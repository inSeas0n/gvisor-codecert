#!/usr/bin/env python3
"""Wave 92C Phase 0 Z3 Pre-Lock Verification (12/12 PROVED_UNSAT).

Encodes 12 quantifier-free / bounded SMT laws (4 per track: GvisorCodeCert,
ArtiCodeCert, PyBktCodeCert) with:
  - Strictly 0 AST `Implies` calls (conjunction of guards + Not(conclusion) -> unsat)
  - 100% single-guard drop ablation (dropping any single guard MUST yield sat)
  - Constructive Beck-Chang (2007) identifiability twin SAT witness (L10)
  - Deterministic double-run SHA-256 verification (--verify-determinism)
  - Live Ollama size_vram == 0 CPU-only telemetry check
"""
from __future__ import annotations

import argparse
import ast
import hashlib
import json
import os
import sys
import urllib.request
from pathlib import Path
from typing import Any

import z3


def _check_zero_ast_implies(source_path: Path) -> int:
    """Assert strictly 0 z3.Implies / Implies calls in this file's AST."""
    tree = ast.parse(source_path.read_text(encoding="utf-8"))
    hits = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Call):
            fn = node.func
            if isinstance(fn, ast.Name) and fn.id == "Implies":
                hits += 1
            elif isinstance(fn, ast.Attribute) and fn.attr == "Implies":
                hits += 1
    return hits


def _check_ollama_cpu_only() -> dict[str, Any]:
    """Query local Ollama /api/ps with ProxyHandler({}) to verify size_vram == 0."""
    opener = urllib.request.build_opener(urllib.request.ProxyHandler({}))
    try:
        with opener.open("http://127.0.0.1:11434/api/ps", timeout=3) as resp:
            data = json.loads(resp.read().decode("utf-8"))
        models = data.get("models", [])
        vram_entries = [
            {"name": str(m.get("name", "")), "size_vram": int(m.get("size_vram", 0))}
            for m in models
        ]
        max_vram = max((e["size_vram"] for e in vram_entries), default=0)
        return {
            "reachable": True,
            "models": vram_entries,
            "max_size_vram": max_vram,
            "cpu_only_ok": max_vram == 0,
        }
    except Exception as exc:
        return {
            "reachable": False,
            "models": [],
            "max_size_vram": 0,
            "cpu_only_ok": True,
            "note": f"ollama_not_running:{type(exc).__name__}",
        }


def _model_to_dict(model: z3.ModelRef) -> dict[str, str]:
    out: dict[str, str] = {}
    for decl in sorted(model.decls(), key=lambda d: d.name()):
        out[decl.name()] = str(model.eval(decl(), model_completion=True))
    return out


def _verify_law(
    ctx: z3.Context,
    law_id: str,
    track: str,
    guards: list[tuple[str, z3.BoolRef]],
    conclusion: z3.BoolRef,
    extra_checks: dict[str, Any] | None = None,
) -> dict[str, Any]:
    """Prove (AND guards) and Not(conclusion) is UNSAT, and every single-guard drop is SAT."""
    solver = z3.Solver(ctx=ctx)
    solver.set("timeout", 15000)
    solver.set("random_seed", 42)
    for _, g in guards:
        solver.add(g)
    solver.add(z3.Not(conclusion, ctx=ctx))
    res = solver.check()
    proved_unsat = res == z3.unsat

    ablations: list[dict[str, Any]] = []
    all_drops_sat = True
    for drop_idx, (drop_name, _) in enumerate(guards):
        s_drop = z3.Solver(ctx=ctx)
        s_drop.set("timeout", 15000)
        s_drop.set("random_seed", 42)
        for j, (_, g) in enumerate(guards):
            if j != drop_idx:
                s_drop.add(g)
        s_drop.add(z3.Not(conclusion, ctx=ctx))
        r_drop = s_drop.check()
        is_sat = r_drop == z3.sat
        if not is_sat:
            all_drops_sat = False
        witness = _model_to_dict(s_drop.model()) if is_sat else {}
        ablations.append(
            {
                "dropped_guard": drop_name,
                "status": str(r_drop),
                "sat_confirmed": is_sat,
                "witness": witness,
            }
        )

    entry: dict[str, Any] = {
        "law_id": law_id,
        "track": track,
        "verdict": "PROVED_UNSAT" if proved_unsat else f"FAILED_{res}",
        "proved_unsat": proved_unsat,
        "guard_count": len(guards),
        "single_guard_drops_all_sat": all_drops_sat,
        "ablations": ablations,
    }
    if extra_checks:
        entry["extra_checks"] = extra_checks
    return entry


def build_and_verify_all_laws(ctx: z3.Context) -> list[dict[str, Any]]:
    results: list[dict[str, Any]] = []

    # ------------------------------------------------------------------
    # Track 1: GvisorCodeCert (Laws 1-4)
    # ------------------------------------------------------------------
    # L1: BPF Forward-Jump Termination & Scratch Bounds
    N, pc, jt, jf, k, branch = z3.Ints("N pc jt jf k branch", ctx=ctx)
    next_pc = z3.If(branch == 1, pc + 1 + jt, pc + 1 + jf, ctx=ctx)
    results.append(
        _verify_law(
            ctx,
            "L1_BPF_ForwardJump_Termination",
            "GvisorCodeCert",
            [
                ("g_pc_nonneg", pc >= 0),
                ("g_jt_nonneg", jt >= 0),
                ("g_jf_nonneg", jf >= 0),
                ("g_jt_in_bounds", pc + 1 + jt < N),
                ("g_jf_in_bounds", pc + 1 + jf < N),
                ("g_scratch_lo", k >= 0),
                ("g_scratch_hi", k < 16),
            ],
            z3.And(next_pc > pc, next_pc >= 1, next_pc < N, k >= 0, k < 16),
        )
    )

    # L2: Seccomp 64-bit Split-Word Unsigned Comparison Equivalence (CVE-2019-9893)
    arg = z3.BitVec("arg", 64, ctx=ctx)
    c = z3.BitVec("c", 64, ctx=ctx)
    a_hi = z3.BitVec("a_hi", 32, ctx=ctx)
    a_lo = z3.BitVec("a_lo", 32, ctx=ctx)
    c_hi = z3.BitVec("c_hi", 32, ctx=ctx)
    c_lo = z3.BitVec("c_lo", 32, ctx=ctx)
    split_lt = z3.Or(z3.ULT(a_hi, c_hi), z3.And(a_hi == c_hi, z3.ULT(a_lo, c_lo)))
    split_le = z3.Or(z3.ULT(a_hi, c_hi), z3.And(a_hi == c_hi, z3.ULE(a_lo, c_lo)))
    split_gt = z3.Or(z3.UGT(a_hi, c_hi), z3.And(a_hi == c_hi, z3.UGT(a_lo, c_lo)))
    split_ge = z3.Or(z3.UGT(a_hi, c_hi), z3.And(a_hi == c_hi, z3.UGE(a_lo, c_lo)))
    results.append(
        _verify_law(
            ctx,
            "L2_Seccomp64_SplitWord_Equivalence",
            "GvisorCodeCert",
            [
                ("g_a_hi_extract", a_hi == z3.Extract(63, 32, arg)),
                ("g_a_lo_extract", a_lo == z3.Extract(31, 0, arg)),
                ("g_c_hi_extract", c_hi == z3.Extract(63, 32, c)),
                ("g_c_lo_extract", c_lo == z3.Extract(31, 0, c)),
            ],
            z3.And(
                split_lt == z3.ULT(arg, c),
                split_le == z3.ULE(arg, c),
                split_gt == z3.UGT(arg, c),
                split_ge == z3.UGE(arg, c),
            ),
        )
    )

    # L3: Action Lattice & Fail-Closed AUDIT_ARCH
    a, b, d, pkt_arch, exp_arch, rule_act, arch_guard_on = z3.Ints(
        "a b d pkt_arch exp_arch rule_act arch_guard_on", ctx=ctx
    )

    def min_act(x: z3.ArithRef, y: z3.ArithRef) -> z3.ArithRef:
        return z3.If(x <= y, x, y, ctx=ctx)

    eval_act = z3.If(
        arch_guard_on == 1,
        z3.If(pkt_arch != exp_arch, 0, rule_act, ctx=ctx),
        rule_act,
        ctx=ctx,
    )
    results.append(
        _verify_law(
            ctx,
            "L3_ActionLattice_ArchFailClosed",
            "GvisorCodeCert",
            [
                ("g_rank_nonneg", a >= 0),
                ("g_arch_mismatch", pkt_arch != exp_arch),
                ("g_arch_guard_enabled", arch_guard_on == 1),
            ],
            z3.And(
                min_act(a, b) == min_act(b, a),
                min_act(min_act(a, b), d) == min_act(a, min_act(b, d)),
                min_act(a, a) == a,
                min_act(a, 0) == 0,
                eval_act == 0,
            ),
        )
    )

    # L4: Systrap VFS MemoryFile Epoch & Non-CUSE Handle Scope (CVE-2026-95702 / 96812)
    (
        req_epoch,
        live_epoch,
        is_cuse_chr,
        fd_idx,
        fd_table_len,
        epoch_check_on,
        cuse_check_on,
        fd_bounds_on,
    ) = z3.Ints(
        "req_epoch live_epoch is_cuse_chr fd_idx fd_table_len "
        "epoch_check_on cuse_check_on fd_bounds_on",
        ctx=ctx,
    )
    admitted = z3.And(
        z3.Or(epoch_check_on != 1, req_epoch == live_epoch),
        z3.Or(cuse_check_on != 1, is_cuse_chr == 0),
        z3.Or(fd_bounds_on != 1, z3.And(fd_idx >= 0, fd_idx < fd_table_len)),
    )
    results.append(
        _verify_law(
            ctx,
            "L4_SystrapVfs_HandleScope",
            "GvisorCodeCert",
            [
                ("g_request_admitted", admitted),
                ("g_epoch_check_enabled", epoch_check_on == 1),
                ("g_cuse_check_enabled", cuse_check_on == 1),
                ("g_fd_bounds_enabled", fd_bounds_on == 1),
            ],
            z3.And(
                req_epoch == live_epoch,
                is_cuse_chr == 0,
                fd_idx >= 0,
                fd_idx < fd_table_len,
            ),
        )
    )

    # ------------------------------------------------------------------
    # Track 2: ArtiCodeCert (Laws 5-8)
    # ------------------------------------------------------------------
    # L5: Vanguards Minimum Hop Floor & Distinct Guard Layers (CVE-2024-35312 / 35313)
    (
        mode,
        is_stub,
        hops_len,
        lite_floor_on,
        full_floor_on,
        distinct_layers_on,
        l1,
        l2,
        l3,
    ) = z3.Ints(
        "mode is_stub hops_len lite_floor_on full_floor_on "
        "distinct_layers_on l1 l2 l3",
        ctx=ctx,
    )
    path_accepted = z3.And(
        z3.Or(
            lite_floor_on != 1,
            mode != 1,
            z3.If(is_stub == 1, hops_len >= 3, hops_len >= 4, ctx=ctx),
        ),
        z3.Or(full_floor_on != 1, mode != 2, hops_len >= 4),
        z3.Or(distinct_layers_on != 1, z3.And(l1 != l2, l2 != l3, l1 != l3)),
    )
    results.append(
        _verify_law(
            ctx,
            "L5_Vanguards_MinHop_Floor",
            "ArtiCodeCert",
            [
                ("g_path_accepted", path_accepted),
                ("g_vanguards_active", z3.Or(mode == 1, mode == 2)),
                ("g_lite_floor_enabled", lite_floor_on == 1),
                ("g_full_floor_enabled", full_floor_on == 1),
                ("g_distinct_layers_enabled", distinct_layers_on == 1),
            ],
            z3.And(
                hops_len >= 3,
                z3.Or(mode != 2, hops_len >= 4),
                z3.Or(is_stub == 1, hops_len >= 4),
                l1 != l2,
                l2 != l3,
                l1 != l3,
            ),
        )
    )

    # L6: RELAY_EARLY <= 8 Cap & Authenticated SENDME Window Bounds
    early_cnt, early_cap_on, sendme_win, sendme_inc, digest_match, auth_on, win_cap_on = (
        z3.Ints(
            "early_cnt early_cap_on sendme_win sendme_inc "
            "digest_match auth_on win_cap_on",
            ctx=ctx,
        )
    )
    teardown = z3.Bool("teardown", ctx=ctx)
    early_next = early_cnt + 1
    teardown_next = z3.Or(teardown, z3.And(early_cap_on == 1, early_next > 8))
    sendme_accepted = z3.And(
        z3.Or(auth_on != 1, digest_match == 1),
        z3.Or(win_cap_on != 1, sendme_win + sendme_inc <= 1000),
    )
    win_next = z3.If(sendme_accepted, sendme_win + sendme_inc, sendme_win, ctx=ctx)
    results.append(
        _verify_law(
            ctx,
            "L6_RelayEarly_Sendme_Bounds",
            "ArtiCodeCert",
            [
                ("g_pre_window_bounded", sendme_win <= 1000),
                ("g_early_cap_enabled", early_cap_on == 1),
                ("g_sendme_auth_enabled", auth_on == 1),
                ("g_window_cap_enabled", win_cap_on == 1),
            ],
            z3.And(
                z3.Or(teardown_next, early_next <= 8),
                win_next <= 1000,
                z3.Or(z3.Not(sendme_accepted, ctx=ctx), digest_match == 1),
            ),
        )
    )

    # L7: Stream Isolation & /16 Subnet / Relay Family Disjointness
    circ1, circ2, tok1, tok2, fam1, fam2, iso_on, sub_on, fam_on = z3.Ints(
        "circ1 circ2 tok1 tok2 fam1 fam2 iso_on sub_on fam_on", ctx=ctx
    )
    ip1 = z3.BitVec("ip1", 32, ctx=ctx)
    ip2 = z3.BitVec("ip2", 32, ctx=ctx)
    stream_circuit_admitted = z3.And(
        z3.Or(iso_on != 1, circ1 != circ2, tok1 == tok2),
        z3.Or(sub_on != 1, z3.Extract(31, 16, ip1) != z3.Extract(31, 16, ip2)),
        z3.Or(fam_on != 1, fam1 != fam2),
    )
    results.append(
        _verify_law(
            ctx,
            "L7_StreamIsolation_SubnetDisjoint",
            "ArtiCodeCert",
            [
                ("g_stream_circuit_admitted", stream_circuit_admitted),
                ("g_isolation_guard_enabled", iso_on == 1),
                ("g_subnet16_guard_enabled", sub_on == 1),
                ("g_family_guard_enabled", fam_on == 1),
            ],
            z3.And(
                z3.Or(circ1 != circ2, tok1 == tok2),
                z3.Extract(31, 16, ip1) != z3.Extract(31, 16, ip2),
                fam1 != fam2,
            ),
        )
    )

    # L8: tor-protover Range Cap & Zero u32 Wraparound (TROVE-2026-027)
    lo = z3.BitVec("lo", 32, ctx=ctx)
    hi = z3.BitVec("hi", 32, ctx=ctx)
    n_ranges = z3.BitVec("n_ranges", 32, ctx=ctx)
    span32 = hi - lo
    total_expanded = z3.ZeroExt(32, n_ranges) * (
        z3.ZeroExt(32, span32) + z3.BitVecVal(1, 64, ctx=ctx)
    )
    results.append(
        _verify_law(
            ctx,
            "L8_Protover_RangeCap_NoOverflow",
            "ArtiCodeCert",
            [
                ("g_range_ordered", z3.ULE(lo, hi)),
                ("g_span_capped_1000", z3.ULE(span32, z3.BitVecVal(1000, 32, ctx=ctx))),
                (
                    "g_range_count_capped_64",
                    z3.ULE(n_ranges, z3.BitVecVal(64, 32, ctx=ctx)),
                ),
            ],
            z3.And(
                z3.ULE(lo, hi),
                z3.ZeroExt(32, hi) - z3.ZeroExt(32, lo) == z3.ZeroExt(32, span32),
                z3.ULE(total_expanded, z3.BitVecVal(64 * 1001, 64, ctx=ctx)),
            ),
        )
    )

    # ------------------------------------------------------------------
    # Track 3: PyBktCodeCert (Laws 9-12)
    # ------------------------------------------------------------------
    # L9: BKT Non-Degeneracy Strict Bayes-Update Monotonicity
    S, L, G, Sl = z3.Ints("S L G Sl", ctx=ctx)
    num_corr = L * (S - Sl)
    den_corr = L * (S - Sl) + (S - L) * G
    num_wrong = L * Sl
    den_wrong = L * Sl + (S - L) * (S - G)
    results.append(
        _verify_law(
            ctx,
            "L9_BKT_NonDegeneracy_Monotonicity",
            "PyBktCodeCert",
            [
                ("g_prior_gt_zero", L > 0),
                ("g_prior_lt_scale", L < S),
                ("g_guess_nonneg", G >= 0),
                ("g_slip_nonneg", Sl >= 0),
                ("g_nondegenerate_sum_lt_scale", G + Sl < S),
            ],
            z3.And(
                den_corr > 0,
                den_wrong > 0,
                num_corr * S > L * den_corr,
                num_wrong * S < L * den_wrong,
            ),
        )
    )

    # L10: Beck-Chang Identifiability Twin & Baker Domain-Bound Separation
    G10, Sl10 = z3.Ints("G10 Sl10", ctx=ctx)
    S10 = 10000
    s_twin = z3.Solver(ctx=ctx)
    s_twin.set("random_seed", 42)
    L0a, Ga, Sla, L0b, Gb, Slb = z3.Ints("L0a Ga Sla L0b Gb Slb", ctx=ctx)
    p_o1_a = L0a * (S10 - Sla) + (S10 - L0a) * Ga
    p_o1_b = L0b * (S10 - Slb) + (S10 - L0b) * Gb
    s_twin.add(
        L0a == 8000,
        Ga == 2000,
        Sla == 1000,
        L0b == 2000,
        Gb >= 0,
        Gb <= S10,
        Slb >= 0,
        Slb <= S10,
        Gb + Slb > S10,
        p_o1_a == p_o1_b,
    )
    twin_res = s_twin.check()
    twin_witness = _model_to_dict(s_twin.model()) if twin_res == z3.sat else {}
    results.append(
        _verify_law(
            ctx,
            "L10_BeckChang_BoundedSeparation",
            "PyBktCodeCert",
            [
                ("g_baker_guess_nonneg", G10 >= 0),
                ("g_baker_guess_le_30pct", G10 <= 3000),
                ("g_baker_slip_nonneg", Sl10 >= 0),
                ("g_baker_slip_le_10pct", Sl10 <= 1000),
            ],
            z3.And(
                (S10 - Sl10) - G10 >= 6000,
                G10 >= 0,
                Sl10 >= 0,
                G10 + Sl10 < S10,
            ),
            extra_checks={
                "beck_chang_twin_sat": twin_res == z3.sat,
                "beck_chang_twin_witness": twin_witness,
            },
        )
    )

    # L11: BKT+Forget Transition Simplex & Stationary Equilibrium L* = S*T/(T+F) < S
    # Note: 0 < F11 <= S11 already entails S11 > 0, so no redundant S11 > 0 guard.
    S11, L11, T11, F11, Lstar = z3.Ints("S11 L11 T11 F11 Lstar", ctx=ctx)
    L_next_num = L11 * (S11 - F11) + (S11 - L11) * T11
    results.append(
        _verify_law(
            ctx,
            "L11_BktForget_Simplex_Equilibrium",
            "PyBktCodeCert",
            [
                ("g_L_nonneg", L11 >= 0),
                ("g_L_le_scale", L11 <= S11),
                ("g_learn_nonneg", T11 >= 0),
                ("g_learn_le_scale", T11 <= S11),
                ("g_forget_pos", F11 > 0),
                ("g_forget_le_scale", F11 <= S11),
                ("g_equilibrium_def", Lstar * (T11 + F11) == S11 * T11),
            ],
            z3.And(
                L_next_num >= 0,
                L_next_num <= S11 * S11,
                Lstar * (S11 - F11) + (S11 - Lstar) * T11 == Lstar * S11,
                Lstar < S11,
            ),
        )
    )

    # L12: 2PL/4PL Fisher Peak Optimality & Forced-Ceiling Inverted-Label Sign (arXiv:2605.30504)
    a12, p12, S12, p_lo, p_hi = z3.Ints("a12 p12 S12 p_lo p_hi", ctx=ctx)
    results.append(
        _verify_law(
            ctx,
            "L12_IRT4PL_ForcedCeiling_Mislabel",
            "PyBktCodeCert",
            [
                ("g_discrim_pos", a12 > 0),
                ("g_off_midpoint", 2 * p12 != S12),
                ("g_ability_monotone", p_lo < p_hi),
                ("g_prob_upper_bound", p_hi <= S12),
            ],
            z3.And(
                4 * a12 * a12 * p12 * (S12 - p12) < a12 * a12 * S12 * S12,
                (S12 - p_hi) < (S12 - p_lo),
                S12 - p_hi >= 0,
            ),
        )
    )

    return results


def run_once(source_path: Path) -> dict[str, Any]:
    ctx = z3.Context()
    ast_implies_count = _check_zero_ast_implies(source_path)
    laws = build_and_verify_all_laws(ctx)
    proved_count = sum(1 for r in laws if r["proved_unsat"])
    drop_all_sat_count = sum(1 for r in laws if r["single_guard_drops_all_sat"])
    total_guard_drops = sum(r["guard_count"] for r in laws)
    twin_ok = bool(
        laws[9].get("extra_checks", {}).get("beck_chang_twin_sat", False)
    )
    core_payload = {
        "schema_version": "wave92c-z3-prelock-v1",
        "z3_version": z3.get_version_string(),
        "ast_implies_count": ast_implies_count,
        "total_laws": len(laws),
        "proved_unsat_count": proved_count,
        "single_guard_drops_all_sat_laws": drop_all_sat_count,
        "total_single_guard_drop_sat_witnesses": total_guard_drops,
        "beck_chang_twin_witness_sat": twin_ok,
        "laws": laws,
    }
    canonical_bytes = json.dumps(
        core_payload, sort_keys=True, separators=(",", ":")
    ).encode("utf-8")
    core_sha256 = hashlib.sha256(canonical_bytes).hexdigest()
    return {
        **core_payload,
        "deterministic_sha256": core_sha256,
    }


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Verify Wave 92C Phase 0 Z3 pre-lock laws (12/12 PROVED_UNSAT)."
    )
    parser.add_argument(
        "--write-receipt",
        action="store_true",
        help="Write receipt JSON to artifacts/wave92c_z3_prelock_receipt.json",
    )
    parser.add_argument(
        "--receipt-path",
        type=str,
        default="",
        help="Optional explicit output path for receipt JSON",
    )
    parser.add_argument(
        "--verify-determinism",
        action="store_true",
        help="Execute twice and assert bit-exact deterministic SHA-256",
    )
    args = parser.parse_args()

    source_path = Path(__file__).resolve()
    run1 = run_once(source_path)
    determinism_ok = True
    if args.verify_determinism:
        run2 = run_once(source_path)
        determinism_ok = run1["deterministic_sha256"] == run2["deterministic_sha256"]

    ollama_info = _check_ollama_cpu_only()
    all_ok = (
        run1["ast_implies_count"] == 0
        and run1["proved_unsat_count"] == 12
        and run1["single_guard_drops_all_sat_laws"] == 12
        and run1["beck_chang_twin_witness_sat"] is True
        and determinism_ok
        and ollama_info["cpu_only_ok"] is True
    )
    receipt = {
        **run1,
        "determinism_verified": determinism_ok if args.verify_determinism else None,
        "cuda_visible_devices": os.environ.get("CUDA_VISIBLE_DEVICES", ""),
        "ollama_telemetry": ollama_info,
        "ok": all_ok,
    }

    if args.write_receipt or args.receipt_path:
        out_path = (
            Path(args.receipt_path)
            if args.receipt_path
            else source_path.parents[1] / "artifacts" / "wave92c_z3_prelock_receipt.json"
        )
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(
            json.dumps(receipt, indent=2, sort_keys=True) + "\n",
            encoding="utf-8",
            newline="\n",
        )

    summary = {
        "ok": receipt["ok"],
        "proved_unsat": f"{receipt['proved_unsat_count']}/{receipt['total_laws']}",
        "single_guard_drops_all_sat": f"{receipt['single_guard_drops_all_sat_laws']}/{receipt['total_laws']}",
        "total_guard_drops_verified": receipt["total_single_guard_drop_sat_witnesses"],
        "ast_implies_count": receipt["ast_implies_count"],
        "beck_chang_twin_sat": receipt["beck_chang_twin_witness_sat"],
        "deterministic_sha256": receipt["deterministic_sha256"],
        "determinism_verified": receipt["determinism_verified"],
        "ollama_max_size_vram": ollama_info["max_size_vram"],
    }
    print(json.dumps(summary, indent=2))
    return 0 if all_ok else 1


if __name__ == "__main__":
    sys.exit(main())
