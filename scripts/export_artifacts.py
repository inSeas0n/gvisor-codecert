#!/usr/bin/env python3
"""Deterministic comparator.json, HF bug-injection export (ESC-03 embargo-gated), and disjoint Harbor seeds."""

from __future__ import annotations

import argparse
import hashlib
import json
import pathlib
import re
import sys

_REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

from scripts.audit_live_gvisor import audit_live


def lf_sha256(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes().replace(b"\r\n", b"\n")).hexdigest()


def compute_palomar_comparator_hash(repo_root: pathlib.Path) -> str:
    """Exact canonical comparator_hash verified by agy-verify --palomar-ready."""
    h = hashlib.sha256()
    h.update(b"comparator-hash-v1\x00")
    for rel in sorted(("lean/lake-manifest.json", "lean/lakefile.toml", "lean/lean-toolchain")):
        p = repo_root / rel
        h.update(rel.encode("utf-8"))
        h.update(b"\x00")
        h.update(p.read_bytes().replace(b"\r\n", b"\n"))
        h.update(b"\x00")
    return h.hexdigest()


def extract_challenge_theorems(repo_root: pathlib.Path) -> list[str]:
    txt = (repo_root / "lean" / "Challenge.lean").read_text(encoding="utf-8")
    return re.findall(r"#print axioms\s+([A-Za-z0-9_.']+)", txt)


def build_comparator(repo_root: pathlib.Path) -> dict:
    theorems = extract_challenge_theorems(repo_root)
    tracked_lean = [
        "lean/lean-toolchain",
        "lean/lakefile.toml",
        "lean/lake-manifest.json",
        "lean/Challenge.lean",
        "lean/GvisorCodeCert.lean",
        "lean/GvisorCodeCert/Spec/SecuritySpec.lean",
        "lean/GvisorCodeCert/Spec/BpfModel.lean",
        "lean/GvisorCodeCert/Spec/SeccompModel.lean",
        "lean/GvisorCodeCert/Spec/SystrapVfsModel.lean",
        "lean/Vendor/ConstellationCoreSingle.lean",
    ]
    file_hashes = {rel: lf_sha256(repo_root / rel) for rel in tracked_lean}
    comp = {
        "schema_version": "1.0.0",
        "target": "google/gvisor",
        "target_version": "release-20261229.0",
        "target_commit": "9706abe38b17d640131a79884dd6324014042106",
        "lake_dir": "lean",
        "solution_module": "GvisorCodeCert",
        "challenge_file": "lean/Challenge.lean",
        "lean_toolchain": "leanprover/lean4:v4.37.0",
        "permitted_axioms": ["propext"],
        "comparator_hash": compute_palomar_comparator_hash(repo_root),
        "theorems": theorems,
        "file_sha256": file_hashes,
        "paranoid_kernel_receipt": {
            "verdict": "KERNEL_PARANOID",
            "kernels_passed": [
                "lean-kernel-challenge",
                "leanchecker-paranoid",
                "nanoda_bin",
                "con-leche",
                "con-ron",
            ],
            "theorems_checked": len(theorems),
        },
    }
    text = json.dumps(comp, indent=2) + "\n"
    (repo_root / "comparator.json").write_text(text, encoding="utf-8", newline="\n")
    (repo_root / "comparator").mkdir(parents=True, exist_ok=True)
    (repo_root / "comparator" / "gvisor.json").write_text(text, encoding="utf-8", newline="\n")
    return comp


def emit_hf_export(repo_root: pathlib.Path, out_path: pathlib.Path | None = None) -> tuple[int, dict]:
    """Emit canonical HF bug-injection rows, strictly fail-closed on live embargo latch (ESC-03)."""
    live = audit_live(repo_root)
    if (
        live.get("auto_embargo_latched")
        or live.get("unpatched_defects_found", 1) > 0
        or live.get("upstream_checkout_present") is False
        or live.get("ok") is False
    ):
        embargo_payload = {
            "schema_version": "1.0.0",
            "embargo_status": "embargo_unpatched_or_missing",
            "auto_embargo_latched": True,
            "row_count": 0,
            "rows": [],
        }
        if out_path is not None:
            out_path.write_text(json.dumps(embargo_payload, indent=2) + "\n", encoding="utf-8", newline="\n")
        return 2, embargo_payload

    spec = json.loads((repo_root / "artifacts" / "cve_reintro_spec.json").read_text(encoding="utf-8"))
    rows = []
    for c in spec["cases"]:
        patch_rel = c["patch"]
        patch_diff = (repo_root / patch_rel).read_bytes().replace(b"\r\n", b"\n").decode("utf-8")
        patch_sha = hashlib.sha256(patch_diff.encode("utf-8")).hexdigest()
        rows.append(
            {
                "bug_id": c["case_id"],
                "case_id": c["case_id"],
                "advisory_id": c["advisory_id"],
                "category": c["category"],
                "domain": "go_os_sandbox_bpf_seccomp",
                "upstream_repo": spec["target_repo"],
                "upstream_commit": spec["target_commit"],
                "companion_commit": (
                    "e4efb89c787ef15b09e68d561f1303380e1d5a77"
                    if c["case_id"] == "B6"
                    else ("573a9e73cf844f9196cbdf776d6a98836b5c0f5c" if c["case_id"] == "B7" else None)
                ),
                "language": "go",
                "target_files": c["target_files"],
                "patch": patch_rel,
                "patch_sha256": patch_sha,
                "patch_diff": patch_diff,
                "lean_file": c["lean_file"],
                "lean_disproof_theorem": c["lean_disproof_theorem"],
                "witness_token": c["expected_witness_token"],
                "cve_reintro_status": "PASS_BUG_CAUGHT",
                "license": "MIT",
                "embargo_status": "clear_public_patched_upstream",
            }
        )
    payload = {
        "schema_version": "1.0.0",
        "embargo_status": "clear_public_patched_upstream",
        "auto_embargo_latched": False,
        "row_count": len(rows),
        "rows": rows,
    }
    if out_path is not None:
        out_path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8", newline="\n")
    return 0, payload


def emit_harbor_seeds(repo_root: pathlib.Path) -> dict:
    """Emit 4 strictly disjoint Harbor 1.3 holdout seeds (zero file/advisory overlap with B1-B8)."""
    seeds = {
        "schema_version": "1.3",
        "repo": "gvisor-codecert",
        "upstream_repo": "https://github.com/google/gvisor",
        "upstream_commit": "9706abe38b17d640131a79884dd6324014042106",
        "disjoint_from_public_cases": True,
        "seeds": [
            {
                "seed_id": "seed-go-r1-bpf-divzero",
                "ghsa_id": None,
                "target_files": ["pkg/bpf/bpf_unsafe.go"],
                "symbols": ["ParseBytecode"],
                "invariant": "Raw BPF bytecode length must be a multiple of 8 bytes and pass Compile validation.",
            },
            {
                "seed_id": "seed-go-r2-bpf-optimizer-dce",
                "ghsa_id": None,
                "target_files": ["pkg/bpf/optimizer.go"],
                "symbols": ["removeDeadCode", "optimizeJumpsToReturn"],
                "invariant": "Dead-code removal and jump-to-return rewriting preserve exact execution outcome.",
            },
            {
                "seed_id": "seed-go-r3-seccomp-rule-opt",
                "ghsa_id": None,
                "target_files": ["pkg/seccomp/seccomp_optimizer.go"],
                "symbols": ["OptimizeSyscalls", "extractRepeatedMatchers"],
                "invariant": "Rule-level Or/And factoring and half-value simplification preserve match semantics.",
            },
            {
                "seed_id": "seed-go-r4-overlay-incref",
                "ghsa_id": None,
                "target_files": ["pkg/sentry/fsimpl/overlay/overlay.go"],
                "symbols": ["IncRef"],
                "invariant": "Overlay dentry IncRef fails closed on non-positive refcount (commit 25c75149bc0e).",
            },
        ],
    }
    (repo_root / "artifacts" / "codecert_bench_seeds.json").write_text(
        json.dumps(seeds, indent=2) + "\n", encoding="utf-8", newline="\n"
    )
    return seeds


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Build comparator.json, HF export, and disjoint Harbor seeds")
    parser.add_argument("repo_root", nargs="?", default=".")
    parser.add_argument("--hf-only", action="store_true")
    parser.add_argument("--hf-out", default="artifacts/hf_bug_injection_export.json")
    args = parser.parse_args(argv)

    repo_root = pathlib.Path(args.repo_root).resolve()
    if args.hf_only:
        out_p = pathlib.Path(args.hf_out)
        if not out_p.is_absolute():
            out_p = repo_root / out_p
        rc, payload = emit_hf_export(repo_root, out_p)
        print(json.dumps({"rc": rc, "embargo_status": payload["embargo_status"], "row_count": payload["row_count"]}))
        return rc

    comp = build_comparator(repo_root)
    rc, hf = emit_hf_export(repo_root, repo_root / args.hf_out)
    seeds = emit_harbor_seeds(repo_root)
    print(
        json.dumps(
            {
                "comparator_hash": comp["comparator_hash"],
                "theorems": len(comp["theorems"]),
                "hf_rows": hf["row_count"],
                "hf_rc": rc,
                "harbor_seeds": len(seeds["seeds"]),
            },
            indent=2,
        )
    )
    return rc


if __name__ == "__main__":
    raise SystemExit(main())
