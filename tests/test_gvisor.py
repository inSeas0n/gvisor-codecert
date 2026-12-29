#!/usr/bin/env python3
"""End-to-end verification test suite for GvisorCodeCert v1.0.0."""

from __future__ import annotations

import hashlib
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys

import pytest
import z3

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from scripts.audit_live_gvisor import audit_live
from scripts.export_artifacts import (
    compute_palomar_comparator_hash,
    emit_hf_export,
    extract_challenge_theorems,
    lf_sha256,
)
from scripts.trust_audit import audit_boundary, run_self_test, scan_lean_forbidden, scan_python_forbidden

ALLOWED_PUBLIC_CODECERT_SLUGS = {
    "gvisor-codecert",
    "libcrux-codecert",
    "wasmtime-codecert",
}

WORKSTATION_LEAK_RE = re.compile(
    r"(?:[A-Za-z]:[/\\]+(?:Users|"
    + r"Anti"
    + r"gravity)|App"
    + r"Data[/\\]+Local[/\\]+Temp)"
)
CODECERT_SLUG_RE = re.compile(r"\b[a-z0-9_-]+-codecert\b")


def test_phase0_z3_prelock_receipt_and_determinism() -> None:
    receipt_path = REPO_ROOT / "artifacts" / "wave92c_z3_prelock_receipt.json"
    script_path = REPO_ROOT / "scripts" / "verify_wave92c_z3_laws.py"
    assert receipt_path.is_file()
    assert script_path.is_file()

    disk_receipt = json.loads(receipt_path.read_text(encoding="utf-8"))
    assert disk_receipt["ok"] is True
    assert disk_receipt["ast_implies_count"] == 0
    assert disk_receipt["proved_unsat_count"] == 12
    assert disk_receipt["total_laws"] == 12
    assert disk_receipt["single_guard_drops_all_sat_laws"] == 12
    assert disk_receipt["determinism_verified"] is True

    proc = subprocess.run(
        [sys.executable, str(script_path), "--verify-determinism"],
        cwd=REPO_ROOT,
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 0, f"Z3 prelock failed:\n{proc.stdout}\n{proc.stderr}"
    live_summary = json.loads(proc.stdout)
    assert live_summary["ok"] is True and live_summary["proved_unsat"] == "12/12"
    assert live_summary["ast_implies_count"] == 0 and live_summary["determinism_verified"] is True
    assert len(live_summary["deterministic_sha256"]) == 64
    if z3.get_version_string() == disk_receipt["z3_version"]:
        assert live_summary["deterministic_sha256"] == disk_receipt["deterministic_sha256"]


def test_upstream_pin_matches_live_gvisor() -> None:
    pin_path = REPO_ROOT / "artifacts" / "upstream_pin.json"
    gv_root = REPO_ROOT / "third_party" / "gvisor"
    assert pin_path.is_file()
    pin = json.loads(pin_path.read_text(encoding="utf-8"))
    assert pin["upstream_tag"] == "release-20261229.0"
    assert pin["upstream_commit"] == "9706abe38b17d640131a79884dd6324014042106"
    assert pin["license"] == "Apache-2.0"

    if gv_root.is_dir():
        head = subprocess.check_output(["git", "-C", str(gv_root), "rev-parse", "HEAD"], text=True).strip()
        assert head == pin["upstream_commit"]
        for rel, expected_sha in pin["core_files_sha256"].items():
            fp = gv_root / rel
            assert fp.is_file(), f"missing pinned upstream file {rel}"
            actual = hashlib.sha256(fp.read_bytes().replace(b"\r\n", b"\n")).hexdigest()
            assert actual == expected_sha, f"SHA-256 mismatch on {rel}"


def test_constellation_core_vendor_pin_exact() -> None:
    pin = json.loads((REPO_ROOT / "artifacts" / "constellation_core_pin.json").read_text(encoding="utf-8"))
    vendor_file = REPO_ROOT / "lean" / "Vendor" / "ConstellationCoreSingle.lean"
    assert vendor_file.is_file()
    raw = vendor_file.read_bytes()
    assert b"\r" not in raw, "ConstellationCoreSingle.lean must be LF-only"
    sha = hashlib.sha256(raw).hexdigest()
    assert sha == "b9877e00382c81ca097945ea56baa6586d7295593c84e319533959b1c12d3c14"
    assert sha == pin["sha256"]
    assert pin["excluded_from_tier1_tcb"] is True


def test_lean_verify_axioms_and_challenge_pins() -> None:
    va_txt = (REPO_ROOT / "lean" / "VerifyAxioms.lean").read_text(encoding="utf-8")
    info_lines = re.findall(r"^info:\s+(.+)$", va_txt, re.MULTILINE)
    assert len(info_lines) == 70, f"expected 70 verified theorem axiom pins, got {len(info_lines)}"
    zero_ax = 0
    propext_only = 0
    for ln in info_lines:
        assert "Classical.choice" not in ln, f"Classical.choice found: {ln}"
        assert "Quot.sound" not in ln, f"Quot.sound found: {ln}"
        assert "sorryAx" not in ln, f"sorryAx found: {ln}"
        assert "Lean.ofReduceBool" not in ln, f"native_decide found: {ln}"
        if "does not depend on any axioms" in ln:
            zero_ax += 1
        elif "depends on axioms: [propext]" in ln:
            propext_only += 1
        else:
            pytest.fail(f"unexpected axiom line: {ln}")
    assert zero_ax == 49
    assert propext_only == 21

    comp = json.loads((REPO_ROOT / "comparator.json").read_text(encoding="utf-8"))
    comp_mirror = json.loads((REPO_ROOT / "comparator" / "gvisor.json").read_text(encoding="utf-8"))
    assert comp == comp_mirror
    assert comp["comparator_hash"] == compute_palomar_comparator_hash(REPO_ROOT)
    assert comp["theorems"] == extract_challenge_theorems(REPO_ROOT)
    assert len(comp["theorems"]) == 46
    for rel, expected_sha in comp["file_sha256"].items():
        assert lf_sha256(REPO_ROOT / rel) == expected_sha, f"comparator file_sha256 drift: {rel}"


def test_lean_negative_controls_genuine_kernel_refutations() -> None:
    neg_dir = REPO_ROOT / "lean" / "neg"
    names = sorted(p.name for p in neg_dir.glob("*.lean"))
    assert [n for n in names if n.startswith("Neg")] == [], "NTFS case-safety: use lowercase neg_*.lean only"
    neg_files = sorted(neg_dir.glob("neg_*.lean"))
    assert len(neg_files) == 8

    forbidden_toolchain_errs = (
        "unknown module prefix",
        "expected token",
        "invalid -D",
        "file not found",
        "object file",
    )
    for nf in neg_files:
        proc = subprocess.run(
            ["lake", "env", "lean", "-D", "warningAsError=true", "-D", "warn.sorry=true", str(nf)],
            cwd=REPO_ROOT / "lean",
            capture_output=True,
            text=True,
            check=False,
        )
        combined = (proc.stdout or "") + (proc.stderr or "")
        assert proc.returncode != 0, f"negative control {nf.name} unexpectedly passed!"
        for bad in forbidden_toolchain_errs:
            assert bad not in combined, f"{nf.name} failed with toolchain error ({bad}):\n{combined}"
        assert (
            "proved that the proposition" in combined
            or "Tactic `rfl` failed" in combined
            or "type mismatch" in combined
            or "unsolved goals" in combined
        ), f"{nf.name} lacked semantic Lean kernel refutation marker:\n{combined}"


def test_emit_golden_vectors_stdout_exact_parity() -> None:
    proc = subprocess.run(
        ["lake", "env", "lean", "-D", "warningAsError=true", "-D", "warn.sorry=true", "--run", "EmitGoldenVectors.lean", "--stdout"],
        cwd=REPO_ROOT / "lean",
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 0, f"EmitGoldenVectors failed:\n{proc.stderr}"
    disk = (REPO_ROOT / "artifacts" / "golden_vectors.json").read_text(encoding="utf-8")
    assert proc.stdout.replace("\r\n", "\n") == disk.replace("\r\n", "\n")
    data = json.loads(disk)
    assert data["total_vectors"] == 160
    assert len(data["vectors"]) == 160
    assert sum(v["lean_bit"] for v in data["vectors"]) == 80
    unique_keys = {(v["suite"], json.dumps(v["params"], sort_keys=True)) for v in data["vectors"]}
    assert len(unique_keys) == 160


def test_trust_audit_self_test_and_dual_tcb_budget() -> None:
    st = run_self_test()
    assert st["ok"] is True, f"trust_audit self-test failed: {st}"
    assert st["checks"]["anti_goodhart_vendor_excluded"] is True
    assert scan_lean_forbidden("def \u00absorryAx\u00bb := 1\n")
    for sample in (
        'import builtins\ng = getattr\ng(builtins, "eval")("1")\n',
        'import builtins\nvars(builtins)["eval"]("1")\n',
        '__builtins__["exec"]("pass")\n',
        'import builtins\nbuiltins.__dict__.get("eval")("1")\n',
        'import pickle\npickle.load(None)\n',
        'from pickle import Unpickler\nUnpickler(None)\n',
        'import _ctypes\n',
        'import subprocess\nopts = {"shell": True}\nsubprocess.run("ls", **opts)\n',
        'import subprocess\ndef run(opts):\n    subprocess.run("ls", **opts)\n',
    ):
        assert scan_python_forbidden(sample), f"missed Python AST evasion: {sample!r}"

    rep = audit_boundary(REPO_ROOT, tier1_max_pct=5.0)
    assert rep["ok"] is True, f"boundary audit failed: {rep['violations']}"
    assert rep["tier1_gate_pass"] is True
    assert rep["strata_4_project_owned"]["tier1_owned_pct"] <= 5.0
    assert rep["strata_4_project_owned"]["partition_sum_exact"] is True
    assert rep["theorems"]["project_owned_public"] == 70

    disk_path = REPO_ROOT / "artifacts" / "trust_boundary_report.json"
    if disk_path.is_file():
        disk = json.loads(disk_path.read_text(encoding="utf-8"))
        assert disk["strata_4_project_owned"] == rep["strata_4_project_owned"]
        assert disk["strata_5_full_repo"] == rep["strata_5_full_repo"]


def test_esc03_unmocked_embargo_latch_fail_closed(tmp_path: pathlib.Path) -> None:
    # 1. Missing upstream checkout latches auto_embargo_latched=True and emits 0 HF rows
    empty_repo = tmp_path / "missing_upstream"
    (empty_repo / "artifacts").mkdir(parents=True)
    live_missing = audit_live(empty_repo)
    assert live_missing["ok"] is False
    assert live_missing["auto_embargo_latched"] is True
    rc1, payload1 = emit_hf_export(empty_repo, empty_repo / "artifacts" / "hf_out.json")
    assert rc1 == 2
    assert payload1["row_count"] == 0
    assert payload1["embargo_status"] == "embargo_unpatched_or_missing"

    # 2. Unpatched upstream (0/8 guards) latches auto_embargo_latched=True
    unpatched_repo = tmp_path / "unpatched_upstream"
    (unpatched_repo / "artifacts").mkdir(parents=True)
    (unpatched_repo / "third_party" / "gvisor").mkdir(parents=True)
    shutil.copy2(REPO_ROOT / "artifacts" / "upstream_pin.json", unpatched_repo / "artifacts" / "upstream_pin.json")
    live_unp = audit_live(unpatched_repo)
    assert live_unp["ok"] is False
    assert live_unp["auto_embargo_latched"] is True
    assert live_unp["unpatched_defects_found"] == 8

    # 3. Direct CLI subprocess with PYTHONPATH stripped must return rc=2 and 0 rows
    cli_out = tmp_path / "cli_hf_out.json"
    clean_env = {k: v for k, v in os.environ.items() if k != "PYTHONPATH"}
    proc = subprocess.run(
        [sys.executable, "-B", str(REPO_ROOT / "scripts" / "export_artifacts.py"), str(empty_repo), "--hf-only", "--hf-out", str(cli_out)],
        cwd=REPO_ROOT,
        env=clean_env,
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 2
    cli_data = json.loads(cli_out.read_text(encoding="utf-8"))
    assert cli_data["row_count"] == 0
    assert cli_data["auto_embargo_latched"] is True


def test_patches_hf_export_and_disjoint_harbor_seeds() -> None:
    spec = json.loads((REPO_ROOT / "artifacts" / "cve_reintro_spec.json").read_text(encoding="utf-8"))
    hf = json.loads((REPO_ROOT / "artifacts" / "hf_bug_injection_export.json").read_text(encoding="utf-8"))
    seeds = json.loads((REPO_ROOT / "artifacts" / "codecert_bench_seeds.json").read_text(encoding="utf-8"))

    assert len(spec["cases"]) == 8
    assert hf["row_count"] == 8
    assert hf["auto_embargo_latched"] is False

    public_files: set[str] = set()
    gv_root = REPO_ROOT / "third_party" / "gvisor"
    for case, row in zip(spec["cases"], hf["rows"], strict=True):
        assert case["case_id"] == row["bug_id"] == row["case_id"]
        assert case["expected_witness_token"] == row["witness_token"]
        pp = REPO_ROOT / case["patch"]
        raw_bytes = pp.read_bytes()
        assert b"\r" not in raw_bytes, f"CR byte found in {case['patch']}"
        sha = hashlib.sha256(raw_bytes).hexdigest()
        assert sha == case["patch_sha256"] == row["patch_sha256"]
        assert hashlib.sha256(row["patch_diff"].encode("utf-8")).hexdigest() == sha
        public_files.update(case["target_files"])
        if gv_root.is_dir():
            chk = subprocess.run(
                ["git", "-C", str(gv_root), "apply", "--check", "--whitespace=nowarn", str(pp)],
                capture_output=True,
                text=True,
                check=False,
            )
            assert chk.returncode == 0, f"git apply --check failed on {case['patch']}: {chk.stderr}"

    # Harbor seeds strictly disjoint from B1-B8 files and exist at pinned HEAD
    assert len(seeds["seeds"]) == 4
    for s in seeds["seeds"]:
        assert s["ghsa_id"] is None
        for tf in s["target_files"]:
            assert tf not in public_files, f"Harbor seed {s['seed_id']} overlaps public target {tf}"
            if gv_root.is_dir():
                assert (gv_root / tf).is_file(), f"Harbor seed target missing at HEAD: {tf}"


def test_formalization_yaml_and_doc_theorem_guards() -> None:
    fy_txt = (REPO_ROOT / "formalization.yaml").read_text(encoding="utf-8")
    assert 'version: "v0.4"' in fy_txt and "golden_vectors: 160" in fy_txt and "lean_neg_files: 8" in fy_txt
    va_txt = (REPO_ROOT / "lean" / "VerifyAxioms.lean").read_text(encoding="utf-8")
    verified_thms = set(re.findall(r"#print axioms\s+([A-Za-z0-9_.']+)", va_txt))
    decls = re.findall(r'declaration:\s+"([^"]+)"', fy_txt)
    assert len(decls) >= 10
    for decl in decls:
        assert decl in verified_thms, f"formalization.yaml declaration unpinned: {decl}"

    # Every backticked GvisorCodeCert.* theorem name in docs/REPORT.md must exist in VerifyAxioms.lean
    report_path = REPO_ROOT / "docs" / "REPORT.md"
    if report_path.is_file():
        report_txt = report_path.read_text(encoding="utf-8")
        for ref in re.findall(r"`(GvisorCodeCert\.[A-Za-z0-9_.']+)`", report_txt):
            leaf = ref.rsplit(".", 1)[-1]
            if leaf == "lean" or (leaf and leaf[0].isupper()):
                continue
            assert ref in verified_thms, f"stale theorem identifier in docs/REPORT.md: {ref}"

    llms = REPO_ROOT / "llms.txt"
    agents = REPO_ROOT / "AGENTS.md"
    if llms.is_file():
        assert len(llms.read_bytes()) <= 2560
    if agents.is_file():
        assert len(agents.read_bytes()) <= 2048


def test_zero_workstation_path_and_embargo_slug_leaks() -> None:
    # Negative unit test proving multi-separator leak regex catches JSON-escaped paths
    probe_json = json.dumps({"repo_root": "C:" + "\\" + "Anti" + "gravity" + "\\" + "foo"})
    assert WORKSTATION_LEAK_RE.search(probe_json) is not None

    skip_dirs = {".git", ".lake", ".venv", "__pycache__", ".pytest_cache", ".ruff_cache", "third_party"}
    for p in REPO_ROOT.rglob("*"):
        if any(part in skip_dirs for part in p.parts) or not p.is_file():
            continue
        if p.suffix.lower() not in {".md", ".json", ".yaml", ".yml", ".txt", ".cff", ".svg", ".toml", ".py", ".go", ".lean", ".diff"}:
            continue
        txt = p.read_text(encoding="utf-8", errors="ignore")
        rel = p.relative_to(REPO_ROOT).as_posix()
        assert WORKSTATION_LEAK_RE.search(txt) is None, f"workstation path leak in {rel}"
        for m in CODECERT_SLUG_RE.finditer(txt):
            slug = m.group(0)
            assert slug in ALLOWED_PUBLIC_CODECERT_SLUGS, f"non-allowlisted codecert slug {slug!r} in {rel}"
