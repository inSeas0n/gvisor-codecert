#!/usr/bin/env python3
"""Isolated TemporaryDirectory() Live Go Parity (160/160) & 8/8 CVE/Mutant Reintroduction Runner."""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile

_REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

from scripts.run_go_witness import run_witness

GVISOR_MINIMAL_PATHS = (
    "go.mod",
    "go.sum",
    "LICENSE",
    "pkg/abi/linux",
    "pkg/bpf",
    "pkg/log",
    "pkg/seccomp",
    "pkg/timing",
    "pkg/sentry/vfs",
    "pkg/sentry/fsimpl/gofer",
    "pkg/sentry/fsimpl/overlay",
)

TEMP_WIN_RE = re.compile(r"[A-Za-z]:\\+[^\s\"']*?(?:Temp|tmp)\\+[^\s\"']+")
TEMP_POSIX_RE = re.compile(r"/(?:tmp|var/folders|private/var/folders)/[^\s\"']+")


def redact_paths(text: str) -> str:
    text = TEMP_WIN_RE.sub("<TempDir>", text)
    text = TEMP_POSIX_RE.sub("<TempDir>", text)
    return text


def snapshot_tree(root: pathlib.Path) -> dict[str, tuple[int, int]]:
    snap: dict[str, tuple[int, int]] = {}
    if not root.exists():
        return snap
    for dirpath, dirnames, filenames in os.walk(root, followlinks=False):
        dirnames[:] = sorted(d for d in dirnames if d != ".git")
        for fn in sorted(filenames):
            p = pathlib.Path(dirpath) / fn
            st = p.lstat()
            rel = p.relative_to(root).as_posix()
            snap[rel] = (st.st_mtime_ns, st.st_size)
    return snap


def copy_sandbox(repo_root: pathlib.Path, tmp_root: pathlib.Path) -> None:
    """Copy minimal immutable gVisor source slice and Go harness into disposable TempDir."""
    src_up = repo_root / "third_party" / "gvisor"
    dst_up = tmp_root / "third_party" / "gvisor"
    dst_up.mkdir(parents=True, exist_ok=True)
    for rel in GVISOR_MINIMAL_PATHS:
        sp = src_up / rel
        dp = dst_up / rel
        if sp.is_dir():
            shutil.copytree(
                sp,
                dp,
                symlinks=True,
                ignore_dangling_symlinks=True,
                ignore=shutil.ignore_patterns(".git", "testdata"),
            )
        elif sp.is_file():
            dp.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(sp, dp)

    shutil.copytree(
        repo_root / "go",
        tmp_root / "go",
        symlinks=True,
        ignore_dangling_symlinks=True,
    )
    shutil.copytree(
        repo_root / "scripts",
        tmp_root / "scripts",
        ignore=shutil.ignore_patterns("__pycache__", "*.pyc"),
    )
    (tmp_root / "artifacts").mkdir(parents=True, exist_ok=True)
    shutil.copy2(
        repo_root / "artifacts" / "golden_vectors.json",
        tmp_root / "artifacts" / "golden_vectors.json",
    )
    shutil.copytree(repo_root / "patches", tmp_root / "patches")


def verify_lean_surrogate_compiled(repo_root: pathlib.Path, case: dict) -> tuple[bool, str]:
    """Bind lean_surrogate strictly to compiled .olean AND VerifyAxioms.lean #guard_msgs pin."""
    case_id = str(case["case_id"])
    category = str(case.get("category", "mutant"))
    subdir = "Historical" if category == "historical_cve" else "Mutants"
    theorem = str(case.get("lean_disproof_theorem", ""))
    olean = (
        repo_root
        / "lean"
        / ".lake"
        / "build"
        / "lib"
        / "lean"
        / "GvisorCodeCert"
        / "BugInjection"
        / subdir
        / case_id
        / "Disproof.olean"
    )
    if not olean.is_file():
        return False, f"missing compiled olean: {olean.relative_to(repo_root).as_posix()}"
    va = repo_root / "lean" / "VerifyAxioms.lean"
    if not va.is_file():
        return False, "missing lean/VerifyAxioms.lean"
    va_txt = va.read_text(encoding="utf-8")
    pin_pat = re.compile(rf"#print axioms\s+{re.escape(theorem)}\b")
    if not pin_pat.search(va_txt):
        return False, f"theorem {theorem} not pinned in VerifyAxioms.lean"
    return True, "compiled_olean_and_verify_axioms_pinned"


def run_live_parity(repo_root: pathlib.Path, timeout: int = 600) -> dict:
    with tempfile.TemporaryDirectory(prefix="gvisor_codecert_parity_") as td:
        tmp_root = pathlib.Path(td)
        copy_sandbox(repo_root, tmp_root)
        out_path = tmp_root / "go_parity_out.json"
        rc, log, bf = run_witness(
            repo_root=tmp_root,
            test_regex="^TestLayer1_GoldenVectorsParity$",
            golden_json=str(tmp_root / "artifacts" / "golden_vectors.json"),
            parity_out=str(out_path),
            timeout=timeout,
        )
        if rc != 0 or bf or not out_path.is_file():
            raise RuntimeError(f"Live Go parity failed (rc={rc}, build_fail={bf}):\n{log[-1500:]}")
        rep = json.loads(out_path.read_text(encoding="utf-8"))
        # Omit verbose per-vector rows from summary artifact while keeping exact counts & suites
        return {
            "schema_version": "1.0.0",
            "ok": bool(rep["ok"]),
            "total_vectors": int(rep["total_vectors"]),
            "agreed_vectors": int(rep["agreed_vectors"]),
            "agreement_rate": float(rep["agreement_rate"]),
            "pearson_r": float(rep["pearson_r"]),
            "integer_gate_20agr_ge_17tot": (20 * int(rep["agreed_vectors"]) >= 17 * int(rep["total_vectors"])),
            "concurrent_race_safe": bool(rep["concurrent_race_safe"]),
            "per_suite": rep["per_suite"],
        }


def apply_patch_in_dir(patch_path: pathlib.Path, target_dir: pathlib.Path) -> tuple[bool, str]:
    proc = subprocess.run(
        ["git", "apply", "--whitespace=nowarn", str(patch_path)],
        cwd=target_dir,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        check=False,
    )
    return proc.returncode == 0, (proc.stdout or "") + (proc.stderr or "")


def run_single_cve_reintro(repo_root: pathlib.Path, case: dict, timeout: int = 600) -> dict:
    case_id = str(case["case_id"])
    patch_rel = str(case["patch"])
    patch_path = (repo_root / patch_rel).resolve()
    patch_bytes = patch_path.read_bytes().replace(b"\r\n", b"\n")
    actual_sha = hashlib.sha256(patch_bytes).hexdigest()
    expected_sha = str(case.get("patch_sha256", "")).lower()
    token = str(case["expected_witness_token"])
    test_regex = str(case["test_regex"])
    patch_cwd_rel = str(case.get("patch_cwd", "third_party/gvisor"))

    lean_ok, lean_detail = verify_lean_surrogate_compiled(repo_root, case)

    with tempfile.TemporaryDirectory(prefix=f"gvisor_codecert_cve_{case_id}_") as td:
        tmp_root = pathlib.Path(td)
        copy_sandbox(repo_root, tmp_root)

        rc_clean, _log_clean, bf_clean = run_witness(
            repo_root=tmp_root,
            test_regex=test_regex,
            timeout=timeout,
        )

        patch_dir = (tmp_root / patch_cwd_rel).resolve()
        ap_ok, ap_out = apply_patch_in_dir(patch_path, patch_dir)
        if not ap_ok:
            return {
                "case_id": case_id,
                "advisory_id": case.get("advisory_id"),
                "category": case.get("category"),
                "verdict": "FAIL_PATCH_APPLY",
                "clean_baseline_rc": rc_clean,
                "mutated_rc": -1,
                "witness_token": token,
                "token_matched": False,
                "patch_sha256": actual_sha,
                "patch_sha256_ok": actual_sha == expected_sha,
                "lean_surrogate_ok": lean_ok,
                "lean_surrogate_detail": lean_detail,
                "detail": redact_paths(ap_out[-600:]),
            }

        rc_mut, log_mut, bf_mut = run_witness(
            repo_root=tmp_root,
            test_regex=test_regex,
            timeout=timeout,
        )

    token_matched = token in log_mut
    if rc_clean != 0 or bf_clean:
        verdict = "FAIL_CLEAN_BASELINE"
    elif bf_mut or "COMPILE_ERROR_NOT_WITNESS" in log_mut:
        verdict = "FAIL_COMPILE_ERROR_MIRAGE"
    elif rc_mut == 0:
        verdict = "FAIL_SILENT_PASS_MIRAGE"
    elif not token_matched:
        verdict = "FAIL_MISSING_WITNESS_TOKEN"
    elif expected_sha and actual_sha != expected_sha:
        verdict = "FAIL_PATCH_SHA256_MISMATCH"
    elif not lean_ok:
        verdict = "FAIL_LEAN_SURROGATE_UNCOMPILED"
    else:
        verdict = "PASS_BUG_CAUGHT"

    return {
        "case_id": case_id,
        "advisory_id": case.get("advisory_id"),
        "category": case.get("category"),
        "verdict": verdict,
        "clean_baseline_rc": rc_clean,
        "mutated_rc": rc_mut,
        "witness_token": token,
        "token_matched": token_matched,
        "patch_sha256": actual_sha,
        "patch_sha256_ok": (not expected_sha) or (actual_sha == expected_sha),
        "lean_surrogate_ok": lean_ok,
        "lean_surrogate_detail": lean_detail,
        "mutated_log_tail": redact_paths(log_mut[-500:]),
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Isolated TempDir Go parity & CVE-reintro runner")
    parser.add_argument("repo_root", nargs="?", default=".")
    parser.add_argument("--spec", default="artifacts/cve_reintro_spec.json")
    parser.add_argument("--write-parity", default="")
    parser.add_argument("--write-reintro", default="")
    parser.add_argument("--skip-parity", action="store_true")
    parser.add_argument("--timeout", type=int, default=600)
    parser.add_argument("--pretty", action="store_true")
    args = parser.parse_args(argv)

    repo_root = pathlib.Path(args.repo_root).resolve()
    spec_path = (repo_root / args.spec).resolve()
    spec = json.loads(spec_path.read_text(encoding="utf-8"))
    up_root = repo_root / "third_party" / "gvisor"

    snap_before = snapshot_tree(up_root)
    parity_report = None
    if not args.skip_parity:
        parity_report = run_live_parity(repo_root, timeout=args.timeout)

    cases_out = [run_single_cve_reintro(repo_root, c, timeout=args.timeout) for c in spec["cases"]]
    snap_after = snapshot_tree(up_root)
    live_unchanged = snap_before == snap_after

    passed_cases = sum(1 for c in cases_out if c["verdict"] == "PASS_BUG_CAUGHT")
    all_ok = (
        live_unchanged
        and passed_cases == len(cases_out)
        and (parity_report is None or bool(parity_report["ok"]))
    )

    reintro_report = {
        "schema_version": "1.0.0",
        "ok": all_ok,
        "repo_root": ".",
        "target_repo": spec["target_repo"],
        "target_version": spec["target_version"],
        "target_commit": spec["target_commit"],
        "live_repo_unchanged": live_unchanged,
        "total_cases": len(cases_out),
        "passed_cases": passed_cases,
        "cases": cases_out,
    }

    if args.write_parity and parity_report is not None:
        p_out = (repo_root / args.write_parity).resolve()
        p_out.write_text(json.dumps(parity_report, indent=2) + "\n", encoding="utf-8", newline="\n")
    if args.write_reintro:
        r_out = (repo_root / args.write_reintro).resolve()
        r_out.write_text(json.dumps(reintro_report, indent=2) + "\n", encoding="utf-8", newline="\n")

    payload = {"parity": parity_report, "cve_reintro": reintro_report}
    print(json.dumps(payload, indent=2 if args.pretty else None))
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
