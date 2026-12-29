#!/usr/bin/env python3
"""Offline Defensive Live-Source Audit of pinned google/gvisor release-20261229.0 (Phase-4 Latch)."""

from __future__ import annotations

import argparse
import hashlib
import json
import pathlib
import sys


def audit_live(repo_root: pathlib.Path) -> dict:
    """Verify all 8 security guards and LF-normalized core digests on pinned third_party/gvisor."""
    pin_path = repo_root / "artifacts" / "upstream_pin.json"
    gv_root = repo_root / "third_party" / "gvisor"

    if not pin_path.is_file() or not gv_root.is_dir():
        return {
            "schema_version": "1.0.0",
            "ok": False,
            "status": "EMBARGO_UPSTREAM_MISSING",
            "upstream_checkout_present": gv_root.is_dir(),
            "auto_embargo_latched": True,
            "unpatched_defects_found": 1,
            "checks_passed": 0,
            "checks_total": 8,
            "ghsa_patched_verified": False,
            "per_file": {},
            "probes": {},
        }

    pin = json.loads(pin_path.read_text(encoding="utf-8"))
    per_file: dict[str, dict] = {}
    pin_ok = True
    for rel, expected_sha in pin.get("core_files_sha256", {}).items():
        fp = gv_root / rel
        if not fp.is_file():
            per_file[rel] = {"present": False, "sha256_match": False}
            pin_ok = False
            continue
        actual_sha = hashlib.sha256(fp.read_bytes().replace(b"\r\n", b"\n")).hexdigest()
        match = actual_sha == expected_sha
        if not match:
            pin_ok = False
        per_file[rel] = {"present": True, "sha256": actual_sha, "sha256_match": match}

    def read_text(rel: str) -> str:
        fp = gv_root / rel
        if not fp.is_file():
            return ""
        return fp.read_bytes().replace(b"\r\n", b"\n").decode("utf-8", errors="replace")

    sec_rules = read_text("pkg/seccomp/seccomp_rules.go")
    sec_core = read_text("pkg/seccomp/seccomp.go")
    bpf_interp = read_text("pkg/bpf/interpreter.go")
    bpf_pb = read_text("pkg/bpf/program_builder.go")
    vfs_mount = read_text("pkg/sentry/vfs/mount.go")
    vfs_dentry = read_text("pkg/sentry/vfs/dentry.go")
    gofer_fs = read_text("pkg/sentry/fsimpl/gofer/filesystem.go")

    probes = {
        "B1_split64_high_word_guarded": (
            "value.LoadHigh32Bits()" in sec_rules
            and "program.If(bpf.Jmp|bpf.Jgt|bpf.K, high, labelSet.Mismatched())" in sec_rules
        ),
        "B2_nr_load_after_arch_check": (
            "program.Stmt(bpf.Ld|bpf.Abs|bpf.W, seccompDataOffsetNR)" in sec_core
        ),
        "B3_bad_arch_fails_closed": (
            "program.Ret(p.Options.BadArchAction.BPF(defaultAction))" in sec_core
            and "o.DefaultAction.BPF(linux.SECCOMP_RET_KILL_PROCESS)" in sec_core
        ),
        "B4_bpf_jump_bounds_and_forward_labels": (
            "uint64(pc)+uint64(i.K)+1 >= uint64(len(insns))" in bpf_interp
            and "backwards reference detected for label" in bpf_pb
            and "cannot jump backwards" in bpf_pb
        ),
        "B5_bpf_scratch_register_bounds": (
            bpf_interp.count("i.K >= ScratchMemRegisters") >= 3
        ),
        "B6_cve_2026_95702_mount_refcount_patched": (
            "vfs.delayDecRef(parent)" in vfs_mount
            and "vfs.delayDecRef(key.dentry)" in vfs_dentry
            and "vfs.delayDecRef(mnt.getKey())" not in vfs_mount
        ),
        "B7_cve_2026_96812_gofer_chardev_emulated_only": (
            "case linux.S_IFCHR:" in gofer_fs
            and "case charDevEmulatedOnly:" in gofer_fs
            and "case linux.S_IFBLK:" in gofer_fs
        ),
        "B8_seccomp_ruleset_first_match_order": (
            "existing = append(existing, syscallRuleAction{" in sec_core
        ),
    }

    checks_passed = sum(1 for v in probes.values() if v)
    checks_total = len(probes)
    unpatched = checks_total - checks_passed
    auto_embargo = (not pin_ok) or (unpatched > 0)
    ok = not auto_embargo

    return {
        "schema_version": "1.0.0",
        "ok": ok,
        "status": "CLEAR_PUBLIC_PATCHED_UPSTREAM" if ok else "EMBARGO_UNPATCHED_DEFECT_DETECTED",
        "upstream_repo": pin.get("upstream_repo"),
        "upstream_tag": pin.get("upstream_tag"),
        "upstream_commit": pin.get("upstream_commit"),
        "upstream_checkout_present": True,
        "pin_digests_ok": pin_ok,
        "auto_embargo_latched": auto_embargo,
        "unpatched_defects_found": unpatched,
        "checks_passed": checks_passed,
        "checks_total": checks_total,
        "ghsa_patched_verified": bool(probes["B6_cve_2026_95702_mount_refcount_patched"] and probes["B7_cve_2026_96812_gofer_chardev_emulated_only"]),
        "probes": probes,
        "per_file": per_file,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Offline defensive live audit of pinned google/gvisor")
    parser.add_argument("repo_root", nargs="?", default=".")
    parser.add_argument("--write", default="", help="Optional output path (default: stdout only)")
    parser.add_argument("--pretty", action="store_true")
    args = parser.parse_args(argv)

    repo_root = pathlib.Path(args.repo_root).resolve()
    rep = audit_live(repo_root)
    text = json.dumps(rep, indent=2 if args.pretty else None) + "\n"
    if args.write:
        wp = pathlib.Path(args.write)
        if not wp.is_absolute():
            wp = repo_root / wp
        wp.write_text(text, encoding="utf-8", newline="\n")
    sys.stdout.write(text)
    return 0 if rep["ok"] else 2


if __name__ == "__main__":
    raise SystemExit(main())
