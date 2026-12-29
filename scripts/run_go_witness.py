#!/usr/bin/env python3
"""Anti-mirage Go witness runner using disposable -overlay JSON against read-only third_party/gvisor."""

from __future__ import annotations

import argparse
import json
import os
import pathlib
import re
import subprocess
import sys
import tempfile

BUILD_FAIL_PATTERNS = (
    "[build failed]",
    "[setup failed]",
    "cannot find package",
    "build constraints exclude all Go files",
    "syntax error:",
    "imported and not used",
    "undefined:",
    "cannot use ",
    "not enough arguments",
    "too many arguments",
    "redeclared in this block",
)

WITNESS_TOKEN_RE = re.compile(r"WITNESS_[A-Z0-9_]+")

ABI_MARSHAL_SHIM = """package linux

import "encoding/binary"

const PR_SET_NO_NEW_PRIVS = 38

func (sd *SeccompData) SizeBytes() int { return 64 }

func (sd *SeccompData) MarshalUnsafe(buf []byte) []byte {
\tbinary.LittleEndian.PutUint32(buf[0:4], uint32(sd.Nr))
\tbinary.LittleEndian.PutUint32(buf[4:8], sd.Arch)
\tbinary.LittleEndian.PutUint64(buf[8:16], sd.InstructionPointer)
\tfor i := 0; i < 6; i++ {
\t\tbinary.LittleEndian.PutUint64(buf[16+i*8:24+i*8], sd.Args[i])
\t}
\treturn buf[64:]
}
"""

LOG_SHIM = """package log

type Level uint32

const (
\tWarning Level = iota
\tInfo
\tDebug
)

func IsLogging(Level) bool { return false }
func Infof(string, ...any) {}
func Debugf(string, ...any) {}
func Warningf(string, ...any) {}
"""

TIMING_SHIM = """package timing

type Timer struct{}

func (t *Timer) Reached(string) {}
"""

SECCOMP_SETFILTER_SHIM = """package seccomp

import (
\t"errors"

\t"gvisor.dev/gvisor/pkg/bpf"
)

func SetFilter(instrs []bpf.Instruction) error {
\treturn errors.New("SetFilter requires live Linux kernel")
}
"""


def classify_go_test_output(rc: int, combined: str) -> tuple[int, str, bool]:
    """Detect build/setup failures and scrub WITNESS_* tokens to prevent compile-error mirages."""
    is_build_fail = any(pat in combined for pat in BUILD_FAIL_PATTERNS)
    if is_build_fail:
        scrubbed = WITNESS_TOKEN_RE.sub("<SCRUBBED_ON_BUILD_FAIL>", combined)
        return 2, f"COMPILE_ERROR_NOT_WITNESS\n{scrubbed}", True
    return rc, combined, False


def build_gvisor_overlay(gvisor_root: pathlib.Path, tmp_dir: pathlib.Path) -> pathlib.Path:
    """Create disposable -overlay JSON exposing unmodified third_party/gvisor pkg/bpf and pkg/seccomp."""
    abs_gv = gvisor_root.resolve()
    shims_dir = tmp_dir / "overlay_shims"
    shims_dir.mkdir(parents=True, exist_ok=True)

    shim_files = {
        "abi_marshal_compat.go": ABI_MARSHAL_SHIM,
        "log_compat.go": LOG_SHIM,
        "timing_compat.go": TIMING_SHIM,
        "seccomp_setfilter.go": SECCOMP_SETFILTER_SHIM,
    }
    for name, body in shim_files.items():
        (shims_dir / name).write_text(body, encoding="utf-8", newline="\n")

    rep: dict[str, str] = {}
    abi_dir = abs_gv / "pkg" / "abi" / "linux"
    keep_abi = {"bpf.go", "seccomp.go", "audit.go"}
    for p in sorted(abi_dir.glob("*.go")):
        if p.name not in keep_abi:
            rep[str(p)] = ""
    rep[str(abi_dir / "marshal_compat_overlay.go")] = str(shims_dir / "abi_marshal_compat.go")

    for sub, add_name, shim_name in (
        (("pkg", "log"), "log_compat_overlay.go", "log_compat.go"),
        (("pkg", "timing"), "timing_compat_overlay.go", "timing_compat.go"),
    ):
        d = abs_gv.joinpath(*sub)
        for p in sorted(d.glob("*.go")):
            rep[str(p)] = ""
        rep[str(d / add_name)] = str(shims_dir / shim_name)

    rep[str(abs_gv / "pkg" / "seccomp" / "seccomp_unsafe.go")] = str(shims_dir / "seccomp_setfilter.go")

    ov_path = tmp_dir / "gvisor_overlay.json"
    ov_path.write_text(json.dumps({"Replace": rep}, indent=2) + "\n", encoding="utf-8", newline="\n")
    return ov_path


def build_env(extra: dict[str, str] | None = None) -> dict[str, str]:
    env = os.environ.copy()
    env.update(
        {
            "CGO_ENABLED": "0",
            "GOTOOLCHAIN": "local",
            "GOPROXY": "off",
            "GOWORK": "off",
            "HTTP_PROXY": "",
            "HTTPS_PROXY": "",
            "http_proxy": "",
            "https_proxy": "",
            "NO_PROXY": "127.0.0.1,localhost",
            "CUDA_VISIBLE_DEVICES": "-1",
            "CONNECTOME_DISABLE_LEDGER": "1",
            "HIPPO_TELEMETRY": "0",
            "PYTHONUTF8": "1",
            "ELAN_NO_UPDATE": "1",
        }
    )
    if extra:
        env.update(extra)
    return env


def run_witness(
    repo_root: pathlib.Path,
    test_regex: str,
    golden_json: str = "",
    parity_out: str = "",
    timeout: int = 600,
) -> tuple[int, str, bool]:
    gvisor_root = (repo_root / "third_party" / "gvisor").resolve()
    live_dir = (repo_root / "go" / "live").resolve()
    if not (gvisor_root / "pkg" / "bpf" / "interpreter.go").is_file():
        return 2, f"COMPILE_ERROR_NOT_WITNESS: missing third_party/gvisor at {gvisor_root}", True
    if not live_dir.is_dir():
        return 2, f"COMPILE_ERROR_NOT_WITNESS: missing go/live at {live_dir}", True

    extra_env: dict[str, str] = {}
    if golden_json:
        gp = pathlib.Path(golden_json)
        if not gp.is_absolute():
            gp = (repo_root / gp).resolve()
        extra_env["GVISOR_GOLDEN_JSON"] = str(gp)
    if parity_out:
        po = pathlib.Path(parity_out)
        if not po.is_absolute():
            po = (repo_root / po).resolve()
        extra_env["GVISOR_PARITY_REPORT"] = str(po)

    env = build_env(extra_env)
    with tempfile.TemporaryDirectory(prefix="gvisor_codecert_ov_") as td:
        ov_path = build_gvisor_overlay(gvisor_root, pathlib.Path(td))
        cmd = [
            "go",
            "test",
            "-mod=readonly",
            "-count=1",
            "-v",
            f"-overlay={ov_path}",
            ".",
            "-run",
            test_regex,
        ]
        proc = subprocess.run(
            cmd,
            cwd=live_dir,
            env=env,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=timeout,
            check=False,
        )
        combined = (proc.stdout or "") + (proc.stderr or "")
        return classify_go_test_output(proc.returncode, combined)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Anti-mirage Go witness runner for GvisorCodeCert")
    parser.add_argument("--repo-root", default=".", help="Repository root directory")
    parser.add_argument("--test-regex", required=True)
    parser.add_argument("--golden-json", default="")
    parser.add_argument("--parity-out", default="")
    parser.add_argument("--timeout", type=int, default=600)
    args = parser.parse_args(argv)

    rc, out, _is_bf = run_witness(
        repo_root=pathlib.Path(args.repo_root).resolve(),
        test_regex=args.test_regex,
        golden_json=args.golden_json,
        parity_out=args.parity_out,
        timeout=args.timeout,
    )
    sys.stdout.write(out)
    if out and not out.endswith("\n"):
        sys.stdout.write("\n")
    return rc


if __name__ == "__main__":
    raise SystemExit(main())
