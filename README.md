# GvisorCodeCert

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
  <img alt="GvisorCodeCert v1.0.0 Verification Hero" src="assets/hero-light.svg" width="900">
</picture>

[![Lean 4.37.0](https://img.shields.io/badge/Lean-4.37.0_Pure--Init-7C3AED)](lean/lean-toolchain)
[![Palomar 5/5](https://img.shields.io/badge/Palomar-5%2F5_Kernels_%2B_K6%2FK7-1A73E8)](comparator.json)
[![ConstellationCore v2.10.0](https://img.shields.io/badge/ConstellationCore-v2.10.0_5--Pillar-0F9D58)](artifacts/constellation_core_pin.json)
[![Go Parity](https://img.shields.io/badge/Go_1.27.4_-race_Parity-160%2F160_(r%3D1.0)-137333)](artifacts/go_parity_report.json)
[![CVE Reintro](https://img.shields.io/badge/CVE--Reintro-8%2F8_Caught-D93025)](artifacts/cve_reintro_report.json)
[![License: MIT](https://img.shields.io/badge/License-MIT-374151)](LICENSE)

Machine-checked Pure-`Init` Lean `4.37.0` real-code formal verification of Google's user-space Linux kernel **`google/gvisor`** (`release-20261229.0`, commit `9706abe38b17d640131a79884dd6324014042106`, Apache-2.0). Covers its classic BPF interpreter and optimizer (`pkg/bpf`), Seccomp-BPF 64-bit split-word compiler and fail-closed `AUDIT_ARCH`/priority lattice (`pkg/seccomp`), and VFS/Gofer confinement boundary (`CVE-2026-95702` and `CVE-2026-96812`). Consumes vendored **`ConstellationCore v2.10.0`** (`ByteSec`, `CertComb`, `Protocol`, `OSKernel`, `WireJson`) with **`160/160`** live Go `1.27.4` `-race` parity (`Pearson r = 1.0`), **`8/8`** isolated `TemporaryDirectory()` CVE/mutant catches, and **`5/5`** Palomar + Kernel `#6`/`#7` verification.

## Verified Kernel & Sandbox Surface (`B1–B8`)

| ID | Advisory / Class | Pillar (`ConstellationCore v2.10.0`) | `gVisor release-20261229.0` Anchor | Lean Disproof | TempDir Go Reintro |
| :--- | :--- | :--- | :--- | :--- | :---: |
| `B1` | Mutant: 64-bit Split Truncation (`CVE-2019-9893` class) | Pure-`Init` `SeccompModel` | `pkg/seccomp/seccomp_rules.go` (`LessThan.Render`) | `b1_mutated_violates_spec` | `PASS_BUG_CAUGHT` |
| `B2` | Mutant: Dropped `seccomp_data.nr` Load | Pure-`Init` `SeccompModel` | `pkg/seccomp/seccomp.go` (`orderedRuleSets.render`) | `b2_mutated_violates_spec` | `PASS_BUG_CAUGHT` |
| `B3` | Mutant: Unknown `AUDIT_ARCH` Fail-Open | Pure-`Init` `SeccompModel` | `pkg/seccomp/seccomp.go` (`Program.Build`) | `b3_mutated_violates_spec` | `PASS_BUG_CAUGHT` |
| `B4` | Mutant: BPF OOB Jump & Backward Label | `ByteSec` + `CertComb` | `pkg/bpf/{interpreter,program_builder}.go` | `b4_mutated_violates_spec` | `PASS_BUG_CAUGHT` |
| `B5` | Mutant: BPF Scratch `M[0..15]` OOB | `ByteSec` (`sliceInBounds`) + `CertComb` | `pkg/bpf/interpreter.go` (`Compile`) | `b5_mutated_violates_spec` | `PASS_BUG_CAUGHT` |
| `B6` | **Historical `CVE-2026-95702`** (`e4efb89c787e`) | `Protocol` (`TransSys`, `Reachable`, `EpochMono`) | `pkg/sentry/vfs/{mount,dentry}.go` (`umountTreeLocked`) | `b6_reverted_violates_spec` | `PASS_BUG_CAUGHT` |
| `B7` | **Historical `CVE-2026-96812`** (`573a9e73cf844f`) | `ByteSec` + `SystrapVfsModel` | `pkg/sentry/fsimpl/gofer/filesystem.go` (`(*dentry).open`) | `b7_reverted_violates_spec` | `PASS_BUG_CAUGHT` |
| `B8` | Mutant: Action-Precedence Allow Override | `OSKernel` (`rightsInter`) + `SeccompModel` | `pkg/seccomp/seccomp.go` (`orderRuleSets`) | `b8_mutated_violates_spec` | `PASS_BUG_CAUGHT` |

Four strictly disjoint Harbor `1.3` holdout seeds (`pkg/bpf/bpf_unsafe.go`, `pkg/bpf/optimizer.go`, `pkg/seccomp/seccomp_optimizer.go`, `pkg/sentry/fsimpl/overlay/overlay.go`) are isolated in [codecert_bench_seeds.json](artifacts/codecert_bench_seeds.json). Offline live audit of `release-20261229.0` reports **`CLEAR_PUBLIC_PATCHED_UPSTREAM`** (`8/8` guards, `15/15` LF-normalized SHA-256 pins, `0` unpatched defects, `0` Go `"unsafe"`/`"C"` imports).

## Anti-Goodhart Dual-TCB & Proof Footprint

The `<= 5.0%` Tier-1 human-audit budget is strictly enforced over the **4-strata project-owned denominator (`5,681` LOC)**, excluding vendored `ConstellationCoreSingle.lean` (`v2.10.0`, `12,749` stripped / `15,931` raw LOC):

| Stratum | Scope | Stripped LOC | Owned % | Repo % |
| :--- | :--- | :---: | :---: | :---: |
| **1. Tier-1 Security Spec** | `Spec/SecuritySpec.lean` (human-audited, `0` imports) | `81` | **`1.4258%`** | `0.4395%` |
| **2. Tier-2 Models** | `Spec/{Bpf,Seccomp,SystrapVfs}Model.lean` | `332` | `5.8440%` | `1.8014%` |
| **3. Disjoint Lean Proofs** | `Proofs/`, `BugInjection/`, `Challenge`, `VerifyAxioms`, `EmitGoldenVectors`, `GvisorCodeCert` | `1,691` | `29.7659%` | `9.1753%` |
| **4. Safe Host Harness** | Go `go/` (`1,004` LOC, `0 unsafe`) + Python (`2,573` LOC) | `3,577` | `62.9643%` | `19.4086%` |
| **Project-Owned Total** | **4-Strata Tier-1 Denominator (Vendor Excluded)** | **`5,681`** | **`100.00%`** | `30.8247%` |
| **5. Vendored Canon** | `Vendor/ConstellationCoreSingle.lean` (`v2.10.0`, verbatim) | `12,749` | *(excluded)* | `69.1753%` |
| **Full-Repo Total** | **5-Strata Sum (`rc` bridge: `17,346 + 80 + 1,004 = 18,430`)** | **`18,430`** | — | **`100.00%`** |

All **`70/70`** public project-owned theorems (`49` zero-axiom `[]` + `21` `[propext]`, `80` owned total with `10` private helpers, `1,195` repo-wide declarations with Canon) depend on `0 Classical.choice`, `0 Quot.sound`, `0 sorryAx`, and `0 native_decide`. See [TRUSTED_BASE.md](docs/TRUSTED_BASE.md) and [REPORT.md](docs/REPORT.md) for proofs, Z3 pre-lock evidence (`12/12 PROVED_UNSAT`), and explicit modeling boundaries.

## Quickstart Reproduction

```bash
# Run from the repository root (gvisor-codecert/)
sha256sum -c SHA256SUMS.txt

# 1. Build Pure-Init Lean 4.37.0 proof tower, verify 160 golden vectors & 8/8 neg controls
(cd lean && lake build && lake env lean -D warningAsError=true -D warn.sorry=true --run EmitGoldenVectors.lean --stdout | diff -u ../artifacts/golden_vectors.json -)
(cd lean && for f in neg/neg_*.lean; do ! lake env lean -D warningAsError=true -D warn.sorry=true "$f"; done)

# 2. Shallow-clone read-only google/gvisor release-20261229.0 (gitignored)
git clone --depth 1 --branch release-20261229.0 https://github.com/google/gvisor.git third_party/gvisor

# 3. Run live Go 1.27.4 -race parity (160/160, r = 1.0) & 8/8 isolated TempDir CVE/mutant catches
GOWORK=off GOPROXY=off go test -race -v -count=1 ./go/...
python3 -m scripts.run_cve_reintro . --spec artifacts/cve_reintro_spec.json --pretty

# 4. Run Phase-0 Z3 pre-lock, Dual-TCB self-test, live audit, pytest, and ruff
python3 scripts/verify_wave92c_z3_laws.py --verify-determinism
python3 -m scripts.trust_audit self-test --pretty
python3 -m scripts.trust_audit boundary . --pretty
python3 -m scripts.audit_live_gvisor . --pretty
uv run --no-project --with pytest --with pyyaml --with z3-solver pytest tests/ -v -p no:cacheprovider
uv run --no-project --with ruff ruff check --no-cache scripts/ tests/
```

<!-- fleet:constellation:start -->
Part of the [Jordan D. Endres](https://jordanendres.com) Formal Verification Constellation (`ConstellationCore v2.10.0` · Palomar 5-kernel + Kernel `#6`/`#7` certified · alongside `libcrux-codecert` and `wasmtime-codecert`).
<!-- fleet:constellation:end -->

## Attribution & Non-Affiliation

Authored by **Jordan D. Endres** (`Independent Researcher`, Madison, WI; `jdendres93@gmail.com`; ORCID [`0009-0007-1081-324X`](https://orcid.org/0009-0007-1081-324X); [`https://jordanendres.com`](https://jordanendres.com)). Independent personal research; not affiliated with, endorsed by, or sponsored by Google LLC, Google DeepMind, Alphabet Inc., or the gVisor Project. Released under the [MIT License](LICENSE).
