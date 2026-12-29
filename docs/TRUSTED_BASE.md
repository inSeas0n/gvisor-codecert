# Trusted Computing Base & Modeling Boundaries (`GvisorCodeCert v1.0.0`)

## 1. Anti-Goodhart Dual-TCB Accounting

`GvisorCodeCert` enforces the **`<= 5.0%`** human-audited Tier-1 security specification budget strictly over **project-owned lines of code** (`5,882` stripped LOC), excluding the vendored `ConstellationCoreSingle.lean` canon (`v2.10.0`, `12,749` stripped / `15,931` raw LOC) so a large vendored library can never dilute or mask Tier-1 specification bloat (enforced by `anti_goodhart_vendor_excluded` in `scripts/trust_audit.py self-test`).

`Spec/SecuritySpec.lean` has **zero imports**, so its normative predicate surface and its **transitive Tier-1 import closure** are identical (`81` stripped LOC = **`1.3771%`** of project-owned LOC).

### 4-Strata Project-Owned & 5-Strata Full-Repo Breakdown

| Stratum | Files / Scope | Stripped LOC | Owned % | Full-Repo % |
| :--- | :--- | :---: | :---: | :---: |
| **1. Tier-1 Security Spec** | `lean/GvisorCodeCert/Spec/SecuritySpec.lean` | `81` | **`1.3771%`** | `0.4348%` |
| **2. Tier-2 Behavioral Models** | `Spec/{BpfModel,SeccompModel,SystrapVfsModel}.lean` | `332` | `5.6443%` | `1.7820%` |
| **3. Disjoint Lean Proofs** | `Proofs/`, `BugInjection/`, `Challenge`, `VerifyAxioms`, `EmitGoldenVectors`, `GvisorCodeCert` | `1,691` | `28.7487%` | `9.0763%` |
| **4. Safe Host Harness** | Go `go/` (`1,074` LOC, `0 unsafe`/`C`) + Python (`2,704` LOC, `0 eval`/`exec`/`ctypes`/`_ctypes`) | `3,778` | `64.2299%` | `20.2780%` |
| **Project-Owned Total** | **4-Strata Anti-Goodhart Denominator (`53` project files)** | **`5,882`** | **`100.00%`** | `31.5710%` |
| **5. Vendored Canon** | `lean/Vendor/ConstellationCoreSingle.lean` (`v2.10.0`, SHA `b9877e00...d3c14`) | `12,749` | *(excluded)* | `68.4290%` |
| **Full-Repo Total** | **5-Strata Sum (`54` scanned source files)** | **`18,631`** | — | **`100.00%`** |

### Per-File Tier-1 & Tier-2 Model Breakdown

| File | Stratum | Stripped LOC | Raw Lines |
| :--- | :--- | :---: | :---: |
| `lean/GvisorCodeCert/Spec/SecuritySpec.lean` | Tier-1 Security Spec | `81` | `116` |
| `lean/GvisorCodeCert/Spec/BpfModel.lean` | Tier-2 Model (`pkg/bpf`) | `163` | `216` |
| `lean/GvisorCodeCert/Spec/SeccompModel.lean` | Tier-2 Model (`pkg/seccomp`) | `78` | `119` |
| `lean/GvisorCodeCert/Spec/SystrapVfsModel.lean` | Tier-2 Model (`pkg/sentry/vfs`, `gofer`) | `91` | `127` |

## 2. Exact Zero-Residual `rc trust-audit boundary` Reconciliation

`rc trust-audit boundary . --exclude-dir third_party --exclude-dir neg` scans Lean (`39` files) and Python (`9` files, excluding triple-quoted docstrings/string-literal continuation lines and `.go` files), reporting:

- `rc` Lean `machine_verified_loc` = **`14,853`** (`81 + 332 + 1,691 + 12,749 = 14,853`, **`0` Lean LOC delta**).
- `rc` Python `safe_host_loc` = **`2,624`** (`+ 80` Python docstring & multi-line string-literal lines = `2,704` Python LOC in `scripts/trust_audit.py`).
- `go/` safe-host Go LOC = **`1,074`** (`0` `"unsafe"`, `0` `"C"`, `0` `//go:linkname`).
- **Exact Zero-Residual Identity:** `17,477 (rc total) + 80 (Python docstrings/multiline strings) + 1,074 (Go safe-host) == 18,631` (`0` unaccounted LOC).
- `rc` verdict: **`PASS_BOUNDARY_WITHIN_BUDGET`**, `beta_audit = 0.0000%`, `sorry_count = 0`, `critical_lean_hole_count = 0`.
- **Theorem Scanner Reconciliation:** `scripts/trust_audit.py` counts `1,195` AST-stripped repo-wide theorem/lemma declarations (`80` project-owned + `1,115` vendored `ConstellationCoreSingle.lean`), while `agy-verify` reports `1,192` lexical `lean_pos_theorems` due to a 3-declaration scanner difference solely inside vendored `ConstellationCoreSingle.lean`; project-owned theorems are exact **`70` public / `80` total** in both.

## 3. Palomar Multi-Kernel, Kernel #6 (`#trusted_closure`), & Kernel #7 (`QED_LEAF`)

- **Axiom Ceiling:** All `70` public project theorems (`49 [] + 21 [propext]`) and all `46` Palomar-pinned headlines in `lean/Challenge.lean` and `comparator.json` use strictly `<= {propext}` (`0 Classical.choice`, `0 Quot.sound`, `0 sorryAx`, `0 native_decide`).
- **Kernel #6 (`#trusted_closure`):** Every definition referenced in any theorem statement lives strictly in `Spec/*.lean` (`Proofs/*.lean` contains theorems only; `BugInjection/` definitions stay strictly inside `BugInjection/`), yielding `0` smuggled definitions.
- **Kernel #7 (`QED_LEAF`):** Passive `.olean` inspection across all `38` compiled Lean modules (`582` constants) verifies `0` `partial`/`unsafe`/`@[implemented_by]`/`@[extern]`/`initialize` trust violations (`PASS_KERNEL7_QED_LEAF`).

## 4. Modeling Boundaries & Explicit Assumptions

1. **Direct Compiled Execution of Upstream `pkg/bpf` & `pkg/seccomp` (`120/160` vectors, `B1`–`B5`, `B8`, `0` inline re-implementations):**
   - `google/gvisor` `release-20261229.0` is a Bazel-authored source tree whose unrelated Linux kernel packages (`pkg/hostarch`, `pkg/sync`, `pkg/abi/linux` non-BPF files) rely on Bazel-generated templates (`AddrRange`, `runtime_spinning_amd64.tmpl.s`, `+marshal`).
   - To compile and execute the **100% verbatim, unmodified upstream** `pkg/bpf/{bpf,interpreter,decoder,optimizer,program_builder,input_bytes}.go` and `pkg/seccomp/{seccomp,seccomp_rules,seccomp_optimizer,seccomp_amd64,seccomp_arm64}.go` files natively offline without modifying `third_party/gvisor` and with **`0` inline re-implementations**, `go/overlay.go` and `scripts/run_go_witness.py` generate a disposable Go `-overlay` JSON hiding unrelated kernel files in `pkg/abi/linux`, `pkg/log`, `pkg/timing`, and `pkg/seccomp/seccomp_unsafe.go` (replacing `SetFilter` with an offline error stub since `prctl`/`seccomp(2)` requires a live Linux host kernel) and providing pure-Go `encoding/binary` serialization for `SeccompData.MarshalUnsafe`/`SizeBytes` (`0` `unsafe`).
   - `go/compat/xsys/unix/unix_compat.go` provides only the `SYS_MMAP`, `SYS_MPROTECT`, `PROT_EXEC`, and `Errno` constants required to compile `seccomp.DenyNewExecMappings` offline across Windows and Linux.
2. **Live `go/parser` + `go/ast` Control-Flow Extraction for Linux-Only Sentry VFS & Gofer (`40/160` vectors, `B6` & `B7`):**
   - Full compilation of `pkg/sentry/vfs` and `pkg/sentry/fsimpl/gofer` requires Bazel codegen (`+stateify`, `+checklocks`) and the full Linux host-kernel Sentry dependency graph.
   - Instead of stubbing or hardcoding booleans, `go/live/gvisor_parity_test.go` combines live `go/parser` + `go/ast` control-flow extraction over unmodified `third_party/gvisor/pkg/sentry/vfs/{mount,dentry}.go` (`umountTreeLocked` and `forgetDeadMountpoint`) and `third_party/gvisor/pkg/sentry/fsimpl/gofer/filesystem.go` (`(*dentry).open`) with parameterized handle-admission and device-registration inputs. For `B6`, `evalVfsMountLifecycle` fails closed unless `!umountDecrefsKeyBeforeBranch && umountPartialDecrefsParent && forgetDeadDecrefsKeyDentry` and verifies `parentRefs == 1 && dentryRefs == 0`, so reverting either the `mount.go` hunk or the `dentry.go` hunk independently triggers `WITNESS_GVISOR_STALE_EPOCH_UAF`. For `B7`, `inspectGoferOpenAst` verifies `case linux.S_IFCHR:` sets `emulate = true` under `charDevEmulatedOnly` and reaches `OpenDeviceSpecialFile`, so reverting commit `573a9e73cf844f` immediately triggers `WITNESS_GVISOR_CUSE_ESCAPE`.
3. **Out-of-Scope Runtime & Hardware Assumptions:**
   - The Lean cBPF model covers classic BPF `Ld`/`St`/`Jmp`/`Ret` instructions over 64-byte `seccomp_data` and 16 scratch slots (`M[0..15]`), and does not model Linux kernel eBPF JIT translation, x86/ARM speculative execution side channels, or live `prctl`/`seccomp(2)` kernel ABI installation.
   - The Go compiler (`go 1.27.4`), Lean 4.37.0 kernel and Palomar independent checkers, and host OS memory safety are trusted components outside the formalized proof boundary.
