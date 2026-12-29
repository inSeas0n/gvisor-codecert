# B3 — MUTANT-B3-ARCH-FAILOPEN

- **Category:** `mutant`
- **Target Files:** `pkg/seccomp/seccomp.go`
- **Summary:** Returns SECCOMP_RET_ALLOW on badArchLabel instead of failing closed to BadArchAction/KillProcess.
- **Lean Disproof:** `GvisorCodeCert.BugInjection.Mutants.B3.b3_mutated_violates_spec` (`0 sorry`, `<= {propext}`)
- **Patch:** `patches/B3_mutant_arch_failopen.diff` (`sha256=5fa0eb56d825075cad0fbe3f92d71e00cbcd36eefba99f75d6df2e2d18d9ea77`)
- **Canonical Witness Token:** `WITNESS_GVISOR_ARCH_FAILOPEN`
