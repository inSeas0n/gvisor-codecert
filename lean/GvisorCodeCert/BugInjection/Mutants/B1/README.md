# B1 — MUTANT-B1-SPLIT64-TRUNCATION

- **Category:** `mutant`
- **Target Files:** `pkg/seccomp/seccomp_rules.go`
- **Summary:** Truncates high 32-bit comparison in LessThan.Render (CVE-2019-9893 libseccomp class).
- **Lean Disproof:** `GvisorCodeCert.BugInjection.Mutants.B1.b1_mutated_violates_spec` (`0 sorry`, `<= {propext}`)
- **Patch:** `patches/B1_mutant_split64_truncation.diff` (`sha256=f55421d66354a78f14651b1186bb8239130034922b19518e037460613fb152b8`)
- **Canonical Witness Token:** `WITNESS_GVISOR_SPLIT64_BYPASS`
