# B2 — MUTANT-B2-MISSING-NR-LOAD

- **Category:** `mutant`
- **Target Files:** `pkg/seccomp/seccomp.go`
- **Summary:** Drops seccomp_data.nr load after AUDIT_ARCH check in orderedRuleSets.render.
- **Lean Disproof:** `GvisorCodeCert.BugInjection.Mutants.B2.b2_mutated_violates_spec` (`0 sorry`, `<= {propext}`)
- **Patch:** `patches/B2_mutant_missing_nr_load.diff` (`sha256=2b337d43857e8dfdeab4c0f4dab7ee9cb4b0bc54e61740f5ffd392dd3dffce83`)
- **Canonical Witness Token:** `WITNESS_GVISOR_STALE_NR_BYPASS`
