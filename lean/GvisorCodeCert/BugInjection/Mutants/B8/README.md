# B8 — MUTANT-B8-ALLOW-OVERRIDES-KILL

- **Category:** `mutant`
- **Target Files:** `pkg/seccomp/seccomp.go`
- **Summary:** Inverts RuleSet priority in orderRuleSets from first-match (deny-before-allow) to last-write-wins.
- **Lean Disproof:** `GvisorCodeCert.BugInjection.Mutants.B8.b8_mutated_violates_spec` (`0 sorry`, `<= {propext}`)
- **Patch:** `patches/B8_mutant_action_allow_override.diff` (`sha256=ac3321869b392e700179d9fdc954f5f9fcf43a85b142171964e6ff41e80d4391`)
- **Canonical Witness Token:** `WITNESS_GVISOR_ALLOW_OVERRIDE`
