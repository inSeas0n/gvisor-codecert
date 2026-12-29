# B4 — MUTANT-B4-BPF-BACKEDGE-CYCLE

- **Category:** `mutant`
- **Target Files:** `pkg/bpf/interpreter.go`, `pkg/bpf/program_builder.go`
- **Summary:** Disables Ja jump-target bounds check in bpf.Compile and backward-label guard in ProgramBuilder.
- **Lean Disproof:** `GvisorCodeCert.BugInjection.Mutants.B4.b4_mutated_violates_spec` (`0 sorry`, `<= {propext}`)
- **Patch:** `patches/B4_mutant_bpf_backedge_cycle.diff` (`sha256=d4116bf5081185ce1b9b8299b7a346f74f84de020b3b0e248c4611c81f63aa51`)
- **Canonical Witness Token:** `WITNESS_GVISOR_BPF_CYCLE`
