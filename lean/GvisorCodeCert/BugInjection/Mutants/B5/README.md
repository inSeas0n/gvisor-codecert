# B5 — MUTANT-B5-BPF-SCRATCH-OOB

- **Category:** `mutant`
- **Target Files:** `pkg/bpf/interpreter.go`
- **Summary:** Removes M[0..15] ScratchMemRegisters bounds check for Ld|Mem and St/Stx in bpf.Compile.
- **Lean Disproof:** `GvisorCodeCert.BugInjection.Mutants.B5.b5_mutated_violates_spec` (`0 sorry`, `<= {propext}`)
- **Patch:** `patches/B5_mutant_bpf_scratch_oob.diff` (`sha256=ee3eb0b0e73ed8831a0277aeefc49b507aaf08efdc48de955a205ac67d92eac9`)
- **Canonical Witness Token:** `WITNESS_GVISOR_SCRATCH_OOB`
