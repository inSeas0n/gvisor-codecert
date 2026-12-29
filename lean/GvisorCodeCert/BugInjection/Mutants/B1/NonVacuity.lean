/-
  BugInjection.Mutants.B1.NonVacuity — Clean gVisor `gvSplitLt64` rejects witness while mutant accepts it.
-/
import GvisorCodeCert.BugInjection.Mutants.B1.Witness

namespace GvisorCodeCert.BugInjection.Mutants.B1

open GvisorCodeCert.Spec

theorem b1_clean_rejects_witness :
    gvSplitLt64 b1ArgHi b1ArgLo b1LimHi b1LimLo = false := rfl

theorem b1_mutated_accepts_witness :
    gvSplitLt64Mutated b1ArgHi b1ArgLo b1LimHi b1LimLo = true := rfl

end GvisorCodeCert.BugInjection.Mutants.B1
