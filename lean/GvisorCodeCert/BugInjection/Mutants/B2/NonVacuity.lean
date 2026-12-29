/-
  BugInjection.Mutants.B2.NonVacuity — Clean `gvEvalArchThenNr` kills `execve`, mutant allows it.
-/
import GvisorCodeCert.BugInjection.Mutants.B2.Witness

namespace GvisorCodeCert.BugInjection.Mutants.B2

open GvisorCodeCert.Spec

theorem b2_clean_kills_witness :
    gvEvalArchThenNr gvAuditArchX86_64 b2DenyNr b2AttackPkt = .killProcess := rfl

theorem b2_mutated_allows_witness :
    gvEvalArchThenNrMutated gvAuditArchX86_64 b2DenyNr b2AttackPkt = .allow := rfl

end GvisorCodeCert.BugInjection.Mutants.B2
