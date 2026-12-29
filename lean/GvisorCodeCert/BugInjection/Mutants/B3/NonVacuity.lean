/-
  BugInjection.Mutants.B3.NonVacuity — Clean policy fails closed on i386 arch, mutant allows it.
-/
import GvisorCodeCert.BugInjection.Mutants.B3.Witness

namespace GvisorCodeCert.BugInjection.Mutants.B3

open GvisorCodeCert.Spec

theorem b3_clean_kills_foreign_arch :
    gvEvalSeccompPolicy b3CleanPolicy b3ForeignArchPkt = .killProcess := rfl

theorem b3_mutated_allows_foreign_arch :
    gvEvalSeccompPolicy b3MutatedPolicy b3ForeignArchPkt = .allow := rfl

end GvisorCodeCert.BugInjection.Mutants.B3
