/-
  BugInjection.Mutants.B8.NonVacuity — Clean policy enforces KillProcess on execve; mutant allows it.
-/
import GvisorCodeCert.BugInjection.Mutants.B8.Witness

namespace GvisorCodeCert.BugInjection.Mutants.B8

open GvisorCodeCert.Spec

theorem b8_clean_enforces_kill :
    gvEvalSeccompPolicy b8CleanPolicy b8AttackPkt = .killProcess := rfl

theorem b8_mutated_overrides_to_allow :
    gvEvalSeccompPolicy b8MutatedPolicy b8AttackPkt = .allow := rfl

end GvisorCodeCert.BugInjection.Mutants.B8
