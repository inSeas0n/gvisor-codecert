/-
  BugInjection.Mutants.B8.Disproof — Constructive Disproof of Tier-1 S5 (`ActionPrioritySafe`).
-/
import GvisorCodeCert.BugInjection.Mutants.B8.NonVacuity

namespace GvisorCodeCert.BugInjection.Mutants.B8

open GvisorCodeCert.Spec

theorem b8_mutated_violates_spec :
    ¬ ActionPrioritySafe (gvEvalSeccompPolicy b8MutatedPolicy) b8DenyNr gvAuditArchX86_64 := by
  intro hSpec
  have hKill := hSpec b8AttackPkt rfl rfl
  rw [b8_mutated_overrides_to_allow] at hKill
  cases hKill

end GvisorCodeCert.BugInjection.Mutants.B8
