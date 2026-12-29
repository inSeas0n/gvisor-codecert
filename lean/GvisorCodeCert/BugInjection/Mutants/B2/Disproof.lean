/-
  BugInjection.Mutants.B2.Disproof — Constructive Disproof of Tier-1 S5 (`ActionPrioritySafe`).
-/
import GvisorCodeCert.BugInjection.Mutants.B2.NonVacuity

namespace GvisorCodeCert.BugInjection.Mutants.B2

open GvisorCodeCert.Spec

theorem b2_mutated_violates_spec :
    ¬ ActionPrioritySafe (gvEvalArchThenNrMutated gvAuditArchX86_64 b2DenyNr) b2DenyNr gvAuditArchX86_64 := by
  intro hSpec
  have hKill := hSpec b2AttackPkt rfl rfl
  rw [b2_mutated_allows_witness] at hKill
  cases hKill

end GvisorCodeCert.BugInjection.Mutants.B2
