/-
  BugInjection.Mutants.B3.Disproof — Constructive Disproof of Tier-1 S4 (`ArchFailClosedSpec`).
-/
import GvisorCodeCert.BugInjection.Mutants.B3.NonVacuity

namespace GvisorCodeCert.BugInjection.Mutants.B3

open GvisorCodeCert.Spec

theorem b3_mutated_violates_spec :
    ¬ ArchFailClosedSpec gvAuditArchX86_64 (gvEvalSeccompPolicy b3MutatedPolicy) := by
  intro hSpec
  have hNe : b3ForeignArchPkt.arch ≠ gvAuditArchX86_64 := by decide
  have hKill := hSpec b3ForeignArchPkt hNe
  rw [b3_mutated_allows_foreign_arch] at hKill
  cases hKill

end GvisorCodeCert.BugInjection.Mutants.B3
