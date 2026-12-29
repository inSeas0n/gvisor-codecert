/-
  BugInjection.Mutants.B4.Disproof — Constructive Disproof of Tier-1 S1 (`CbpfTerminatesSafe`) & Back-Edge Safety.
-/
import GvisorCodeCert.BugInjection.Mutants.B4.NonVacuity

namespace GvisorCodeCert.BugInjection.Mutants.B4

open GvisorCodeCert.Spec

theorem b4_mutated_violates_spec :
    ¬ CbpfTerminatesSafe gvEvalBpf gvWellFormedBpfMutatedB4 b4OobJumpProg := by
  intro hSpec
  obtain ⟨res, hRes⟩ := hSpec b4_mutated_accepts_oob_jump b4SamplePkt
  rw [b4_oob_jump_returns_none] at hRes
  cases hRes

theorem b4_mutated_violates_forward_label_clause :
    ¬ (∀ src dst, gvLabelJumpMutatedB4 src dst = true → src < dst) := by
  intro hSpec
  have hLt := hSpec 3 1 b4_mutated_accepts_back_edge_label
  have hNot : ¬ (3 < 1) := by decide
  exact hNot hLt

end GvisorCodeCert.BugInjection.Mutants.B4
