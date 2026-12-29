/-
  BugInjection.Mutants.B5.Disproof — Constructive Disproof of Scratch Register Safety (`k < 16`).
-/
import GvisorCodeCert.BugInjection.Mutants.B5.NonVacuity

namespace GvisorCodeCert.BugInjection.Mutants.B5

open GvisorCodeCert.Spec

theorem b5_mutated_violates_spec :
    ¬ (∀ progLen pc ins, gvInsnValidAtMutatedB5 progLen pc ins = true →
        (ins.op = .ldMem ∨ ins.op = .stMem) → ins.k < gvScratchMemRegs) := by
  intro hSpec
  have hLt := hSpec 2 0 b5OobScratchInsn b5_mutated_accepts_oob_load (Or.inl rfl)
  have hNot : ¬ (16 < gvScratchMemRegs) := by decide
  exact hNot hLt

theorem b5_mutated_violates_store_clause :
    ¬ (∀ progLen pc ins, gvInsnValidAtMutatedB5 progLen pc ins = true →
        (ins.op = .ldMem ∨ ins.op = .stMem) → ins.k < gvScratchMemRegs) := by
  intro hSpec
  have hLt := hSpec 2 0 b5OobStoreInsn b5_mutated_accepts_oob_store (Or.inr rfl)
  have hNot : ¬ (19 < gvScratchMemRegs) := by decide
  exact hNot hLt

end GvisorCodeCert.BugInjection.Mutants.B5
