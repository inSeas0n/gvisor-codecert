/-
  BugInjection.Mutants.B5.NonVacuity — Clean `gvInsnValidAt` rejects M[16]/M[19], mutant accepts them.
-/
import GvisorCodeCert.BugInjection.Mutants.B5.Witness

namespace GvisorCodeCert.BugInjection.Mutants.B5

open GvisorCodeCert.Spec

theorem b5_clean_rejects_oob_load :
    gvInsnValidAt 2 0 b5OobScratchInsn = false := rfl

theorem b5_mutated_accepts_oob_load :
    gvInsnValidAtMutatedB5 2 0 b5OobScratchInsn = true := rfl

theorem b5_clean_rejects_oob_store :
    gvInsnValidAt 2 0 b5OobStoreInsn = false := rfl

theorem b5_mutated_accepts_oob_store :
    gvInsnValidAtMutatedB5 2 0 b5OobStoreInsn = true := rfl

end GvisorCodeCert.BugInjection.Mutants.B5
