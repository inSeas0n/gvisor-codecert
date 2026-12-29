/-
  BugInjection.Mutants.B4.NonVacuity — Clean validator rejects OOB jump; mutant accepts it and fails to return.
-/
import GvisorCodeCert.BugInjection.Mutants.B4.Witness

namespace GvisorCodeCert.BugInjection.Mutants.B4

open GvisorCodeCert.Spec

theorem b4_clean_rejects_oob_jump :
    gvWellFormedBpf b4OobJumpProg = false := rfl

theorem b4_mutated_accepts_oob_jump :
    gvWellFormedBpfMutatedB4 b4OobJumpProg = true := rfl

theorem b4_oob_jump_returns_none :
    gvEvalBpf b4OobJumpProg b4SamplePkt = none := rfl

theorem b4_clean_rejects_back_edge_label :
    gvLabelJumpForward 3 1 = false := rfl

theorem b4_mutated_accepts_back_edge_label :
    gvLabelJumpMutatedB4 3 1 = true := rfl

end GvisorCodeCert.BugInjection.Mutants.B4
