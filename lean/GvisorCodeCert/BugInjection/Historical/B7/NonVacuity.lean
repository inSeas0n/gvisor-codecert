/-
  BugInjection.Historical.B7.NonVacuity — Clean Gofer blocks `/dev/cuse` passthrough; reverted falls through to host.
-/
import GvisorCodeCert.BugInjection.Historical.B7.Witness

namespace GvisorCodeCert.BugInjection.Historical.B7

open GvisorCodeCert.Spec

theorem b7_clean_rejects_cuse :
    gvGoferOpenDispatch .charDev .emulatedOnly false = .rejectEnxio := rfl

theorem b7_reverted_passthrough_cuse :
    gvGoferOpenDispatchReverted .charDev .emulatedOnly false = .hostPassthrough := rfl

theorem b7_clean_gate_rejects_cuse :
    gvAllowVfsHandle b7State b7CuseReq = false := rfl

theorem b7_mutated_gate_accepts_cuse :
    gvAllowVfsHandleMutatedB7 b7State b7CuseReq = true := rfl

end GvisorCodeCert.BugInjection.Historical.B7
