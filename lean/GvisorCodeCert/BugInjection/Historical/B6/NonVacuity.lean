/-
  BugInjection.Historical.B6.NonVacuity — Clean gate rejects stale epoch; reverted TransSys reaches double-free.
-/
import GvisorCodeCert.BugInjection.Historical.B6.Witness

namespace GvisorCodeCert.BugInjection.Historical.B6

open GvisorCodeCert.Spec
open ConstellationCore.Protocol

theorem b6_clean_rejects_stale_epoch :
    gvAllowVfsHandle b6LiveState b6StaleReq = false := rfl

theorem b6_mutated_accepts_stale_epoch :
    gvAllowVfsHandleMutatedB6 b6LiveState b6StaleReq = true := rfl

theorem b6_reverted_reaches_double_free :
    Reachable gvVfsMountSysReverted b6BadState := by
  have h0 : Reachable gvVfsMountSysReverted b6InitState :=
    Reachable.init ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hStep1 : gvVfsMountStepReverted b6InitState b6MidState :=
    gvVfsMountStepReverted.umountPartialBuggy b6InitState rfl rfl (by decide)
  have h1 : Reachable gvVfsMountSysReverted b6MidState :=
    Reachable.step h0 hStep1
  have hStep2 : gvVfsMountStepReverted b6MidState b6BadState :=
    gvVfsMountStepReverted.forgetDead b6MidState rfl rfl
  exact Reachable.step h1 hStep2

end GvisorCodeCert.BugInjection.Historical.B6
