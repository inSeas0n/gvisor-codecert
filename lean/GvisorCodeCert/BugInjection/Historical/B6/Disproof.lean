/-
  BugInjection.Historical.B6.Disproof — Constructive Disproof of CVE-2026-95702 Mount Refcount & Epoch Safety.
-/
import GvisorCodeCert.BugInjection.Historical.B6.NonVacuity

namespace GvisorCodeCert.BugInjection.Historical.B6

open GvisorCodeCert.Spec
open ConstellationCore.Protocol

theorem b6_reverted_violates_spec :
    ¬ (∀ s, Reachable gvVfsMountSysReverted s → gvVfsMountInv s) := by
  intro hAll
  have hBad := hAll b6BadState b6_reverted_reaches_double_free
  have hDf := hBad.1
  cases hDf

theorem b6_reverted_violates_epoch_clause :
    ¬ VfsHandleConfinedSpec gvAllowVfsHandleMutatedB6 := by
  intro hSpec
  have hRes := hSpec b6LiveState b6StaleReq rfl b6_mutated_accepts_stale_epoch
  have hEq := hRes.1
  cases hEq

end GvisorCodeCert.BugInjection.Historical.B6
