/-
  BugInjection.Historical.B7.Disproof — Constructive Disproof of CVE-2026-96812 CUSE Confinement.
-/
import GvisorCodeCert.BugInjection.Historical.B7.NonVacuity

namespace GvisorCodeCert.BugInjection.Historical.B7

open GvisorCodeCert.Spec

theorem b7_reverted_violates_spec :
    ¬ (∀ registered, gvGoferOpenDispatchReverted .charDev .emulatedOnly registered ≠ .hostPassthrough) := by
  intro hSpec
  exact hSpec false b7_reverted_passthrough_cuse

theorem b7_reverted_violates_gate_clause :
    ¬ VfsHandleConfinedSpec gvAllowVfsHandleMutatedB7 := by
  intro hSpec
  have hRes := hSpec b7State b7CuseReq rfl b7_mutated_gate_accepts_cuse
  cases hRes.2.2.1 with
  | inl hC => cases hC
  | inr hR => cases hR

end GvisorCodeCert.BugInjection.Historical.B7
