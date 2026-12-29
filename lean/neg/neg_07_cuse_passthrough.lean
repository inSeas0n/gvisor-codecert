/-
  neg_07_cuse_passthrough.lean — Negative control (MUST FAIL):
  Falsely claims `gvGoferOpenDispatch` passes unregistered `S_IFCHR` (`/dev/cuse`) to host under `emulatedOnly`.
-/
import GvisorCodeCert.Spec.SystrapVfsModel

open GvisorCodeCert.Spec

example :
    gvGoferOpenDispatch .charDev .emulatedOnly false = .hostPassthrough := by decide
