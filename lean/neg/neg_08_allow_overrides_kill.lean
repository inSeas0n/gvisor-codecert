/-
  neg_08_allow_overrides_kill.lean — Negative control (MUST FAIL):
  Falsely claims trailing Allow rule overrides earlier KillProcess deny rule on `execve` (nr=59).
-/
import GvisorCodeCert.Spec.SeccompModel

open GvisorCodeCert.Spec

example :
    gvEvalSeccompPolicy
      (gvDenyBeforeAllowPolicy gvAuditArchX86_64 59
        [{ sysno := 59, cmpKind := .anyVal, limHi := 0, limLo := 0, action := .allow }])
      { nr := 59, arch := gvAuditArchX86_64, ipHi := 0, ipLo := 0, arg0Hi := 0, arg0Lo := 0 }
    = .allow := by decide
