/-
  neg_03_arch_failopen.lean — Negative control (MUST FAIL):
  Falsely claims `gvEvalSeccompPolicy` allows foreign `AUDIT_ARCH_I386` syscall on x86_64 sandbox.
-/
import GvisorCodeCert.Spec.SeccompModel

open GvisorCodeCert.Spec

example :
    gvEvalSeccompPolicy (gvDenyBeforeAllowPolicy gvAuditArchX86_64 59 [])
      { nr := 1, arch := gvAuditArchI386, ipHi := 0, ipLo := 0, arg0Hi := 0, arg0Lo := 0 }
    = .allow := by decide
