/-
  neg_02_missing_nr_load.lean — Negative control (MUST FAIL):
  Falsely claims `gvEvalArchThenNr` allows denied syscall 59 (`execve`) on x86_64.
-/
import GvisorCodeCert.Spec.SeccompModel

open GvisorCodeCert.Spec

example :
    gvEvalArchThenNr gvAuditArchX86_64 59
      { nr := 59, arch := gvAuditArchX86_64, ipHi := 0, ipLo := 0, arg0Hi := 0, arg0Lo := 0 }
    = .allow := by decide
