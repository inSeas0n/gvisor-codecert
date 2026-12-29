/-
  BugInjection.Mutants.B3.Witness — Unknown `AUDIT_ARCH` Fails Open to `Allow`
  Mutates `pkg/seccomp/seccomp.go` (`badArchLabel` returns `SECCOMP_RET_ALLOW`).
-/
import GvisorCodeCert.Spec.SecuritySpec
import GvisorCodeCert.Spec.SeccompModel

namespace GvisorCodeCert.BugInjection.Mutants.B3

open GvisorCodeCert.Spec

def b3CleanPolicy : SeccompPolicy :=
  gvDenyBeforeAllowPolicy gvAuditArchX86_64 59 []

/-- Mutated policy returning `Allow` on unknown `AUDIT_ARCH`. -/
def b3MutatedPolicy : SeccompPolicy :=
  { b3CleanPolicy with badArchAction := .allow }

/-- Attack packet: i386 compatibility syscall (`AUDIT_ARCH_I386 = 0x40000003`) on x86_64 sandbox. -/
def b3ForeignArchPkt : SeccompData :=
  { nr := 11, arch := gvAuditArchI386, ipHi := 0, ipLo := 0, arg0Hi := 0, arg0Lo := 0 }

end GvisorCodeCert.BugInjection.Mutants.B3
