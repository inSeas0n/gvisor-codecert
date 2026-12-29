/-
  BugInjection.Mutants.B2.Witness — Dropped `seccomp_data.nr` Load After Arch Check
  Mutates `pkg/seccomp/seccomp.go` (`orderedRuleSets.render` omits `Ld Abs W seccompDataOffsetNR`).
-/
import GvisorCodeCert.Spec.SecuritySpec
import GvisorCodeCert.Spec.SeccompModel

namespace GvisorCodeCert.BugInjection.Mutants.B2

open GvisorCodeCert.Spec

/-- Mutated evaluator: forgets to load `pkt.nr`, leaving `regA = pkt.arch` from the arch check. -/
def gvEvalArchThenNrMutated (expectedArch denyNr : Nat) (pkt : SeccompData) : SeccompAction :=
  if Nat.beq pkt.arch expectedArch then
    let regA := pkt.arch
    if Nat.beq regA denyNr then .killProcess else .allow
  else
    .killProcess

/-- Attack packet: `execve` (nr=59) on x86_64 (`0xc000003e`). -/
def b2DenyNr : Nat := 59
def b2AttackPkt : SeccompData :=
  { nr := 59, arch := gvAuditArchX86_64, ipHi := 0, ipLo := 0, arg0Hi := 0, arg0Lo := 0 }

end GvisorCodeCert.BugInjection.Mutants.B2
