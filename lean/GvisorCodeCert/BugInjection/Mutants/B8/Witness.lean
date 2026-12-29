/-
  BugInjection.Mutants.B8.Witness — Action-Precedence Inversion (Allow Overrides Deny/Kill)
  Mutates `pkg/seccomp/seccomp.go` (`orderRuleSets` prepends later rules instead of appending,
  turning deny-before-allow priority into last-write-wins).
-/
import GvisorCodeCert.Spec.SecuritySpec
import GvisorCodeCert.Spec.SeccompModel

namespace GvisorCodeCert.BugInjection.Mutants.B8

open GvisorCodeCert.Spec

/-- Mutated policy constructor placing later Allow rule ahead of earlier KillProcess deny rule. -/
def gvMutatedLastWriteWinsPolicy (expectedArch denyNr : Nat) (allowRule : SeccompRuleEntry) :
    SeccompPolicy :=
  { expectedArch := expectedArch
  , defaultAction := .killProcess
  , badArchAction := .killProcess
  , rules := allowRule ::
      [{ sysno := denyNr, cmpKind := .anyVal, limHi := 0, limLo := 0, action := .killProcess }]
  }

def b8DenyNr : Nat := 59 -- execve

def b8TrailingAllow : SeccompRuleEntry :=
  { sysno := 59, cmpKind := .anyVal, limHi := 0, limLo := 0, action := .allow }

def b8CleanPolicy : SeccompPolicy :=
  gvDenyBeforeAllowPolicy gvAuditArchX86_64 b8DenyNr [b8TrailingAllow]

def b8MutatedPolicy : SeccompPolicy :=
  gvMutatedLastWriteWinsPolicy gvAuditArchX86_64 b8DenyNr b8TrailingAllow

def b8AttackPkt : SeccompData :=
  { nr := 59, arch := gvAuditArchX86_64, ipHi := 0, ipLo := 0, arg0Hi := 0, arg0Lo := 0 }

end GvisorCodeCert.BugInjection.Mutants.B8
