/-
  BugInjection.Mutants.B1.Witness — Split-64 High-Word Truncation (CVE-2019-9893 class)
  Mutates `pkg/seccomp/seccomp_rules.go` (`LessThan.Render` drops high 32-bit comparison).
-/
import GvisorCodeCert.Spec.SecuritySpec
import GvisorCodeCert.Spec.SeccompModel

namespace GvisorCodeCert.BugInjection.Mutants.B1

open GvisorCodeCert.Spec

/-- Mutated comparator ignoring high 32-bit word (truncates to low 32 bits only). -/
def gvSplitLt64Mutated (_aHi aLo _cHi cLo : Nat) : Bool :=
  Nat.blt aLo cLo

/-- Concrete attack input: arg0 = 2^32 + 0 (aHi=1, aLo=0) vs limit = 10 (cHi=0, cLo=10). -/
def b1ArgHi : Nat := 1
def b1ArgLo : Nat := 0
def b1LimHi : Nat := 0
def b1LimLo : Nat := 10

end GvisorCodeCert.BugInjection.Mutants.B1
