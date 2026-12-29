/-
  GvisorCodeCert.Spec.SeccompModel — Tier-2 Executable Model of gVisor pkg/seccomp
  Models pkg/seccomp/{seccomp,seccomp_rules,seccomp_optimizer}.go.
  Consumes ConstellationCore.OSKernel (RightsMask, rightsInter, rightsSubset).
-/
import Vendor.ConstellationCoreSingle
import GvisorCodeCert.Spec.SecuritySpec

namespace GvisorCodeCert.Spec

open ConstellationCore.OSKernel

def gvWord32Base : Nat := 4294967296
def gvAuditArchX86_64 : Nat := 3221225534  -- 0xc000003e
def gvAuditArchAarch64 : Nat := 3221225655 -- 0xc00000b7
def gvAuditArchI386 : Nat := 1073741827    -- 0x40000003

/-- Split 32-bit unsigned `<` comparator mirroring `seccomp.LessThan.Render`. -/
def gvSplitLt64 (aHi aLo cHi cLo : Nat) : Bool :=
  Nat.blt aHi cHi || (Nat.beq aHi cHi && Nat.blt aLo cLo)

/-- Split 32-bit unsigned `<=` comparator mirroring `seccomp.LessThanOrEqual.Render`. -/
def gvSplitLe64 (aHi aLo cHi cLo : Nat) : Bool :=
  Nat.blt aHi cHi || (Nat.beq aHi cHi && Nat.ble aLo cLo)

/-- Split 32-bit unsigned `>` comparator mirroring `seccomp.GreaterThan.Render`. -/
def gvSplitGt64 (aHi aLo cHi cLo : Nat) : Bool :=
  Nat.blt cHi aHi || (Nat.beq aHi cHi && Nat.blt cLo aLo)

/-- Split 32-bit unsigned `>=` comparator mirroring `seccomp.GreaterThanOrEqual.Render`. -/
def gvSplitGe64 (aHi aLo cHi cLo : Nat) : Bool :=
  Nat.blt cHi aHi || (Nat.beq aHi cHi && Nat.ble cLo aLo)

/-- Split 32-bit unsigned `==` comparator mirroring `seccomp.EqualTo.split`. -/
def gvSplitEq64 (aHi aLo cHi cLo : Nat) : Bool :=
  Nat.beq aHi cHi && Nat.beq aLo cLo

/-- Argument relation selector for a seccomp rule. -/
inductive ArgCmpKind : Type where
  | anyVal
  | eq64
  | lt64
  | le64
  | gt64
  | ge64
  deriving DecidableEq

/-- A single syscall rule entry inside a gVisor `seccomp.RuleSet`. -/
structure SeccompRuleEntry where
  sysno   : Nat
  cmpKind : ArgCmpKind
  limHi   : Nat
  limLo   : Nat
  action  : SeccompAction
  deriving DecidableEq

/-- Complete seccomp policy mirroring `seccomp.Program` + `ProgramOptions`. -/
structure SeccompPolicy where
  expectedArch  : Nat
  defaultAction : SeccompAction
  badArchAction : SeccompAction
  rules         : List SeccompRuleEntry
  deriving DecidableEq

/-- Evaluate an `ArgCmpKind` against `pkt`'s 64-bit split arg0. -/
def gvEvalArgCmp (k : ArgCmpKind) (pkt : SeccompData) (limHi limLo : Nat) : Bool :=
  match k with
  | .anyVal => true
  | .eq64   => gvSplitEq64 pkt.arg0Hi pkt.arg0Lo limHi limLo
  | .lt64   => gvSplitLt64 pkt.arg0Hi pkt.arg0Lo limHi limLo
  | .le64   => gvSplitLe64 pkt.arg0Hi pkt.arg0Lo limHi limLo
  | .gt64   => gvSplitGt64 pkt.arg0Hi pkt.arg0Lo limHi limLo
  | .ge64   => gvSplitGe64 pkt.arg0Hi pkt.arg0Lo limHi limLo

/-- Match a single rule against a loaded syscall number `regNr` and packet `pkt`. -/
def gvRuleMatches (r : SeccompRuleEntry) (regNr : Nat) (pkt : SeccompData) : Bool :=
  Nat.beq regNr r.sysno && gvEvalArgCmp r.cmpKind pkt r.limHi r.limLo

/-- Evaluate ordered rulesets with first-match semantics (deny-before-allow, `seccomp.go:49`). -/
def gvEvalRulesFirstMatch (defaultAct : SeccompAction) (regNr : Nat) (pkt : SeccompData) :
    List SeccompRuleEntry → SeccompAction
  | [] => defaultAct
  | r :: rest =>
    if gvRuleMatches r regNr pkt then r.action
    else gvEvalRulesFirstMatch defaultAct regNr pkt rest

/-- Clean seccomp evaluator: checks `AUDIT_ARCH` first, then loads `pkt.nr`, then runs rules. -/
def gvEvalSeccompPolicy (pol : SeccompPolicy) (pkt : SeccompData) : SeccompAction :=
  if Nat.beq pkt.arch pol.expectedArch then
    gvEvalRulesFirstMatch pol.defaultAction pkt.nr pkt pol.rules
  else
    pol.badArchAction

/-- Explicit arch-check -> load NR -> deny-check model (isolates B2 missing `Ld NR` bug). -/
def gvEvalArchThenNr (expectedArch denyNr : Nat) (pkt : SeccompData) : SeccompAction :=
  if Nat.beq pkt.arch expectedArch then
    let regA := pkt.nr
    if Nat.beq regA denyNr then .killProcess else .allow
  else
    .killProcess

/-- Construct a fail-closed deny-before-allow policy matching `seccomp.go:orderRuleSets`. -/
def gvDenyBeforeAllowPolicy (expectedArch denyNr : Nat) (allowRules : List SeccompRuleEntry) :
    SeccompPolicy :=
  { expectedArch := expectedArch
  , defaultAction := .killProcess
  , badArchAction := .killProcess
  , rules := { sysno := denyNr, cmpKind := .anyVal, limHi := 0, limLo := 0, action := .killProcess } :: allowRules
  }

/-- Compose two seccomp action verdicts via the action lattice meet (`actionMin`). -/
def gvComposeActions (a b : SeccompAction) : SeccompAction :=
  actionMin a b

/-- Bridge to ConstellationCore.OSKernel: intersecting two syscall allow-masks strictly attenuates rights. -/
def gvAttenuateSyscallMask (m1 m2 : RightsMask) : RightsMask :=
  rightsInter m1 m2

end GvisorCodeCert.Spec
