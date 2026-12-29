/-
  BugInjection.Mutants.B4.Witness — Dropped BPF Forward-Jump Bounds & Backward-Label Guards
  Mutates `pkg/bpf/interpreter.go` (drops `InvalidJumpTarget`) and `pkg/bpf/program_builder.go`.
-/
import GvisorCodeCert.Spec.SecuritySpec
import GvisorCodeCert.Spec.BpfModel

namespace GvisorCodeCert.BugInjection.Mutants.B4

open GvisorCodeCert.Spec

/-- Mutated instruction validator omitting jump-target bounds check. -/
def gvInsnValidAtMutatedB4 (progLen pc : Nat) (ins : BpfInsn) : Bool :=
  match ins.op with
  | .jmpJa => true
  | .jmpJeq => true
  | .jmpJgt => true
  | .jmpJge => true
  | .ldImm => gvInsnValidAt progLen pc ins
  | .ldAbs => gvInsnValidAt progLen pc ins
  | .ldMem => gvInsnValidAt progLen pc ins
  | .stMem => gvInsnValidAt progLen pc ins
  | .retK => true
  | .retA => true

def gvCheckInsnsFromMutatedB4 (progLen : Nat) : Nat → List BpfInsn → Bool
  | _, [] => true
  | pc, ins :: rest => gvInsnValidAtMutatedB4 progLen pc ins && gvCheckInsnsFromMutatedB4 progLen (pc + 1) rest

def gvWellFormedBpfMutatedB4 (prog : List BpfInsn) : Bool :=
  Nat.blt 0 prog.length &&
  Nat.ble prog.length gvMaxBpfInsns &&
  gvLastIsRet prog &&
  gvCheckInsnsFromMutatedB4 prog.length 0 prog

/-- Mutated label-jump check allowing backward/self-loop labels (`srcLine >= targetLine`). -/
def gvLabelJumpMutatedB4 (_srcLine _targetLine : Nat) : Bool := true

/-- Attack program: `jmpJa` jumping past end (`k = 10` in a 2-insn program). -/
def b4OobJumpProg : List BpfInsn :=
  [{ op := .jmpJa, jt := 0, jf := 0, k := 10 },
   { op := .retK, jt := 0, jf := 0, k := gvRetAllow }]

def b4SamplePkt : SeccompData :=
  { nr := 0, arch := 3221225534, ipHi := 0, ipLo := 0, arg0Hi := 0, arg0Lo := 0 }

end GvisorCodeCert.BugInjection.Mutants.B4
