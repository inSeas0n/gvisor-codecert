/-
  BugInjection.Mutants.B5.Witness — Dropped BPF Scratch Register Bounds (`k < 16`)
  Mutates `pkg/bpf/interpreter.go` (drops `i.K >= ScratchMemRegisters` check in `Compile`).
-/
import GvisorCodeCert.Spec.SecuritySpec
import GvisorCodeCert.Spec.BpfModel

namespace GvisorCodeCert.BugInjection.Mutants.B5

open GvisorCodeCert.Spec

/-- Mutated validator omitting `k < 16` scratch-memory bounds check on `ldMem`/`stMem`. -/
def gvInsnValidAtMutatedB5 (progLen pc : Nat) (ins : BpfInsn) : Bool :=
  match ins.op with
  | .ldMem => true
  | .stMem => true
  | .ldImm => gvInsnValidAt progLen pc ins
  | .ldAbs => gvInsnValidAt progLen pc ins
  | .jmpJa => gvInsnValidAt progLen pc ins
  | .jmpJeq => gvInsnValidAt progLen pc ins
  | .jmpJgt => gvInsnValidAt progLen pc ins
  | .jmpJge => gvInsnValidAt progLen pc ins
  | .retK => true
  | .retA => true

/-- Attack instruction: `Ld | Mem | W` at out-of-bounds scratch slot `M[16]`. -/
def b5OobScratchInsn : BpfInsn :=
  { op := .ldMem, jt := 0, jf := 0, k := 16 }

/-- Attack instruction: `St` at out-of-bounds scratch slot `M[19]`. -/
def b5OobStoreInsn : BpfInsn :=
  { op := .stMem, jt := 0, jf := 0, k := 19 }

end GvisorCodeCert.BugInjection.Mutants.B5
