/-
  GvisorCodeCert.Spec.BpfModel — Tier-2 Executable Model of gVisor pkg/bpf
  Models pkg/bpf/{bpf,interpreter,decoder,optimizer,program_builder}.go.
  Consumes ConstellationCore.ByteSec (sliceInBounds) and ConstellationCore.CertComb (checkAll).
-/
import Vendor.ConstellationCoreSingle
import GvisorCodeCert.Spec.SecuritySpec

namespace GvisorCodeCert.Spec

open ConstellationCore.ByteSec
open ConstellationCore.CertComb

def gvScratchMemRegs : Nat := 16
def gvMaxBpfInsns : Nat := 4096
def gvSeccompDataBytes : Nat := 64

/-- Linux SECCOMP_RET_* action constants matching pkg/abi/linux/seccomp.go. -/
def gvRetKillProcess : Nat := 2147483648 -- 0x80000000
def gvRetKillThread  : Nat := 0          -- 0x00000000
def gvRetTrap        : Nat := 196608     -- 0x00030000
def gvRetErrnoBase   : Nat := 327680     -- 0x00050000
def gvRetTrace       : Nat := 2146435072 -- 0x7ff00000
def gvRetLog         : Nat := 2147221504 -- 0x7ffc0000
def gvRetAllow       : Nat := 2147418112 -- 0x7fff0000

/-- Decode a 32-bit BPF return value into a structured SeccompAction. -/
def gvDecodeAction (code : Nat) : SeccompAction :=
  if Nat.beq code gvRetAllow then .allow
  else if Nat.beq code gvRetLog then .log
  else if Nat.beq code gvRetTrace then .trace
  else if Nat.beq code gvRetTrap then .trap
  else if Nat.beq code gvRetKillThread then .killThread
  else if Nat.beq (code / 65536) 5 then .errno (code % 65536)
  else .killProcess

/-- Encode a SeccompAction into its 32-bit Linux SECCOMP_RET_* immediate. -/
def gvEncodeAction : SeccompAction → Nat
  | .killProcess => gvRetKillProcess
  | .killThread  => gvRetKillThread
  | .trap        => gvRetTrap
  | .errno c     => gvRetErrnoBase + (c % 65536)
  | .trace       => gvRetTrace
  | .log         => gvRetLog
  | .allow       => gvRetAllow

/-- Load a 32-bit word from `struct seccomp_data` at byte offset `off`. -/
def gvLoadSeccompWord (pkt : SeccompData) (off : Nat) : Nat :=
  if Nat.beq off 0 then pkt.nr
  else if Nat.beq off 4 then pkt.arch
  else if Nat.beq off 8 then pkt.ipLo
  else if Nat.beq off 12 then pkt.ipHi
  else if Nat.beq off 16 then pkt.arg0Lo
  else if Nat.beq off 20 then pkt.arg0Hi
  else 0

/-- Scratch memory bounds predicate for a single instruction (M[0..15]). -/
def gvInsnScratchOk (ins : BpfInsn) : Bool :=
  match ins.op with
  | .ldMem => sliceInBounds ins.k 1 gvScratchMemRegs
  | .stMem => sliceInBounds ins.k 1 gvScratchMemRegs
  | .ldImm => true
  | .ldAbs => true
  | .jmpJa => true
  | .jmpJeq => true
  | .jmpJgt => true
  | .jmpJge => true
  | .retK => true
  | .retA => true

/-- Check all instructions in a program satisfy M[0..15] scratch bounds via CertComb.checkAll. -/
def gvAllScratchOk (prog : List BpfInsn) : Bool :=
  checkAll gvInsnScratchOk prog

/-- Single-instruction validator at index `pc` in a program of length `progLen` (pkg/bpf/interpreter.go:Compile). -/
def gvInsnValidAt (progLen pc : Nat) (ins : BpfInsn) : Bool :=
  match ins.op with
  | .ldImm => true
  | .ldAbs => sliceInBounds ins.k 4 gvSeccompDataBytes
  | .ldMem => sliceInBounds ins.k 1 gvScratchMemRegs
  | .stMem => sliceInBounds ins.k 1 gvScratchMemRegs
  | .jmpJa => Nat.blt (pc + 1 + ins.k) progLen
  | .jmpJeq => Nat.blt (pc + 1 + ins.jt) progLen && Nat.blt (pc + 1 + ins.jf) progLen
  | .jmpJgt => Nat.blt (pc + 1 + ins.jt) progLen && Nat.blt (pc + 1 + ins.jf) progLen
  | .jmpJge => Nat.blt (pc + 1 + ins.jt) progLen && Nat.blt (pc + 1 + ins.jf) progLen
  | .retK => true
  | .retA => true

/-- Whether an instruction is a terminal return instruction. -/
def gvIsRetInsn (ins : BpfInsn) : Bool :=
  match ins.op with
  | .retK => true
  | .retA => true
  | .ldImm => false
  | .ldAbs => false
  | .ldMem => false
  | .stMem => false
  | .jmpJa => false
  | .jmpJeq => false
  | .jmpJgt => false
  | .jmpJge => false

/-- Structural suffix validator tracking current PC across `prog`. -/
def gvCheckInsnsFrom (progLen : Nat) : Nat → List BpfInsn → Bool
  | _, [] => true
  | pc, ins :: rest => gvInsnValidAt progLen pc ins && gvCheckInsnsFrom progLen (pc + 1) rest

/-- Structural 1-step last-element return check (zero multi-element list patterns -> 0 Quot.sound). -/
def gvLastIsRetAux (cur : BpfInsn) : List BpfInsn → Bool
  | [] => gvIsRetInsn cur
  | next :: rest => gvLastIsRetAux next rest

/-- Structural check that the last instruction of `prog` is a return (pkg/bpf/interpreter.go:106). -/
def gvLastIsRet : List BpfInsn → Bool
  | [] => false
  | ins :: rest => gvLastIsRetAux ins rest

/-- Complete cBPF compile-time validator mirroring gVisor `bpf.Compile`. -/
def gvWellFormedBpf (prog : List BpfInsn) : Bool :=
  Nat.blt 0 prog.length &&
  Nat.ble prog.length gvMaxBpfInsns &&
  gvLastIsRet prog &&
  gvCheckInsnsFrom prog.length 0 prog

/-- Structural instruction fetch at index `pc` (zero-axiom, no Option/Fin indexing axioms). -/
def gvGetInsn : List BpfInsn → Nat → Option BpfInsn
  | [], _ => none
  | ins :: _, 0 => some ins
  | _ :: rest, pc + 1 => gvGetInsn rest pc

/-- Structural scratch-memory read M[idx] (defaults to 0 if OOB). -/
def gvMemGet : List Nat → Nat → Nat
  | [], _ => 0
  | v :: _, 0 => v
  | _ :: rest, idx + 1 => gvMemGet rest idx

/-- Structural scratch-memory write M[idx] := val. -/
def gvMemSet : List Nat → Nat → Nat → List Nat
  | [], _, _ => []
  | _ :: rest, 0, val => val :: rest
  | v :: rest, idx + 1, val => v :: gvMemSet rest idx val

/-- Initial zeroed 16-word BPF scratch memory M[0..15]. -/
def gvZeroScratch : List Nat :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- Compute next PC for a non-return instruction (strictly > pc). -/
def gvNextPc (pc regA : Nat) (ins : BpfInsn) : Nat :=
  match ins.op with
  | .ldImm => pc + 1
  | .ldAbs => pc + 1
  | .ldMem => pc + 1
  | .stMem => pc + 1
  | .jmpJa => pc + 1 + ins.k
  | .jmpJeq => if Nat.beq regA ins.k then pc + 1 + ins.jt else pc + 1 + ins.jf
  | .jmpJgt => if Nat.blt ins.k regA then pc + 1 + ins.jt else pc + 1 + ins.jf
  | .jmpJge => if Nat.ble ins.k regA then pc + 1 + ins.jt else pc + 1 + ins.jf
  | .retK => pc
  | .retA => pc

/-- Fuel-indexed cBPF interpreter mirroring gVisor `bpf.Exec` (pure match -> 0 Quot.sound). -/
def gvEvalBpfFuel : Nat → List BpfInsn → SeccompData → Nat → Nat → List Nat → Option SeccompAction
  | 0, _, _, _, _, _ => none
  | fuel + 1, prog, pkt, pc, regA, mem =>
    match gvGetInsn prog pc with
    | none => none
    | some ins =>
      match ins.op with
      | .ldImm => gvEvalBpfFuel fuel prog pkt (pc + 1) ins.k mem
      | .ldAbs => gvEvalBpfFuel fuel prog pkt (pc + 1) (gvLoadSeccompWord pkt ins.k) mem
      | .ldMem => gvEvalBpfFuel fuel prog pkt (pc + 1) (gvMemGet mem ins.k) mem
      | .stMem => gvEvalBpfFuel fuel prog pkt (pc + 1) regA (gvMemSet mem ins.k regA)
      | .jmpJa => gvEvalBpfFuel fuel prog pkt (pc + 1 + ins.k) regA mem
      | .jmpJeq =>
        match Nat.beq regA ins.k with
        | true => gvEvalBpfFuel fuel prog pkt (pc + 1 + ins.jt) regA mem
        | false => gvEvalBpfFuel fuel prog pkt (pc + 1 + ins.jf) regA mem
      | .jmpJgt =>
        match Nat.blt ins.k regA with
        | true => gvEvalBpfFuel fuel prog pkt (pc + 1 + ins.jt) regA mem
        | false => gvEvalBpfFuel fuel prog pkt (pc + 1 + ins.jf) regA mem
      | .jmpJge =>
        match Nat.ble ins.k regA with
        | true => gvEvalBpfFuel fuel prog pkt (pc + 1 + ins.jt) regA mem
        | false => gvEvalBpfFuel fuel prog pkt (pc + 1 + ins.jf) regA mem
      | .retK => some (gvDecodeAction ins.k)
      | .retA => some (gvDecodeAction regA)

/-- Top-level cBPF evaluator running with fuel = prog.length from pc=0, A=0, M=0. -/
def gvEvalBpf (prog : List BpfInsn) (pkt : SeccompData) : Option SeccompAction :=
  gvEvalBpfFuel prog.length prog pkt 0 0 gvZeroScratch

/-- Lossless optimizer pass: mirrors `pkg/bpf/optimizer.go:optimizeSameTargetConditionalJumps`. -/
def gvOptSameTargetInsn (ins : BpfInsn) : BpfInsn :=
  match ins.op with
  | .jmpJeq => match Nat.beq ins.jt ins.jf with | true => { op := .jmpJa, jt := 0, jf := 0, k := ins.jt } | false => ins
  | .jmpJgt => match Nat.beq ins.jt ins.jf with | true => { op := .jmpJa, jt := 0, jf := 0, k := ins.jt } | false => ins
  | .jmpJge => match Nat.beq ins.jt ins.jf with | true => { op := .jmpJa, jt := 0, jf := 0, k := ins.jt } | false => ins
  | .ldImm => ins
  | .ldAbs => ins
  | .ldMem => ins
  | .stMem => ins
  | .jmpJa => ins
  | .retK => ins
  | .retA => ins

/-- Apply `optimizeSameTargetConditionalJumps` across a BPF instruction list. -/
def gvOptSameTargetProg : List BpfInsn → List BpfInsn
  | [] => []
  | ins :: rest => gvOptSameTargetInsn ins :: gvOptSameTargetProg rest

/-- Label-resolution forward-jump guard mirroring `pkg/bpf/program_builder.go:resolveLabels`. -/
def gvLabelJumpForward (srcLine targetLine : Nat) : Bool :=
  Nat.blt srcLine targetLine

end GvisorCodeCert.Spec
