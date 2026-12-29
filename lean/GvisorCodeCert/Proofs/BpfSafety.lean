/-
  GvisorCodeCert.Proofs.BpfSafety — Theorems ONLY (Kernel #6: 0 defs in Proofs/)
  Proves cBPF validation soundness, M[0..15] scratch safety (ByteSec + CertComb),
  strict forward-jump progress, bounded fuel termination, and optimizer preservation.
-/
import Vendor.ConstellationCoreSingle
import GvisorCodeCert.Spec.SecuritySpec
import GvisorCodeCert.Spec.BpfModel

namespace GvisorCodeCert.Proofs

open GvisorCodeCert.Spec
open ConstellationCore.ByteSec
open ConstellationCore.CertComb

private theorem gvGetInsn_some_of_lt :
    ∀ (prog : List BpfInsn) (pc : Nat), pc < prog.length →
      ∃ ins, gvGetInsn prog pc = some ins
  | [], _, h => False.elim (Nat.not_lt_zero _ h)
  | ins :: _, 0, _ => ⟨ins, rfl⟩
  | _ :: rest, pc + 1, h => gvGetInsn_some_of_lt rest pc (Nat.lt_of_succ_lt_succ h)

private theorem gvCheckInsnsFrom_get :
    ∀ (progLen base : Nat) (prog : List BpfInsn) (off : Nat) (ins : BpfInsn),
      gvCheckInsnsFrom progLen base prog = true →
      gvGetInsn prog off = some ins →
      gvInsnValidAt progLen (base + off) ins = true
  | _, _, [], _, _, _, hGet => by cases hGet
  | progLen, base, x :: rest, 0, ins, hChk, hGet => by
    cases hGet
    exact bool_and_left hChk
  | progLen, base, x :: rest, off + 1, ins, hChk, hGet => by
    have hRest : gvCheckInsnsFrom progLen (base + 1) rest = true := bool_and_right hChk
    have hRec := gvCheckInsnsFrom_get progLen (base + 1) rest off ins hRest hGet
    have hEq : base + 1 + off = base + (off + 1) := by
      rw [Nat.add_assoc, Nat.add_comm 1 off]
    rw [hEq] at hRec
    exact hRec

private theorem gvLastIsRetAux_at_last :
    ∀ (rest : List BpfInsn) (cur ins : BpfInsn),
      gvLastIsRetAux cur rest = true →
      gvGetInsn (cur :: rest) rest.length = some ins →
      gvIsRetInsn ins = true
  | [], cur, ins, hLast, hGet => by
    cases hGet
    exact hLast
  | next :: tail, _, ins, hLast, hGet =>
    gvLastIsRetAux_at_last tail next ins hLast hGet

private theorem gvLastIsRet_at_last :
    ∀ (prog : List BpfInsn) (ins : BpfInsn),
      gvLastIsRet prog = true →
      gvGetInsn prog (prog.length - 1) = some ins →
      gvIsRetInsn ins = true
  | [], _, hLast, _ => by cases hLast
  | x :: rest, ins, hLast, hGet =>
    gvLastIsRetAux_at_last rest x ins hLast hGet

/-- Every instruction in a program validated by `gvAllScratchOk` satisfies `k < 16` via `ByteSec.sliceInBounds` + `CertComb.checkAll`. -/
theorem bpf_all_scratch_in_bounds (prog : List BpfInsn)
    (hAll : gvAllScratchOk prog = true) (ins : BpfInsn) (hMem : ins ∈ prog) :
    (ins.op = .ldMem ∨ ins.op = .stMem) → ins.k < gvScratchMemRegs := by
  intro hOp
  have hOk : gvInsnScratchOk ins = true := checkAll_sound gvInsnScratchOk prog hAll ins hMem
  cases hOp with
  | inl hLd =>
    rw [gvInsnScratchOk, hLd] at hOk
    have hWin := sliceInBounds_sound ins.k 1 gvScratchMemRegs hOk
    exact Nat.lt_of_succ_le hWin.2.2
  | inr hSt =>
    rw [gvInsnScratchOk, hSt] at hOk
    have hWin := sliceInBounds_sound ins.k 1 gvScratchMemRegs hOk
    exact Nat.lt_of_succ_le hWin.2.2

/-- Scratch bounds for any single validated instruction at PC `pc` (closes B5). -/
theorem bpf_valid_insn_scratch_bounds (progLen pc : Nat) (ins : BpfInsn)
    (hVal : gvInsnValidAt progLen pc ins = true) :
    (ins.op = .ldMem ∨ ins.op = .stMem) → ins.k < gvScratchMemRegs := by
  intro hOp
  cases hOp with
  | inl hLd =>
    rw [gvInsnValidAt, hLd] at hVal
    have hWin := sliceInBounds_sound ins.k 1 gvScratchMemRegs hVal
    exact Nat.lt_of_succ_le hWin.2.2
  | inr hSt =>
    rw [gvInsnValidAt, hSt] at hVal
    have hWin := sliceInBounds_sound ins.k 1 gvScratchMemRegs hVal
    exact Nat.lt_of_succ_le hWin.2.2

/-- Packet word load offset safety: any validated `ldAbs` satisfies `k + 4 <= 64`. -/
theorem bpf_valid_ldAbs_in_bounds (progLen pc : Nat) (ins : BpfInsn)
    (hVal : gvInsnValidAt progLen pc ins = true) (hOp : ins.op = .ldAbs) :
    ins.k + 4 ≤ gvSeccompDataBytes := by
  rw [gvInsnValidAt, hOp] at hVal
  exact (sliceInBounds_sound ins.k 4 gvSeccompDataBytes hVal).2.2

/-- Every non-return instruction advances PC strictly forward (`pc < gvNextPc`) and stays `< progLen` (closes B4). -/
theorem bpf_valid_step_strict_forward (progLen pc regA : Nat) (ins : BpfInsn)
    (hVal : gvInsnValidAt progLen pc ins = true)
    (hNotRet : gvIsRetInsn ins = false)
    (hNotLast : pc + 1 < progLen) :
    pc < gvNextPc pc regA ins ∧ gvNextPc pc regA ins < progLen := by
  cases hOp : ins.op
  · simp only [gvNextPc, hOp]; exact ⟨Nat.lt_succ_self pc, hNotLast⟩
  · simp only [gvNextPc, hOp]; exact ⟨Nat.lt_succ_self pc, hNotLast⟩
  · simp only [gvNextPc, hOp]; exact ⟨Nat.lt_succ_self pc, hNotLast⟩
  · simp only [gvNextPc, hOp]; exact ⟨Nat.lt_succ_self pc, hNotLast⟩
  · rw [gvInsnValidAt, hOp] at hVal
    have hLt : pc + 1 + ins.k < progLen := Nat.le_of_ble_eq_true hVal
    have hFwd : pc < pc + 1 + ins.k := Nat.lt_of_lt_of_le (Nat.lt_succ_self pc) (Nat.le_add_right (pc + 1) ins.k)
    simp only [gvNextPc, hOp]
    exact ⟨hFwd, hLt⟩
  · rw [gvInsnValidAt, hOp] at hVal
    have hJt : pc + 1 + ins.jt < progLen := Nat.le_of_ble_eq_true (bool_and_left hVal)
    have hJf : pc + 1 + ins.jf < progLen := Nat.le_of_ble_eq_true (bool_and_right hVal)
    simp only [gvNextPc, hOp]
    cases Nat.beq regA ins.k
    · exact ⟨Nat.lt_of_lt_of_le (Nat.lt_succ_self pc) (Nat.le_add_right (pc + 1) ins.jf), hJf⟩
    · exact ⟨Nat.lt_of_lt_of_le (Nat.lt_succ_self pc) (Nat.le_add_right (pc + 1) ins.jt), hJt⟩
  · rw [gvInsnValidAt, hOp] at hVal
    have hJt : pc + 1 + ins.jt < progLen := Nat.le_of_ble_eq_true (bool_and_left hVal)
    have hJf : pc + 1 + ins.jf < progLen := Nat.le_of_ble_eq_true (bool_and_right hVal)
    simp only [gvNextPc, hOp]
    cases Nat.blt ins.k regA
    · exact ⟨Nat.lt_of_lt_of_le (Nat.lt_succ_self pc) (Nat.le_add_right (pc + 1) ins.jf), hJf⟩
    · exact ⟨Nat.lt_of_lt_of_le (Nat.lt_succ_self pc) (Nat.le_add_right (pc + 1) ins.jt), hJt⟩
  · rw [gvInsnValidAt, hOp] at hVal
    have hJt : pc + 1 + ins.jt < progLen := Nat.le_of_ble_eq_true (bool_and_left hVal)
    have hJf : pc + 1 + ins.jf < progLen := Nat.le_of_ble_eq_true (bool_and_right hVal)
    simp only [gvNextPc, hOp]
    cases Nat.ble ins.k regA
    · exact ⟨Nat.lt_of_lt_of_le (Nat.lt_succ_self pc) (Nat.le_add_right (pc + 1) ins.jf), hJf⟩
    · exact ⟨Nat.lt_of_lt_of_le (Nat.lt_succ_self pc) (Nat.le_add_right (pc + 1) ins.jt), hJt⟩
  · rw [gvIsRetInsn, hOp] at hNotRet; cases hNotRet
  · rw [gvIsRetInsn, hOp] at hNotRet; cases hNotRet

/-- Label-resolution forward-jump guard implies strictly forward jump `srcLine < targetLine`. -/
theorem bpf_label_jump_forward_sound (srcLine targetLine : Nat)
    (h : gvLabelJumpForward srcLine targetLine = true) :
    srcLine < targetLine :=
  Nat.le_of_ble_eq_true h

private theorem evalBpfFuel_terminates_aux :
    ∀ (fuel : Nat) (prog : List BpfInsn) (pkt : SeccompData) (pc regA : Nat) (mem : List Nat),
      gvLastIsRet prog = true →
      gvCheckInsnsFrom prog.length 0 prog = true →
      pc < prog.length →
      prog.length - pc ≤ fuel →
      ∃ res : SeccompAction, gvEvalBpfFuel fuel prog pkt pc regA mem = some res
  | 0, prog, _, pc, _, _, _, _, hPcLt, hFuel => by
    have hPos : 0 < prog.length - pc := Nat.sub_pos_of_lt hPcLt
    have hZero : prog.length - pc = 0 := Nat.eq_zero_of_le_zero hFuel
    rw [hZero] at hPos
    exact False.elim (Nat.lt_irrefl 0 hPos)
  | fuel + 1, prog, pkt, pc, regA, mem, hLast, hChk, hPcLt, hFuel => by
    obtain ⟨ins, hGet⟩ := gvGetInsn_some_of_lt prog pc hPcLt
    have hVal0 := gvCheckInsnsFrom_get prog.length 0 prog pc ins hChk hGet
    rw [Nat.zero_add] at hVal0
    have hNextFuel : ∀ npc, pc < npc → npc < prog.length → prog.length - npc ≤ fuel := by
      intro npc hGt _
      have h1 : prog.length - npc + 1 ≤ prog.length - pc := by
        have hLe : pc + 1 ≤ npc := hGt
        have hSub : prog.length - npc ≤ prog.length - (pc + 1) := Nat.sub_le_sub_left hLe prog.length
        have hEq : prog.length - (pc + 1) + 1 = prog.length - pc := by
          have hStep : prog.length - pc = (prog.length - (pc + 1)) + 1 := by
            rw [Nat.sub_add_eq]
            have hPos : 1 ≤ prog.length - pc := Nat.sub_pos_of_lt hPcLt
            exact (Nat.sub_add_cancel hPos).symm
          exact hStep.symm
        exact Nat.le_trans (Nat.add_le_add_right hSub 1) (Nat.le_of_eq hEq)
      exact Nat.le_of_succ_le_succ (Nat.le_trans h1 hFuel)
    have hPcNotLast : gvIsRetInsn ins = false → pc + 1 < prog.length := by
      intro hNR
      cases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hPcLt) with
      | inl hStrict => exact hStrict
      | inr hEq =>
        have hPcEq : pc = prog.length - 1 := by
          have hSub := congrArg (fun x => x - 1) hEq
          exact hSub
        rw [hPcEq] at hGet
        have hIsRet := gvLastIsRet_at_last prog ins hLast hGet
        rw [hIsRet] at hNR
        cases hNR
    cases hOp : ins.op
    · have hStep := hPcNotLast (by rw [gvIsRetInsn, hOp])
      dsimp only [gvEvalBpfFuel]; rw [hGet]; dsimp only; rw [hOp]
      exact evalBpfFuel_terminates_aux fuel prog pkt (pc + 1) ins.k mem hLast hChk hStep
        (hNextFuel (pc + 1) (Nat.lt_succ_self pc) hStep)
    · have hStep := hPcNotLast (by rw [gvIsRetInsn, hOp])
      dsimp only [gvEvalBpfFuel]; rw [hGet]; dsimp only; rw [hOp]
      exact evalBpfFuel_terminates_aux fuel prog pkt (pc + 1) (gvLoadSeccompWord pkt ins.k) mem hLast hChk hStep
        (hNextFuel (pc + 1) (Nat.lt_succ_self pc) hStep)
    · have hStep := hPcNotLast (by rw [gvIsRetInsn, hOp])
      dsimp only [gvEvalBpfFuel]; rw [hGet]; dsimp only; rw [hOp]
      exact evalBpfFuel_terminates_aux fuel prog pkt (pc + 1) (gvMemGet mem ins.k) mem hLast hChk hStep
        (hNextFuel (pc + 1) (Nat.lt_succ_self pc) hStep)
    · have hStep := hPcNotLast (by rw [gvIsRetInsn, hOp])
      dsimp only [gvEvalBpfFuel]; rw [hGet]; dsimp only; rw [hOp]
      exact evalBpfFuel_terminates_aux fuel prog pkt (pc + 1) regA (gvMemSet mem ins.k regA) hLast hChk hStep
        (hNextFuel (pc + 1) (Nat.lt_succ_self pc) hStep)
    · rw [gvInsnValidAt, hOp] at hVal0
      have hLt : pc + 1 + ins.k < prog.length := Nat.le_of_ble_eq_true hVal0
      have hFwd : pc < pc + 1 + ins.k := Nat.lt_of_lt_of_le (Nat.lt_succ_self pc) (Nat.le_add_right (pc + 1) ins.k)
      dsimp only [gvEvalBpfFuel]; rw [hGet]; dsimp only; rw [hOp]
      exact evalBpfFuel_terminates_aux fuel prog pkt (pc + 1 + ins.k) regA mem hLast hChk hLt
        (hNextFuel (pc + 1 + ins.k) hFwd hLt)
    · rw [gvInsnValidAt, hOp] at hVal0
      have hJt : pc + 1 + ins.jt < prog.length := Nat.le_of_ble_eq_true (bool_and_left hVal0)
      have hJf : pc + 1 + ins.jf < prog.length := Nat.le_of_ble_eq_true (bool_and_right hVal0)
      dsimp only [gvEvalBpfFuel]; rw [hGet]; dsimp only; rw [hOp]; dsimp only
      cases Nat.beq regA ins.k
      · have hFwd := Nat.lt_of_lt_of_le (Nat.lt_succ_self pc) (Nat.le_add_right (pc + 1) ins.jf)
        exact evalBpfFuel_terminates_aux fuel prog pkt (pc + 1 + ins.jf) regA mem hLast hChk hJf
          (hNextFuel _ hFwd hJf)
      · have hFwd := Nat.lt_of_lt_of_le (Nat.lt_succ_self pc) (Nat.le_add_right (pc + 1) ins.jt)
        exact evalBpfFuel_terminates_aux fuel prog pkt (pc + 1 + ins.jt) regA mem hLast hChk hJt
          (hNextFuel _ hFwd hJt)
    · rw [gvInsnValidAt, hOp] at hVal0
      have hJt : pc + 1 + ins.jt < prog.length := Nat.le_of_ble_eq_true (bool_and_left hVal0)
      have hJf : pc + 1 + ins.jf < prog.length := Nat.le_of_ble_eq_true (bool_and_right hVal0)
      dsimp only [gvEvalBpfFuel]; rw [hGet]; dsimp only; rw [hOp]; dsimp only
      cases Nat.blt ins.k regA
      · have hFwd := Nat.lt_of_lt_of_le (Nat.lt_succ_self pc) (Nat.le_add_right (pc + 1) ins.jf)
        exact evalBpfFuel_terminates_aux fuel prog pkt (pc + 1 + ins.jf) regA mem hLast hChk hJf
          (hNextFuel _ hFwd hJf)
      · have hFwd := Nat.lt_of_lt_of_le (Nat.lt_succ_self pc) (Nat.le_add_right (pc + 1) ins.jt)
        exact evalBpfFuel_terminates_aux fuel prog pkt (pc + 1 + ins.jt) regA mem hLast hChk hJt
          (hNextFuel _ hFwd hJt)
    · rw [gvInsnValidAt, hOp] at hVal0
      have hJt : pc + 1 + ins.jt < prog.length := Nat.le_of_ble_eq_true (bool_and_left hVal0)
      have hJf : pc + 1 + ins.jf < prog.length := Nat.le_of_ble_eq_true (bool_and_right hVal0)
      dsimp only [gvEvalBpfFuel]; rw [hGet]; dsimp only; rw [hOp]; dsimp only
      cases Nat.ble ins.k regA
      · have hFwd := Nat.lt_of_lt_of_le (Nat.lt_succ_self pc) (Nat.le_add_right (pc + 1) ins.jf)
        exact evalBpfFuel_terminates_aux fuel prog pkt (pc + 1 + ins.jf) regA mem hLast hChk hJf
          (hNextFuel _ hFwd hJf)
      · have hFwd := Nat.lt_of_lt_of_le (Nat.lt_succ_self pc) (Nat.le_add_right (pc + 1) ins.jt)
        exact evalBpfFuel_terminates_aux fuel prog pkt (pc + 1 + ins.jt) regA mem hLast hChk hJt
          (hNextFuel _ hFwd hJt)
    · dsimp only [gvEvalBpfFuel]; rw [hGet]; dsimp only; rw [hOp]; exact ⟨gvDecodeAction ins.k, rfl⟩
    · dsimp only [gvEvalBpfFuel]; rw [hGet]; dsimp only; rw [hOp]; exact ⟨gvDecodeAction regA, rfl⟩

/-- Headline Theorem S1: Every `gvWellFormedBpf` program terminates deterministically within `prog.length` steps. -/
theorem cbpf_well_formed_terminates (prog : List BpfInsn) :
    CbpfTerminatesSafe gvEvalBpf gvWellFormedBpf prog := by
  intro hWf pkt
  have hLeft := bool_and_left hWf
  have hChk : gvCheckInsnsFrom prog.length 0 prog = true := bool_and_right hWf
  have hLast : gvLastIsRet prog = true := bool_and_right hLeft
  have hLenB := bool_and_left (bool_and_left hLeft)
  have hPos : 0 < prog.length := Nat.le_of_ble_eq_true hLenB
  have hFuel : prog.length - 0 ≤ prog.length := by
    rw [Nat.sub_zero]
    exact Nat.le_refl prog.length
  exact evalBpfFuel_terminates_aux prog.length prog pkt 0 0 gvZeroScratch hLast hChk hPos hFuel

private theorem gvOptSameTargetProg_length :
    ∀ prog : List BpfInsn, (gvOptSameTargetProg prog).length = prog.length
  | [] => rfl
  | _ :: rest => congrArg Nat.succ (gvOptSameTargetProg_length rest)

private theorem gvGetInsn_optSameTarget :
    ∀ (prog : List BpfInsn) (pc : Nat),
      gvGetInsn (gvOptSameTargetProg prog) pc =
        match gvGetInsn prog pc with
        | none => none
        | some ins => some (gvOptSameTargetInsn ins)
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: rest, pc + 1 => gvGetInsn_optSameTarget rest pc

private theorem gvEvalBpfFuel_optSameTarget :
    ∀ (fuel : Nat) (prog : List BpfInsn) (pkt : SeccompData) (pc regA : Nat) (mem : List Nat),
      gvEvalBpfFuel fuel (gvOptSameTargetProg prog) pkt pc regA mem =
      gvEvalBpfFuel fuel prog pkt pc regA mem
  | 0, _, _, _, _, _ => rfl
  | fuel + 1, prog, pkt, pc, regA, mem => by
    dsimp only [gvEvalBpfFuel]
    rw [gvGetInsn_optSameTarget]
    cases hGet : gvGetInsn prog pc with
    | none => rfl
    | some ins =>
      cases ins with
      | mk op jt jf k =>
        cases op
        · exact gvEvalBpfFuel_optSameTarget fuel prog pkt (pc + 1) k mem
        · exact gvEvalBpfFuel_optSameTarget fuel prog pkt (pc + 1) (gvLoadSeccompWord pkt k) mem
        · exact gvEvalBpfFuel_optSameTarget fuel prog pkt (pc + 1) (gvMemGet mem k) mem
        · exact gvEvalBpfFuel_optSameTarget fuel prog pkt (pc + 1) regA (gvMemSet mem k regA)
        · exact gvEvalBpfFuel_optSameTarget fuel prog pkt (pc + 1 + k) regA mem
        · dsimp only [gvOptSameTargetInsn]
          cases hEq : Nat.beq jt jf
          · dsimp only
            cases Nat.beq regA k
            · exact gvEvalBpfFuel_optSameTarget fuel prog pkt (pc + 1 + jf) regA mem
            · exact gvEvalBpfFuel_optSameTarget fuel prog pkt (pc + 1 + jt) regA mem
          · have hJtJf : jt = jf := Nat.eq_of_beq_eq_true hEq
            dsimp only
            cases Nat.beq regA k
            · rw [hJtJf]
              exact gvEvalBpfFuel_optSameTarget fuel prog pkt (pc + 1 + jf) regA mem
            · exact gvEvalBpfFuel_optSameTarget fuel prog pkt (pc + 1 + jt) regA mem
        · dsimp only [gvOptSameTargetInsn]
          cases hEq : Nat.beq jt jf
          · dsimp only
            cases Nat.blt k regA
            · exact gvEvalBpfFuel_optSameTarget fuel prog pkt (pc + 1 + jf) regA mem
            · exact gvEvalBpfFuel_optSameTarget fuel prog pkt (pc + 1 + jt) regA mem
          · have hJtJf : jt = jf := Nat.eq_of_beq_eq_true hEq
            dsimp only
            cases Nat.blt k regA
            · rw [hJtJf]
              exact gvEvalBpfFuel_optSameTarget fuel prog pkt (pc + 1 + jf) regA mem
            · exact gvEvalBpfFuel_optSameTarget fuel prog pkt (pc + 1 + jt) regA mem
        · dsimp only [gvOptSameTargetInsn]
          cases hEq : Nat.beq jt jf
          · dsimp only
            cases Nat.ble k regA
            · exact gvEvalBpfFuel_optSameTarget fuel prog pkt (pc + 1 + jf) regA mem
            · exact gvEvalBpfFuel_optSameTarget fuel prog pkt (pc + 1 + jt) regA mem
          · have hJtJf : jt = jf := Nat.eq_of_beq_eq_true hEq
            dsimp only
            cases Nat.ble k regA
            · rw [hJtJf]
              exact gvEvalBpfFuel_optSameTarget fuel prog pkt (pc + 1 + jf) regA mem
            · exact gvEvalBpfFuel_optSameTarget fuel prog pkt (pc + 1 + jt) regA mem
        · rfl
        · rfl

/-- Headline Theorem S2: `optimizeSameTargetConditionalJumps` preserves exact return action on all packets. -/
theorem cbpf_opt_same_target_sound :
    OptimizerPreservesAction gvEvalBpf gvOptSameTargetProg gvWellFormedBpf := by
  intro prog pkt _
  unfold gvEvalBpf
  rw [gvOptSameTargetProg_length]
  exact gvEvalBpfFuel_optSameTarget prog.length prog pkt 0 0 gvZeroScratch

end GvisorCodeCert.Proofs
