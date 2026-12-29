/-
  GvisorCodeCert.Proofs.SystrapVfs — Theorems ONLY (Kernel #6: 0 defs in Proofs/)
  Proves:
    - S6 VFS/Gofer handle confinement gate soundness (`ByteSec.sliceInBounds` + `CertComb`)
    - CVE-2026-95702 VFS mount refcounting reachability invariant via `ConstellationCore.Protocol.inv_holds_all_reachable`
    - CVE-2026-96812 Gofer `S_IFCHR` (CUSE) & `S_IFBLK` device dispatch zero-passthrough proofs.
-/
import Vendor.ConstellationCoreSingle
import GvisorCodeCert.Spec.SecuritySpec
import GvisorCodeCert.Spec.SystrapVfsModel

namespace GvisorCodeCert.Proofs

open GvisorCodeCert.Spec
open ConstellationCore.Protocol
open ConstellationCore.ByteSec
open ConstellationCore.CertComb

/-- Headline Theorem S6: `gvAllowVfsHandle` strictly enforces live epoch, non-block, non-CUSE passthrough, and FD bounds. -/
theorem vfs_handle_gate_confined : VfsHandleConfinedSpec gvAllowVfsHandle := by
  intro st req hEmul hAdm
  have hLeft := bool_and_left hAdm
  have hFdB : sliceInBounds req.fdIdx 1 st.fdTableLen = true := bool_and_right hAdm
  have hCuseB : ((!req.isCharDeviceCuse) || (!st.charDevEmulatedOnly) || req.deviceRegistered) = true :=
    bool_and_right hLeft
  have hLeft2 := bool_and_left hLeft
  have hBlkB : (!req.isBlockDevice) = true := bool_and_right hLeft2
  have hEpochB : Nat.beq req.reqEpoch st.liveEpoch = true := bool_and_left hLeft2
  have hEpoch : req.reqEpoch = st.liveEpoch := Nat.eq_of_beq_eq_true hEpochB
  have hBlk : req.isBlockDevice = false := by
    cases h : req.isBlockDevice
    · rfl
    · rw [h] at hBlkB; cases hBlkB
  have hFd : req.fdIdx < st.fdTableLen :=
    Nat.lt_of_succ_le (sliceInBounds_sound req.fdIdx 1 st.fdTableLen hFdB).2.2
  have hCuse : req.isCharDeviceCuse = false ∨ req.deviceRegistered = true := by
    rw [hEmul] at hCuseB
    cases hC : req.isCharDeviceCuse
    · exact Or.inl rfl
    · rw [hC] at hCuseB
      exact Or.inr hCuseB
  exact ⟨hEpoch, hBlk, hCuse, hFd⟩

/-- Step preservation for clean VFS mount refcounting (`CVE-2026-95702`, commit `e4efb89c787e`). -/
theorem vfs_mount_inv_preserved : InvPreserved gvVfsMountSys gvVfsMountInv := by
  constructor
  · intro s0 hInit
    exact ⟨hInit.2.2.2.2.2.2, fun _ => by rw [hInit.2.2.1]; exact Nat.le_refl 1⟩
  · intro s s' hInv hStep
    cases hStep with
    | umountPartial hU hD hP =>
      exact ⟨hInv.1, hInv.2⟩
    | forgetDead hU hD =>
      have hGe : 1 ≤ s.dentryRefs := hInv.2 hD
      have hNeZ : Nat.beq s.dentryRefs 0 = false :=
        bool_eq_false_of_not_true (fun hz => by
          have hEq0 := Nat.eq_of_beq_eq_true hz
          rw [hEq0] at hGe
          exact Nat.not_succ_le_zero 0 hGe)
      refine ⟨?_, ?_⟩
      · simp only [hInv.1, hNeZ, Bool.false_or]
      · intro hAbs; cases hAbs
    | umountFull hU hD =>
      have hGe : 1 ≤ s.dentryRefs := hInv.2 hD
      have hNeZ : Nat.beq s.dentryRefs 0 = false :=
        bool_eq_false_of_not_true (fun hz => by
          have hEq0 := Nat.eq_of_beq_eq_true hz
          rw [hEq0] at hGe
          exact Nat.not_succ_le_zero 0 hGe)
      refine ⟨?_, ?_⟩
      · simp only [hInv.1, hNeZ, Bool.false_or]
      · intro hAbs; cases hAbs

/-- Headline Theorem (CVE-2026-95702): All reachable states of `gvVfsMountSys` have zero MemoryFile/dentry double-free. -/
theorem vfs_mount_all_reachable_no_double_free (s : VfsMountState)
    (hReach : Reachable gvVfsMountSys s) :
    gvVfsMountInv s :=
  inv_holds_all_reachable gvVfsMountSys gvVfsMountInv vfs_mount_inv_preserved s hReach

/-- Monotonicity of VFS mount generation epoch across all reachable states (`ConstellationCore.Protocol.EpochMono`). -/
theorem vfs_mount_epoch_mono : EpochMono gvVfsMountSys (fun s => s.epoch) := by
  intro s s' hStep
  cases hStep with
  | umountPartial _ _ _ => exact Nat.le_refl _
  | forgetDead _ _ => exact Nat.le_succ _
  | umountFull _ _ => exact Nat.le_succ _

/-- Headline Theorem (CVE-2026-96812): Under default `emulatedOnly`, Gofer never passes `S_IFCHR` (e.g., `/dev/cuse`) to the host. -/
theorem gofer_chardev_emulatedOnly_no_host_passthrough (registered : Bool) :
    gvGoferOpenDispatch .charDev .emulatedOnly registered ≠ .hostPassthrough := by
  cases registered
  · intro h; cases h
  · intro h; cases h

/-- Unregistered `/dev/cuse` character device under `emulatedOnly` strictly returns `ENXIO`. -/
theorem gofer_unregistered_cuse_returns_enxio :
    gvGoferOpenDispatch .charDev .emulatedOnly false = .rejectEnxio := rfl

/-- Block devices (`S_IFBLK`) unconditionally fail closed with `ENXIO` under EVERY policy. -/
theorem gofer_blockdev_always_reject_enxio (pol : GoferCharDevPolicy) (registered : Bool) :
    gvGoferOpenDispatch .blockDev pol registered = .rejectEnxio := rfl

end GvisorCodeCert.Proofs
