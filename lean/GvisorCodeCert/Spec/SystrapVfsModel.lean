/-
  GvisorCodeCert.Spec.SystrapVfsModel — Tier-2 Executable Model of gVisor VFS & Gofer Confinement
  Models:
    - CVE-2026-95702 (commit e4efb89c787e, pkg/sentry/vfs/{mount,dentry}.go): partially-unmounted
      mount refcounting preserving mountpoint dentry reference (preventing MemoryFile double-free/UAF).
    - CVE-2026-96812 (commit 573a9e73cf844f, pkg/sentry/fsimpl/gofer/filesystem.go): S_IFCHR/S_IFBLK
      character/block device open dispatch under `charDevEmulatedOnly` (blocking /dev/cuse host escape).
  Consumes ConstellationCore.Protocol (TransSys, Reachable, InvPreserved) and ByteSec (sliceInBounds).
-/
import Vendor.ConstellationCoreSingle
import GvisorCodeCert.Spec.SecuritySpec

namespace GvisorCodeCert.Spec

open ConstellationCore.Protocol
open ConstellationCore.ByteSec

/-- Combined Systrap VFS handle & Gofer device admission gate. -/
def gvAllowVfsHandle (st : SentryVfsState) (req : VfsHandleReq) : Bool :=
  Nat.beq req.reqEpoch st.liveEpoch &&
  (!req.isBlockDevice) &&
  ((!req.isCharDeviceCuse) || (!st.charDevEmulatedOnly) || req.deviceRegistered) &&
  sliceInBounds req.fdIdx 1 st.fdTableLen

/-- Gofer character-device dispatch policy mirroring `pkg/sentry/fsimpl/gofer/gofer.go`. -/
inductive GoferCharDevPolicy : Type where
  | emulatedOnly
  | preferEmulated
  | passthrough
  deriving DecidableEq

/-- File type subset modeled for Gofer `(*dentry).open` (pkg/sentry/fsimpl/gofer/filesystem.go). -/
inductive GoferFileType : Type where
  | regFile
  | dirFile
  | charDev
  | blockDev
  deriving DecidableEq

/-- Dispatch outcome of Gofer `(*dentry).open`. -/
inductive GoferOpenOutcome : Type where
  | openRegular
  | openEmulated
  | rejectEnxio
  | hostPassthrough
  deriving DecidableEq

/-- Exact clean Gofer `(*dentry).open` dispatch (commit 573a9e73cf844f, CVE-2026-96812). -/
def gvGoferOpenDispatch (ft : GoferFileType) (pol : GoferCharDevPolicy) (registered : Bool) :
    GoferOpenOutcome :=
  match ft with
  | .regFile => .openRegular
  | .dirFile => .openRegular
  | .charDev =>
    match pol with
    | .emulatedOnly => if registered then .openEmulated else .rejectEnxio
    | .preferEmulated => if registered then .openEmulated else .hostPassthrough
    | .passthrough => .hostPassthrough
  | .blockDev => .rejectEnxio

/-- Operational VFS mount/dentry refcount state for CVE-2026-95702 (`mount.go` + `dentry.go`). -/
structure VfsMountState where
  mountRefs          : Nat
  parentRefs         : Nat
  dentryRefs         : Nat
  umounted           : Bool
  disconnected       : Bool
  epoch              : Nat
  doubleFreeObserved : Bool
  deriving DecidableEq

/-- Initial mounted state: mount holds 1 ref on mountpoint dentry and 1 ref on parent mount. -/
def gvVfsMountInit (s : VfsMountState) : Prop :=
  s.mountRefs = 1 ∧
  s.parentRefs = 2 ∧
  s.dentryRefs = 1 ∧
  s.umounted = false ∧
  s.disconnected = false ∧
  s.epoch = 1 ∧
  s.doubleFreeObserved = false

/-- Safety invariant for CVE-2026-95702: no double-free observed and connected mount keeps dentryRefs >= 1. -/
def gvVfsMountInv (s : VfsMountState) : Prop :=
  s.doubleFreeObserved = false ∧
  (s.disconnected = false → 1 ≤ s.dentryRefs)

/--
  Operational small-step relation for clean gVisor `umountTreeLocked` + `forgetDeadMountpoint`
  (commit e4efb89c787e). Uses the exact symmetric violation observer `s.doubleFreeObserved || Nat.beq s.dentryRefs 0`
  on disconnect so clean and reverted systems differ strictly in the `umountPartial` dentry-ref guard.
-/
inductive gvVfsMountStep : VfsMountState → VfsMountState → Prop where
  | umountPartial (s : VfsMountState)
      (hU : s.umounted = false)
      (hD : s.disconnected = false)
      (hP : 1 ≤ s.parentRefs) :
      gvVfsMountStep s
        { s with
          mountRefs := s.mountRefs + 1
          parentRefs := s.parentRefs - 1
          umounted := true }
  | forgetDead (s : VfsMountState)
      (hU : s.umounted = true)
      (hD : s.disconnected = false) :
      gvVfsMountStep s
        { s with
          dentryRefs := s.dentryRefs - 1
          disconnected := true
          epoch := s.epoch + 1
          doubleFreeObserved := s.doubleFreeObserved || Nat.beq s.dentryRefs 0 }
  | umountFull (s : VfsMountState)
      (hU : s.umounted = false)
      (hD : s.disconnected = false) :
      gvVfsMountStep s
        { s with
          dentryRefs := s.dentryRefs - 1
          umounted := true
          disconnected := true
          epoch := s.epoch + 1
          doubleFreeObserved := s.doubleFreeObserved || Nat.beq s.dentryRefs 0 }

/-- ConstellationCore.Protocol.TransSys instance for clean VFS mount refcounting. -/
def gvVfsMountSys : TransSys VfsMountState :=
  { init := gvVfsMountInit
  , step := gvVfsMountStep }

end GvisorCodeCert.Spec
