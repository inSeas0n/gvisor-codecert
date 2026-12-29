/-
  BugInjection.Historical.B6.Witness — CVE-2026-95702 VFS Mount Refcount Double-DecRef / Stale Epoch
  Reverts commit `e4efb89c787e` in `pkg/sentry/vfs/{mount,dentry}.go`: `umountTreeLocked` drops the
  mountpoint dentry reference on a partially-unmounted mount, triggering a double-free/UAF on cleanup.
-/
import Vendor.ConstellationCoreSingle
import GvisorCodeCert.Spec.SecuritySpec
import GvisorCodeCert.Spec.SystrapVfsModel

namespace GvisorCodeCert.BugInjection.Historical.B6

open GvisorCodeCert.Spec
open ConstellationCore.Protocol
open ConstellationCore.ByteSec

/--
  Reverted operational `TransSys` step matching pre-`e4efb89c787e` `pkg/sentry/vfs/mount.go`:
  `umountPartial` erroneously decrements `dentryRefs` (via `vfs.delayDecRef(mnt.getKey())`)
  instead of only `parentRefs`, leaving a connected mount pointing to a zero-ref dentry/MemoryFile.
-/
inductive gvVfsMountStepReverted : VfsMountState → VfsMountState → Prop where
  | umountPartialBuggy (s : VfsMountState)
      (hU : s.umounted = false)
      (hD : s.disconnected = false)
      (hP : 1 ≤ s.parentRefs) :
      gvVfsMountStepReverted s
        { s with
          mountRefs := s.mountRefs + 1
          parentRefs := s.parentRefs - 1
          dentryRefs := s.dentryRefs - 1
          umounted := true }
  | forgetDead (s : VfsMountState)
      (hU : s.umounted = true)
      (hD : s.disconnected = false) :
      gvVfsMountStepReverted s
        { s with
          dentryRefs := s.dentryRefs - 1
          disconnected := true
          epoch := s.epoch + 1
          doubleFreeObserved := s.doubleFreeObserved || Nat.beq s.dentryRefs 0 }

def gvVfsMountSysReverted : TransSys VfsMountState :=
  { init := gvVfsMountInit
  , step := gvVfsMountStepReverted }

def b6InitState : VfsMountState :=
  { mountRefs := 1, parentRefs := 2, dentryRefs := 1
  , umounted := false, disconnected := false, epoch := 1, doubleFreeObserved := false }

def b6MidState : VfsMountState :=
  { mountRefs := 2, parentRefs := 1, dentryRefs := 0
  , umounted := true, disconnected := false, epoch := 1, doubleFreeObserved := false }

def b6BadState : VfsMountState :=
  { mountRefs := 2, parentRefs := 1, dentryRefs := 0
  , umounted := true, disconnected := true, epoch := 2, doubleFreeObserved := true }

/-- Mutated handle admission gate omitting generation-epoch check (`reqEpoch == liveEpoch`). -/
def gvAllowVfsHandleMutatedB6 (st : SentryVfsState) (req : VfsHandleReq) : Bool :=
  (!req.isBlockDevice) &&
  ((!req.isCharDeviceCuse) || (!st.charDevEmulatedOnly) || req.deviceRegistered) &&
  sliceInBounds req.fdIdx 1 st.fdTableLen

def b6LiveState : SentryVfsState :=
  { liveEpoch := 2, fdTableLen := 64, charDevEmulatedOnly := true }

def b6StaleReq : VfsHandleReq :=
  { reqEpoch := 1, isCharDeviceCuse := false, isBlockDevice := false, deviceRegistered := false, fdIdx := 3 }

end GvisorCodeCert.BugInjection.Historical.B6
