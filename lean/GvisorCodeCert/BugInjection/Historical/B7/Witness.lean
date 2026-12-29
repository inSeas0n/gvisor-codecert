/-
  BugInjection.Historical.B7.Witness — CVE-2026-96812 Gofer `S_IFCHR` (`/dev/cuse`) Host Passthrough
  Reverts commit `573a9e73cf844f` in `pkg/sentry/fsimpl/gofer/filesystem.go`: omits `case linux.S_IFCHR:`
  sentry-emulation dispatch so character device nodes fall through to `openSpecialFile` host passthrough.
-/
import Vendor.ConstellationCoreSingle
import GvisorCodeCert.Spec.SecuritySpec
import GvisorCodeCert.Spec.SystrapVfsModel

namespace GvisorCodeCert.BugInjection.Historical.B7

open GvisorCodeCert.Spec
open ConstellationCore.ByteSec

/-- Pre-`573a9e73cf844f` Gofer open dispatch: `S_IFCHR` falls directly through to host passthrough. -/
def gvGoferOpenDispatchReverted (ft : GoferFileType) (_pol : GoferCharDevPolicy) (_registered : Bool) :
    GoferOpenOutcome :=
  match ft with
  | .regFile => .openRegular
  | .dirFile => .openRegular
  | .charDev => .hostPassthrough
  | .blockDev => .rejectEnxio

/-- Mutated handle admission gate omitting `isCharDeviceCuse` confinement check. -/
def gvAllowVfsHandleMutatedB7 (st : SentryVfsState) (req : VfsHandleReq) : Bool :=
  Nat.beq req.reqEpoch st.liveEpoch &&
  (!req.isBlockDevice) &&
  sliceInBounds req.fdIdx 1 st.fdTableLen

def b7State : SentryVfsState :=
  { liveEpoch := 5, fdTableLen := 64, charDevEmulatedOnly := true }

def b7CuseReq : VfsHandleReq :=
  { reqEpoch := 5, isCharDeviceCuse := true, isBlockDevice := false, deviceRegistered := false, fdIdx := 4 }

end GvisorCodeCert.BugInjection.Historical.B7
