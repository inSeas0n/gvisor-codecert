/-
  neg_06_stale_epoch_admitted.lean — Negative control (MUST FAIL):
  Falsely claims `gvAllowVfsHandle` admits a stale MemoryFile epoch (`reqEpoch=1, liveEpoch=2`).
-/
import GvisorCodeCert.Spec.SystrapVfsModel

open GvisorCodeCert.Spec

example :
    gvAllowVfsHandle
      { liveEpoch := 2, fdTableLen := 64, charDevEmulatedOnly := true }
      { reqEpoch := 1, isCharDeviceCuse := false, isBlockDevice := false, deviceRegistered := false, fdIdx := 0 }
    = true := by decide
