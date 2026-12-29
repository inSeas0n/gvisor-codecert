/-
  neg_05_bpf_scratch_oob.lean — Negative control (MUST FAIL):
  Falsely claims `gvInsnValidAt` accepts out-of-bounds scratch register load `M[16]`.
-/
import GvisorCodeCert.Spec.BpfModel

open GvisorCodeCert.Spec

example :
    gvInsnValidAt 2 0 { op := .ldMem, jt := 0, jf := 0, k := 16 } = true := by decide
