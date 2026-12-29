/-
  neg_04_bpf_oob_jump.lean — Negative control (MUST FAIL):
  Falsely claims `gvWellFormedBpf` accepts an out-of-bounds `jmpJa` jump (`k = 10` in 2-insn prog).
-/
import GvisorCodeCert.Spec.BpfModel

open GvisorCodeCert.Spec

example :
    gvWellFormedBpf
      [{ op := .jmpJa, jt := 0, jf := 0, k := 10 },
       { op := .retK, jt := 0, jf := 0, k := gvRetAllow }] = true := by decide
