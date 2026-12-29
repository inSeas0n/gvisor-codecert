/-
  neg_01_split64_high_truncation.lean — Negative control (MUST FAIL):
  Falsely claims `gvSplitLt64` accepts `2^32 + 0 < 10` (CVE-2019-9893 high-word truncation).
-/
import GvisorCodeCert.Spec.SeccompModel

open GvisorCodeCert.Spec

example : gvSplitLt64 1 0 0 10 = true := by decide
