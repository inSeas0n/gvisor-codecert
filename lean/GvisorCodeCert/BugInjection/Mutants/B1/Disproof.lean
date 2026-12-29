/-
  BugInjection.Mutants.B1.Disproof — Constructive Disproof of Tier-1 S3 (`Split64RelExact`).
-/
import GvisorCodeCert.BugInjection.Mutants.B1.NonVacuity

namespace GvisorCodeCert.BugInjection.Mutants.B1

open GvisorCodeCert.Spec

theorem b1_mutated_violates_spec :
    ¬ Split64RelExact gvSplitLt64Mutated (fun x y => x < y) := by
  intro hSpec
  have hLt := (hSpec b1ArgHi b1ArgLo b1LimHi b1LimLo (by decide) (by decide)).mp
    b1_mutated_accepts_witness
  have hNotLt : ¬ (b1ArgHi * 4294967296 + b1ArgLo < b1LimHi * 4294967296 + b1LimLo) := by decide
  exact hNotLt hLt

end GvisorCodeCert.BugInjection.Mutants.B1
