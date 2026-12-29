/-
  GvisorCodeCert.Proofs.SeccompOpt — Theorems ONLY (Kernel #6: 0 defs in Proofs/)
  Proves exact 64-bit split-word comparator soundness (LT, LE, GT, GE, EQ — closing the
  CVE-2019-9893 truncation class) and multi-arch NR-load soundness (closing B2).
-/
import Vendor.ConstellationCoreSingle
import GvisorCodeCert.Spec.SecuritySpec
import GvisorCodeCert.Spec.SeccompModel

namespace GvisorCodeCert.Proofs

open GvisorCodeCert.Spec
open ConstellationCore.CertComb

private theorem mul_base_lt_of_hi_lt (aHi aLo cHi cLo : Nat)
    (hHi : aHi < cHi) (hALo : aLo < gvWord32Base) :
    aHi * gvWord32Base + aLo < cHi * gvWord32Base + cLo := by
  have h1 : aHi * gvWord32Base + aLo < aHi * gvWord32Base + gvWord32Base :=
    Nat.add_lt_add_left hALo (aHi * gvWord32Base)
  have h2 : aHi * gvWord32Base + gvWord32Base = (aHi + 1) * gvWord32Base :=
    (Nat.succ_mul aHi gvWord32Base).symm
  have h3 : (aHi + 1) * gvWord32Base ≤ cHi * gvWord32Base :=
    Nat.mul_le_mul_right gvWord32Base hHi
  have h4 : cHi * gvWord32Base ≤ cHi * gvWord32Base + cLo :=
    Nat.le_add_right _ _
  rw [h2] at h1
  exact Nat.lt_of_lt_of_le h1 (Nat.le_trans h3 h4)

private theorem hi_le_of_mul_base_le (aHi aLo cHi cLo : Nat)
    (hCLo : cLo < gvWord32Base)
    (hLe : aHi * gvWord32Base + aLo ≤ cHi * gvWord32Base + cLo) :
    aHi ≤ cHi := by
  cases Nat.lt_or_ge cHi aHi with
  | inr h => exact h
  | inl hGt =>
    have hContra := mul_base_lt_of_hi_lt cHi cLo aHi aLo hGt hCLo
    exact False.elim (Nat.not_lt_of_ge hLe hContra)

/-- Headline Theorem S3a: Split 32-bit `<` matches exact unsigned 64-bit `<` (closes B1). -/
theorem splitLt64_exact : Split64RelExact gvSplitLt64 (fun x y => x < y) := by
  intro aHi aLo cHi cLo hALo hCLo
  constructor
  · intro h
    cases bool_or_cases h with
    | inl hHiB =>
      have hHi : aHi < cHi := Nat.le_of_ble_eq_true hHiB
      exact mul_base_lt_of_hi_lt aHi aLo cHi cLo hHi hALo
    | inr hAnd =>
      have hEq : aHi = cHi := Nat.eq_of_beq_eq_true (bool_and_left hAnd)
      have hLo : aLo < cLo := Nat.le_of_ble_eq_true (bool_and_right hAnd)
      rw [hEq]
      exact Nat.add_lt_add_left hLo (cHi * gvWord32Base)
  · intro hLt
    have hHiLe : aHi ≤ cHi := hi_le_of_mul_base_le aHi aLo cHi cLo hCLo (Nat.le_of_lt hLt)
    cases Nat.lt_or_eq_of_le hHiLe with
    | inl hHiLt =>
      have hb : Nat.blt aHi cHi = true := Nat.ble_eq_true_of_le hHiLt
      simp only [gvSplitLt64, hb, Bool.true_or]
    | inr hHiEq =>
      rw [hHiEq] at hLt
      have hLoLt : aLo < cLo := Nat.lt_of_add_lt_add_left hLt
      have hb1 : Nat.beq aHi cHi = true := by rw [hHiEq]; exact Nat.beq_refl cHi
      have hb2 : Nat.blt aLo cLo = true := Nat.ble_eq_true_of_le hLoLt
      simp only [gvSplitLt64, hb1, hb2, Bool.and_true, Bool.or_true]

/-- Headline Theorem S3b: Split 32-bit `<=` matches exact unsigned 64-bit `<=`. -/
theorem splitLe64_exact : Split64RelExact gvSplitLe64 (fun x y => x ≤ y) := by
  intro aHi aLo cHi cLo hALo hCLo
  constructor
  · intro h
    cases bool_or_cases h with
    | inl hHiB =>
      have hHi : aHi < cHi := Nat.le_of_ble_eq_true hHiB
      exact Nat.le_of_lt (mul_base_lt_of_hi_lt aHi aLo cHi cLo hHi hALo)
    | inr hAnd =>
      have hEq : aHi = cHi := Nat.eq_of_beq_eq_true (bool_and_left hAnd)
      have hLo : aLo ≤ cLo := Nat.le_of_ble_eq_true (bool_and_right hAnd)
      rw [hEq]
      exact Nat.add_le_add_left hLo (cHi * gvWord32Base)
  · intro hLe
    have hHiLe : aHi ≤ cHi := hi_le_of_mul_base_le aHi aLo cHi cLo hCLo hLe
    cases Nat.lt_or_eq_of_le hHiLe with
    | inl hHiLt =>
      have hb : Nat.blt aHi cHi = true := Nat.ble_eq_true_of_le hHiLt
      simp only [gvSplitLe64, hb, Bool.true_or]
    | inr hHiEq =>
      rw [hHiEq] at hLe
      have hLoLe : aLo ≤ cLo := Nat.le_of_add_le_add_left hLe
      have hb1 : Nat.beq aHi cHi = true := by rw [hHiEq]; exact Nat.beq_refl cHi
      have hb2 : Nat.ble aLo cLo = true := Nat.ble_eq_true_of_le hLoLe
      simp only [gvSplitLe64, hb1, hb2, Bool.and_true, Bool.or_true]

/-- Headline Theorem S3c: Split 32-bit `>` matches exact unsigned 64-bit `>`. -/
theorem splitGt64_exact : Split64RelExact gvSplitGt64 (fun x y => y < x) := by
  intro aHi aLo cHi cLo hALo hCLo
  have hSym := splitLt64_exact cHi cLo aHi aLo hCLo hALo
  constructor
  · intro h
    apply hSym.mp
    cases bool_or_cases h with
    | inl hHi =>
      simp only [gvSplitLt64, hHi, Bool.true_or]
    | inr hAnd =>
      have hEq : aHi = cHi := Nat.eq_of_beq_eq_true (bool_and_left hAnd)
      have hLo : Nat.blt cLo aLo = true := bool_and_right hAnd
      have hb1 : Nat.beq cHi aHi = true := by rw [hEq]; exact Nat.beq_refl cHi
      simp only [gvSplitLt64, hb1, hLo, Bool.and_true, Bool.or_true]
  · intro hGt
    have hLt := hSym.mpr hGt
    cases bool_or_cases hLt with
    | inl hHi =>
      simp only [gvSplitGt64, hHi, Bool.true_or]
    | inr hAnd =>
      have hEq : cHi = aHi := Nat.eq_of_beq_eq_true (bool_and_left hAnd)
      have hLo : Nat.blt cLo aLo = true := bool_and_right hAnd
      have hb1 : Nat.beq aHi cHi = true := by rw [hEq]; exact Nat.beq_refl aHi
      simp only [gvSplitGt64, hb1, hLo, Bool.and_true, Bool.or_true]

/-- Headline Theorem S3d: Split 32-bit `>=` matches exact unsigned 64-bit `>=`. -/
theorem splitGe64_exact : Split64RelExact gvSplitGe64 (fun x y => y ≤ x) := by
  intro aHi aLo cHi cLo hALo hCLo
  have hSym := splitLe64_exact cHi cLo aHi aLo hCLo hALo
  constructor
  · intro h
    apply hSym.mp
    cases bool_or_cases h with
    | inl hHi =>
      simp only [gvSplitLe64, hHi, Bool.true_or]
    | inr hAnd =>
      have hEq : aHi = cHi := Nat.eq_of_beq_eq_true (bool_and_left hAnd)
      have hLo : Nat.ble cLo aLo = true := bool_and_right hAnd
      have hb1 : Nat.beq cHi aHi = true := by rw [hEq]; exact Nat.beq_refl cHi
      simp only [gvSplitLe64, hb1, hLo, Bool.and_true, Bool.or_true]
  · intro hGe
    have hLe := hSym.mpr hGe
    cases bool_or_cases hLe with
    | inl hHi =>
      simp only [gvSplitGe64, hHi, Bool.true_or]
    | inr hAnd =>
      have hEq : cHi = aHi := Nat.eq_of_beq_eq_true (bool_and_left hAnd)
      have hLo : Nat.ble cLo aLo = true := bool_and_right hAnd
      have hb1 : Nat.beq aHi cHi = true := by rw [hEq]; exact Nat.beq_refl aHi
      simp only [gvSplitGe64, hb1, hLo, Bool.and_true, Bool.or_true]

/-- Headline Theorem S3e: Split 32-bit `==` matches exact unsigned 64-bit `=`. -/
theorem splitEq64_exact : Split64RelExact gvSplitEq64 (fun x y => x = y) := by
  intro aHi aLo cHi cLo hALo hCLo
  constructor
  · intro h
    have hHi : aHi = cHi := Nat.eq_of_beq_eq_true (bool_and_left h)
    have hLo : aLo = cLo := Nat.eq_of_beq_eq_true (bool_and_right h)
    rw [hHi, hLo]
  · intro hEq
    have h1 := hi_le_of_mul_base_le aHi aLo cHi cLo hCLo (Nat.le_of_eq hEq)
    have h2 := hi_le_of_mul_base_le cHi cLo aHi aLo hALo (Nat.le_of_eq hEq.symm)
    have hHi : aHi = cHi := Nat.le_antisymm h1 h2
    rw [hHi] at hEq
    have hLo : aLo = cLo := Nat.add_left_cancel hEq
    have hb1 : Nat.beq aHi cHi = true := by rw [hHi]; exact Nat.beq_refl cHi
    have hb2 : Nat.beq aLo cLo = true := by rw [hLo]; exact Nat.beq_refl cLo
    simp only [gvSplitEq64, hb1, hb2, Bool.and_true]

/-- Multi-arch NR-load invariant (closes B2): clean arch-then-NR evaluator kills `denyNr` on `expectedArch`. -/
theorem arch_then_nr_blocks_deny_syscall (expectedArch denyNr : Nat) :
    ActionPrioritySafe (gvEvalArchThenNr expectedArch denyNr) denyNr expectedArch := by
  intro pkt hArch hNr
  have hbArch : Nat.beq pkt.arch expectedArch = true := by rw [hArch]; exact Nat.beq_refl expectedArch
  have hbNr : Nat.beq pkt.nr denyNr = true := by rw [hNr]; exact Nat.beq_refl denyNr
  simp only [gvEvalArchThenNr, hbArch, hbNr, ↓reduceIte]

/-- Clean arch-then-NR evaluator also fails closed on unknown architectures. -/
theorem arch_then_nr_fails_closed (expectedArch denyNr : Nat) :
    ArchFailClosedSpec expectedArch (gvEvalArchThenNr expectedArch denyNr) := by
  intro pkt hNe
  have hb : Nat.beq pkt.arch expectedArch = false :=
    bool_eq_false_of_not_true (fun ht => hNe (Nat.eq_of_beq_eq_true ht))
  simp only [gvEvalArchThenNr, hb, Bool.false_eq_true, ↓reduceIte]

end GvisorCodeCert.Proofs
