/-
  GvisorCodeCert.Proofs.ArchLattice — Theorems ONLY (Kernel #6: 0 defs in Proofs/)
  Proves seccomp action-lattice laws (idempotence, rank-commutativity, rank-associativity,
  KillProcess bottom absorption), fail-closed AUDIT_ARCH, deny-before-allow priority (B3/B8),
  and ConstellationCore.OSKernel capability-attenuation bridge.
-/
import Vendor.ConstellationCoreSingle
import GvisorCodeCert.Spec.SecuritySpec
import GvisorCodeCert.Spec.SeccompModel

namespace GvisorCodeCert.Proofs

open GvisorCodeCert.Spec
open ConstellationCore.CertComb
open ConstellationCore.OSKernel

/-- Action lattice meet rank equals `Nat.min` of input ranks. -/
theorem actionMin_rank_eq (a b : SeccompAction) :
    actionRank (actionMin a b) =
      if Nat.ble (actionRank a) (actionRank b) then actionRank a else actionRank b := by
  unfold actionMin
  cases Nat.ble (actionRank a) (actionRank b)
  · rfl
  · rfl

/-- Action lattice meet is idempotent (`actionMin a a = a`). -/
theorem actionMin_idem (a : SeccompAction) : actionMin a a = a := by
  have hb : Nat.ble (actionRank a) (actionRank a) = true := Nat.ble_eq_true_of_le (Nat.le_refl _)
  simp only [actionMin, hb, ↓reduceIte]

/-- Action lattice meet rank is commutative. -/
theorem actionMin_rank_comm (a b : SeccompAction) :
    actionRank (actionMin a b) = actionRank (actionMin b a) := by
  rw [actionMin_rank_eq, actionMin_rank_eq]
  cases h1 : Nat.ble (actionRank a) (actionRank b)
  · have hLt : actionRank b < actionRank a := by
      cases Nat.lt_or_ge (actionRank b) (actionRank a) with
      | inl hGt => exact hGt
      | inr hLe =>
        have ht := Nat.ble_eq_true_of_le hLe
        rw [ht] at h1
        cases h1
    have h2 : Nat.ble (actionRank b) (actionRank a) = true := Nat.ble_eq_true_of_le (Nat.le_of_lt hLt)
    simp only [h2, Bool.false_eq_true, ↓reduceIte]
  · have hLe : actionRank a ≤ actionRank b := Nat.le_of_ble_eq_true h1
    cases h2 : Nat.ble (actionRank b) (actionRank a)
    · simp only [Bool.false_eq_true, ↓reduceIte]
    · have hGe : actionRank b ≤ actionRank a := Nat.le_of_ble_eq_true h2
      simp only [↓reduceIte]
      exact Nat.le_antisymm hLe hGe

/-- Action lattice meet rank is upper-bounded by both operands. -/
theorem actionMin_rank_le_left (a b : SeccompAction) :
    actionRank (actionMin a b) ≤ actionRank a := by
  rw [actionMin_rank_eq]
  cases h : Nat.ble (actionRank a) (actionRank b)
  · cases Nat.lt_or_ge (actionRank b) (actionRank a) with
    | inl hGt => exact Nat.le_of_lt hGt
    | inr hLe =>
      have ht := Nat.ble_eq_true_of_le hLe
      rw [ht] at h
      cases h
  · exact Nat.le_refl _

theorem actionMin_rank_le_right (a b : SeccompAction) :
    actionRank (actionMin a b) ≤ actionRank b := by
  rw [actionMin_rank_comm]
  exact actionMin_rank_le_left b a

/-- Action lattice meet rank is associative. -/
theorem actionMin_rank_assoc (a b c : SeccompAction) :
    actionRank (actionMin (actionMin a b) c) = actionRank (actionMin a (actionMin b c)) := by
  apply Nat.le_antisymm
  · rw [actionMin_rank_eq a (actionMin b c)]
    cases Nat.ble (actionRank a) (actionRank (actionMin b c))
    · rw [actionMin_rank_eq b c]
      cases Nat.ble (actionRank b) (actionRank c)
      · exact actionMin_rank_le_right (actionMin a b) c
      · exact Nat.le_trans (actionMin_rank_le_left (actionMin a b) c) (actionMin_rank_le_right a b)
    · exact Nat.le_trans (actionMin_rank_le_left (actionMin a b) c) (actionMin_rank_le_left a b)
  · rw [actionMin_rank_eq (actionMin a b) c]
    cases Nat.ble (actionRank (actionMin a b)) (actionRank c)
    · exact Nat.le_trans (actionMin_rank_le_right a (actionMin b c)) (actionMin_rank_le_right b c)
    · rw [actionMin_rank_eq a b]
      cases Nat.ble (actionRank a) (actionRank b)
      · exact Nat.le_trans (actionMin_rank_le_right a (actionMin b c)) (actionMin_rank_le_left b c)
      · exact actionMin_rank_le_left a (actionMin b c)

/-- `KillProcess` is the absorbing bottom element on the left and right (rank = 0). -/
theorem actionMin_killProcess_left (a : SeccompAction) :
    actionMin .killProcess a = .killProcess := by
  have hb : Nat.ble 0 (actionRank a) = true := Nat.ble_eq_true_of_le (Nat.zero_le _)
  unfold actionMin
  change (if Nat.ble 0 (actionRank a) then SeccompAction.killProcess else a) = SeccompAction.killProcess
  rw [hb]
  rfl

theorem actionMin_killProcess_right_rank (a : SeccompAction) :
    actionRank (actionMin a .killProcess) = 0 := by
  rw [actionMin_rank_comm, actionMin_killProcess_left]
  rfl

/-- Headline Theorem S4: Unknown `AUDIT_ARCH` unconditionally fails closed to `KillProcess` (closes B3). -/
theorem seccomp_arch_fail_closed (pol : SeccompPolicy)
    (hBad : pol.badArchAction = .killProcess) :
    ArchFailClosedSpec pol.expectedArch (gvEvalSeccompPolicy pol) := by
  intro pkt hNe
  have hb : Nat.beq pkt.arch pol.expectedArch = false :=
    bool_eq_false_of_not_true (fun ht => hNe (Nat.eq_of_beq_eq_true ht))
  simp only [gvEvalSeccompPolicy, hb, hBad, Bool.false_eq_true, ↓reduceIte]

/-- Headline Theorem S5: Deny-before-allow priority policy never lets trailing Allow rules override KillProcess (closes B8). -/
theorem seccomp_deny_before_allow_priority (expectedArch denyNr : Nat)
    (allowRules : List SeccompRuleEntry) :
    ActionPrioritySafe (gvEvalSeccompPolicy (gvDenyBeforeAllowPolicy expectedArch denyNr allowRules))
      denyNr expectedArch := by
  intro pkt hArch hNr
  have hbArch : Nat.beq pkt.arch expectedArch = true := by rw [hArch]; exact Nat.beq_refl expectedArch
  have hbNr : Nat.beq pkt.nr denyNr = true := by rw [hNr]; exact Nat.beq_refl denyNr
  simp only [gvEvalSeccompPolicy, gvDenyBeforeAllowPolicy, hbArch, gvEvalRulesFirstMatch,
    gvRuleMatches, hbNr, gvEvalArgCmp, Bool.and_true, ↓reduceIte]

/-- Deny-before-allow policy also satisfies `ArchFailClosedSpec`. -/
theorem seccomp_deny_before_allow_arch_fail_closed (expectedArch denyNr : Nat)
    (allowRules : List SeccompRuleEntry) :
    ArchFailClosedSpec expectedArch
      (gvEvalSeccompPolicy (gvDenyBeforeAllowPolicy expectedArch denyNr allowRules)) :=
  seccomp_arch_fail_closed (gvDenyBeforeAllowPolicy expectedArch denyNr allowRules) rfl

/-- ConstellationCore.OSKernel bridge: stacking seccomp allow-masks via `gvAttenuateSyscallMask` strictly attenuates rights. -/
theorem seccomp_mask_attenuation_sound (m1 m2 : RightsMask) :
    rightsSubset (gvAttenuateSyscallMask m1 m2) m1 ∧
    rightsSubset (gvAttenuateSyscallMask m1 m2) m2 :=
  ⟨rightsInter_subset_left m1 m2, rightsInter_subset_right m1 m2⟩

end GvisorCodeCert.Proofs
