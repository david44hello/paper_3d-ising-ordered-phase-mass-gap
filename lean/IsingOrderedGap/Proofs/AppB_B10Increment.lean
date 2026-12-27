-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppB_CapacityChain
public import IsingOrderedGap.Proofs.AppB_B10Base
public import IsingOrderedGap.Proofs.AppB_B10Loss
import all IsingOrderedGap.Proofs.AppA_A5LossMoment

/-!
# Appendix B.2 — Expected additional loss on one band

The conditional pair estimate in LowTemp, Lemma 3.16, is needed only on
the support of the loss matrix. Its entry sum cancels the scale factor.
-/

@[expose] public section

open scoped Classical

namespace IsingOrderedGap.AppBB10

open AppAFull

namespace Stack

variable {M k K : ℕ} (s : Stack M k K) {Δ E δ : ℝ}

private lemma expected_increment_eq (ν : ℝ) (z : Site) (m : ℕ) (C : Finset (cube M))
    {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (hprob : (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1)
    (D : Ω → Finset (cube M)) :
    (∑ a, p a * (s.loss ν z m (D a) - s.loss ν z m C)) =
      ∑ x : cube M, ∑ y : cube M, bandLossMat (bandBoxEmb (cube M)) z ν {m} x y *
        (s.F.pairDeleted C x y - ∑ a, p a * s.F.pairDeleted (D a) x y) := by
  have hdiff (x y : cube M) :
      (∑ a, p a * (s.F.pairDeleted C x y - s.F.pairDeleted (D a) x y)) =
        s.F.pairDeleted C x y - ∑ a, p a * s.F.pairDeleted (D a) x y := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hprob.2, one_mul]
  simp only [loss, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, ← mul_sub,
    sub_sub_sub_cancel_left, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← hdiff, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => mul_left_comm _ _ _

/-- A uniform bound on the mean pair decrease controls the mean loss increment,
including the zero-extended diagonal. -/
theorem expected_increment (h : Stage1PublishedInputs Δ E δ) {ν : ℝ} (hν : 0 < ν)
    (z : Site) {m : ℕ} (hm : 1 ≤ m) (C : Finset (cube M))
    {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (hp : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1)
    (D : Ω → Finset (cube M)) (L : ℝ) (hL : 0 ≤ L)
    (hpair : ∀ x y : cube M, x.val ∈ bandSet z m → y.val ∈ bandSet z m →
      s.F.pairDeleted C x y - (∑ a, p a * s.F.pairDeleted (D a) x y) ≤ L * criticalA m) :
    (∑ a, p a * (s.loss ν z m (D a) - s.loss ν z m C)) ≤
      (13 ^ 3 * ((2 : ℝ) ^ ν / ((2 : ℝ) ^ ν - 1))) * L := by
  have hA := h.critical.criticalA_pos m
  let B := bandLossMat (bandBoxEmb (cube M)) z ν {m}
  have hsum : (∑ x : cube M, ∑ y : cube M, B x y) ≤
      (13 ^ 3 * ((2 : ℝ) ^ ν / ((2 : ℝ) ^ ν - 1))) / criticalA m := by
    simpa only [B, bandLossMat_eq_sum_one, Finset.sum_singleton] using
      bandLossMatOne_entry_sum_le (bandBoxEmb (cube M)) z hν hm hA
  rw [s.expected_increment_eq ν z m C p ⟨hp, hp1⟩ D]
  calc
    _ ≤ (∑ x : cube M, ∑ y : cube M, B x y) * (L * criticalA m) := by
      simp only [Finset.sum_mul]
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
      by_cases hxy : B x y = 0
      · simp only [B] at hxy ⊢
        rw [hxy, zero_mul, zero_mul]
      obtain ⟨hx, hy⟩ := bandLossMat_box_support (cube M) z ν m x y hxy
      exact mul_le_mul_of_nonneg_left (hpair x y hx hy)
        (bandLossMat_nonneg _ _ _ _ (fun u _ => h.critical.criticalA_pos u) x y)
    _ ≤ (13 ^ 3 * ((2 : ℝ) ^ ν / ((2 : ℝ) ^ ν - 1))) / criticalA m * (L * criticalA m) :=
      mul_le_mul_of_nonneg_right hsum (mul_nonneg hL hA.le)
    _ = _ := by rw [mul_comm L, ← mul_assoc, div_mul_cancel₀ _ hA.ne']

/-- Increasing the exponent decreases every dyadic weight since the side is at most
the band radius. The pair deficit is nonnegative even on deleted vertices. -/
lemma loss_anti_exp (h : Stage1PublishedInputs Δ E δ) {ν μ : ℝ} (hνμ : ν ≤ μ)
    (z : Site) {m : ℕ} (hm : 1 ≤ m) (C : Finset (cube M)) :
    s.loss μ z m C ≤ s.loss ν z m C := by
  unfold loss
  refine add_le_add le_rfl (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_)
  refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr (pairDeleted_bounds s.F C x y).2.1)
  simp only [bandLossMat, Finset.sum_singleton]
  refine Finset.sum_le_sum fun j hj => ?_
  have hjm : 2 ^ j ≤ m :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).trans
      (Nat.pow_log_le_self 2 (by omega))
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hratio : ((2 ^ j : ℕ) : ℝ) / m ≤ 1 := (div_le_one hm').mpr (Nat.cast_le.mpr hjm)
  refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_ge (by positivity) hratio (add_le_add le_rfl hνμ))
    (h.critical.criticalA_pos m).le) ?_
  exact Finset.sum_nonneg fun c _ => mul_nonneg
    (Finset.sum_nonneg fun a _ => by unfold uniformWeight; split_ifs <;> positivity)
    (Finset.sum_nonneg fun a _ => by unfold uniformWeight; split_ifs <;> positivity)

end Stack

end IsingOrderedGap.AppBB10
