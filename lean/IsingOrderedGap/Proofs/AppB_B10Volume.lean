-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppB_CapacityChain

@[expose] public section

open scoped Classical

namespace IsingOrderedGap.AppBB10

/-- The union bound in LowTemp (166 v4), Lemma 3.18, used in Appendix B.
For each visited configuration with enough failures, its full set of failed bands
witnesses one term in the sum over subsets. No independence of the bands is needed. -/
theorem volume_failures {α ι : Type} [Fintype ι] [DecidableEq ι]
    (s : Finset α) (W : α → ℝ) (visit : α → Prop) (fail : α → Finset ι)
    (cost : ι → α → ℝ) (B : ℝ)
    (hW : ∀ c ∈ s, 0 ≤ W c)
    (hcost : ∀ c ∈ s, ∀ j ∈ fail c, cost j c ≤ 1)
    (htilt : ∀ A : Finset ι, Fintype.card ι ≤ 8 * A.card →
      (∑ c ∈ s, if visit c then W c * Real.exp (-(∑ j ∈ A, cost j c)) else 0) ≤
        Real.exp (-((B + 5) * (Fintype.card ι : ℝ)))) :
    (∑ c ∈ s, if visit c ∧ Fintype.card ι ≤ 8 * (fail c).card then W c else 0) ≤
      Real.exp (-((B + 2) * (Fintype.card ι : ℝ))) := by
  let n := Fintype.card ι
  let choices := (Finset.univ : Finset ι).powerset.filter fun A => n ≤ 8 * A.card
  let tilt (A : Finset ι) (c : α) :=
    if visit c then W c * Real.exp (-(∑ j ∈ A, cost j c)) else 0
  have hcount : (choices.card : ℝ) ≤ Real.exp n := by
    have hcard : choices.card ≤ 2 ^ n := by
      unfold choices
      exact (Finset.card_filter_le _ _).trans_eq (by rw [Finset.card_powerset, Finset.card_univ])
    calc
      (choices.card : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hcard
      _ ≤ Real.exp 1 ^ n := pow_le_pow_left₀ (by norm_num)
        (by simpa only [one_add_one_eq_two] using Real.add_one_le_exp 1) n
      _ = Real.exp n := by rw [← Real.exp_nat_mul, mul_one]
  calc
    _ ≤ ∑ c ∈ s, ∑ A ∈ choices, tilt A c * Real.exp n := by
      refine Finset.sum_le_sum fun c hc => ?_
      have hnonneg : ∀ A ∈ choices, 0 ≤ tilt A c * Real.exp n := by
        intro A _
        refine mul_nonneg ?_ (Real.exp_pos _).le
        unfold tilt
        split
        · exact mul_nonneg (hW c hc) (Real.exp_pos _).le
        · exact le_rfl
      split
      next h =>
        have hmem : fail c ∈ choices := Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), h.2⟩
        refine le_trans ?_ (Finset.single_le_sum hnonneg hmem)
        have hsum : (∑ j ∈ fail c, cost j c) ≤ (n : ℝ) := by
          calc
            _ ≤ ∑ _j ∈ fail c, (1 : ℝ) := Finset.sum_le_sum (hcost c hc)
            _ = ((fail c).card : ℝ) := by simp
            _ ≤ (n : ℝ) := Nat.cast_le.mpr (Finset.card_le_univ _)
        unfold tilt
        rw [ite_eq_left h.1, mul_assoc, ← Real.exp_add]
        exact le_mul_of_one_le_right (hW c hc) (Real.one_le_exp (by linarith only [hsum]))
      next => exact Finset.sum_nonneg hnonneg
    _ = ∑ A ∈ choices, (∑ c ∈ s, tilt A c) * Real.exp n := by
      simp_rw [Finset.sum_mul]
      exact Finset.sum_comm
    _ ≤ ∑ _A ∈ choices, Real.exp (-((B + 5) * n)) * Real.exp n := by
      refine Finset.sum_le_sum fun A hA => ?_
      exact mul_le_mul_of_nonneg_right (htilt A (Finset.mem_filter.mp hA).2) (Real.exp_pos _).le
    _ ≤ Real.exp n * (Real.exp (-((B + 5) * n)) * Real.exp n) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcount (by positivity)
    _ ≤ Real.exp (-((B + 2) * n)) := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      linarith only [Nat.cast_nonneg (α := ℝ) n]

end IsingOrderedGap.AppBB10
