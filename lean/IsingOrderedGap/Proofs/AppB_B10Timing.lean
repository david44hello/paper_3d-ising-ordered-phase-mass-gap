-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppB_CapacityChain
public import IsingOrderedGap.Proofs.AppB_B10Markov

@[expose] public section

open scoped Classical

namespace IsingOrderedGap.AppBB10
namespace Path

/-- The clock field of `Trace.Bounds` follows by conditioning just before band `j`.
Both readings of each earlier band are already known at that time. -/
lemma clock_estimate {ι X : Type} [Fintype X] [Fintype ι] [DecidableEq ι] {n : ℕ}
    (P : Kernel X n) (hP : Markov P) (start : X) (e : ι ≃ Fin n) (A : Finset ι)
    (pre post : ι → X → ℝ) (r : History X n → BandReadings ι) (M δ D : ℝ)
    (hδ : 0 < δ) (hD : 0 ≤ D)
    (hb : ∀ a j, (r a).before j = pre j (a (e j).castSucc))
    (ha : ∀ a j, (r a).after j = post j (a (e j).succ))
    (hstep : ∀ j ∈ A, ∀ x, pre j x ≤ M →
      (∑ y, P (e j) x y * post j y) ≤ δ * Real.exp (-(16 * (D + 3)))) :
    ∀ j ∈ A, ∀ S : Finset ι, S ⊆ A → (∀ i ∈ S, (e i).val < (e j).val) →
      (∑ a : History X n, if S ⊆ (r a).fire M δ A ∧ (r a).before j ≤ M
        then weight P start a * (r a).after j else 0) ≤
        δ * Real.exp (-(16 * (D + 3))) *
          (∑ a : History X n, if S ⊆ (r a).fire M δ A then weight P start a else 0) := by
  -- The exponential factor is positive for every D.
  have _ := hD
  intro j hj S _ hlt
  let f : History X n → ℝ := fun a =>
    if S ⊆ (r a).fire M δ A ∧ (r a).before j ≤ M then 1 else 0
  have hf : ∀ a b : History X n, (∀ k ≤ (e j).castSucc, a k = b k) → f a = f b := by
    intro a b hagree
    have hmem (i : ι) (hi : i ∈ S) :
        i ∈ (r a).fire M δ A ↔ i ∈ (r b).fire M δ A := by
      have hbefore := hagree (e i).castSucc (hlt i hi).le
      have hafter := hagree (e i).succ (hlt i hi)
      simp only [BandReadings.fire, Finset.mem_filter, hb, ha, hbefore, hafter]
    have hfire : S ⊆ (r a).fire M δ A ↔ S ⊆ (r b).fire M δ A :=
      ⟨fun h i hi => (hmem i hi).mp (h hi), fun h i hi => (hmem i hi).mpr (h hi)⟩
    simp only [f, hfire, hb, hagree _ le_rfl]
  have hcond := expect_step P hP start (e j) f hf (fun _ y => post j y)
  simp only [expect, f, ite_mul, one_mul, zero_mul, mul_ite, mul_zero] at hcond
  simp only [ha]
  rw [hcond, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have hw := weight_nonneg P hP start a
  by_cases h : S ⊆ (r a).fire M δ A ∧ (r a).before j ≤ M
  · rw [ite_eq_left h, ite_eq_left h.1, mul_comm _ (weight P start a)]
    exact mul_le_mul_of_nonneg_left (hstep j hj _ ((hb a j) ▸ h.2)) hw
  · rw [ite_eq_right h]
    exact mul_nonneg (mul_nonneg hδ.le (Real.exp_pos _).le) (ite_nonneg hw le_rfl)

end Path
end IsingOrderedGap.AppBB10
