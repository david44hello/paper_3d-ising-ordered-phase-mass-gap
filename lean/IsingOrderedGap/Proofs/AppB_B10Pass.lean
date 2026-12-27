-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppB_CapacityChain

@[expose] public section

open scoped Classical

namespace IsingOrderedGap.AppBB10

/-- Sum the site bounds over low-potential viewers in a fixed band. -/
theorem low_count_bound {α V : Type} [DecidableEq V]
    (s : Finset α) (E high : Finset V) (C : α → Finset V) (J : α → ℝ)
    (q : V → ℝ) (P u b : ℝ) (hP : 0 ≤ P)
    (hsite : ∀ z ∈ E \ high, (∑ c ∈ s, if z ∈ C c then J c else 0) ≤ P * (q z + b))
    (hq : (∑ z ∈ E \ high, q z) + ((E \ high).card : ℝ) * b ≤ u) :
    (∑ c ∈ s, J c * (((C c ∩ E) \ high).card : ℝ)) ≤ P * u := by
  calc
    _ = ∑ z ∈ E \ high, ∑ c ∈ s, if z ∈ C c then J c else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hset : ((E \ high).filter fun z => z ∈ C c) = (C c ∩ E) \ high := by
        ext z
        simp [and_assoc, and_left_comm, and_comm]
      rw [← Finset.sum_filter, hset, Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ z ∈ E \ high, P * (q z + b) := Finset.sum_le_sum hsite
    _ ≤ P * u := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left hq hP

/-- LowTemp v4, Lemma 3.20. Conditional Markov for a single band, with row mass
retained so the estimate also applies to a row of mass zero. -/
theorem band_pass {α V : Type} [DecidableEq V]
    (s : Finset α) (E high : Finset V) (C : α → Finset V) (J : α → ℝ)
    (energy : Finset V → ℝ) (P A U a H cap L ε : ℝ)
    (hJ : ∀ c ∈ s, 0 ≤ J c) (hA : 0 < A) (hU : 0 < U) (ha : 0 < a)
    (hH : 0 < H) (hcap : 0 ≤ cap) (heps : 0 < ε)
    (hsmall : 4 * L ^ 2 * H * ε ≤ a) (hce : cap ≤ ε / A)
    (hhigh : ∀ R : Finset V, R ⊆ E → ((R ∩ high).card : ℝ) ^ 2 ≤ L ^ 2 * energy R * cap)
    (hlow : (∑ c ∈ s, J c * (((C c ∩ E) \ high).card : ℝ)) ≤ P * (a * U / 16)) :
    (∑ c ∈ s, if a * U ≤ ((C c ∩ E).card : ℝ) ∧
      energy (C c ∩ E) ≤ ((C c ∩ E).card : ℝ) * H * (A * U) then J c else 0) ≤ P / 8 := by
  have hscale : cap * A * (4 * L ^ 2 * H) ≤ a := by
    calc
      _ ≤ ε * (a / ε) :=
        mul_le_mul ((le_div_iff₀ hA).mp hce) ((le_div_iff₀ heps).mpr hsmall)
          (by positivity) heps.le
      _ = a := by rw [mul_comm, div_mul_cancel₀ _ heps.ne']
  -- On a pass, at most half the viewers can reach the equilibrium threshold.
  have hmany (R : Finset V) (hRE : R ⊆ E) (hvol : a * U ≤ (R.card : ℝ))
      (hen : energy R ≤ (R.card : ℝ) * H * (A * U)) :
      a * U / 2 ≤ ((R \ high).card : ℝ) := by
    have hhalf : ((R ∩ high).card : ℝ) ≤ (R.card : ℝ) / 2 := by
      refine le_of_sq_le_sq ((hhigh R hRE).trans ?_) (by positivity)
      calc
        _ ≤ L ^ 2 * ((R.card : ℝ) * H * (A * U)) * cap :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hen (sq_nonneg L)) hcap
        _ = (cap * A * (4 * L ^ 2 * H) * U) * ((R.card : ℝ) / 4) := by ring
        _ ≤ (R.card : ℝ) * ((R.card : ℝ) / 4) :=
          mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hscale hU.le).trans hvol)
            (by positivity)
        _ = _ := by ring
    have hpart : ((R \ high).card : ℝ) + ((R ∩ high).card : ℝ) = (R.card : ℝ) := by
      exact_mod_cast Finset.card_sdiff_add_card_inter R high
    linarith only [hvol, hhalf, hpart]
  -- Multiply the passing mass by the required low count before summing.
  apply le_of_mul_le_mul_right _ (show 0 < a * U / 2 by positivity)
  rw [Finset.sum_mul, show P / 8 * (a * U / 2) = P * (a * U / 16) by ring]
  refine le_trans (Finset.sum_le_sum ?_) hlow
  intro c hc
  split
  · rename_i h
    exact mul_le_mul_of_nonneg_left (hmany _ Finset.inter_subset_right h.1 h.2) (hJ c hc)
  · rw [zero_mul]
    exact mul_nonneg (hJ c hc) (by positivity)

end IsingOrderedGap.AppBB10
