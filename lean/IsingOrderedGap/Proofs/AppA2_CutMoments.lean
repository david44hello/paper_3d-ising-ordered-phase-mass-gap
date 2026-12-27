-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Earlier material and modification notices are listed in NOTICE.
module

public import IsingOrderedGap.Proofs.AppA2_ChiTools

/-! # Finite-box upper bounds for the marks in Proposition A.14 -/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped BigOperators

namespace IsingOrderedGap.AppA2OrderPropA14

lemma cut_weight_nonneg (S : Finset Site) (x : Site) : 0 ≤ uniformWeight S x := by
  unfold uniformWeight
  split
  · exact inv_nonneg.mpr (Nat.cast_nonneg _)
  · exact le_rfl

lemma cut_weight_sum {S : Finset Site} (hs : 0 < S.card) :
    ∑ x ∈ S, uniformWeight S x = 1 := by
  calc
    _ = ∑ _x ∈ S, (S.card : ℝ)⁻¹ :=
      Finset.sum_congr rfl fun x hx => by simp only [uniformWeight, if_pos hx]
    _ = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_pos.mpr hs).ne']

lemma cut_spin_limit {β : ℝ}
    (hplus : Tendsto (fun n : ℕ => plusBoxLaw β (cube n) 0) atTop (𝓝 (plusState β)))
    (htrans : ∀ z : Site, (plusState β : Measure (Site → Bool)).map (fun σ y => σ (y + z)) =
        (plusState β : Measure (Site → Bool))) (x : Site) :
    Tendsto (fun n => plusBoxExpect β (cube n) (fun τ => spin (τ x))) atTop
      (𝓝 (spontMag β)) := by
  have ht := tendsto_integral_of_bounded (F := fun τ : Site → Bool => spin (τ x)) hplus
    (continuous_spin_at x) (fun τ => by rw [abs_spin_eq_one])
  simp_rw [integral_plusBoxLaw_eq] at ht
  rw [← plusExpect_spin_eq_spontMag htrans x]
  exact ht

lemma cut_second_moment {β Cd m : ℝ} {s : ℕ} {S Λ : Finset Site}
    (hs : 1 ≤ s) (hc : s ^ 3 ≤ S.card) (hm : m ^ 2 ≤ criticalA s)
    (hm₀ : 0 < m)
    (hmean : ∀ x ∈ S, |plusBoxExpect β Λ (fun σ => spin (σ x))| ≤ 2 * m)
    (hcov : ∀ x ∈ S, ∀ y ∈ S, plusBoxCov β Λ x y ≤ truncPair β x y)
    (hfc : ∀ (U : Finset Site) (V : Site → ℝ),
      (∀ x, 0 ≤ V x) → (∑ x ∈ U, V x = 1) → (∀ x ∈ U, V x ≤ 1 / (s : ℝ) ^ 3) →
      ∑ x ∈ U, ∑ y ∈ U, V x * V y * truncPair β x y ≤ Cd * criticalA s) :
    (∑ x ∈ S, ∑ y ∈ S, uniformWeight S x * uniformWeight S y *
      plusBoxExpect β Λ (fun σ => spin (σ x) * spin (σ y))) ≤ (Cd + 4) * criticalA s := by
  have hsum := cut_weight_sum ((pow_pos (show 0 < s from hs) 3).trans_le hc)
  have htr := hfc S (uniformWeight S) (cut_weight_nonneg S) hsum (by
    intro x hx
    rw [uniformWeight, if_pos hx, one_div]
    exact inv_anti₀ (pow_pos (Nat.cast_pos.mpr hs) 3) (by exact_mod_cast hc))
  have hmain (x : Site) (hx : x ∈ S) (y : Site) (hy : y ∈ S) :
      plusBoxExpect β Λ (fun σ => spin (σ x) * spin (σ y)) ≤
        truncPair β x y + 4 * criticalA s := by
    have hprod := mul_le_mul (hmean x hx) (hmean y hy) (abs_nonneg _) (by positivity)
    rw [← abs_mul] at hprod
    have hb := (le_abs_self _).trans hprod
    have ht := hcov x hx y hy
    unfold plusBoxCov at ht
    linarith only [hm, hb, ht]
  have hconst : (∑ x ∈ S, ∑ y ∈ S, uniformWeight S x * uniformWeight S y *
      (4 * criticalA s)) = 4 * criticalA s := by
    simp only [← Finset.sum_mul, ← Finset.mul_sum, hsum, mul_one, one_mul]
  calc
    _ ≤ ∑ x ∈ S, ∑ y ∈ S, uniformWeight S x * uniformWeight S y *
          (truncPair β x y + 4 * criticalA s) :=
      Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy =>
        mul_le_mul_of_nonneg_left (hmain x hx y hy)
          (mul_nonneg (cut_weight_nonneg S x) (cut_weight_nonneg S y))
    _ ≤ (Cd + 4) * criticalA s := by
      simp only [mul_add, Finset.sum_add_distrib]
      rw [hconst, add_mul]
      exact add_le_add htr le_rfl

theorem cut_grid_error_sum {G : Finset Site} {s : ℕ} {B T C : ℝ}
    {X Y : Site → Site → ℝ} (hsize : (G.card : ℝ) ≤ B) (hT : 0 ≤ T)
    (hle : ∀ w ∈ G, ∀ z ∈ G, X w z ≤ T + C * Y w z) :
    (∑ w ∈ G, ∑ z ∈ G.filter (fun z => supDist w z ≤ 24 * s), X w z) ≤
      B ^ 2 * T + C * ∑ w ∈ G, ∑ z ∈ G.filter (fun z => supDist w z ≤ 24 * s), Y w z := by
  calc
    _ ≤ ∑ w ∈ G, ∑ z ∈ G.filter (fun z => supDist w z ≤ 24 * s), (T + C * Y w z) :=
      Finset.sum_le_sum fun w hw => Finset.sum_le_sum fun z hz =>
        hle w hw z (Finset.mem_filter.mp hz).1
    _ ≤ _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      refine add_le_add ?_ le_rfl
      calc
        _ ≤ ∑ _w ∈ G, ∑ _z ∈ G, T :=
          Finset.sum_le_sum fun w _ =>
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => hT)
        _ = (G.card : ℝ) ^ 2 * T := by
          rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, sq, mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hsize 2) hT

end IsingOrderedGap.AppA2OrderPropA14
