-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Earlier material and modification notices are listed in NOTICE.
module

public import IsingOrderedGap.Proofs.AppA2_ChiTools

@[expose] public section

set_option autoImplicit false

namespace IsingOrderedGap.AppA2OrderPropA14

/-- Uniform comparison of critical amplitudes at nested positive scales. -/
lemma exists_criticalA_le_mul_of_le {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ) :
    ∃ CA : ℝ, 1 ≤ CA ∧
      ∀ s r : ℕ, 1 ≤ s → s ≤ r → criticalA r ≤ CA * criticalA s := by
  obtain ⟨pMinus, hpM1, hpM2⟩ :=
    exists_between (show (1 : ℝ) < 2 * Δ by linarith only [h.critical.delta_gt])
  obtain ⟨pPlus, hpP1, hpP2⟩ :=
    exists_between (show 2 * Δ < 3 / 2 by linarith only [h.critical.delta_lt])
  obtain ⟨c, _, hc, _, _, hratio⟩ :=
    h.critical.critical_pair_bounds pMinus pPlus hpM1 hpM2 hpP1 hpP2
  refine ⟨max 1 c⁻¹, le_max_left _ _, ?_⟩
  intro s r hs hsr
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbase : (1 : ℝ) ≤ (r : ℝ) / (s : ℝ) :=
    (one_le_div hs_pos).mpr (Nat.cast_le.mpr hsr)
  have hpow : 1 ≤ ((r : ℝ) / (s : ℝ)) ^ pMinus :=
    Real.one_le_rpow hbase (zero_lt_one.trans hpM1).le
  have hc_le : c ≤ criticalA s / criticalA r :=
    (le_mul_of_one_le_right hc.le hpow).trans (hratio s r hs hsr).1
  calc
    criticalA r ≤ c⁻¹ * criticalA s :=
      (le_inv_mul_iff₀ hc).mpr
        ((le_div_iff₀ (h.critical.criticalA_pos r)).mp hc_le)
    _ ≤ max 1 c⁻¹ * criticalA s :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (h.critical.criticalA_pos s).le

/-- Scale selection for Proposition A.14, including the rounding estimates
and containment in the susceptibility scale of Proposition A.13. -/
lemma cut_scale_selection {H : ℝ} {r : ℕ}
    (hH : max 100 ((100 : ℝ) ^ (200 : ℝ)) ≤ H)
    (hr : 1 ≤ r)
    (hHr : H ^ (2 : ℝ) ≤ (r : ℝ)) :
    let ϱ : ℝ := H ^ (-(1 : ℝ) / 200)
    let s : ℕ := ⌊ϱ * (r : ℝ)⌋₊
    let L : ℕ := ⌊H ^ (8 : ℝ) * (r : ℝ)⌋₊
    2 ≤ ϱ * (r : ℝ) ∧
    100 * ϱ ≤ 1 ∧
    1 ≤ s ∧
    s ≤ r ∧
    100 * s ≤ L ∧
    10 * L ≤ ⌊H ^ (10 : ℝ) * (r : ℝ)⌋₊ ∧
    (1 / 2 : ℝ) * (ϱ * (r : ℝ)) ≤ (s : ℝ) ∧
    (1 / 2 : ℝ) * (H ^ (8 : ℝ) * (r : ℝ)) ≤ (L : ℝ) ∧
    (L : ℝ) ≤ H ^ (8 : ℝ) * (r : ℝ) ∧
    1 ≤ Real.log H := by
  intro ϱ s L
  obtain ⟨hH100, hHpow⟩ := max_le_iff.mp hH
  have hH2 : 2 ≤ H := by linarith only [hH100]
  have hH1 : 1 ≤ H := by linarith only [hH2]
  have hHpos : 0 < H := zero_lt_one.trans_le hH1
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hϱpos : 0 < ϱ := Real.rpow_pos_of_pos hHpos _

  -- The lower bound on r absorbs the negative exponent of ϱ.
  have hϱr : 2 ≤ ϱ * (r : ℝ) := by
    calc
      (2 : ℝ) ≤ H := hH2
      _ ≤ H ^ (-(1 : ℝ) / 200 + 2) :=
        Real.self_le_rpow_of_one_le hH1 (by norm_num)
      _ = ϱ * H ^ (2 : ℝ) := Real.rpow_add hHpos _ _
      _ ≤ ϱ * (r : ℝ) := mul_le_mul_of_nonneg_left hHr hϱpos.le

  have hroot : (100 : ℝ) ≤ H ^ (1 / 200 : ℝ) := by
    rw [one_div]
    exact (Real.le_rpow_inv_iff_of_pos
      (by norm_num : (0 : ℝ) ≤ 100) hHpos.le
      (by norm_num : (0 : ℝ) < 200)).mpr hHpow
  have h100ϱ : 100 * ϱ ≤ 1 := by
    calc
      100 * ϱ ≤ H ^ (1 / 200 : ℝ) * H ^ (-(1 : ℝ) / 200) :=
        mul_le_mul_of_nonneg_right hroot hϱpos.le
      _ = 1 := by
        rw [← Real.rpow_add hHpos,
          show (1 / 200 : ℝ) + -(1 : ℝ) / 200 = 0 by norm_num,
          Real.rpow_zero]

  have hs1 : 1 ≤ s :=
    (Nat.one_le_floor_iff (ϱ * (r : ℝ))).mpr (by linarith only [hϱr])
  have hs_le : (s : ℝ) ≤ ϱ * (r : ℝ) :=
    Nat.floor_le (mul_nonneg hϱpos.le (Nat.cast_nonneg r))
  have hsr : s ≤ r := by
    have hϱ1 : ϱ ≤ 1 := by linarith only [h100ϱ]
    have hreal : (s : ℝ) ≤ (r : ℝ) :=
      hs_le.trans (mul_le_of_le_one_left (Nat.cast_nonneg r) hϱ1)
    exact_mod_cast hreal

  have hH8 : 100 ≤ H ^ (8 : ℝ) :=
    hH100.trans (Real.self_le_rpow_of_one_le hH1 (by norm_num))
  have hL2 : 2 ≤ H ^ (8 : ℝ) * (r : ℝ) := by
    calc
      (2 : ℝ) ≤ 100 := by norm_num
      _ ≤ H ^ (8 : ℝ) := hH8
      _ ≤ H ^ (8 : ℝ) * (r : ℝ) :=
        le_mul_of_one_le_right (Real.rpow_nonneg hHpos.le _) hr1
  have hL_le : (L : ℝ) ≤ H ^ (8 : ℝ) * (r : ℝ) :=
    Nat.floor_le (zero_le_two.trans hL2)

  -- Compare integer radii before taking the floor on the right.
  have h100sL : 100 * s ≤ L := by
    refine Nat.le_floor ?_
    push_cast
    exact mul_le_mul hH8 (Nat.cast_le.mpr hsr) (Nat.cast_nonneg s)
      (Real.rpow_nonneg hHpos.le _)
  have h10L : 10 * L ≤ ⌊H ^ (10 : ℝ) * (r : ℝ)⌋₊ := by
    have hHsq : 10 ≤ H ^ (2 : ℝ) :=
      (show (10 : ℝ) ≤ H by linarith only [hH100]).trans
        (Real.self_le_rpow_of_one_le hH1 (by norm_num))
    refine Nat.le_floor ?_
    push_cast
    calc
      (10 : ℝ) * (L : ℝ) ≤ H ^ (2 : ℝ) * (H ^ (8 : ℝ) * (r : ℝ)) :=
        mul_le_mul hHsq hL_le (Nat.cast_nonneg L) (Real.rpow_nonneg hHpos.le _)
      _ = H ^ (10 : ℝ) * (r : ℝ) := by
        rw [← mul_assoc, ← Real.rpow_add hHpos,
          show (2 : ℝ) + 8 = 10 by norm_num]

  have hhalf (x : ℝ) (hx : 2 ≤ x) :
      (1 / 2 : ℝ) * x ≤ (⌊x⌋₊ : ℝ) := by
    linarith only [hx, Nat.lt_floor_add_one x]

  have hlog : 1 ≤ Real.log H := by
    calc
      (1 : ℝ) = 2 * 2 / (2 + 2) := by norm_num
      _ ≤ Real.log (1 + 2) := Real.le_log_one_add_of_nonneg (by norm_num)
      _ ≤ Real.log H :=
        Real.log_le_log (by norm_num) (by linarith only [hH100])

  exact ⟨hϱr, h100ϱ, hs1, hsr, h100sL, h10L,
    hhalf _ hϱr, hhalf _ hL2, hL_le, hlog⟩

end IsingOrderedGap.AppA2OrderPropA14
