-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Earlier material and modification notices are listed in NOTICE.
module

public import IsingOrderedGap.Proofs.AppB_TiltRays
public import IsingOrderedGap.Proofs.LowTempInvDist

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped BigOperators ENNReal

namespace IsingOrderedGap

open IsingOrderedGap.AppBTiltPropB7
open IsingOrderedGap.AppBTiltFinish

/-- At the chosen scales the whole short segment lies inside the homogeneous box. -/
private theorem far_segment_eventually {c γ η : ℝ} (hc : 0 < c) (hγ : γ < 1) (hη : 0 < η) :
    ∀ᶠ N : ℝ in atTop,
      let R : ℕ := ⌊c * N⌋₊
      let r : ℕ := ⌊(R : ℝ) ^ (1 - γ)⌋₊
      200 * ⌊(r : ℝ) ^ (1 - 3 * η)⌋₊ ≤ r := by
  have hR : Tendsto (fun N : ℝ => (⌊c * N⌋₊ : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop.comp
      (tendsto_id.const_mul_atTop hc))
  have hr : Tendsto (fun N : ℝ => (⌊(⌊c * N⌋₊ : ℝ) ^ (1 - γ)⌋₊ : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop.comp
      ((tendsto_rpow_atTop (sub_pos.mpr hγ)).comp hR))
  have hpow := (tendsto_rpow_atTop (show 0 < 3 * η by positivity)).comp hr
  filter_upwards [hr.eventually_ge_atTop 1, hpow.eventually_ge_atTop 200] with N hr1 h200
  intro R r
  change (1 : ℝ) ≤ (r : ℝ) at hr1
  change (200 : ℝ) ≤ (r : ℝ) ^ (3 * η) at h200
  have hr0 : 0 < (r : ℝ) := zero_lt_one.trans_le hr1
  have hle : (200 : ℝ) * (⌊(r : ℝ) ^ (1 - 3 * η)⌋₊ : ℝ) ≤ (r : ℝ) := by
    calc
      _ ≤ (r : ℝ) ^ (3 * η) * (r : ℝ) ^ (1 - 3 * η) :=
        mul_le_mul h200 (Nat.floor_le (by positivity)) (Nat.cast_nonneg _) (by positivity)
      _ = (r : ℝ) := by rw [← Real.rpow_add hr0, show 3 * η + (1 - 3 * η) = 1 by ring, Real.rpow_one]
  exact_mod_cast hle

/-- Verbatim `LowTemp` Lemma 3.5 scale comparison: derives `1 ≤ r'`, `r' ≤ r_sub`,
`(1/2) * r_sub^(1 - γ_r) ≤ r'`, and `200 * s' ≤ r'` for `r' = ⌊t^{-(3 - E)⁻¹ + α₀}⌋₊` and
`s' = ⌊(r')^(1 - 3 η₀)⌋₊` from `c_W1 ≤ t * energyResponse N ≤ C_W1` and `bondNorm_ratio`. -/
private theorem tilt_far_ray_scales
    {E γ_r η₀ c_sh c_W1 C_W1 c_bd C_bd t : ℝ} {N r_sub : ℕ}
    (hE2 : E < 2.71) (hγr_pos : 0 < γ_r) (hγr_le : γ_r ≤ 1 / 4)
    (hη₀_pos : 0 < η₀) (hη₀_le : η₀ ≤ γ_r / 20)
    (hc_sh_pos : 0 < c_sh) (hc_sh_half : c_sh ≤ 1 / 2)
    (hc_W1 : 0 < c_W1) (hC_W1 : 0 < C_W1)
    (hc_bd : 0 < c_bd) (hC_bd : 0 < C_bd)
    (hb1_pos : 0 < bondNorm 1) (ht_pos : 0 < t)
    (hr_sub1 : 1 ≤ r_sub) (hr_sub_le_N : r_sub ≤ N)
    (hN_le_2rsub : (N : ℝ) ≤ (2 / c_sh) * (r_sub : ℝ))
    (hbd_lo : c_bd * ((N : ℝ) / 1) ^ (-E - (3 - E) * γ_r / 8) ≤ bondNorm (N : ℝ) / bondNorm 1)
    (hbd_hi : bondNorm (N : ℝ) / bondNorm 1 ≤ C_bd * ((N : ℝ) / 1) ^ (-E + (3 - E) * γ_r / 8))
    (hW1_lo : c_W1 ≤ t * energyResponse N) (hW1_hi : t * energyResponse N ≤ C_W1)
    (hRt_4 : (4 : ℝ) ^ ((1 - γ_r)⁻¹) ≤ (r_sub : ℝ))
    (hRt_hi : (((C_bd * bondNorm 1) / c_W1) ^ ((3 - E)⁻¹ - γ_r / (4 * (3 - E))) * (2 / c_sh)) ^ (8 / γ_r) ≤ (r_sub : ℝ))
    (hRt_lo : (2 * (C_W1 / (c_bd * bondNorm 1)) ^ ((3 - E)⁻¹ - γ_r / (4 * (3 - E)))) ^ (2 / γ_r) ≤ (r_sub : ℝ))
    (hRt_seg : (2 * (200 : ℝ) ^ ((3 * η₀)⁻¹)) ^ ((1 - γ_r)⁻¹) ≤ (r_sub : ℝ)) :
    let α₀ : ℝ := γ_r / (4 * (3 - E))
    let r' : ℕ := ⌊t ^ (-(3 - E)⁻¹ + α₀)⌋₊
    let s' : ℕ := ⌊(r' : ℝ) ^ (1 - 3 * η₀)⌋₊
    1 ≤ r' ∧ r' ≤ r_sub ∧
    (1 / 2 : ℝ) * (r_sub : ℝ) ^ (1 - γ_r) ≤ (r' : ℝ) ∧
    200 * s' ≤ r' := by
  intro α₀ r' s'
  have h3mE_pos : 0 < 3 - E := by linarith only [hE2]
  have h1mγ_pos : 0 < 1 - γ_r := by linarith only [hγr_le]
  let p_exp : ℝ := (3 - E)⁻¹ - α₀
  have hp_exp_eq : p_exp = (1 - γ_r / 4) / (3 - E) := by
    dsimp [p_exp, α₀]; field_simp [h3mE_pos.ne']
  have hp_exp_pos : 0 < p_exp := by rw [hp_exp_eq]; exact div_pos (by linarith only [hγr_le]) h3mE_pos
  have hp_exp_neg : -(3 - E)⁻¹ + α₀ = -p_exp := by dsimp [p_exp]; ring
  let ε_d : ℝ := (3 - E) * γ_r / 8
  let c_E : ℝ := c_bd * bondNorm 1
  let C_E : ℝ := C_bd * bondNorm 1
  have hc_E : 0 < c_E := mul_pos hc_bd hb1_pos
  have hC_E : 0 < C_E := mul_pos hC_bd hb1_pos
  have hr_sub_pos : (0 : ℝ) < (r_sub : ℝ) := Nat.cast_pos.mpr hr_sub1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (hr_sub1.trans hr_sub_le_N)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (hr_sub1.trans hr_sub_le_N)
  rw [div_one] at hbd_lo hbd_hi
  have hlo' : c_E * (N : ℝ) ^ (-E - ε_d) ≤ bondNorm (N : ℝ) := by
    have := (le_div_iff₀ hb1_pos).mp hbd_lo; dsimp [c_E, ε_d]; linarith only [this]
  have hhi' : bondNorm (N : ℝ) ≤ C_E * (N : ℝ) ^ (-E + ε_d) := by
    have := (div_le_iff₀ hb1_pos).mp hbd_hi; dsimp [C_E, ε_d]; linarith only [this]
  have hN3 : (N : ℝ) ^ 3 = (N : ℝ) ^ (3 : ℝ) := by norm_cast
  have hWN_lo : c_E * (N : ℝ) ^ (3 - E - ε_d) ≤ energyResponse N := by
    unfold energyResponse
    calc c_E * (N : ℝ) ^ (3 - E - ε_d)
        = c_E * ((N : ℝ) ^ (3 : ℝ) * (N : ℝ) ^ (-E - ε_d)) := by
          rw [← Real.rpow_add hN_pos]; congr 2; ring
      _ = (N : ℝ) ^ 3 * (c_E * (N : ℝ) ^ (-E - ε_d)) := by rw [← hN3]; ring
      _ ≤ (N : ℝ) ^ 3 * bondNorm (N : ℝ) := mul_le_mul_of_nonneg_left hlo' (pow_nonneg hN_pos.le 3)
  have hWN_hi : energyResponse N ≤ C_E * (N : ℝ) ^ (3 - E + ε_d) := by
    unfold energyResponse
    calc (N : ℝ) ^ 3 * bondNorm (N : ℝ)
        ≤ (N : ℝ) ^ 3 * (C_E * (N : ℝ) ^ (-E + ε_d)) := mul_le_mul_of_nonneg_left hhi' (pow_nonneg hN_pos.le 3)
      _ = C_E * ((N : ℝ) ^ (3 : ℝ) * (N : ℝ) ^ (-E + ε_d)) := by rw [hN3]; ring
      _ = C_E * (N : ℝ) ^ (3 - E + ε_d) := by rw [← Real.rpow_add hN_pos]; congr 2; ring
  have ht_inv_lo : (c_E / C_W1) * (N : ℝ) ^ (3 - E - ε_d) ≤ t⁻¹ := by
    have h2 : energyResponse N / C_W1 ≤ t⁻¹ := by
      rw [inv_eq_one_div, div_le_div_iff₀ hC_W1 ht_pos]; linarith only [hW1_hi]
    calc (c_E / C_W1) * (N : ℝ) ^ (3 - E - ε_d)
        = (c_E * (N : ℝ) ^ (3 - E - ε_d)) / C_W1 := by ring
      _ ≤ energyResponse N / C_W1 := div_le_div_of_nonneg_right hWN_lo hC_W1.le
      _ ≤ t⁻¹ := h2
  have ht_inv_hi : t⁻¹ ≤ (C_E / c_W1) * (N : ℝ) ^ (3 - E + ε_d) := by
    have h2 : t⁻¹ ≤ energyResponse N / c_W1 := by
      rw [inv_eq_one_div, div_le_div_iff₀ ht_pos hc_W1]; linarith only [hW1_lo]
    calc t⁻¹ ≤ energyResponse N / c_W1 := h2
      _ ≤ (C_E * (N : ℝ) ^ (3 - E + ε_d)) / c_W1 := div_le_div_of_nonneg_right hWN_hi hc_W1.le
      _ = (C_E / c_W1) * (N : ℝ) ^ (3 - E + ε_d) := by ring
  have ht_pow_eq : t ^ (-(3 - E)⁻¹ + α₀) = (t⁻¹) ^ p_exp := by
    rw [hp_exp_neg, Real.rpow_neg ht_pos.le, Real.inv_rpow ht_pos.le]
  have hr'_real_hi : t ^ (-(3 - E)⁻¹ + α₀) ≤ (r_sub : ℝ) := by
    rw [ht_pow_eq]
    have h1 := Real.rpow_le_rpow (inv_nonneg.mpr ht_pos.le) ht_inv_hi hp_exp_pos.le
    rw [Real.mul_rpow (div_nonneg hC_E.le hc_W1.le) (Real.rpow_nonneg hN_pos.le _),
      ← Real.rpow_mul hN_pos.le] at h1
    have hexp_le : (3 - E + ε_d) * p_exp ≤ 1 - γ_r / 8 := by
      rw [hp_exp_eq]; dsimp [ε_d]
      have hsimp : (3 - E + (3 - E) * γ_r / 8) * ((1 - γ_r / 4) / (3 - E)) =
          (1 + γ_r / 8) * (1 - γ_r / 4) := by field_simp [h3mE_pos.ne']
      rw [hsimp]; nlinarith only [sq_nonneg γ_r]
    have hNpow_le : (N : ℝ) ^ ((3 - E + ε_d) * p_exp) ≤ (2 / c_sh) * (r_sub : ℝ) ^ (1 - γ_r / 8) := by
      have h2 := Real.rpow_le_rpow_of_exponent_le hN_ge1 hexp_le
      have h3 := Real.rpow_le_rpow hN_pos.le hN_le_2rsub (by linarith only [hγr_le] : 0 ≤ 1 - γ_r / 8)
      rw [Real.mul_rpow (div_nonneg zero_le_two hc_sh_pos.le) hr_sub_pos.le] at h3
      have h2c_ge1 : (1 : ℝ) ≤ 2 / c_sh := by rw [one_le_div hc_sh_pos]; linarith only [hc_sh_half]
      have h2c_le : (2 / c_sh) ^ (1 - γ_r / 8) ≤ 2 / c_sh := by
        calc (2 / c_sh) ^ (1 - γ_r / 8) ≤ (2 / c_sh) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le h2c_ge1 (by linarith only [hγr_pos])
          _ = 2 / c_sh := Real.rpow_one _
      exact h2.trans (h3.trans (mul_le_mul_of_nonneg_right h2c_le (Real.rpow_nonneg hr_sub_pos.le _)))
    have hcoef_le : (C_E / c_W1) ^ p_exp * (2 / c_sh) ≤ (r_sub : ℝ) ^ (γ_r / 8) := by
      have hbase_nn : 0 ≤ (C_E / c_W1) ^ p_exp * (2 / c_sh) :=
        mul_nonneg (Real.rpow_nonneg (div_nonneg hC_E.le hc_W1.le) _) (div_nonneg zero_le_two hc_sh_pos.le)
      have h4 := Real.rpow_le_rpow (Real.rpow_nonneg hbase_nn _) hRt_hi (by positivity : 0 ≤ γ_r / 8)
      rw [← Real.rpow_mul hbase_nn,
        show (8 / γ_r) * (γ_r / 8) = 1 by field_simp [hγr_pos.ne'], Real.rpow_one] at h4
      exact h4
    calc (t⁻¹) ^ p_exp
        ≤ (C_E / c_W1) ^ p_exp * (N : ℝ) ^ ((3 - E + ε_d) * p_exp) := h1
      _ ≤ (C_E / c_W1) ^ p_exp * ((2 / c_sh) * (r_sub : ℝ) ^ (1 - γ_r / 8)) :=
          mul_le_mul_of_nonneg_left hNpow_le (Real.rpow_nonneg (div_nonneg hC_E.le hc_W1.le) _)
      _ = ((C_E / c_W1) ^ p_exp * (2 / c_sh)) * (r_sub : ℝ) ^ (1 - γ_r / 8) := by ring
      _ ≤ (r_sub : ℝ) ^ (γ_r / 8) * (r_sub : ℝ) ^ (1 - γ_r / 8) :=
          mul_le_mul_of_nonneg_right hcoef_le (Real.rpow_nonneg hr_sub_pos.le _)
      _ = (r_sub : ℝ) ^ (γ_r / 8 + (1 - γ_r / 8)) := (Real.rpow_add hr_sub_pos _ _).symm
      _ = (r_sub : ℝ) := by rw [show γ_r / 8 + (1 - γ_r / 8) = 1 by ring, Real.rpow_one]
  have hr'_pow_ge4 : 4 ≤ (r_sub : ℝ) ^ (1 - γ_r) := by
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) hRt_4 h1mγ_pos.le
    rw [← Real.rpow_mul (by norm_num), inv_mul_cancel₀ h1mγ_pos.ne', Real.rpow_one] at h2
    exact h2
  have hr'_real_lo : 2 * (r_sub : ℝ) ^ (1 - γ_r) ≤ t ^ (-(3 - E)⁻¹ + α₀) := by
    rw [ht_pow_eq]
    have h1 := Real.rpow_le_rpow
      (mul_nonneg (div_nonneg hc_E.le hC_W1.le) (Real.rpow_nonneg hN_pos.le _)) ht_inv_lo hp_exp_pos.le
    rw [Real.mul_rpow (div_nonneg hc_E.le hC_W1.le) (Real.rpow_nonneg hN_pos.le _),
      ← Real.rpow_mul hN_pos.le] at h1
    have hexp_ge : 1 - γ_r / 2 ≤ (3 - E - ε_d) * p_exp := by
      rw [hp_exp_eq]; dsimp [ε_d]
      have hsimp : (3 - E - (3 - E) * γ_r / 8) * ((1 - γ_r / 4) / (3 - E)) =
          (1 - γ_r / 8) * (1 - γ_r / 4) := by field_simp [h3mE_pos.ne']
      rw [hsimp]; nlinarith only [hγr_pos, sq_nonneg γ_r]
    have hrsub_le_N_r : (r_sub : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hr_sub_le_N
    have hNpow_ge : (r_sub : ℝ) ^ (1 - γ_r / 2) ≤ (N : ℝ) ^ ((3 - E - ε_d) * p_exp) :=
      (Real.rpow_le_rpow hr_sub_pos.le hrsub_le_N_r (by linarith only [hγr_le])).trans
        (Real.rpow_le_rpow_of_exponent_le hN_ge1 hexp_ge)
    have hcoef_ge : 2 * (C_W1 / c_E) ^ p_exp ≤ (r_sub : ℝ) ^ (γ_r / 2) := by
      have hbase_nn : 0 ≤ 2 * (C_W1 / c_E) ^ p_exp :=
        mul_nonneg zero_le_two (Real.rpow_nonneg (div_nonneg hC_W1.le hc_E.le) _)
      have h4 := Real.rpow_le_rpow (Real.rpow_nonneg hbase_nn _) hRt_lo (by positivity : 0 ≤ γ_r / 2)
      rw [← Real.rpow_mul hbase_nn,
        show (2 / γ_r) * (γ_r / 2) = 1 by field_simp [hγr_pos.ne'], Real.rpow_one] at h4
      exact h4
    have hinv_cancel : (c_E / C_W1) ^ p_exp * (C_W1 / c_E) ^ p_exp = 1 := by
      rw [← Real.mul_rpow (div_nonneg hc_E.le hC_W1.le) (div_nonneg hC_W1.le hc_E.le),
        show (c_E / C_W1) * (C_W1 / c_E) = 1 by field_simp [hc_E.ne', hC_W1.ne'], Real.one_rpow]
    have hstep_ge : 2 ≤ (c_E / C_W1) ^ p_exp * (r_sub : ℝ) ^ (γ_r / 2) := by
      have hmul := mul_le_mul_of_nonneg_left hcoef_ge (Real.rpow_nonneg (div_nonneg hc_E.le hC_W1.le) p_exp)
      have hrew : (c_E / C_W1) ^ p_exp * (2 * (C_W1 / c_E) ^ p_exp) = 2 := by
        calc _ = 2 * ((c_E / C_W1) ^ p_exp * (C_W1 / c_E) ^ p_exp) := by ring
          _ = 2 := by rw [hinv_cancel, mul_one]
      linarith only [hmul, hrew]
    calc 2 * (r_sub : ℝ) ^ (1 - γ_r)
        ≤ ((c_E / C_W1) ^ p_exp * (r_sub : ℝ) ^ (γ_r / 2)) * (r_sub : ℝ) ^ (1 - γ_r) :=
          mul_le_mul_of_nonneg_right hstep_ge (Real.rpow_nonneg hr_sub_pos.le _)
      _ = (c_E / C_W1) ^ p_exp * ((r_sub : ℝ) ^ (γ_r / 2) * (r_sub : ℝ) ^ (1 - γ_r)) := by ring
      _ = (c_E / C_W1) ^ p_exp * (r_sub : ℝ) ^ (1 - γ_r / 2) := by
          rw [← Real.rpow_add hr_sub_pos]; congr 2; ring
      _ ≤ (c_E / C_W1) ^ p_exp * (N : ℝ) ^ ((3 - E - ε_d) * p_exp) :=
          mul_le_mul_of_nonneg_left hNpow_ge (Real.rpow_nonneg (div_nonneg hc_E.le hC_W1.le) _)
      _ ≤ (t⁻¹) ^ p_exp := h1
  have hr'_lo : (1 / 2 : ℝ) * (r_sub : ℝ) ^ (1 - γ_r) ≤ (r' : ℝ) := by
    have hfl := (Nat.lt_floor_add_one (t ^ (-(3 - E)⁻¹ + α₀))).le
    dsimp only [r']; linarith only [hfl, hr'_real_lo, hr'_pow_ge4]
  have hr'1 : 1 ≤ r' := Nat.le_floor (by push_cast; linarith only [hr'_real_lo, hr'_pow_ge4])
  have hr'_le : r' ≤ r_sub := by
    have hfl : (r' : ℝ) ≤ t ^ (-(3 - E)⁻¹ + α₀) := Nat.floor_le (Real.rpow_nonneg ht_pos.le _)
    exact_mod_cast (hfl.trans hr'_real_hi)
  have hseg : 200 * s' ≤ r' := by
    have hbase_nn : 0 ≤ 2 * (200 : ℝ) ^ ((3 * η₀)⁻¹) :=
      mul_nonneg zero_le_two (Real.rpow_nonneg (by norm_num) _)
    have hr'_200 : (200 : ℝ) ^ ((3 * η₀)⁻¹) ≤ (r' : ℝ) := by
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hbase_nn _) hRt_seg h1mγ_pos.le
      rw [← Real.rpow_mul hbase_nn, inv_mul_cancel₀ h1mγ_pos.ne', Real.rpow_one] at h1
      linarith only [h1, hr'_lo]
    have hr'_pos_r : (0 : ℝ) < (r' : ℝ) := Nat.cast_pos.mpr hr'1
    have h200_le : (200 : ℝ) ≤ (r' : ℝ) ^ (3 * η₀) := by
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) hr'_200 (by positivity : 0 ≤ 3 * η₀)
      rwa [← Real.rpow_mul (by norm_num), inv_mul_cancel₀ (by positivity : 3 * η₀ ≠ 0), Real.rpow_one] at h1
    have h200_mul : 200 * (r' : ℝ) ^ (1 - 3 * η₀) ≤ (r' : ℝ) := by
      calc 200 * (r' : ℝ) ^ (1 - 3 * η₀)
          ≤ (r' : ℝ) ^ (3 * η₀) * (r' : ℝ) ^ (1 - 3 * η₀) :=
            mul_le_mul_of_nonneg_right h200_le (Real.rpow_nonneg hr'_pos_r.le _)
        _ = (r' : ℝ) ^ (3 * η₀ + (1 - 3 * η₀)) := (Real.rpow_add hr'_pos_r _ _).symm
        _ = (r' : ℝ) := by rw [show 3 * η₀ + (1 - 3 * η₀) = 1 by ring, Real.rpow_one]
    have hs'_fl : (s' : ℝ) ≤ (r' : ℝ) ^ (1 - 3 * η₀) := Nat.floor_le (Real.rpow_nonneg hr'_pos_r.le _)
    exact_mod_cast (by push_cast; linarith only [h200_mul, hs'_fl] : ((200 * s' : ℕ) : ℝ) ≤ (r' : ℝ))
  exact ⟨hr'1, hr'_le, hr'_lo, hseg⟩

set_option maxHeartbeats 4500000 in
/-- **Form of Proposition B.7 (`tilt:main`) used for Theorems B.8 and B.9.**
Here H₁ may depend on κ. This is the form used below, with κ fixed before the spacing.
-/
theorem prop_B_7_tilt_main {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ)
    (hA2 : ThmA2JoinTwo δ) :
    ∀ (c₁_in : ℝ), 0 < c₁_in →
      ∀ (δ' a C₃ C₄ κ : ℝ), 0 < δ' → δ' ≤ 1 / 2 → 1 ≤ a → a < 2 → 1 ≤ C₃ → 1 ≤ C₄ → 0 < κ →
        ∃ H₁ ubar : ℝ, 1 ≤ H₁ ∧ 0 < ubar ∧
          ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
            let r := ⌊c₁_in * (firstExcessScale β δ : ℝ)⌋₊
            let t := β - criticalCoupling
            ∀ (H u₀ : ℝ), H₁ ≤ H → 0 < u₀ → u₀ ≤ ubar →
              let u := u₀ * (criticalA r) ^ (-(1 / 2 : ℝ))
              ∀ (n : ℕ) (z : Fin n → Site) (π : Fin n → Site → ℝ),
                TiltGapAssembly.IsAdmissiblePatchFamily β r a C₃ C₄ H z π →
                Real.log (plusExpect β (fun σ =>
                  Real.exp (-(u * ∑ i : Fin n, ∑ x ∈ closedCube (z i) (4 * r), π i x * spin (σ x))))) ≤
                  -(u * (n : ℝ) * (2 * spontMag (β - δ' * t) - spontMag β)) + κ * u₀ * (n : ℝ) := by
  classical
  intro c₁_in hc₁_in δ' a C₃ C₄ κ hδ'0 hδ'1 ha1 ha2 hC₃ hC₄ hκ
  have hΔ1 := h.critical.delta_gt
  have hΔ2 := h.critical.delta_lt
  have hE1 := h.critical.energy_gt
  have hE2 := h.critical.energy_lt
  have h3mE_pos : 0 < 3 - E := by linarith only [hE2]
  have hA_pos := h.critical.criticalA_pos
  -- 1. Unpack `ThmA2JoinTwo δ` with `ε = min (1/200) ((2 - a) / 8)`, `P = 5`, `C₁ = 1`:
  obtain ⟨c₀_A2, C₂_raw, hc₀_A2, hC₂_raw, hA2_all⟩ := hA2
  let C₂_A2 : ℕ := max 2 C₂_raw
  have hC₂_2 : 2 ≤ C₂_A2 := le_max_left _ _
  have hC₂_raw_le : C₂_raw ≤ C₂_A2 := le_max_right _ _
  let ε : ℝ := min (1 / 200) ((2 - a) / 8)
  have hε0 : 0 < ε := lt_min (by norm_num) (by linarith)
  have hε1 : ε ≤ 1 / 100 := (min_le_left _ _).trans (by norm_num)
  have hε_10 : ε < 1 / 10 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hε_a : ε ≤ (2 - a) / 8 := min_le_right _ _
  obtain ⟨C_A2, C₅, H₀_A2, hC_A2, hC₅, hH₀_A2, hA2_ev⟩ :=
    hA2_all ε 5 1 hε0 hε_10 (by norm_num) le_rfl
  -- 2. Choose Step-3 exponents `ε₁, γ_r, η₀` and unpack `lowtemp_lem_3_5_far_ray`:
  let ε₁ : ℝ := 1 / (2 * C₅)
  have hε₁_pos : 0 < ε₁ := by dsimp [ε₁]; positivity
  have hε₁_C₅ : ε₁ * C₅ ≤ 1 / 2 := le_of_eq (by dsimp [ε₁]; field_simp [(by linarith only [hC₅] : C₅ ≠ 0)])
  let γ_r : ℝ := min (1 / 4) ((2 - a) * ε₁ / 20)
  have hγr_pos : 0 < γ_r := lt_min (by norm_num) (by positivity)
  have hγr_le : γ_r ≤ 1 / 4 := min_le_left _ _
  have hγr_a : γ_r ≤ (2 - a) * ε₁ / 20 := min_le_right _ _
  let η₀ : ℝ := min (γ_r / 20) (0.05 * γ_r)
  have hη₀_pos : 0 < η₀ := lt_min (by positivity) (by positivity)
  have hη₀_le : η₀ ≤ γ_r / 20 := min_le_left _ _
  have hη₀_lt10 : η₀ < 1 / 10 := by linarith only [hη₀_le, hγr_le]
  let α₀ : ℝ := γ_r / (4 * (3 - E))
  have hα₀_pos : 0 < α₀ := by dsimp [α₀]; positivity
  have hα₀_lt : α₀ < (3 - E)⁻¹ / 2 := by
    dsimp [α₀]
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    have hinv : (3 - E)⁻¹ * (4 * (3 - E)) = 4 := by field_simp [h3mE_pos.ne']
    linarith only [hγr_le, hinv]
  let p_exp : ℝ := (3 - E)⁻¹ - α₀
  have hp_exp_eq : p_exp = (1 - γ_r / 4) / (3 - E) := by
    dsimp [p_exp, α₀]; field_simp [h3mE_pos.ne']
  have hp_exp_pos : 0 < p_exp := by rw [hp_exp_eq]; exact div_pos (by linarith only [hγr_le]) h3mE_pos
  have hp_exp_neg : -(3 - E)⁻¹ + α₀ = -p_exp := by dsimp [p_exp]; ring
  let ε_d : ℝ := (3 - E) * γ_r / 8
  have hεd_pos : 0 < ε_d := by dsimp [ε_d]; positivity
  have hγ_bound : γ_r + 3 * η₀ ≤ (2 - a) * ε₁ / 4 := by linarith
  have hε₂_bound : (3 / 2 : ℝ) * γ_r + 2 * η₀ ≤ (2 - a) * ε₁ / 4 := by linarith
  obtain ⟨C_35, hC_35, h35_ev⟩ :=
    h.appB.lowtemp_lem_3_5_far_ray α₀ η₀ 2 20 hα₀_pos hα₀_lt hη₀_pos hη₀_lt10 (by norm_num) (by norm_num)
  -- 3. Unpack published constants from `Stage1PublishedInputs`:
  obtain ⟨cstar_loc, c_loc, C_loc, hcstar_loc, hc_loc, hC_loc, hloc_ev⟩ :=
    h.upstream.local_est.exists_cstar
  obtain ⟨cstar_sep, hcstar_sep, hsep_all⟩ := h.upstream.local_est.exists_sep_bound
  obtain ⟨C_sep, hC_sep, hsep_ev⟩ := hsep_all 1 2 zero_lt_one two_pos
  obtain ⟨ℓ₀, b₀, cstar_therm, C_lat, hℓ₀, hb₀, hcstar_therm, hC_lat, htherm_ev⟩ :=
    h.appB.lattice_shell
  let C_therm := Real.exp (6 * C_sep) * C_lat
  have hC_therm : 0 < C_therm := mul_pos (Real.exp_pos _) hC_lat
  obtain ⟨C_mag, hC_mag, hmag_ev⟩ := h.upstream.mag_upper
  obtain ⟨C_inv, hC_inv, hinv_ev⟩ := h.lowtemp_decay_inv_dist
  obtain ⟨c_W1, C_W1, hc_W1, hC_W1, hW1_ev⟩ := h.p261G_prop41.part_i
  obtain ⟨c_bd, C_bd, hc_bd, hC_bd, hbd_ratio⟩ := h.critical.bondNorm_ratio ε_d hεd_pos
  let c_E : ℝ := c_bd * bondNorm 1
  let C_E : ℝ := C_bd * bondNorm 1
  have hc_E : 0 < c_E := mul_pos hc_bd (h.critical.bondNorm_pos 1 le_rfl)
  have hC_E : 0 < C_E := mul_pos hC_bd (h.critical.bondNorm_pos 1 le_rfl)
  obtain ⟨c_d, C_d_raw, hc_d, hC_d_raw, hd_ratio⟩ := h.critical.bondNorm_ratio η₀ hη₀_pos
  let C_d_rsub : ℝ := C_d_raw * bondNorm 1
  have hC_d_rsub : 0 < C_d_rsub := mul_pos hC_d_raw (h.critical.bondNorm_pos 1 le_rfl)
  obtain ⟨C_crit, hC_crit, hcrit_pair⟩ := exists_criticalPair_le h
  obtain ⟨c_Ap, C_A, hc_Ap, hC_A, -, hA_pow_all⟩ := h.critical.critical_pair_bounds
    ((1 + 2 * Δ) / 2) ((2 * Δ + 3 / 2) / 2)
    (by linarith) (by linarith) (by linarith) (by linarith)
  -- 4. Choose fixed sub-scale `c_sh ≤ 1/2` and `K_sh`, plus scale comparability `K_A`:
  let c_sh : ℝ := min (1 / 2) (min (c₁_in / ((C₂_A2 : ℝ) + 25))
    (min (c₀_A2 / 2) (min (cstar_loc / 25) (min (cstar_sep / 25) (cstar_therm / 25)))))
  have hc_sh_pos : 0 < c_sh := by dsimp [c_sh]; positivity
  have hc_sh_half : c_sh ≤ 1 / 2 := min_le_left _ _
  have hc_sh_c1 : c_sh ≤ c₁_in / ((C₂_A2 : ℝ) + 25) := (min_le_right _ _).trans (min_le_left _ _)
  have hc_sh_c0 : c_sh ≤ c₀_A2 / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hc_sh_loc : c_sh ≤ cstar_loc / 25 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hc_sh_sep : c_sh ≤ cstar_sep / 25 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hc_sh_therm : c_sh ≤ cstar_therm / 25 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
  let K_sh : ℕ := max 1 (⌈2 * c₁_in / c_sh⌉₊ + 1)
  have hK_sh : 1 ≤ K_sh := le_max_left _ _
  let L_comp : ℝ := max 2 (max (2 / c_sh) (2 * c₁_in / c_sh + 2))
  have hL_comp : 1 ≤ L_comp := le_trans (by norm_num) (le_max_left _ _)
  obtain ⟨K_A, hK_A, hA_anti, hscale_comp⟩ := scale_ratio_comparability h L_comp hL_comp
  -- 5. Fix Lemma B.11 and Lemma B.12 constants INDEPENDENT of `β, n, z, π, u₀, H`:
  let c_U : ℝ := κ / 4
  have hc_U : 0 < c_U := by dsimp [c_U]; positivity
  let C_mag_r : ℝ := √(C_mag * K_A)
  have hC_mag_r : 0 ≤ C_mag_r := Real.sqrt_nonneg _
  let C_resp : ℝ := 4 * C_mag_r + 4
  have hC_resp : 0 < C_resp := by dsimp [C_resp]; positivity
  let C_W_rsub : ℝ := K_A / c_W1
  have hC_W_rsub : 0 < C_W_rsub := by dsimp [C_W_rsub]; positivity
  let C₁_B11 : ℝ := max 2 (54 * (10 * (K_sh : ℝ) + 16) ^ 2 * (C_loc * √K_A) *
    (2 * (ℓ₀ : ℝ)) ^ 10 * (2 * Real.exp (8 * C_sep)))
  have hC₁_B11 : 0 < C₁_B11 := lt_of_lt_of_le (by norm_num) (le_max_left 2 _)
  -- Choose `ϑ ∈ (0, 1/100)` so `C₁_B11 * ϑ ^ 8 ≤ κ / 6`:
  let ϑ : ℝ := min (1 / 200) (κ / (6 * C₁_B11))
  have hϑ0 : 0 < ϑ := lt_min (by norm_num) (by positivity)
  have hϑ1 : ϑ < 1 / 100 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hϑ_term : C₁_B11 * ϑ ^ 8 ≤ κ / 6 := by
    have h1 : ϑ ≤ 1 / 200 := min_le_left _ _
    have h2 : ϑ ≤ κ / (6 * C₁_B11) := min_le_right _ _
    have h3 : ϑ ^ 8 ≤ ϑ := pow_le_of_le_one hϑ0.le (by linarith) (by norm_num)
    have h4 : C₁_B11 * ϑ ≤ κ / 6 := by
      have := (le_div_iff₀ (by positivity : 0 < 6 * C₁_B11)).mp h2; linarith
    nlinarith [mul_le_mul_of_nonneg_left h3 hC₁_B11.le]
  let C_ϑ_B11 : ℝ := 54 * (10 * (K_sh : ℝ) + 16) ^ 2 * (C_loc * C_therm * √(max C_A K_A)) *
    (10 * (K_sh : ℝ) + 21) ^ 3 * 32 * ϑ ^ (-(7 : ℝ))
  have hC_ϑ_B11 : 0 < C_ϑ_B11 := by dsimp [C_ϑ_B11]; positivity
  -- Lemma B.12 constants (matching `lem_B_12_tilt_rays` verbatim!):
  let C₀_B12 : ℝ := C_mag_r + C_inv * K_A + 1
  let C₁_B12 : ℝ := (10 * (K_sh : ℝ) + 23) ^ 3 * (672 * K_A / c_U ^ 2)
  let C₂_B12 : ℝ :=
    (C_A2 * K_A / c_U ^ 2) *
      (10 ^ 13 * ((K_sh : ℝ) + 1) ^ 6 * (1 + C₄ * (2 : ℝ) ^ a * (1 - (2 : ℝ) ^ (a + ε - 2))⁻¹)) *
      C_W_rsub * C_resp
  let C₃_B12 : ℝ :=
    (C_35 * K_A / c_U ^ 2) * (10 ^ 5 * (10 * (K_sh : ℝ) + 23) ^ 3 * (2 * (K_sh : ℝ)) ^ (2 - a) *
      (C₄ * (2 : ℝ) ^ a * (1 - (2 : ℝ) ^ (a - 2))⁻¹)) *
      (4 * C_A * C_d_rsub * C_W_rsub * C_resp * 40 * (2 : ℝ) ^ (3 - a)) +
    (K_A * C_A / (c_U ^ 2 * criticalA 1)) * (10 ^ 6 * (10 * (K_sh : ℝ) + 23) ^ 3 *
      (C₄ * (2 : ℝ) ^ a * (1 - (2 : ℝ) ^ (a - 2))⁻¹)) * C_W_rsub * C_d_rsub * C_resp
  have h1m_a_pos : 0 < 1 - (2 : ℝ) ^ (a - 2) := by
    have : (2 : ℝ) ^ (a - 2) < (2 : ℝ) ^ (0 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    rw [Real.rpow_zero] at this; linarith
  have h1m_ae_pos : 0 < 1 - (2 : ℝ) ^ (a + ε - 2) := by
    have : (2 : ℝ) ^ (a + ε - 2) < (2 : ℝ) ^ (0 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    rw [Real.rpow_zero] at this; linarith
  have hA1_pos : 0 < criticalA 1 := hA_pos 1
  have hC₀_B12 : 0 < C₀_B12 := by dsimp [C₀_B12]; positivity
  have hC₁_B12 : 0 < C₁_B12 := by dsimp [C₁_B12]; positivity
  have hC₂_B12 : 0 < C₂_B12 := by dsimp [C₂_B12]; positivity
  have hC₃_B12 : 0 < C₃_B12 := by dsimp [C₃_B12]; positivity
  -- Choose fixed `H₁` (serves as both `H₁` and `H₀` in Lemma B.12!) and `ubar`:
  let H_cone : ℝ := (2 * (15984 * C₄ * (2 : ℝ) ^ a * (1 - (2 : ℝ) ^ (a - 2))⁻¹)) ^ ((2 - a)⁻¹)
  let H_en : ℝ := ((C_A / criticalA 1 + 80 * C_crit * C_A) * (40 : ℝ) ^ (3 / 2 : ℝ)) ^ ((1 - 2 * ε)⁻¹)
  let H_b12 : ℝ := 6 * C_ϑ_B11 * (C₀_B12 * C₁_B12) / κ
  let H₁ : ℝ := max 100 (max H₀_A2 (max H_cone (max H_en H_b12)))
  have hH₁_100 : 100 ≤ H₁ := le_max_left _ _
  have hH₁_ge1 : 1 ≤ H₁ := by linarith only [hH₁_100]
  have hH₁_A2 : H₀_A2 ≤ H₁ := (le_max_left _ _).trans (le_max_right _ _)
  have hH₁_cone : H_cone ≤ H₁ := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hH₁_en_raw : H_en ≤ H₁ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hH₁_b12 : H_b12 ≤ H₁ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hH₁_en : (C_A / criticalA 1 + 80 * C_crit * C_A) * (40 : ℝ) ^ (3 / 2 : ℝ) ≤ H₁ ^ (1 - 2 * ε) := by
    have hbase_nn : 0 ≤ (C_A / criticalA 1 + 80 * C_crit * C_A) * (40 : ℝ) ^ (3 / 2 : ℝ) := by positivity
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hbase_nn _) hH₁_en_raw (by linarith only [hε1] : 0 ≤ 1 - 2 * ε)
    rw [← Real.rpow_mul hbase_nn, inv_mul_cancel₀ (by linarith only [hε1]), Real.rpow_one] at h1
    exact h1
  have hH₁_term : C_ϑ_B11 * ((C₀_B12 * C₁_B12) / H₁) ≤ κ / 6 := by
    have h1 : 6 * C_ϑ_B11 * (C₀_B12 * C₁_B12) ≤ H₁ * κ := (div_le_iff₀ hκ).mp hH₁_b12
    rw [← mul_div_assoc, div_le_iff₀ (by linarith only [hH₁_100] : 0 < H₁)]
    linarith only [h1]
  let K_u : ℝ := C₁_B11 * C₃ + C_ϑ_B11 * (C₀_B12 * (C₂_B12 * H₁ ^ (3 * ε) + C₃_B12)) / δ'
  have hKu_pos : 0 < K_u := by dsimp [K_u]; positivity
  let ubar : ℝ := min (1 / C₃) (min (κ / (2 * C₃)) (κ / (6 * K_u)))
  have hubar_pos : 0 < ubar := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  refine ⟨H₁, ubar, hH₁_ge1, hubar_pos, ?_⟩
  -- 6. Collect all `∀ᶠ β` conditions simultaneously on `[β - (δ'/2) t, β]`!
  have hev_all : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
      Tendsto (fun M : ℕ => plusBoxLaw β (cube M) 0) atTop (𝓝 (plusState β)) ∧
      Tendsto (fun M : ℕ => boxLaw β (cube M) 0) atTop (𝓝 (fieldState β 0)) ∧
      (∀ z₀ : Site, (plusState β : Measure (Site → Bool)).map (fun σ y => σ (y + z₀)) =
        (plusState β : Measure (Site → Bool))) ∧
      (∀ x y z₀ : Site, plusPair β (x + z₀) (y + z₀) = plusPair β x y ∧
        truncPair β (x + z₀) (y + z₀) = truncPair β x y) ∧
      (∀ x y : Site, plusPair β x y = stateCorr β 2 ![x, y]) ∧
      (∀ x y : Site, 0 ≤ truncPair β x y) ∧
      (1 ≤ firstExcessScale β δ) ∧
      (∀ (r_d : ℕ) (y : Site), 1 ≤ r_d → r_d ≤ firstExcessScale β δ → r_d ≤ supNorm y →
        truncPair β 0 y ≤ C_inv * (r_d : ℝ) * criticalA r_d / (supNorm y : ℝ)) ∧
      (∀ (x : Site) (s : ℕ), 1 ≤ s → (s : ℝ) ≤ cstar_loc * (firstExcessScale β δ : ℝ) →
        boxMean β (closedCube x s) (boundaryField β (closedCube x s) fun _ => 1) x ≤
          C_loc * √(criticalA s)) ∧
      (∀ (J : Site → Site → ℝ), IsCoupling 0 β J →
        ∀ (Λ B D : Finset Site) (g : Site → ℝ) (τ : Site → Bool),
          B ⊆ Λ → D ⊆ Λ → Disjoint B D →
          ∀ (L : ℕ), 1 ≤ L → (L : ℝ) ≤ cstar_sep * (firstExcessScale β δ : ℝ) →
            (∀ b₁ ∈ B, ∀ b₂ ∈ B, (supDist b₁ b₂ : ℝ) ≤ 2 * (L : ℝ)) →
            (∀ b ∈ B, ∀ d ∈ D, 1 * (L : ℝ) ≤ (supDist b d : ℝ)) →
            |logOdds (couplingLaw J Λ g : Measure _) B D τ| ≤ C_sep) ∧
      (∀ {V : Type} [Fintype V] [DecidableEq V] (F : FiniteGraph V) (ι : Site → Option V)
        (z₀ z₀' : Site) (vz vz' : V) (r_in : ℕ) (H_in : ℝ),
        H₀_A2 ≤ H_in → H_in ^ C₅ ≤ (r_in : ℝ) → (r_in : ℝ) ≤ c₀_A2 * (firstExcessScale β δ : ℝ) →
        Adjacent z₀ z₀' →
        IsHomogeneousInCube F ι β z₀ (C₂_raw * r_in) →
        ι z₀ = some vz → ι z₀' = some vz' →
        let ϱ : ℕ := ⌊(r_in : ℝ) * H_in ^ (-ε)⌋₊
        ∀ (η : Site → Site → ℝ),
          (∀ x y, 0 ≤ η x y) →
          (∀ x y, η x y ≠ 0 → x ∈ closedCube z₀ ϱ ∧ y ∈ closedCube z₀ ϱ) →
          (∑ x ∈ closedCube z₀ ϱ, ∑ y ∈ closedCube z₀ ϱ, η x y = 1) →
          let η₁ : Site → ℝ := fun x => ∑ y ∈ closedCube z₀ ϱ, η x y
          let η₂ : Site → ℝ := fun y => ∑ x ∈ closedCube z₀ ϱ, η x y
          (∑ x ∈ closedCube z₀ ϱ, ∑ y ∈ closedCube z₀ ϱ, η₁ x * η₁ y * criticalPair x y) ≤
            H_in ^ (1 : ℝ) * criticalA r_in →
          (∑ x ∈ closedCube z₀ ϱ, ∑ y ∈ closedCube z₀ ϱ, η₂ x * η₂ y * criticalPair x y) ≤
            H_in ^ (1 : ℝ) * criticalA r_in →
          ∀ (s g : V),
            (∀ x ∈ closedCube z₀ (2 * r_in), ι x ≠ some s ∧ ι x ≠ some g) →
            0 < signMatchProb F s g → signMatchProb F s g < 1 →
            let Δ_F (f : (V → Bool) → ℝ) : ℝ :=
              F.condMeanSign s g true f - F.condMeanSign s g false f
            let X_η : (V → Bool) → ℝ := fun σ =>
              ∑ x ∈ closedCube z₀ ϱ, ∑ y ∈ closedCube z₀ ϱ,
                η x y *
                  match ι x, ι y with
                  | some vx, some vy => spin (σ vx) * spin (σ vy)
                  | _, _ => 0
            Δ_F X_η ≤
              C_A2 * (criticalA r_in / bondNorm (r_in : ℝ)) *
                Δ_F (fun σ => spin (σ vz) * spin (σ vz')) +
              H_in ^ (-(5 : ℝ)) * criticalA r_in) := by
    filter_upwards [h.upstream.plus_state_exists, h.upstream.free_state_exists,
      h.upstream.plus_state_trans_inv, h.upstream.plus_trans_inv, h.upstream.pair_eq_free,
      h.upstream.truncPair_nonneg, h.upstream.firstExcess_atTop.eventually_ge_atTop (1 : ℝ),
      hinv_ev, hloc_ev, hsep_ev, hA2_ev] with β hp hf htr htp hpeq htnn hN1 hinv hloc hsep hA2β
    exact ⟨hp, hf, htr, htp, hpeq, htnn, by exact_mod_cast hN1, hinv,
      fun x s hs1 hs => (hloc.1 x s hs1 hs).2, hsep, hA2β⟩
  have hev_int := eventually_interval_of_nhdsWithin hev_all
  -- Large-`r_sub` threshold (OPAQUE existential so `whnf` never unfolds nested `max`!)
  let R_r'_hi : ℝ := ((C_E / c_W1) ^ p_exp * (2 / c_sh)) ^ (8 / γ_r)
  let R_r'_lo : ℝ := (2 * (C_W1 / c_E) ^ p_exp) ^ (2 / γ_r)
  let R_seg : ℝ := (2 * (200 : ℝ) ^ ((3 * η₀)⁻¹)) ^ ((1 - γ_r)⁻¹)
  obtain ⟨R_thresh, hRt_100, hRt_l0, hRt_2e1, hRt_R0, hRt_H1, hRt_20, hRt_4, hRt_8, hRt_W, hRt_U⟩ :
      ∃ R_thresh : ℝ,
        100 ≤ R_thresh ∧
        2 * (ℓ₀ : ℝ) / ϑ + 2 + (b₀ : ℝ) / ϑ ≤ R_thresh ∧
        (2 : ℝ) ^ (1 / ε₁) ≤ R_thresh ∧
        (2 * max (2 * H₁) (max (20 * (K_sh : ℝ) + 44) (20 * (C₂_A2 : ℝ) + 40))) ^ (ε₁⁻¹) ≤ R_thresh ∧
        H₁ ^ C₅ ≤ R_thresh ∧
        (20 : ℝ) ^ ((1 - ε₁ * ε)⁻¹) ≤ R_thresh ∧
        (4 : ℝ) ^ ((1 - γ_r)⁻¹) ≤ R_thresh ∧
        (8 : ℝ) ^ (((1 - γ_r) * (1 - 3 * η₀))⁻¹) ≤ R_thresh ∧
        max R_r'_hi (max R_r'_lo R_seg) ≤ R_thresh ∧
        (8 * √(K_A * C_A / criticalA 1) / c_U) ^ (4 / 3 : ℝ) ≤ R_thresh := by
    refine ⟨max 100
      (max (2 * (ℓ₀ : ℝ) / ϑ + 2 + (b₀ : ℝ) / ϑ)
        (max ((2 : ℝ) ^ (1 / ε₁))
          (max ((2 * max (2 * H₁) (max (20 * (K_sh : ℝ) + 44) (20 * (C₂_A2 : ℝ) + 40))) ^ (ε₁⁻¹))
            (max (H₁ ^ C₅)
              (max ((20 : ℝ) ^ ((1 - ε₁ * ε)⁻¹))
                (max ((4 : ℝ) ^ ((1 - γ_r)⁻¹))
                  (max ((8 : ℝ) ^ (((1 - γ_r) * (1 - 3 * η₀))⁻¹))
                    (max (max R_r'_hi (max R_r'_lo R_seg))
                      ((8 * √(K_A * C_A / criticalA 1) / c_U) ^ (4 / 3 : ℝ)))))))))),
      le_max_left _ _,
      (le_max_left _ _).trans (le_max_right _ _),
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))),
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))),
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))),
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans (le_max_right _ _))))))),
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))))),
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))))))⟩
  let N_thresh : ℝ := max (2 * R_thresh / c_sh + 4) (max (4 / c_sh) (4 * ((C₂_A2 : ℝ) + 25) / c₁_in))
  filter_upwards [hev_int, htherm_ev, h35_ev, hmag_ev, hW1_ev,
    h.upstream.firstExcess_atTop.eventually_ge_atTop N_thresh, self_mem_nhdsWithin]
    with β hβ_int htherm_β h35_β hmag_β hW1_β hN_large hβ_gt
  intro r t H u₀ hH_ge hu₀_pos hu₀_le u n z π hadm
  have hβ_gt' : criticalCoupling < β := hβ_gt
  have ht_pos : 0 < t := sub_pos.mpr hβ_gt'
  have hβ_nn : 0 ≤ β := criticalCoupling_nonneg'.trans hβ_gt'.le
  have hπ0 : ∀ i x, 0 ≤ π i x := fun i => (hadm.1 i).1
  have hπ1 : ∀ i, ∑ x ∈ closedCube (z i) (4 * r), π i x = 1 := fun i => (hadm.1 i).2.2.1
  -- Handle `n = 0` trivially:
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hzero : (fun σ : Site → Bool =>
        Real.exp (-(u * ∑ i : Fin 0, ∑ x ∈ closedCube (z i) (4 * r), π i x * spin (σ x)))) =
        fun _ => (1 : ℝ) := by funext σ; simp
    rw [hzero]
    unfold plusExpect
    rw [integral_const, probReal_univ, one_smul, Real.log_one]
    simp
  -- For `n ≥ 1`, verify all scale inequalities at `β`:
  set N := firstExcessScale β δ
  set r_sub := ⌊c_sh * (N : ℝ)⌋₊
  have hr_sub_ge_thresh : R_thresh ≤ (r_sub : ℝ) := by
    have h1 : 2 * R_thresh / c_sh + 4 ≤ (N : ℝ) := (le_max_left _ _).trans hN_large
    have h2 : 2 * R_thresh ≤ ((N : ℝ) - 4) * c_sh :=
      (div_le_iff₀ hc_sh_pos).mp (by linarith only [h1])
    have hfl := (Nat.lt_floor_add_one (c_sh * (N : ℝ))).le
    dsimp [r_sub]; linarith only [h2, hfl, hRt_100, hc_sh_pos]
  have hr_sub_100 : 100 ≤ (r_sub : ℝ) := hRt_100.trans hr_sub_ge_thresh
  have hr_sub1 : 1 ≤ r_sub := by
    have : (1 : ℝ) ≤ (r_sub : ℝ) := by linarith only [hr_sub_100]
    exact_mod_cast this
  have hr_sub_pos : (0 : ℝ) < (r_sub : ℝ) := Nat.cast_pos.mpr hr_sub1
  have hr_sub_le_N : r_sub ≤ N := by
    have h1 : (r_sub : ℝ) ≤ c_sh * (N : ℝ) := Nat.floor_le (by positivity)
    exact_mod_cast (h1.trans (mul_le_of_le_one_left (Nat.cast_nonneg N) (by linarith only [hc_sh_half])))
  -- Split on `m_lo ≤ (κ / 4) * √(criticalA r)` vs `(κ / 4) * √(criticalA r) < m_lo`:
  have hAr_pos : 0 < criticalA r := hA_pos r
  have hu_nn : 0 ≤ u := mul_nonneg hu₀_pos.le (Real.rpow_nonneg hAr_pos.le _)
  have hu₀_le_invC₃ : u₀ ≤ 1 / C₃ := hu₀_le.trans (min_le_left _ _)
  have hu₀_le_1 : u₀ ≤ 1 := hu₀_le_invC₃.trans ((div_le_one (by linarith only [hC₃])).mpr hC₃)
  have hu₀_C₃_half : C₃ * u₀ ≤ κ / 2 := by
    have h1 : u₀ ≤ κ / (2 * C₃) := hu₀_le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 := (le_div_iff₀ (by positivity : 0 < 2 * C₃)).mp h1; linarith only [h2]
  have hphi_pos := tiltPhi_pos_le_of_admissible hβ_nn hu₀_pos.le hC₃ (by linarith only [hH₁_100, hH_ge]) hAr_pos
    hβ_int.1.1 hβ_int.1.2.2.1 hβ_int.1.2.2.2.2.2.1 hadm
  have hbas_β := tilt_basic_and_lp_bounds hβ_nn hu_nn hβ_int.1.1 hβ_int.1.2.2.1 hπ0 hπ1
  let m_lo : ℝ := spontMag (β - δ' * t)
  by_cases hm_small : m_lo ≤ c_U * √(criticalA r)
  · -- Subcase 1: `m_lo ≤ (κ / 4) * √(criticalA r)` — direct from `tiltPhi (-u) ≤ tiltPhi u`!
    have hD_nn : tiltPhi β (-u) r z π ≤ tiltPhi β u r z π := by linarith only [hbas_β.2.2.2.1]
    have hu_sqrt : u * √(criticalA r) = u₀ := by
      dsimp [u]
      rw [Real.rpow_neg hAr_pos.le, ← Real.sqrt_eq_rpow]
      have hs : 0 < √(criticalA r) := Real.sqrt_pos.mpr hAr_pos
      field_simp [hs.ne']
    have h2m_le : 2 * (u * (n : ℝ) * m_lo) ≤ (κ / 2) * u₀ * (n : ℝ) := by
      calc 2 * (u * (n : ℝ) * m_lo)
          ≤ 2 * (u * (n : ℝ) * (c_U * √(criticalA r))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm_small (by positivity)) (by norm_num)
        _ = 2 * c_U * (u * √(criticalA r)) * (n : ℝ) := by ring
        _ = (κ / 2) * u₀ * (n : ℝ) := by rw [hu_sqrt]; dsimp [c_U]; ring
    have hC3_le : C₃ * u₀ ^ 2 * (n : ℝ) ≤ (κ / 2) * u₀ * (n : ℝ) := by
      have h1 : C₃ * u₀ ^ 2 * (n : ℝ) = (C₃ * u₀) * (u₀ * (n : ℝ)) := by ring
      have h2 : (κ / 2) * u₀ * (n : ℝ) = (κ / 2) * (u₀ * (n : ℝ)) := by ring
      have h3 := mul_le_mul_of_nonneg_right hu₀_C₃_half (by positivity : 0 ≤ u₀ * (n : ℝ))
      linarith only [h1, h2, h3]
    have hphi_eq : Real.log (plusExpect β (fun σ =>
        Real.exp (-(u * ∑ i : Fin n, ∑ x ∈ closedCube (z i) (4 * r), π i x * spin (σ x))))) =
        tiltPhi β (-u) r z π := by
      unfold tiltPhi tiltZ patchSpinSum
      congr 1; congr 1; funext σ; congr 1; ring
    rw [hphi_eq]
    have hgoal_rew : -(u * (n : ℝ) * (2 * m_lo - spontMag β)) + κ * u₀ * (n : ℝ) =
        u * (n : ℝ) * spontMag β + κ * u₀ * (n : ℝ) - 2 * (u * (n : ℝ) * m_lo) := by ring
    dsimp [m_lo] at hgoal_rew h2m_le ⊢
    linarith only [hD_nn, hphi_pos.1, h2m_le, hC3_le, hgoal_rew]
  · -- Subcase 2: `(κ / 4) * √(criticalA r) < m_lo`: choose `β' ∈ [β - (δ'/2) t, β]` via `(B.13)`,
    -- apply `lem_B_11_tilt_shell` + `lem_B_12_tilt_rays`, then `prop_B_7_of_lem_B_10_algebra`!
    push_neg at hm_small
    -- Scale comparisons for `r, r_sub, N`:
    have hr_sub_half_cN : (c_sh / 2) * (N : ℝ) ≤ (r_sub : ℝ) := by
      have h1 : 4 / c_sh ≤ (N : ℝ) := (le_max_left _ _).trans ((le_max_right _ _).trans hN_large)
      have h2 : 4 ≤ (N : ℝ) * c_sh := (div_le_iff₀ hc_sh_pos).mp h1
      have hfl := (Nat.lt_floor_add_one (c_sh * (N : ℝ))).le
      dsimp [r_sub]; linarith only [h2, hfl]
    have hr_sub_C₂ : (C₂_A2 + 20) * r_sub ≤ r := by
      have h1 : 4 * ((C₂_A2 : ℝ) + 25) / c₁_in ≤ (N : ℝ) :=
        (le_max_right _ _).trans ((le_max_right _ _).trans hN_large)
      have h2 : 4 * ((C₂_A2 : ℝ) + 25) ≤ (N : ℝ) * c₁_in := (div_le_iff₀ hc₁_in).mp h1
      have h3 : c_sh * ((C₂_A2 : ℝ) + 25) ≤ c₁_in := (le_div_iff₀ (by positivity)).mp hc_sh_c1
      have h4 : (r_sub : ℝ) ≤ c_sh * (N : ℝ) := Nat.floor_le (by positivity)
      have h5 : c₁_in * (N : ℝ) - 1 ≤ (r : ℝ) := by
        have hfl := (Nat.lt_floor_add_one (c₁_in * (N : ℝ))).le; dsimp [r]; linarith only [hfl]
      have h6 : (((C₂_A2 + 20) * r_sub : ℕ) : ℝ) ≤ (r : ℝ) := by
        have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
        have hC₂_nn : (0 : ℝ) ≤ (C₂_A2 : ℝ) := Nat.cast_nonneg C₂_A2
        push_cast; nlinarith only [h3, h4, h5, hr_sub_100, hN_nn, hC₂_nn]
      exact_mod_cast h6
    have h20r_sub : 20 * r_sub ≤ r := by nlinarith only [hr_sub_C₂]
    have hr1 : 1 ≤ r := by omega
    have hr_le_K : r ≤ K_sh * r_sub := by
      have h1 : (r : ℝ) ≤ c₁_in * (N : ℝ) := Nat.floor_le (by positivity)
      have h2 : (N : ℝ) ≤ (2 / c_sh) * (r_sub : ℝ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hc_sh_pos]; linarith only [hr_sub_half_cN]
      have h3 : (2 * c₁_in / c_sh : ℝ) ≤ (K_sh : ℝ) := by
        have : ⌈2 * c₁_in / c_sh⌉₊ ≤ K_sh := le_trans (Nat.le_succ _) (le_max_right _ _)
        exact (Nat.le_ceil _).trans (by exact_mod_cast this)
      have h4 : (r : ℝ) ≤ ((K_sh * r_sub : ℕ) : ℝ) := by
        push_cast
        calc (r : ℝ) ≤ c₁_in * ((2 / c_sh) * (r_sub : ℝ)) :=
              h1.trans (mul_le_mul_of_nonneg_left h2 hc₁_in.le)
          _ = (2 * c₁_in / c_sh) * (r_sub : ℝ) := by ring
          _ ≤ (K_sh : ℝ) * (r_sub : ℝ) := mul_le_mul_of_nonneg_right h3 hr_sub_pos.le
      exact_mod_cast h4
    have hN_le_L_rsub : (N : ℝ) ≤ L_comp * (r_sub : ℝ) := by
      have h1 : (N : ℝ) ≤ (2 / c_sh) * (r_sub : ℝ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hc_sh_pos]; linarith only [hr_sub_half_cN]
      have h2 : 2 / c_sh ≤ L_comp := (le_max_left _ _).trans (le_max_right _ _)
      exact h1.trans (mul_le_mul_of_nonneg_right h2 hr_sub_pos.le)
    have hr_le_L_rsub : (r : ℝ) ≤ L_comp * (r_sub : ℝ) := by
      have h1 : (r : ℝ) ≤ (2 * c₁_in / c_sh) * (r_sub : ℝ) := by
        have h1a : (r : ℝ) ≤ c₁_in * (N : ℝ) := Nat.floor_le (by positivity)
        have h1b : (N : ℝ) ≤ (2 / c_sh) * (r_sub : ℝ) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hc_sh_pos]; linarith only [hr_sub_half_cN]
        calc (r : ℝ) ≤ c₁_in * ((2 / c_sh) * (r_sub : ℝ)) :=
              h1a.trans (mul_le_mul_of_nonneg_left h1b hc₁_in.le)
          _ = (2 * c₁_in / c_sh) * (r_sub : ℝ) := by ring
      have h2 : 2 * c₁_in / c_sh ≤ L_comp :=
        (by linarith only : 2 * c₁_in / c_sh ≤ 2 * c₁_in / c_sh + 2).trans
          ((le_max_right _ _).trans (le_max_right _ _))
      exact h1.trans (mul_le_mul_of_nonneg_right h2 hr_sub_pos.le)
    have hA_rsub_le : criticalA r_sub ≤ K_A * criticalA r :=
      (hscale_comp r_sub r hr_sub1 (by omega) hr_le_L_rsub).1
    have hA_N_le : criticalA N ≤ K_A * criticalA r := by
      rcases le_total r N with hrN | hNr
      · exact hA_anti r N hr1 hrN
      · exact (hscale_comp N r (by omega) hNr
          (hr_le_L_rsub.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hr_sub_le_N) (by linarith only [hL_comp])))).1
    have hW_N_le : energyResponse N ≤ K_A * energyResponse r_sub :=
      (hscale_comp r_sub N hr_sub1 hr_sub_le_N hN_le_L_rsub).2.2.2.2
    have hmag_ub : spontMag β ≤ C_mag_r * √(criticalA r) := by
      have h1 : spontMag β ^ 2 ≤ C_mag * K_A * criticalA r := by
        calc spontMag β ^ 2 ≤ C_mag * criticalA N := hmag_β
          _ ≤ C_mag * (K_A * criticalA r) := mul_le_mul_of_nonneg_left hA_N_le hC_mag.le
          _ = C_mag * K_A * criticalA r := by ring
      have h2 := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_sq (h.upstream.mag_nonneg β hβ_gt'),
        Real.sqrt_mul (mul_nonneg hC_mag.le (by linarith only [hK_A]))] at h2
      exact h2
    -- Apply `(B.13)` (`exists_temp_small_response`) on `[β_lo, β]` where `β_lo = β - (δ' / 2) * t`:
    let β_lo : ℝ := β - (δ' / 2) * t
    have hβ_lo_gt : criticalCoupling < β_lo := by dsimp [β_lo, t]; nlinarith only [hδ'1, ht_pos]
    have hβ_lo_nn : 0 ≤ β_lo := criticalCoupling_nonneg'.trans hβ_lo_gt.le
    have hβ_lo_lt : β_lo < β := by dsimp [β_lo]; nlinarith only [hδ'0, ht_pos]
    have hplus_int : ∀ β' ∈ Icc β_lo β,
        Tendsto (fun M : ℕ => plusBoxLaw β' (cube M) 0) atTop (𝓝 (plusState β')) := fun β' hβ' =>
      (hβ_int.2 (δ' / 2) (by linarith only [hδ'1]) β' hβ').2.1
    have hη_pos : 0 < u₀ * (n : ℝ) := mul_pos hu₀_pos (Nat.cast_pos.mpr hn_pos)
    obtain ⟨hD_mono_all, β', hβ'_mem, hsum_edge, htsum_raw⟩ :=
      exists_temp_small_response hβ_lo_nn hβ_lo_lt hu_nn hη_pos hplus_int hπ0 hπ1
    have hβ'_all := hβ_int.2 (δ' / 2) (by linarith only [hδ'1]) β' hβ'_mem
    have hβ'_gt : criticalCoupling < β' := hβ'_all.1
    have hβ'_nn : 0 ≤ β' := criticalCoupling_nonneg'.trans hβ'_gt.le
    have hβ'_le : β' ≤ β := hβ'_mem.2
    have hβ'_mid : criticalCoupling + (β - criticalCoupling) / 2 ≤ β' := by
      have h1 := hβ'_mem.1; dsimp [β_lo, t] at h1; nlinarith only [h1, hδ'1, ht_pos]
    have hD_mono : tiltPhi β' u r z π - tiltPhi β' (-u) r z π ≤
        tiltPhi β u r z π - tiltPhi β (-u) r z π := hD_mono_all β' hβ'_mem
    -- Bound `∑' e, tiltEdgeDelta β' u r z π e ≤ C_resp * (u₀ / δ') * n / t`:
    have hu_sqrt : u * √(criticalA r) = u₀ := by
      dsimp [u]
      rw [Real.rpow_neg hAr_pos.le, ← Real.sqrt_eq_rpow]
      have hs : 0 < √(criticalA r) := Real.sqrt_pos.mpr hAr_pos
      field_simp [hs.ne']
    have hD_inf_ub : tiltPhi β u r z π - tiltPhi β (-u) r z π ≤ (2 * C_mag_r + 1) * u₀ * (n : ℝ) := by
      have hum : u * (n : ℝ) * spontMag β ≤ C_mag_r * u₀ * (n : ℝ) := by
        calc u * (n : ℝ) * spontMag β
            ≤ u * (n : ℝ) * (C_mag_r * √(criticalA r)) :=
              mul_le_mul_of_nonneg_left hmag_ub (by positivity)
          _ = C_mag_r * (u * √(criticalA r)) * (n : ℝ) := by ring
          _ = C_mag_r * u₀ * (n : ℝ) := by rw [hu_sqrt]
      have hC3_u : C₃ * u₀ ^ 2 * (n : ℝ) ≤ u₀ * (n : ℝ) := by
        have h1 : C₃ * u₀ ≤ 1 := by
          have := (le_div_iff₀ (by linarith only [hC₃] : 0 < C₃)).mp hu₀_le_invC₃; linarith only [this]
        have h2 : C₃ * u₀ ^ 2 * (n : ℝ) = (C₃ * u₀) * (u₀ * (n : ℝ)) := by ring
        have h3 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ u₀ * (n : ℝ))
        linarith only [h2, h3]
      linarith only [hphi_pos.1, hphi_pos.2, hum, hC3_u]
    have htsum_edge : ∑' e : Site × Fin 3, tiltEdgeDelta β' u r z π e ≤
        C_resp * (u₀ / δ') * (n : ℝ) / (β - criticalCoupling) := by
      have hdiff_eq : β - β_lo = (δ' / 2) * (β - criticalCoupling) := by dsimp [β_lo, t]; ring
      refine htsum_raw.trans ?_
      rw [hdiff_eq]
      have hnum : tiltPhi β u r z π - tiltPhi β (-u) r z π + u₀ * (n : ℝ) ≤
          (2 * C_mag_r + 2) * u₀ * (n : ℝ) := by linarith only [hD_inf_ub]
      calc (tiltPhi β u r z π - tiltPhi β (-u) r z π + u₀ * (n : ℝ)) / ((δ' / 2) * (β - criticalCoupling))
          ≤ ((2 * C_mag_r + 2) * u₀ * (n : ℝ)) / ((δ' / 2) * (β - criticalCoupling)) :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ = C_resp * (u₀ / δ') * (n : ℝ) / (β - criticalCoupling) := by
            dsimp [C_resp]; field_simp [hδ'0.ne', ht_pos.ne']; ring
    -- Lower bound `tiltU β' u r z π x ≥ c_U * √(criticalA r)` from `m_lo ≤ spontMag β'`:
    have hm_lo_le_β' : m_lo ≤ spontMag β' := by
      apply h.upstream.mag_monotone
      · show criticalCoupling < β - δ' * t; dsimp [t]; nlinarith only [hδ'1, ht_pos]
      · exact hβ'_gt
      · have h1 := hβ'_mem.1; dsimp [β_lo, t] at h1; nlinarith only [h1, hδ'0, ht_pos]
    have hbas_β' := tilt_basic_and_lp_bounds hβ'_nn hu_nn hβ'_all.2.1 hβ'_all.2.2.2.1 hπ0 hπ1
    have hU_lb : ∀ x : Site, c_U * √(criticalA r) ≤ tiltU β' u r z π x := fun x =>
      hm_small.le.trans (hm_lo_le_β'.trans (hbas_β'.1 x).2.2.2)
    -- Apply `lem_B_11_tilt_shell` at `β'`:
    have hN_le_N' : N ≤ firstExcessScale β' δ :=
      firstExcessScale_anti hβ'_nn hβ'_le hβ'_all.2.2.1 hβ_int.1.2.1 hβ'_all.2.2.2.2.2.2.2.1
    have hA_pow_32 : ∀ s : ℕ, 1 ≤ s → s ≤ r_sub →
        criticalA s / criticalA r_sub ≤ C_A * ((r_sub : ℝ) / (s : ℝ)) ^ (3 / 2 : ℝ) := by
      intro s hs1 hs_le
      have h1 := (hA_pow_all s r_sub hs1 hs_le).2
      have hge1 : (1 : ℝ) ≤ (r_sub : ℝ) / (s : ℝ) :=
        (one_le_div (Nat.cast_pos.mpr hs1)).mpr (Nat.cast_le.mpr hs_le)
      exact h1.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hge1 (by linarith only [hΔ2])) hC_A.le)
    have hr_sub_therm : (20 * (r_sub : ℝ)) ≤ cstar_therm * (N : ℝ) := by
      have h1 : (r_sub : ℝ) ≤ c_sh * (N : ℝ) := Nat.floor_le (by positivity)
      have h2 : c_sh * 25 ≤ cstar_therm := (le_div_iff₀ (by norm_num)).mp hc_sh_therm
      have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      nlinarith only [h1, h2, hN_nn, hc_sh_pos]
    have hB11 := lem_B_11_tilt_shell (C_A := max C_A K_A)
      criticalCoupling_nonneg' hβ'_gt.le hβ'_le hu₀_pos hC₃ hC_loc hC_therm hC_sep
      (lt_of_lt_of_le hC_A (le_max_left _ _)) (by linarith only [hK_A] : 0 < K_A) hℓ₀ hK_sh hϑ0 hϑ1
      (by linarith only [hRt_l0, hr_sub_ge_thresh, show 0 ≤ (b₀ : ℝ) / ϑ by positivity])
      hr_le_K h20r_sub hAr_pos hA_pos hA_rsub_le
      (fun s s' hs1 hss' => by
        have h1 : criticalA s' / criticalA s ≤ K_A :=
          (div_le_iff₀ (hA_pos s)).mpr (hA_anti s s' hs1 hss')
        have hge1 : (1 : ℝ) ≤ ((s' : ℝ) / (s : ℝ)) ^ (2 : ℝ) :=
          Real.one_le_rpow ((one_le_div (Nat.cast_pos.mpr hs1)).mpr (Nat.cast_le.mpr hss')) (by norm_num)
        exact h1.trans ((le_max_right C_A K_A).trans (le_mul_of_one_le_right (by positivity) hge1)))
      hβ'_all.2.1 hβ'_all.2.2.1 hβ_int.1.2.1 hβ_int.1.2.2.2.2.1
      (fun x => hβ'_all.2.2.2.2.2.2.2.2.2.1 x r_sub hr_sub1 (by
        have h1 : (r_sub : ℝ) ≤ c_sh * (N : ℝ) := Nat.floor_le (by positivity)
        have h2 : c_sh * 25 ≤ cstar_loc := (le_div_iff₀ (by norm_num)).mp hc_sh_loc
        have h3 : (N : ℝ) ≤ (firstExcessScale β' δ : ℝ) := by exact_mod_cast hN_le_N'
        have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
        nlinarith only [h1, h2, h3, hN_nn, hc_sh_pos, hcstar_loc]))
      (fun y J_lat hJ B_lat hB_sub g_lat τ =>
        hβ'_all.2.2.2.2.2.2.2.2.2.2.1 J_lat hJ (closedCube y (4 * r_sub - 1))
          B_lat (closedCube y (4 * r_sub - 1) \ openCube y (4 * r_sub - 1)) g_lat τ
          (hB_sub.trans (AppA1Local261GProof.closedCube_mono y (by omega)))
          Finset.sdiff_subset
          (Finset.disjoint_left.mpr fun w hwB hwD => by
            have hd := (mem_closedCube_iff_supDist y w r_sub).mp (hB_sub hwB)
            exact (Finset.mem_sdiff.mp hwD).2 ((mem_openCube_iff_supDist y w (by omega)).mpr (by omega)))
          r_sub hr_sub1
          (by
            have h1 : (r_sub : ℝ) ≤ c_sh * (N : ℝ) := Nat.floor_le (by positivity)
            have h2 : c_sh * 25 ≤ cstar_sep := (le_div_iff₀ (by norm_num)).mp hc_sh_sep
            have h3 : (N : ℝ) ≤ (firstExcessScale β' δ : ℝ) := by exact_mod_cast hN_le_N'
            have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
            nlinarith only [h1, h2, h3, hN_nn, hc_sh_pos, hcstar_sep])
          (fun b₁ hb₁ b₂ hb₂ => by
            have d1 := (mem_closedCube_iff_supDist y b₁ r_sub).mp (hB_sub hb₁)
            have d2 := (mem_closedCube_iff_supDist y b₂ r_sub).mp (hB_sub hb₂)
            have htri := supDist_triangle b₁ y b₂
            rw [supDist_symm y b₂] at htri
            have : supDist b₁ b₂ ≤ 2 * r_sub := by omega
            exact_mod_cast this)
          (fun b hb d hd => by
            have db := (mem_closedCube_iff_supDist y b r_sub).mp (hB_sub hb)
            have dd_not : ¬ supDist d y < 4 * r_sub - 1 := fun hlt =>
              (Finset.mem_sdiff.mp hd).2 ((mem_openCube_iff_supDist y d (by omega)).mpr hlt)
            have htri := supDist_triangle d b y
            rw [supDist_symm d b] at htri
            have : r_sub ≤ supDist b d := by omega
            rw [one_mul]; exact_mod_cast this))
      (C_lat := C_lat) rfl
      (fun b_in hb hlb => by
        have hstart : (b₀ : ℝ) / ϑ ≤ (r_sub : ℝ) := by
          have hpos : 0 ≤ 2 * (ℓ₀ : ℝ) / ϑ := by positivity
          linarith only [hRt_l0, hr_sub_ge_thresh, hpos]
        have hfloor : b₀ ≤ ⌊ϑ * (r_sub : ℝ)⌋₊ :=
          Nat.le_floor (by rw [mul_comm]; exact (div_le_iff₀ hϑ0).mp hstart)
        exact htherm_β β' b_in hβ'_gt hβ'_le (hfloor.trans hb)
          (by
            have h1 : ((2 * (ℓ₀ * b_in) : ℕ) : ℝ) ≤ 20 * (r_sub : ℝ) := by
              exact_mod_cast (by omega : 2 * (ℓ₀ * b_in) ≤ 20 * r_sub)
            linarith only [h1, hr_sub_therm]))
      hadm.1
      (fun i j hij => (mul_le_mul_of_nonneg_right (hH₁_100.trans hH_ge) (Nat.cast_nonneg r)).trans
        (hadm.2.2.1 i j hij))
    -- Apply `lem_B_12_tilt_rays` at `β'` with verbatim `LowTemp` Lemma 3.5 scales
    -- `r' = ⌊t^{-(3 - E)⁻¹ + α₀}⌋₊` and `s' = ⌊(r')^(1 - 3 η₀)⌋₊`:
    let r' : ℕ := ⌊t ^ (-(3 - E)⁻¹ + α₀)⌋₊
    let s' : ℕ := ⌊(r' : ℝ) ^ (1 - 3 * η₀)⌋₊
    have h1mγ_pos : 0 < 1 - γ_r := by linarith only [hγr_le]
    have h1m3η_pos : 0 < 1 - 3 * η₀ := by linarith only [hη₀_le, hγr_le]
    have hprod_pos : 0 < (1 - γ_r) * (1 - 3 * η₀) := mul_pos h1mγ_pos h1m3η_pos
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (hr_sub1.trans hr_sub_le_N)
    have hN_le_2rsub : (N : ℝ) ≤ (2 / c_sh) * (r_sub : ℝ) := by
      have h1 : 4 / c_sh ≤ (N : ℝ) := (le_max_left _ _).trans ((le_max_right _ _).trans hN_large)
      have h2 : 4 ≤ c_sh * (N : ℝ) := (div_le_iff₀ hc_sh_pos).mp h1 |> fun h' => by linarith only [h']
      have hfl := (Nat.lt_floor_add_one (c_sh * (N : ℝ))).le
      have h3 : (1 / 2 : ℝ) * (c_sh * (N : ℝ)) ≤ (r_sub : ℝ) := by dsimp [r_sub]; linarith only [h2, hfl]
      have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 / c_sh)
      have hcancel : (2 / c_sh) * ((1 / 2 : ℝ) * (c_sh * (N : ℝ))) = (N : ℝ) := by
        field_simp [hc_sh_pos.ne']
      linarith only [h4, hcancel]
    obtain ⟨hr'1, hr'_le, hr'_lo, hseg⟩ :=
      tilt_far_ray_scales hE2 hγr_pos hγr_le hη₀_pos hη₀_le hc_sh_pos hc_sh_half
        hc_W1 hC_W1 hc_bd hC_bd (h.critical.bondNorm_pos 1 le_rfl) ht_pos
        hr_sub1 hr_sub_le_N hN_le_2rsub
        (hbd_ratio 1 (N : ℝ) le_rfl hN_ge1).1 (hbd_ratio 1 (N : ℝ) le_rfl hN_ge1).2
        hW1_β.1 hW1_β.2.1 (hRt_4.trans hr_sub_ge_thresh)
        (((le_max_left _ _).trans hRt_W).trans hr_sub_ge_thresh)
        ((((le_max_left _ _).trans (le_max_right _ _)).trans hRt_W).trans hr_sub_ge_thresh)
        ((((le_max_right _ _).trans (le_max_right _ _)).trans hRt_W).trans hr_sub_ge_thresh)
    have hs'_pow_ge4 : 4 ≤ (r' : ℝ) ^ (1 - 3 * η₀) := by
      have h1 : (8 : ℝ) ^ (((1 - γ_r) * (1 - 3 * η₀))⁻¹) ≤ (r_sub : ℝ) := hRt_8.trans hr_sub_ge_thresh
      have h2 := Real.rpow_le_rpow (by positivity) h1 hprod_pos.le
      rw [← Real.rpow_mul (by norm_num), inv_mul_cancel₀ hprod_pos.ne', Real.rpow_one] at h2
      have hhalf : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 - 3 * η₀) := by
        calc (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (1 / 2 : ℝ) ^ (1 - 3 * η₀) :=
              Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith only [hη₀_pos])
      calc (4 : ℝ) = (1 / 2 : ℝ) * 8 := by norm_num
        _ ≤ (1 / 2 : ℝ) ^ (1 - 3 * η₀) * ((r_sub : ℝ) ^ (1 - γ_r)) ^ (1 - 3 * η₀) := by
            rw [← Real.rpow_mul hr_sub_pos.le]; exact mul_le_mul hhalf h2 (by norm_num) (by positivity)
        _ = ((1 / 2 : ℝ) * (r_sub : ℝ) ^ (1 - γ_r)) ^ (1 - 3 * η₀) :=
            (Real.mul_rpow (by norm_num) (by positivity)).symm
        _ ≤ (r' : ℝ) ^ (1 - 3 * η₀) := Real.rpow_le_rpow (by positivity) hr'_lo h1m3η_pos.le
    have hs'_lo : (1 / 2 : ℝ) * (r' : ℝ) ^ (1 - 3 * η₀) ≤ (s' : ℝ) := by
      have hfl := (Nat.lt_floor_add_one ((r' : ℝ) ^ (1 - 3 * η₀))).le
      dsimp only [s']; linarith only [hfl, hs'_pow_ge4]
    have hs'_le : (s' : ℝ) ≤ (r' : ℝ) ^ (1 - 3 * η₀) := Nat.floor_le (by positivity)
    have hs'1 : 1 ≤ s' := Nat.le_floor (by push_cast; linarith only [hs'_pow_ge4])
    -- Verify the remaining scale inequalities for `lem_B_12_tilt_rays`:
    have hr_sub_R₀_base : (2 : ℝ) ^ (1 / ε₁) ≤ (r_sub : ℝ) := hRt_2e1.trans hr_sub_ge_thresh
    have hR₀_large : max (2 * H₁) (max (20 * (K_sh : ℝ) + 44) (20 * (C₂_A2 : ℝ) + 40)) ≤
        (1 / 2 : ℝ) * (r_sub : ℝ) ^ ε₁ := by
      have h1 := hRt_R0.trans hr_sub_ge_thresh
      have h2 := Real.rpow_le_rpow (by positivity) h1 hε₁_pos.le
      rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hε₁_pos.ne', Real.rpow_one] at h2
      linarith only [h2]
    have hR₀_C₅ : ((r_sub : ℝ) ^ ε₁) ^ C₅ ≤ (r_sub : ℝ) := by
      rw [← Real.rpow_mul hr_sub_pos.le]
      calc (r_sub : ℝ) ^ (ε₁ * C₅) ≤ (r_sub : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith only [hr_sub_100]) (by linarith only [hε₁_C₅])
        _ = (r_sub : ℝ) := Real.rpow_one _
    have hH₁_C₅ : H₁ ^ C₅ ≤ (r_sub : ℝ) := hRt_H1.trans hr_sub_ge_thresh
    have hr_sub_b : 20 ≤ (r_sub : ℝ) * ((r_sub : ℝ) ^ ε₁) ^ (-ε) := by
      have h1 : (20 : ℝ) ^ ((1 - ε₁ * ε)⁻¹) ≤ (r_sub : ℝ) := hRt_20.trans hr_sub_ge_thresh
      have h1e_pos : 0 < 1 - ε₁ * ε := by
        have hε₁_le : ε₁ ≤ 1 / 2 := by
          dsimp [ε₁]; rw [div_le_iff₀ (by positivity)]; linarith only [hC₅]
        nlinarith only [hε₁_pos, hε₁_le, hε0, hε1]
      have h2 := Real.rpow_le_rpow (by positivity) h1 h1e_pos.le
      rw [← Real.rpow_mul (by norm_num), inv_mul_cancel₀ h1e_pos.ne', Real.rpow_one] at h2
      rw [← Real.rpow_mul hr_sub_pos.le]
      calc (20 : ℝ) ≤ (r_sub : ℝ) ^ (1 - ε₁ * ε) := h2
        _ = (r_sub : ℝ) ^ ((1 : ℝ) + ε₁ * (-ε)) := by congr 1; ring
        _ = (r_sub : ℝ) * (r_sub : ℝ) ^ (ε₁ * (-ε)) := by rw [Real.rpow_add hr_sub_pos, Real.rpow_one]
    have hr'_K20 : (r_sub : ℝ) ^ (6 : ℝ) ≤ (r' : ℝ) ^ (20 : ℝ) := by
      have h1 : (1 / 2 : ℝ) * (r_sub : ℝ) ^ (3 / 4 : ℝ) ≤ (r' : ℝ) :=
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by linarith only [hr_sub_100]) (by linarith only [hγr_le]))
          (by norm_num)).trans hr'_lo
      have h2 : ((1 / 2 : ℝ) * (r_sub : ℝ) ^ (3 / 4 : ℝ)) ^ (20 : ℝ) ≤ (r' : ℝ) ^ (20 : ℝ) :=
        Real.rpow_le_rpow (by positivity) h1 (by norm_num)
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hr_sub_pos.le] at h2
      have h20 : (1 / 2 : ℝ) ^ (20 : ℝ) = ((2 : ℝ) ^ 20)⁻¹ := by
        rw [one_div, Real.inv_rpow (by norm_num)]
        norm_num [Real.rpow_ofNat]
      rw [h20, show (3 / 4 : ℝ) * 20 = 15 by norm_num] at h2
      have h9 : (2 : ℝ) ^ 20 ≤ (r_sub : ℝ) ^ (9 : ℝ) := by
        have h100 : (2 : ℝ) ^ 20 ≤ (100 : ℝ) ^ (9 : ℝ) := by
          norm_num [Real.rpow_ofNat]
        exact h100.trans (Real.rpow_le_rpow (by norm_num) hr_sub_100 (by norm_num))
      have hmul : (r_sub : ℝ) ^ (6 : ℝ) ≤ ((2 : ℝ) ^ 20)⁻¹ * (r_sub : ℝ) ^ (15 : ℝ) := by
        rw [show (15 : ℝ) = 6 + 9 by norm_num, Real.rpow_add hr_sub_pos]
        have hm := mul_le_mul_of_nonneg_left h9 (by positivity : 0 ≤ ((2 : ℝ) ^ 20)⁻¹ * (r_sub : ℝ) ^ (6 : ℝ))
        have hcancel : ((2 : ℝ) ^ 20)⁻¹ * (r_sub : ℝ) ^ (6 : ℝ) * (2 : ℝ) ^ 20 = (r_sub : ℝ) ^ (6 : ℝ) := by
          field_simp
        linarith only [hm, hcancel]
      exact hmul.trans h2
    have hA_r_lb : (K_A * C_A * (r_sub : ℝ) ^ (3 / 2 : ℝ))⁻¹ * criticalA 1 ≤ criticalA r := by
      have h1 := hA_pow_32 1 le_rfl hr_sub1
      rw [Nat.cast_one, div_one] at h1
      have h2 : criticalA 1 ≤ C_A * (r_sub : ℝ) ^ (3 / 2 : ℝ) * criticalA r_sub :=
        (div_le_iff₀ (hA_pos r_sub)).mp h1
      have h3 : criticalA 1 ≤ (K_A * C_A * (r_sub : ℝ) ^ (3 / 2 : ℝ)) * criticalA r := by
        calc criticalA 1 ≤ C_A * (r_sub : ℝ) ^ (3 / 2 : ℝ) * (K_A * criticalA r) :=
              h2.trans (mul_le_mul_of_nonneg_left hA_rsub_le (by positivity))
          _ = _ := by ring
      rw [inv_mul_eq_div, div_le_iff₀ (by positivity)]
      linarith only [h3]
    have hW_t_rsub : (β - criticalCoupling)⁻¹ ≤ C_W_rsub * ((r_sub : ℝ) ^ 3 * bondNorm (r_sub : ℝ)) := by
      have h1 : c_W1 ≤ (β - criticalCoupling) * energyResponse N := hW1_β.1
      have h2 : (β - criticalCoupling)⁻¹ ≤ energyResponse N / c_W1 := by
        rw [inv_eq_one_div, div_le_div_iff₀ ht_pos hc_W1]; linarith only [h1]
      calc (β - criticalCoupling)⁻¹ ≤ (K_A * energyResponse r_sub) / c_W1 :=
            h2.trans (div_le_div_of_nonneg_right hW_N_le hc_W1.le)
        _ = C_W_rsub * ((r_sub : ℝ) ^ 3 * bondNorm (r_sub : ℝ)) := by
            dsimp [C_W_rsub, energyResponse]; ring
    have hbond_ub : bondNorm (r_sub : ℝ) ≤ C_d_rsub * (r_sub : ℝ) ^ (-E + η₀) := by
      have h1 := (hd_ratio 1 (r_sub : ℝ) le_rfl (by linarith only [hr_sub_100])).2
      rw [div_one] at h1
      have h2 := (div_le_iff₀ (h.critical.bondNorm_pos 1 le_rfl)).mp h1
      dsimp only [C_d_rsub]; linarith only [h2]
    have hU_far_lb : 2 * (r' : ℝ) ^ (-(2 : ℝ)) ≤ c_U * √(criticalA r) := by
      have hr'_ge : (1 / 2 : ℝ) * (r_sub : ℝ) ^ (3 / 4 : ℝ) ≤ (r' : ℝ) :=
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by linarith only [hr_sub_100]) (by linarith only [hγr_le]))
          (by norm_num)).trans hr'_lo
      have h1 : 2 * (r' : ℝ) ^ (-(2 : ℝ)) ≤ 8 * (r_sub : ℝ) ^ (-(3 / 2 : ℝ)) := by
        have hpow := Real.rpow_le_rpow_of_nonpos (by positivity) hr'_ge (by norm_num : -(2 : ℝ) ≤ 0)
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hr_sub_pos.le] at hpow
        have h2m : (1 / 2 : ℝ) ^ (-(2 : ℝ)) = 4 := by
          rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
          norm_num
        rw [h2m, show (3 / 4 : ℝ) * -(2 : ℝ) = -(3 / 2 : ℝ) by norm_num] at hpow
        linarith only [hpow]
      have h2 : √(criticalA 1 / (K_A * C_A)) * (r_sub : ℝ) ^ (-(3 / 4 : ℝ)) ≤ √(criticalA r) := by
        have hsq := Real.sqrt_le_sqrt hA_r_lb
        refine le_trans (le_of_eq ?_) hsq
        rw [Real.sqrt_mul (by positivity), Real.sqrt_inv,
          Real.sqrt_mul (mul_nonneg (by linarith only [hK_A]) hC_A.le), mul_inv,
          Real.sqrt_eq_rpow ((r_sub : ℝ) ^ (3 / 2 : ℝ)),
          ← Real.rpow_mul hr_sub_pos.le, ← Real.rpow_neg hr_sub_pos.le,
          Real.sqrt_div (hA_pos 1).le, show (3 / 2 : ℝ) * (1 / 2 : ℝ) = 3 / 4 by norm_num]
        ring
      have h3 : 8 * √(K_A * C_A / criticalA 1) / c_U ≤ (r_sub : ℝ) ^ (3 / 4 : ℝ) := by
        have ht := hRt_U.trans hr_sub_ge_thresh
        have h4 := Real.rpow_le_rpow (by positivity) ht (by norm_num : (0 : ℝ) ≤ 3 / 4)
        rw [← Real.rpow_mul (by positivity), show (4 / 3 : ℝ) * (3 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at h4
        exact h4
      have hsq_inv : √(K_A * C_A / criticalA 1) * √(criticalA 1 / (K_A * C_A)) = 1 := by
        rw [← Real.sqrt_mul (by positivity), div_mul_div_cancel₀ (hA_pos 1).ne',
          div_self (mul_pos (zero_lt_one.trans_le hK_A) hC_A).ne', Real.sqrt_one]
      have h4 : 8 * (r_sub : ℝ) ^ (-(3 / 2 : ℝ)) ≤ c_U * (√(criticalA 1 / (K_A * C_A)) * (r_sub : ℝ) ^ (-(3 / 4 : ℝ))) := by
        have hmul := mul_le_mul_of_nonneg_right h3
          (by positivity : 0 ≤ c_U * √(criticalA 1 / (K_A * C_A)) * (r_sub : ℝ) ^ (-(3 / 2 : ℝ)))
        have hl : (8 * √(K_A * C_A / criticalA 1) / c_U) *
            (c_U * √(criticalA 1 / (K_A * C_A)) * (r_sub : ℝ) ^ (-(3 / 2 : ℝ))) =
            8 * (r_sub : ℝ) ^ (-(3 / 2 : ℝ)) := by
          calc _ = 8 * (c_U / c_U) * (√(K_A * C_A / criticalA 1) * √(criticalA 1 / (K_A * C_A))) *
                (r_sub : ℝ) ^ (-(3 / 2 : ℝ)) := by ring
            _ = 8 * (r_sub : ℝ) ^ (-(3 / 2 : ℝ)) := by rw [div_self hc_U.ne', hsq_inv, mul_one, mul_one]
        have hr_eq : (r_sub : ℝ) ^ (3 / 4 : ℝ) *
            (c_U * √(criticalA 1 / (K_A * C_A)) * (r_sub : ℝ) ^ (-(3 / 2 : ℝ))) =
            c_U * (√(criticalA 1 / (K_A * C_A)) * (r_sub : ℝ) ^ (-(3 / 4 : ℝ))) := by
          calc _ = c_U * (√(criticalA 1 / (K_A * C_A)) *
                ((r_sub : ℝ) ^ (3 / 4 : ℝ) * (r_sub : ℝ) ^ (-(3 / 2 : ℝ)))) := by ring
            _ = _ := by rw [← Real.rpow_add hr_sub_pos]; norm_num
        linarith only [hmul, hl, hr_eq]
      exact h1.trans (h4.trans (mul_le_mul_of_nonneg_left h2 hc_U.le))
    have hB12 := lem_B_12_tilt_rays hβ'_nn hβ'_le hβ'_mid ht_pos hu₀_pos hu₀_le_1 hC₃ hC₄
      ha1 ha2 hδ'0 hC₂_2 hK_sh hE1 hc_U hC_A2 hC_35 hC₅ hH₀_A2 hC_mag_r hC_inv hK_A hC_crit hC_A
      hC_W_rsub hC_d_rsub hC_resp hε₁_pos hε₁_C₅ hε0 hε1 hε_a hγr_pos hγr_le hη₀_pos hη₀_le
      hγ_bound hε₂_bound hH₁_100 hH₁_A2 hH₁_cone hH₁_en hH_ge hr_sub1 hr_sub_C₂ hr_le_K
      hr_sub_R₀_base hR₀_large hR₀_C₅ hH₁_C₅ hr_sub_b
      (by
        have h1 : (r_sub : ℝ) ≤ c_sh * (N : ℝ) := Nat.floor_le (by positivity)
        have h2 : (N : ℝ) ≤ (firstExcessScale β' δ : ℝ) := by exact_mod_cast hN_le_N'
        have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
        nlinarith only [h1, h2, hN_nn, hc_sh_c0, hc₀_A2])
      hr'1 hr'_le hr'_lo hseg hs'1 hs'_le hs'_lo hr'_K20
      hA_pos hA_rsub_le hA_r_lb hA_pow_32 hcrit_pair hW_t_rsub
      (h.critical.bondNorm_pos _ (by exact_mod_cast hr_sub1)) hbond_ub hmag_ub
      hβ'_all.2.1 hβ_int.1.1 hβ'_all.2.2.2.1 hβ_int.1.2.2.1
      (fun u_s v_s z₀ => (hβ'_all.2.2.2.2.1 u_s v_s z₀).2)
      hβ_int.1.2.2.2.2.2.1
      (fun x y hxy => by
        have htr := (hβ_int.1.2.2.2.1 0 (y - x) x).2
        rw [zero_add, sub_add_cancel] at htr
        rw [htr]
        rw [supDist_symm x y] at hxy
        change r_sub ≤ supNorm (y - x) at hxy
        have hinv := hβ_int.1.2.2.2.2.2.2.2.1 r_sub (y - x) hr_sub1 hr_sub_le_N hxy
        have hpos : (0 : ℝ) < (supNorm (y - x) : ℝ) :=
          Nat.cast_pos.mpr (hr_sub1.trans hxy)
        refine hinv.trans ((div_le_iff₀ hpos).mpr ?_)
        calc C_inv * (r_sub : ℝ) * criticalA r_sub
            ≤ C_inv * (supNorm (y - x) : ℝ) * (K_A * criticalA r) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hxy) hC_inv.le)
                hA_rsub_le (hA_pos r_sub).le (by positivity)
          _ = _ := by ring)
      (fun y hy => by
        simpa only [Nat.cast_one] using
          hβ'_all.2.2.2.2.2.2.2.2.1 1 y le_rfl hβ'_all.2.2.2.2.2.2.2.1 hy)
      hadm hU_lb hsum_edge htsum_edge
      (fun F ι z₀ z₀' vz vz' r_in H_in hH0 hHC5 hrN hadj hHom =>
        hβ'_all.2.2.2.2.2.2.2.2.2.2.2 F ι z₀ z₀' vz vz' r_in H_in hH0 hHC5 hrN hadj
          (isHomogeneousInCube_mono hHom (AppA1Local261GProof.closedCube_mono z₀ (Nat.mul_le_mul_right r_in hC₂_raw_le))))
      h35_β hU_far_lb
    -- Combine `hB11` and `hB12` to get `∑_i ∑_x π_i(x) tiltW ≤ (κ / 2) * n * √(criticalA r)`:
    have hKu_bound : K_u * u₀ ≤ κ / 6 := by
      have h1 : u₀ ≤ κ / (6 * K_u) := hu₀_le.trans ((min_le_right _ _).trans (min_le_right _ _))
      have h2 := (le_div_iff₀ (by positivity : 0 < 6 * K_u)).mp h1; linarith only [h2]
    have hsum_w_le : (∑ i : Fin n, ∑ x ∈ closedCube (z i) (4 * r), π i x * tiltW β' u r z π x) ≤
        (κ / 2) * (n : ℝ) * √(criticalA r) := by
      have h1 := hB11.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hB12 (by positivity)))
      have htot : C₁_B11 * C₃ * u₀ + C₁_B11 * ϑ ^ 8 +
          C_ϑ_B11 * ((C₀_B12 * C₁_B12) / H₁ + (C₀_B12 * (C₂_B12 * H₁ ^ (3 * ε) + C₃_B12)) * (u₀ / δ')) ≤ κ / 2 := by
        have hku_eq : C₁_B11 * C₃ * u₀ +
            C_ϑ_B11 * ((C₀_B12 * (C₂_B12 * H₁ ^ (3 * ε) + C₃_B12)) * (u₀ / δ')) = K_u * u₀ := by
          dsimp [K_u]; ring
        linarith only [hϑ_term, hH₁_term, hKu_bound, hku_eq]
      have hmul := mul_le_mul_of_nonneg_right htot (by positivity : 0 ≤ √(criticalA r) * (n : ℝ))
      have hrew : (C₁_B11 * C₃ * u₀ + C₁_B11 * ϑ ^ 8 +
          C_ϑ_B11 * ((C₀_B12 * C₁_B12) / H₁ + (C₀_B12 * (C₂_B12 * H₁ ^ (3 * ε) + C₃_B12)) * (u₀ / δ'))) *
          (√(criticalA r) * (n : ℝ)) =
          (C₁_B11 * C₃ * u₀ + C₁_B11 * ϑ ^ 8) * √(criticalA r) * (n : ℝ) +
          C_ϑ_B11 * (((C₀_B12 * C₁_B12) / H₁ + (C₀_B12 * (C₂_B12 * H₁ ^ (3 * ε) + C₃_B12)) * (u₀ / δ')) *
            √(criticalA r) * (n : ℝ)) := by ring
      have hrew2 : (κ / 2) * (√(criticalA r) * (n : ℝ)) = (κ / 2) * (n : ℝ) * √(criticalA r) := by ring
      dsimp only [C₁_B11, C_ϑ_B11] at h1 hmul hrew
      linarith only [h1, hmul, hrew, hrew2]
    -- Finish by `AppBTiltCore.prop_B_7_of_lem_B_10_algebra`!
    have hE_eq : tiltExpect β' (-u) r z π (patchSpinSum r z π) =
        (∑ i : Fin n, ∑ x ∈ closedCube (z i) (4 * r), π i x * tiltU β' u r z π x) -
        (∑ i : Fin n, ∑ x ∈ closedCube (z i) (4 * r), π i x * tiltW β' u r z π x) := by
      have hlin : tiltExpect β' (-u) r z π (patchSpinSum r z π) =
          ∑ i : Fin n, ∑ x ∈ closedCube (z i) (4 * r), π i x * tiltV β' u r z π x := by
        unfold tiltV tiltExpect plusExpect
        simp_rw [← mul_div_assoc, ← Finset.sum_div]
        congr 1
        let μ : Measure (Site → Bool) := (plusState β' : Measure (Site → Bool))
        have hcont : Continuous (fun σ : Site → Bool => Real.exp (-u * patchSpinSum r z π σ)) :=
          Real.continuous_exp.comp (continuous_const.mul (continuous_patchSpinSum r z π))
        have hint : ∀ (i : Fin n) (x : Site), Integrable (fun σ : Site → Bool =>
            Real.exp (-u * patchSpinSum r z π σ) * (π i x * spin (σ x))) μ := by
          intro i x
          refine ⟨(hcont.mul (continuous_const.mul (continuous_spin_at x))).aestronglyMeasurable,
            HasFiniteIntegral.of_bounded (C := Real.exp (|(-u)| * (n : ℝ)) * |π i x|)
              (Eventually.of_forall fun σ => ?_)⟩
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul]
          have h1 : Real.exp (-u * patchSpinSum r z π σ) ≤ Real.exp (|(-u)| * (n : ℝ)) := by
            refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_patchSpinSum_le_card hπ0 hπ1 σ) (abs_nonneg _)
          have h2 : |spin (σ x)| ≤ 1 := by cases σ x <;> simp [spin]
          calc Real.exp (-u * patchSpinSum r z π σ) * (|π i x| * |spin (σ x)|)
              ≤ Real.exp (|(-u)| * (n : ℝ)) * (|π i x| * 1) :=
                mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)) (by positivity) (Real.exp_pos _).le
            _ = _ := by rw [mul_one]
        have hmul_sum : (fun σ : Site → Bool =>
            Real.exp (-u * patchSpinSum r z π σ) * patchSpinSum r z π σ) =
            fun σ => ∑ i : Fin n, ∑ x ∈ closedCube (z i) (4 * r),
              Real.exp (-u * patchSpinSum r z π σ) * (π i x * spin (σ x)) := by
          funext σ; unfold patchSpinSum; simp_rw [Finset.mul_sum]
        rw [hmul_sum, integral_finsetSum Finset.univ (fun i _ =>
          integrable_finsetSum (closedCube (z i) (4 * r)) fun x _ => hint i x)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum (closedCube (z i) (4 * r)) (fun x _ => hint i x)]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
        exact mul_left_comm _ _ _
      rw [hlin, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      unfold tiltW; ring
    have hU_sum_ge : (n : ℝ) * spontMag β' ≤
        ∑ i : Fin n, ∑ x ∈ closedCube (z i) (4 * r), π i x * tiltU β' u r z π x := by
      calc (n : ℝ) * spontMag β'
          = ∑ _i : Fin n, spontMag β' := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = ∑ i : Fin n, ∑ x ∈ closedCube (z i) (4 * r), π i x * spontMag β' := by
            refine Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, hπ1 i, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun x _ =>
            mul_le_mul_of_nonneg_left (hbas_β'.1 x).2.2.2 (hπ0 i x)
    have hu_eq : u = u₀ / √(criticalA r) := by
      dsimp [u]; rw [Real.rpow_neg hAr_pos.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
    have hphi_eq : Real.log (plusExpect β (fun σ =>
        Real.exp (-(u * ∑ i : Fin n, ∑ x ∈ closedCube (z i) (4 * r), π i x * spin (σ x))))) =
        tiltPhi β (-u) r z π := by
      unfold tiltPhi tiltZ patchSpinSum
      congr 1; congr 1; funext σ; congr 1; ring
    rw [hphi_eq]
    exact AppBTiltCore.prop_B_7_of_lem_B_10_algebra
      (mul_pos hu₀_pos (Real.rpow_pos_of_pos hAr_pos _)) hu₀_pos
      (Real.sqrt_pos.mpr hAr_pos) hC₃ hu_eq hm_lo_le_β' hD_mono hphi_pos.1
      hbas_β'.2.2.2.2.1 hbas_β'.2.2.2.2.2 hE_eq hU_sum_ge hsum_w_le hu₀_C₃_half

/-- **Theorem B.8 (`tilt:gap`, version 3):**
1-line assembly from `Stage1PublishedInputs`, `ThmA8`, `AppBPropB6Bridge.prop_B_6_cap_gap_discharged`,
and `prop_B_7_tilt_main`. -/
theorem theorem_B_8_of_A8_A2 {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ)
    (hOrder : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        c * criticalA (firstExcessScale β δ) ≤ spontMag β ^ 2 ∧
        spontMag β ^ 2 ≤ C * criticalA (firstExcessScale β δ))
    (hA2 : ThmA2JoinTwo δ)
    (hPosPred : AppAFull.HuangPositivePrediction)
    (hVisit : AppAFull.HuangVisitMoments)
    (hB2 : AppBFull.CapacityInputs δ) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 ∧
      ∀ (δ' : ℝ), 0 < δ' → δ' ≤ 1 / 2 →
        ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
          ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
            IsGoodTemp δ' β →
            ∀ x : Site, ⌊c₁ * (firstExcessScale β δ : ℝ)⌋₊ ≤ supNorm x →
              0 ≤ truncPair β 0 x ∧
              truncPair β 0 x ≤
                C * criticalA (firstExcessScale β δ) *
                  Real.exp (-(c * (supNorm x : ℝ) / (firstExcessScale β δ : ℝ))) :=
  TiltGapAssembly.tilt_gap_of_prop_B6_B7 h hOrder
    (AppBPropB6Bridge.prop_B_6_cap_gap_discharged h hPosPred hVisit hB2)
    (prop_B_7_tilt_main h hA2)

/-- **Theorem B.9 (`tilt:many`, version 3):**
2-line assembly from `theorem_B_8_of_A8_A2`, `prop_B_7_tilt_main`, and
`AppBTiltCore.thm_B_9_many_patches_fixed_c1`. -/
theorem theorem_B_9_of_A8_A2 {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ)
    (hOrder : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        c * criticalA (firstExcessScale β δ) ≤ spontMag β ^ 2 ∧
        spontMag β ^ 2 ≤ C * criticalA (firstExcessScale β δ))
    (hA2 : ThmA2JoinTwo δ)
    (hPosPred : AppAFull.HuangPositivePrediction)
    (hVisit : AppAFull.HuangVisitMoments)
    (hB2 : AppBFull.CapacityInputs δ) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 ∧
      ∀ (δ' a C₃ C₄ : ℝ), 0 < δ' → δ' ≤ 1 / 2 → 1 ≤ a → a < 2 → 1 ≤ C₃ → 1 ≤ C₄ →
        ∃ c u₀ : ℝ, 0 < c ∧ 0 < u₀ ∧
          ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
            spontMag β ≤ (11 / 10 : ℝ) * spontMag (β - δ' * (β - criticalCoupling)) →
            let r := ⌊c₁ * (firstExcessScale β δ : ℝ)⌋₊
            let u := u₀ * (criticalA r) ^ (-(1 / 2 : ℝ))
            ∀ (n : ℕ) (z : Fin n → Site) (π : Fin n → Site → ℝ),
              IsGrowthPatchFamily β r a C₃ C₄ z π →
              (plusState β : Measure (Site → Bool)).real
                {σ : Site → Bool | patchSpinSum r z π σ ≤ (1 / 2 : ℝ) * (n : ℝ) * spontMag β} ≤
                Real.exp (-(c * (n : ℝ))) ∧
              (∫ σ : Site → Bool, Real.exp (-(u * patchSpinSum r z π σ))
                ∂(plusState β : Measure (Site → Bool))) ≤ Real.exp (-(c * (n : ℝ))) := by
  obtain ⟨c₁, hc₁0, hc₁1, hB8⟩ := theorem_B_8_of_A8_A2 h hOrder hA2 hPosPred hVisit hB2
  exact AppBTiltCore.thm_B_9_many_patches_fixed_c1 h hOrder hc₁0 hc₁1 hB8
    (prop_B_7_tilt_main h hA2)

end IsingOrderedGap
