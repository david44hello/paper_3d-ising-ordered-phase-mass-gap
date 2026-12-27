-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Earlier material and modification notices are listed in NOTICE.
module

public import IsingOrderedGap.Defs.Core
public import IsingOrderedGap.Defs.Inputs

/-!
# Derivation of full-range inverse-distance decay from single-scale `LowTemp` Lemma 3.1

Version 3 uses `LowTemp` Lemma 3.1 (`T_β(0, y) ≤ C r₀ A_{r₀} / |y|` for `|y| ≥ r₀`) at a
fixed macroscopic comparison scale `r₀ = ⌊c₀ N(β, δ)⌋₊` (Appendices A.2 and B.3). Here we derive
the uniform intermediate-scale bound for all `1 ≤ r ≤ N(β, δ)` and all `|y| ≥ r` directly from:
1. the single-scale cited `LowTemp` Lemma 3.1 estimate at `r₀ = ⌊c₀ N(β, δ)⌋₊`,
2. the critical power bounds (`1 < p_- < 2 Δ < p_+ < 3/2`), and
3. the near-critical pair upper bound `G_β(0, y) ≤ C A_{min(|y|, N)}`.
-/

@[expose] public section

open Filter Topology

namespace IsingOrderedGap

/-- Full-range inverse-distance decay `T_β(0, y) ≤ C r A_r / |y|` for all `1 ≤ r ≤ N(β, δ)` and
all `|y| ≥ r`, proved from the single-scale cited `LowTemp` Lemma 3.1 estimate, critical power
bounds, and the near-critical pair upper bound. -/
theorem lowtemp_decay_inv_dist_of_single_scale {Δ δ : ℝ}
    (hdelta_gt : (1 / 2 : ℝ) < Δ)
    (hdelta_lt : Δ < (3 / 4 : ℝ))
    (hA_pos : ∀ r : ℕ, 0 < criticalA r)
    (hpair_bounds :
      ∀ pMinus pPlus : ℝ, 1 < pMinus → pMinus < 2 * Δ → 2 * Δ < pPlus → pPlus < 3 / 2 →
        ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
          (∀ x : Site, x ≠ 0 →
            c * criticalA (supNorm x) ≤ criticalPair 0 x ∧
            criticalPair 0 x ≤ C * criticalA (supNorm x)) ∧
          (∀ r r' : ℕ, 1 ≤ r → r ≤ r' →
            c * ((r' : ℝ) / (r : ℝ)) ^ pMinus ≤ criticalA r / criticalA r' ∧
            criticalA r / criticalA r' ≤ C * ((r' : ℝ) / (r : ℝ)) ^ pPlus))
    (hN_top : Tendsto (fun β : ℝ => (firstExcessScale β δ : ℝ)) (𝓝[>] criticalCoupling) atTop)
    (hnear : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, ∀ x : Site, x ≠ 0 →
        c * criticalA (supNorm x) ≤ plusPair β 0 x ∧
        plusPair β 0 x ≤ C * criticalA (min (supNorm x) (firstExcessScale β δ)))
    (hsingle : LowTempSingleScaleInvDist δ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, ∀ (r : ℕ) (y : Site),
        1 ≤ r → r ≤ firstExcessScale β δ → r ≤ supNorm y →
        truncPair β 0 y ≤ C * (r : ℝ) * criticalA r / (supNorm y : ℝ) := by
  let pMinus : ℝ := (1 + 2 * Δ) / 2
  let pPlus : ℝ := (2 * Δ + 3 / 2) / 2
  have hpM_gt : 1 < pMinus := by dsimp [pMinus]; linarith
  have hpM_lt : pMinus < 2 * Δ := by dsimp [pMinus]; linarith
  have hpP_gt : 2 * Δ < pPlus := by dsimp [pPlus]; linarith
  have hpP_lt : pPlus < 3 / 2 := by dsimp [pPlus]; linarith
  obtain ⟨cA, CA, hcA, hCA, _, hA_pow⟩ := hpair_bounds pMinus pPlus hpM_gt hpM_lt hpP_gt hpP_lt
  obtain ⟨_, C_near, _, hC_near, hnear_ev⟩ := hnear
  obtain ⟨c₀, C₁, hc₀_pos, hc₀_le, hC₁_pos, hsingle_ev⟩ := hsingle
  -- Because `pMinus > 1`, `r ↦ r * A_r` is almost decreasing: `r' * A_{r'} ≤ cA⁻¹ * r * A_r`.
  have hrA_dec : ∀ r r' : ℕ, 1 ≤ r → r ≤ r' →
      (r' : ℝ) * criticalA r' ≤ cA⁻¹ * ((r : ℝ) * criticalA r) := by
    intro r r' hr hrr'
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have hAr' : 0 < criticalA r' := hA_pos r'
    have hratio_ge : (1 : ℝ) ≤ (r' : ℝ) / (r : ℝ) := by
      rw [one_le_div hr_pos]
      exact_mod_cast hrr'
    have hpow_ge : (r' : ℝ) / (r : ℝ) ≤ ((r' : ℝ) / (r : ℝ)) ^ pMinus := by
      simpa using Real.rpow_le_rpow_of_exponent_le hratio_ge hpM_gt.le
    have hlo := (hA_pow r r' hr hrr').1
    have h1 : cA * ((r' : ℝ) / (r : ℝ)) ≤ criticalA r / criticalA r' :=
      (mul_le_mul_of_nonneg_left hpow_ge hcA.le).trans hlo
    have h2 : cA * ((r' : ℝ) * criticalA r') ≤ (r : ℝ) * criticalA r := by
      have hmul := mul_le_mul_of_nonneg_right h1 hAr'.le
      rw [div_mul_cancel₀ _ hAr'.ne'] at hmul
      have hmul2 := mul_le_mul_of_nonneg_right hmul hr_pos.le
      have hEq : cA * ((r' : ℝ) / (r : ℝ)) * criticalA r' * (r : ℝ) =
          cA * ((r' : ℝ) * criticalA r') := by
        field_simp [hr_pos.ne']
      linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hcA.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hcA.ne', one_mul] at h3
  -- Combine constants across both regimes `|y| ≥ r₀` and `r ≤ |y| < r₀`.
  let C_hi : ℝ := max (cA⁻¹) (CA * (2 / c₀) ^ pPlus)
  have hC_hi_pos : 0 < C_hi := lt_of_lt_of_le (inv_pos.mpr hcA) (le_max_left _ _)
  let C_tot : ℝ := max (C₁ * C_hi) (C_near * cA⁻¹)
  have hC_tot_pos : 0 < C_tot := lt_of_lt_of_le (mul_pos hC₁_pos hC_hi_pos) (le_max_left _ _)
  refine ⟨C_tot, hC_tot_pos, ?_⟩
  have hN_large : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, 2 / c₀ ≤ (firstExcessScale β δ : ℝ) :=
    hN_top.eventually (Filter.eventually_ge_atTop (2 / c₀))
  filter_upwards [hsingle_ev, hnear_ev, hN_large] with β hβ_single hβ_near hN_ge
  let N : ℕ := firstExcessScale β δ
  let r₀ : ℕ := ⌊c₀ * (N : ℝ)⌋₊
  have hcN_ge_two : (2 : ℝ) ≤ c₀ * (N : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hN_ge hc₀_pos.le
    have hEq : c₀ * (2 / c₀) = 2 := by field_simp [hc₀_pos.ne']
    linarith
  have hr₀_ge_one : 1 ≤ r₀ := by
    dsimp [r₀]
    have h2 : 2 ≤ ⌊c₀ * (N : ℝ)⌋₊ := Nat.le_floor (by exact_mod_cast hcN_ge_two)
    omega
  have hr₀_le_N : r₀ ≤ N := by
    dsimp [r₀]
    refine Nat.floor_le_of_le ?_
    have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    nlinarith
  have hr₀_ge_half : c₀ * (N : ℝ) / 2 ≤ (r₀ : ℝ) := by
    have hlt : c₀ * (N : ℝ) - 1 < (r₀ : ℝ) := Nat.sub_one_lt_floor (c₀ * (N : ℝ))
    linarith
  intro r y hr hrN hry
  have hy_pos_nat : 1 ≤ supNorm y := hr.trans hry
  have hy_pos : (0 : ℝ) < (supNorm y : ℝ) := by exact_mod_cast (by omega : 0 < supNorm y)
  by_cases hy_ge : r₀ ≤ supNorm y
  · -- Regime 1: `|y| ≥ r₀`. Apply single-scale `LowTemp` Lemma 3.1 and compare `r₀ A_{r₀}` to `r A_r`.
    have hstep1 : truncPair β 0 y ≤ C₁ * (r₀ : ℝ) * criticalA r₀ / (supNorm y : ℝ) :=
      hβ_single y hy_ge
    have hr₀A_le : (r₀ : ℝ) * criticalA r₀ ≤ C_hi * ((r : ℝ) * criticalA r) := by
      by_cases hrr₀ : r ≤ r₀
      · exact (hrA_dec r r₀ hr hrr₀).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (mul_nonneg (Nat.cast_nonneg r) (hA_pos r).le))
      · push Not at hrr₀
        have hr₀_le_r : r₀ ≤ r := hrr₀.le
        have hr₀_pos : (0 : ℝ) < (r₀ : ℝ) := by exact_mod_cast (by omega : 0 < r₀)
        have hAr_pos : 0 < criticalA r := hA_pos r
        have hA_hi := (hA_pow r₀ r hr₀_ge_one hr₀_le_r).2
        have hratio_le : (r : ℝ) / (r₀ : ℝ) ≤ 2 / c₀ := by
          rw [div_le_div_iff₀ hr₀_pos hc₀_pos]
          have hrN_real : (r : ℝ) ≤ (N : ℝ) := by exact_mod_cast hrN
          nlinarith
        have hpow_le : ((r : ℝ) / (r₀ : ℝ)) ^ pPlus ≤ (2 / c₀) ^ pPlus :=
          Real.rpow_le_rpow (div_nonneg (Nat.cast_nonneg r) hr₀_pos.le) hratio_le (by linarith)
        have hAr₀_le : criticalA r₀ ≤ CA * (2 / c₀) ^ pPlus * criticalA r := by
          have h1 : criticalA r₀ / criticalA r ≤ CA * (2 / c₀) ^ pPlus :=
            hA_hi.trans (mul_le_mul_of_nonneg_left hpow_le hCA.le)
          exact (div_le_iff₀ hAr_pos).mp h1
        have hr₀_le_r_real : (r₀ : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr₀_le_r
        calc (r₀ : ℝ) * criticalA r₀
            ≤ (r : ℝ) * (CA * (2 / c₀) ^ pPlus * criticalA r) :=
              mul_le_mul hr₀_le_r_real hAr₀_le (hA_pos r₀).le (Nat.cast_nonneg r)
          _ = (CA * (2 / c₀) ^ pPlus) * ((r : ℝ) * criticalA r) := by ring
          _ ≤ C_hi * ((r : ℝ) * criticalA r) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _)
                (mul_nonneg (Nat.cast_nonneg r) (hA_pos r).le)
    calc truncPair β 0 y
        ≤ C₁ * ((r₀ : ℝ) * criticalA r₀) / (supNorm y : ℝ) := by
          simpa [mul_assoc] using hstep1
      _ ≤ C₁ * (C_hi * ((r : ℝ) * criticalA r)) / (supNorm y : ℝ) := by
          gcongr
      _ = (C₁ * C_hi) * (r : ℝ) * criticalA r / (supNorm y : ℝ) := by ring
      _ ≤ C_tot * (r : ℝ) * criticalA r / (supNorm y : ℝ) := by
          have hnn : 0 ≤ (r : ℝ) * criticalA r / (supNorm y : ℝ) := by
            exact div_nonneg (mul_nonneg (Nat.cast_nonneg r) (hA_pos r).le) hy_pos.le
          have hle : C₁ * C_hi ≤ C_tot := le_max_left _ _
          have hmul := mul_le_mul_of_nonneg_right hle hnn
          simpa [mul_div_assoc, mul_assoc] using hmul
  · -- Regime 2: `r ≤ |y| < r₀ ≤ N`. Use `T_β(0, y) ≤ G_β(0, y) ≤ C_near A_{|y|}` and `hrA_dec`.
    push Not at hy_ge
    have hy_ne : y ≠ 0 := by
      intro h0
      rw [h0] at hy_pos_nat
      have hzero : supNorm (0 : Site) = 0 := by simp [supNorm]
      omega
    have hmin_eq : min (supNorm y) N = supNorm y := min_eq_left (hy_ge.le.trans hr₀_le_N)
    have hG_le : plusPair β 0 y ≤ C_near * criticalA (supNorm y) := by
      have h := (hβ_near y hy_ne).2
      simpa [N, hmin_eq] using h
    have hT_le : truncPair β 0 y ≤ plusPair β 0 y := by
      unfold truncPair
      nlinarith [sq_nonneg (spontMag β)]
    have hyA_le : (supNorm y : ℝ) * criticalA (supNorm y) ≤ cA⁻¹ * ((r : ℝ) * criticalA r) :=
      hrA_dec r (supNorm y) hr hry
    have hAy_le : criticalA (supNorm y) ≤ cA⁻¹ * ((r : ℝ) * criticalA r) / (supNorm y : ℝ) := by
      rw [le_div_iff₀ hy_pos]
      linarith
    calc truncPair β 0 y
        ≤ C_near * criticalA (supNorm y) := hT_le.trans hG_le
      _ ≤ C_near * (cA⁻¹ * ((r : ℝ) * criticalA r) / (supNorm y : ℝ)) :=
          mul_le_mul_of_nonneg_left hAy_le hC_near.le
      _ = (C_near * cA⁻¹) * (r : ℝ) * criticalA r / (supNorm y : ℝ) := by ring
      _ ≤ C_tot * (r : ℝ) * criticalA r / (supNorm y : ℝ) := by
          have hnn : 0 ≤ (r : ℝ) * criticalA r / (supNorm y : ℝ) :=
            div_nonneg (mul_nonneg (Nat.cast_nonneg r) (hA_pos r).le) hy_pos.le
          have hle : C_near * cA⁻¹ ≤ C_tot := le_max_right _ _
          have hmul := mul_le_mul_of_nonneg_right hle hnn
          simpa [mul_div_assoc, mul_assoc] using hmul

/-- Convenience dot-projection deriving full-range inverse-distance decay from
`Stage1PublishedInputs.upstream.lowtemp_decay_single_scale`. -/
theorem Stage1PublishedInputs.lowtemp_decay_inv_dist {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, ∀ (r : ℕ) (y : Site),
        1 ≤ r → r ≤ firstExcessScale β δ → r ≤ supNorm y →
        truncPair β 0 y ≤ C * (r : ℝ) * criticalA r / (supNorm y : ℝ) :=
  lowtemp_decay_inv_dist_of_single_scale h.critical.delta_gt h.critical.delta_lt
    h.critical.criticalA_pos h.critical.critical_pair_bounds
    h.upstream.firstExcess_atTop h.upstream.pair_near_critical
    h.upstream.lowtemp_decay_single_scale

end IsingOrderedGap
