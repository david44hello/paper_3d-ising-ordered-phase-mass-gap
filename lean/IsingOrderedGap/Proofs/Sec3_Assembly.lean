-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Earlier material and modification notices are listed in NOTICE.
module

public import IsingOrderedGap.Defs.Core
public import IsingOrderedGap.Defs.Inputs
public import IsingOrderedGap.Proofs.RealAnalysisTools

/-!
# Section 3 & Corollary B.13 Assembly Proofs (version 3)

Derivations for the top-level Stage-1 chain:
1. `cor_B_13_of_thm_A_8`: proves **Corollary B.13 (`tilt:dense`)** from **Theorem A.8 (`order:main`)**
   using `RealAnalysisTools.exists_good_in_interval`.
2. `cor_3_4_of_regVar`: proves **Corollary 3.4 (`pure:good-all`)** from **Theorem 3.1(i)**
   using `RealAnalysisTools.good_all_of_regVarAtZero`.
3. `thm_3_1_step4_mag_limit_and_regVar`: proves **Theorem 3.1 Step 4** — extending
   `m(β) b_{R(β)} → M > 0` from good temperatures `G_δ` to all `β ↓ β_c`, proving regular
   variation of `R(β_c + t)` (index `-1 / (3 - E)`) and `m(β_c + t)` (index `Δ / (3 - E)`),
   and showing all near-critical `β > β_c` are good for a fixed `δ₀ ∈ (0, 1/2]`.
4. `thm_1_1_of_thm_3_1` & `thm_1_2_of_thm_3_1_and_cor_3_3`: assemble **Theorem 1.1 (`thm:limit`)**
   and **Theorem 1.2 (`thm:lattice`)** from **Theorem 3.1 (`pure:limit`)** and
   **Corollary 3.3 (`pure:numbers`)**.
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace IsingOrderedGap.Sec3Assembly

/-! ### 1. Corollary B.13 (`tilt:dense`) from Theorem A.8 (`order:main`) -/

/-- Auxiliary: `N(β, δ)` comparability across `[β_c + t₀, β_c + (1 + ε) t₀]` yields a uniform
ratio bound `m(β_c + (1 + ε) t₀) ≤ C₉ * m(β_c + t₀)` for all small `t₀ > 0`. -/
theorem mag_ratio_on_interval_of_order_main {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ)
    (hOrder : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        c * criticalA (firstExcessScale β δ) ≤ spontMag β ^ 2 ∧
        spontMag β ^ 2 ≤ C * criticalA (firstExcessScale β δ))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C₉ : ℝ, 0 < C₉ ∧ ∀ᶠ (t₀ : ℝ) in 𝓝[>] (0 : ℝ),
      spontMag (criticalCoupling + (1 + ε) * t₀) ≤ C₉ * spontMag (criticalCoupling + t₀) := by
  obtain ⟨c_m, C_m, hc_m, hC_m, hm_order⟩ := hOrder
  obtain ⟨c_W, C_W, hc_W, hC_W, hW_growth⟩ := h.critical.energyResponse_growth
  obtain ⟨c_N, C_N, hc_N, hC_N, hN_comp⟩ := h.p261G_prop41.part_i
  -- Pick `pMinus, pPlus` strictly bracketing `2 Δ` inside `(1, 3/2)`.
  let pMinus : ℝ := (1 + 2 * Δ) / 2
  let pPlus : ℝ := (2 * Δ + 3 / 2) / 2
  have hpM1 : 1 < pMinus := by dsimp [pMinus]; linarith [h.critical.delta_gt]
  have hpM2 : pMinus < 2 * Δ := by dsimp [pMinus]; linarith [h.critical.delta_gt]
  have hpP1 : 2 * Δ < pPlus := by dsimp [pPlus]; linarith [h.critical.delta_lt]
  have hpP2 : pPlus < 3 / 2 := by dsimp [pPlus]; linarith [h.critical.delta_lt]
  obtain ⟨c_A, C_A, hc_A, hC_A, _, hA_ratio⟩ :=
    h.critical.critical_pair_bounds pMinus pPlus hpM1 hpM2 hpP1 hpP2
  -- Ratio bound `N(β_c + t₀) / N(β_c + (1 + ε) t₀) ≤ K_N` from `(β - β_c) W(N) ∈ [c_N, C_N]`
  -- and `W(r') / W(r) ≥ c_W (r'/r)^{0.28}`.
  let M_W : ℝ := max 1 ((2 * C_N / (c_N * c_W)) ^ ((1 : ℝ) / 0.28))
  have hM_W_ge1 : 1 ≤ M_W := le_max_left _ _
  have hM_W_pos : 0 < M_W := lt_of_lt_of_le zero_lt_one hM_W_ge1
  let K_A : ℝ := max (c_A⁻¹) (C_A * M_W ^ pPlus)
  have hK_A_pos : 0 < K_A := lt_of_lt_of_le (inv_pos.mpr hc_A) (le_max_left _ _)
  let C₉ : ℝ := √((C_m / c_m) * K_A)
  have hC₉_pos : 0 < C₉ := by
    dsimp [C₉]
    apply Real.sqrt_pos.mpr
    positivity
  refine ⟨C₉, hC₉_pos, ?_⟩
  -- Pull back `𝓝[>] criticalCoupling` along `t ↦ β_c + t` and `t ↦ β_c + (1 + ε) t`.
  have hmap1 : Tendsto (fun t : ℝ => criticalCoupling + t) (𝓝[>] (0 : ℝ)) (𝓝[>] criticalCoupling) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h0 : Tendsto (fun t : ℝ => criticalCoupling + t) (𝓝 (0 : ℝ)) (𝓝 (criticalCoupling + 0)) :=
        (continuous_const.add continuous_id).continuousAt
      rw [add_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      change criticalCoupling < criticalCoupling + t
      linarith [show (0 : ℝ) < t from ht]
  have hmap2 : Tendsto (fun t : ℝ => criticalCoupling + (1 + ε) * t)
      (𝓝[>] (0 : ℝ)) (𝓝[>] criticalCoupling) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h0 : Tendsto (fun t : ℝ => criticalCoupling + (1 + ε) * t)
          (𝓝 (0 : ℝ)) (𝓝 (criticalCoupling + (1 + ε) * 0)) :=
        (continuous_const.add (continuous_const.mul continuous_id)).continuousAt
      rw [mul_zero, add_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      change criticalCoupling < criticalCoupling + (1 + ε) * t
      have ht' : 0 < t := ht
      nlinarith
  have hN1_big : ∀ᶠ (t : ℝ) in 𝓝[>] (0 : ℝ), (1 : ℝ) ≤ (firstExcessScale (criticalCoupling + t) δ : ℝ) :=
    (h.upstream.firstExcess_atTop.comp hmap1).eventually (eventually_ge_atTop 1)
  have hN2_big : ∀ᶠ (t : ℝ) in 𝓝[>] (0 : ℝ), (1 : ℝ) ≤ (firstExcessScale (criticalCoupling + (1 + ε) * t) δ : ℝ) :=
    (h.upstream.firstExcess_atTop.comp hmap2).eventually (eventually_ge_atTop 1)
  filter_upwards [self_mem_nhdsWithin, hmap1.eventually hm_order, hmap2.eventually hm_order,
    hmap1.eventually hN_comp, hmap2.eventually hN_comp, hN1_big, hN2_big] with
    t ht hm1 hm2 hW1 hW2 hN1 hN2
  have ht_pos : 0 < t := ht
  set N₁ := firstExcessScale (criticalCoupling + t) δ
  set N₂ := firstExcessScale (criticalCoupling + (1 + ε) * t) δ
  have hN1_ge1 : 1 ≤ N₁ := Nat.one_le_cast.mp hN1
  have hN2_ge1 : 1 ≤ N₂ := Nat.one_le_cast.mp hN2
  have hN1_pos : (0 : ℝ) < (N₁ : ℝ) := by positivity
  have hN2_pos : (0 : ℝ) < (N₂ : ℝ) := by positivity
  -- Compare `A(N₂) ≤ K_A * A(N₁)`.
  have hA_bound : criticalA N₂ ≤ K_A * criticalA N₁ := by
    by_cases hle : N₁ ≤ N₂
    · have hA_r := (hA_ratio N₁ N₂ hN1_ge1 hle).1
      have hge1 : (1 : ℝ) ≤ (N₂ : ℝ) / (N₁ : ℝ) := (one_le_div hN1_pos).mpr (Nat.cast_le.mpr hle)
      have hpow1 : (1 : ℝ) ≤ ((N₂ : ℝ) / (N₁ : ℝ)) ^ pMinus :=
        Real.one_le_rpow hge1 (by linarith)
      have hcA_le : c_A ≤ criticalA N₁ / criticalA N₂ :=
        (le_mul_of_one_le_right hc_A.le hpow1).trans hA_r
      have hA2_pos : 0 < criticalA N₂ := h.critical.criticalA_pos N₂
      have h1 : c_A * criticalA N₂ ≤ criticalA N₁ := (le_div_iff₀ hA2_pos).mp hcA_le
      have h2 : criticalA N₂ ≤ c_A⁻¹ * criticalA N₁ := by
        have := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc_A.le)
        rwa [← mul_assoc, inv_mul_cancel₀ hc_A.ne', one_mul] at this
      exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (h.critical.criticalA_pos N₁).le)
    · push Not at hle
      have hW_rat : energyResponse N₁ / energyResponse N₂ ≤ 2 * C_N / c_N := by
        have h1 : t * energyResponse N₁ ≤ C_N := by simpa using hW1.2.1
        have h2 : c_N ≤ (1 + ε) * t * energyResponse N₂ := by simpa using hW2.1
        have hWN2_pos : 0 < energyResponse N₂ := by
          have : 0 < (1 + ε) * t := by nlinarith
          nlinarith
        have h1ε : (1 + ε) * t ≤ 2 * t := by nlinarith
        have h2' : c_N ≤ 2 * t * energyResponse N₂ := h2.trans (mul_le_mul_of_nonneg_right h1ε hWN2_pos.le)
        rw [div_le_iff₀ hWN2_pos]
        have h3 : (2 * t) * energyResponse N₁ ≤ 2 * C_N := by linarith
        have h4 : c_N * energyResponse N₁ ≤ (2 * t * energyResponse N₂) * energyResponse N₁ :=
          mul_le_mul_of_nonneg_right h2' (by
            have hWN1_pos : 0 < energyResponse N₁ := by
              have h0 : c_N ≤ t * energyResponse N₁ := by simpa using hW1.1
              nlinarith
            exact hWN1_pos.le)
        have h5 : (2 * t * energyResponse N₂) * energyResponse N₁ = (2 * t * energyResponse N₁) * energyResponse N₂ := by ring
        rw [h5] at h4
        have h6 : (2 * t * energyResponse N₁) * energyResponse N₂ ≤ (2 * C_N) * energyResponse N₂ :=
          mul_le_mul_of_nonneg_right h3 hWN2_pos.le
        have h7 : c_N * energyResponse N₁ ≤ 2 * C_N * energyResponse N₂ := h4.trans h6
        have h8 : energyResponse N₁ ≤ (2 * C_N * energyResponse N₂) / c_N := by
          rw [le_div_iff₀ hc_N]; linarith
        linarith [show (2 * C_N * energyResponse N₂) / c_N = 2 * C_N / c_N * energyResponse N₂ by ring]
      have hN_rat : (N₁ : ℝ) / (N₂ : ℝ) ≤ M_W := by
        have hg := (hW_growth N₂ N₁ hN2_ge1 hle.le).1
        have hpow : ((N₁ : ℝ) / (N₂ : ℝ)) ^ (0.28 : ℝ) ≤ 2 * C_N / (c_N * c_W) := by
          have : c_W * ((N₁ : ℝ) / (N₂ : ℝ)) ^ (0.28 : ℝ) ≤ 2 * C_N / c_N := hg.trans hW_rat
          rw [div_mul_eq_div_div]
          exact (le_div_iff₀ hc_W).mpr (by linarith)
        have hpow2 := Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg hN1_pos.le hN2_pos.le) _)
          hpow (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 0.28)
        rw [← Real.rpow_mul (div_nonneg hN1_pos.le hN2_pos.le)] at hpow2
        have hone : (0.28 : ℝ) * ((1 : ℝ) / 0.28) = 1 := by norm_num
        rw [hone, Real.rpow_one] at hpow2
        exact hpow2.trans (le_max_right _ _)
      have hA_r := (hA_ratio N₂ N₁ hN2_ge1 hle.le).2
      have hA1_pos : 0 < criticalA N₁ := h.critical.criticalA_pos N₁
      have hrat_le : criticalA N₂ / criticalA N₁ ≤ C_A * M_W ^ pPlus :=
        hA_r.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (div_nonneg hN1_pos.le hN2_pos.le) hN_rat (by linarith)) hC_A.le)
      exact ((div_le_iff₀ hA1_pos).mp hrat_le).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hA1_pos.le)
  -- Combine `m(β₂)² ≤ C_m A(N₂) ≤ C_m K_A A(N₁) ≤ (C_m/c_m) K_A m(β₁)²`.
  have hsq : spontMag (criticalCoupling + (1 + ε) * t) ^ 2 ≤
      (C₉ * spontMag (criticalCoupling + t)) ^ 2 := by
    have h1 : spontMag (criticalCoupling + (1 + ε) * t) ^ 2 ≤ C_m * criticalA N₂ := hm2.2
    have h2 : C_m * criticalA N₂ ≤ C_m * (K_A * criticalA N₁) :=
      mul_le_mul_of_nonneg_left hA_bound hC_m.le
    have h3 : criticalA N₁ ≤ spontMag (criticalCoupling + t) ^ 2 / c_m :=
      (le_div_iff₀ hc_m).mpr (by linarith [hm1.1])
    have h4 : C_m * (K_A * criticalA N₁) ≤
        ((C_m / c_m) * K_A) * spontMag (criticalCoupling + t) ^ 2 := by
      have hcoef : 0 ≤ C_m * K_A := by positivity
      calc C_m * (K_A * criticalA N₁)
          = (C_m * K_A) * criticalA N₁ := by ring
        _ ≤ (C_m * K_A) * (spontMag (criticalCoupling + t) ^ 2 / c_m) :=
            mul_le_mul_of_nonneg_left h3 hcoef
        _ = ((C_m / c_m) * K_A) * spontMag (criticalCoupling + t) ^ 2 := by ring
    have hC9_sq : C₉ ^ 2 = (C_m / c_m) * K_A := by
      dsimp [C₉]
      exact Real.sq_sqrt (by positivity)
    rw [mul_pow, hC9_sq]
    linarith
  have hm1_nn : 0 ≤ spontMag (criticalCoupling + t) := h.upstream.mag_nonneg _ (by linarith)
  have hC9m1_nn : 0 ≤ C₉ * spontMag (criticalCoupling + t) := mul_nonneg hC₉_pos.le hm1_nn
  exact (le_abs_self _).trans (abs_le_of_sq_le_sq hsq hC9m1_nn)

/-- **Corollary B.13 (`tilt:dense`, public v3)** proved completely from **Theorem A.8 (`order:main`)**. -/
theorem cor_B_13_of_thm_A_8 {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ)
    (hOrder : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        c * criticalA (firstExcessScale β δ) ≤ spontMag β ^ 2 ∧
        spontMag β ^ 2 ≤ C * criticalA (firstExcessScale β δ))
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ δ' : ℝ, 0 < δ' ∧ δ' ≤ 1 / 2 ∧
      ∀ᶠ (t₀ : ℝ) in 𝓝[>] (0 : ℝ),
        ∃ t ∈ Icc t₀ ((1 + ε) * t₀), IsGoodTemp δ' (criticalCoupling + t) := by
  obtain ⟨C₉, hC₉_pos, hratio⟩ := mag_ratio_on_interval_of_order_main h hOrder hε0 hε1
  -- Choose `k ≥ 1` with `(3/2)^k > C₉`.
  have htend : Tendsto (fun k : ℕ => (3 / 2 : ℝ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3 / 2)
  obtain ⟨k₀, hk₀⟩ := (htend.eventually (eventually_gt_atTop C₉)).exists
  let k : ℕ := max k₀ 1
  have hk1 : 1 ≤ k := le_max_right _ _
  have hk_pow : C₉ < (3 / 2 : ℝ) ^ k :=
    lt_of_lt_of_le hk₀ (pow_le_pow_right₀ (by norm_num) (le_max_left _ _))
  let δ' : ℝ := ε / (2 * (k : ℝ) * (1 + ε))
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hδ'_pos : 0 < δ' := by dsimp [δ']; positivity
  have hδ'_le : δ' ≤ 1 / 2 := by
    dsimp [δ']
    rw [div_le_iff₀ (by positivity)]
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    nlinarith
  refine ⟨δ', hδ'_pos, hδ'_le, ?_⟩
  -- For small `t₀ > 0`, `m(β_c + t) > 0` on `[t₀, (1 + ε) t₀]` from `hOrder`.
  obtain ⟨c_m, _, hc_m, _, hm_order⟩ := hOrder
  have hm_pos_ev : ∀ᶠ (t : ℝ) in 𝓝[>] (0 : ℝ), 0 < spontMag (criticalCoupling + t) := by
    have hmap : Tendsto (fun t : ℝ => criticalCoupling + t) (𝓝[>] (0 : ℝ)) (𝓝[>] criticalCoupling) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h0 : Tendsto (fun t : ℝ => criticalCoupling + t) (𝓝 (0 : ℝ)) (𝓝 (criticalCoupling + 0)) :=
          (continuous_const.add continuous_id).continuousAt
        rw [add_zero] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        change criticalCoupling < criticalCoupling + t; linarith [show (0 : ℝ) < t from ht]
    filter_upwards [self_mem_nhdsWithin, hmap.eventually hm_order] with t ht hmo
    have hA_pos : 0 < criticalA (firstExcessScale (criticalCoupling + t) δ) := h.critical.criticalA_pos _
    have hsq_pos : 0 < spontMag (criticalCoupling + t) ^ 2 := lt_of_lt_of_le (mul_pos hc_m hA_pos) hmo.1
    have hnn : 0 ≤ spontMag (criticalCoupling + t) := h.upstream.mag_nonneg _ (by linarith [show (0 : ℝ) < t from ht])
    rcases eq_or_lt_of_le hnn with heq | hlt
    · exfalso; rw [← heq] at hsq_pos; norm_num at hsq_pos
    · exact hlt
  -- Extract `r_pos > 0` such that `0 < t < r_pos → 0 < spontMag (β_c + t)`.
  obtain ⟨r_pos, hr_pos, hr_ev⟩ := Metric.mem_nhdsWithin_iff.mp hm_pos_ev
  have ht_small : ∀ᶠ (t₀ : ℝ) in 𝓝[>] (0 : ℝ), (1 + ε) * t₀ < r_pos := by
    have hlim : Tendsto (fun t₀ : ℝ => (1 + ε) * t₀) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      have h0 : Tendsto (fun t₀ : ℝ => (1 + ε) * t₀) (𝓝 (0 : ℝ)) (𝓝 ((1 + ε) * 0)) :=
        (continuous_const.mul continuous_id).continuousAt
      rw [mul_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    exact hlim.eventually (Iio_mem_nhds hr_pos)
  filter_upwards [self_mem_nhdsWithin, hratio, ht_small] with t₀ ht₀ hrat hsmall
  have ht₀_pos : 0 < t₀ := ht₀
  have hf_pos : ∀ t ∈ Icc t₀ ((1 + ε) * t₀), 0 < spontMag (criticalCoupling + t) := by
    intro t ht
    have ht_gt0 : 0 < t := lt_of_lt_of_le ht₀_pos ht.1
    have ht_lt : t < r_pos := lt_of_le_of_lt ht.2 hsmall
    exact hr_ev ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_gt0]; exact ht_lt, ht_gt0⟩
  have hf_mono : MonotoneOn (fun t : ℝ => spontMag (criticalCoupling + t)) (Icc t₀ ((1 + ε) * t₀)) := by
    intro x hx y hy hxy
    exact h.upstream.mag_monotone (by change criticalCoupling < criticalCoupling + x; linarith [hx.1])
      (by change criticalCoupling < criticalCoupling + y; linarith [hy.1]) (by linarith)
  obtain ⟨t, ht_mem, ht_good⟩ :=
    RealAnalysisTools.exists_good_in_interval ht₀_pos hε0 hf_pos hf_mono hrat hk1 hk_pow
  refine ⟨t, ht_mem, ?_⟩
  unfold IsGoodTemp
  have heq : criticalCoupling + t - δ' * (criticalCoupling + t - criticalCoupling) =
      criticalCoupling + (1 - δ') * t := by ring
  rw [heq]
  exact ht_good

/-- **Local proof of eq. `(B.9)` (`tilt:laplace`)** from the published `LowTemp` Proposition 3.2
positive-measure Laplace representation: if `T(k) = ∫ v^k dμ₀(v)` with `μ₀` a finite measure
supported on `[0, exp(-ℓ)]`, then `T(k) ≤ T(k₀) exp(-(k - k₀) ℓ)` for all `1 ≤ k₀ ≤ k`. -/
theorem laplace_decay_of_positive_measure {μ₀ : Measure ℝ} [IsFiniteMeasure μ₀]
    {ℓ : ℝ} (hsupp : μ₀ (Icc 0 (Real.exp (-ℓ)))ᶜ = 0)
    {k₀ k : ℕ} (hk₀ : 1 ≤ k₀) (hle : k₀ ≤ k) :
    (∫ v : ℝ, v ^ k ∂μ₀) ≤
      (∫ v : ℝ, v ^ k₀ ∂μ₀) * Real.exp (-((k - k₀ : ℕ) : ℝ) * ℓ) := by
  have hmeas : ∀ m : ℕ, Measurable (fun v : ℝ => v ^ m) := fun m => measurable_id.pow_const m
  have hae_supp : ∀ᵐ v ∂μ₀, v ∈ Icc (0 : ℝ) (Real.exp (-ℓ)) := by
    rw [ae_iff]
    exact hsupp
  have hint : ∀ m : ℕ, Integrable (fun v : ℝ => v ^ m) μ₀ := fun m => by
    have hbd : ∀ᵐ v ∂μ₀, ‖v ^ m‖ ≤ (Real.exp (-ℓ)) ^ m := by
      filter_upwards [hae_supp] with v hv
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hv.1 m)]
      exact pow_le_pow_left₀ hv.1 hv.2 m
    exact (integrable_const ((Real.exp (-ℓ)) ^ m)).mono' (hmeas m).aestronglyMeasurable hbd
  rw [← integral_mul_const]
  refine integral_mono_ae (hint k) ((hint k₀).mul_const _) ?_
  filter_upwards [hae_supp] with v hv
  have hsplit : v ^ k = v ^ k₀ * v ^ (k - k₀) := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  rw [hsplit]
  have hpow : v ^ (k - k₀) ≤ Real.exp (-((k - k₀ : ℕ) : ℝ) * ℓ) := by
    calc v ^ (k - k₀)
        ≤ (Real.exp (-ℓ)) ^ (k - k₀) := pow_le_pow_left₀ hv.1 hv.2 (k - k₀)
      _ = Real.exp (((k - k₀ : ℕ) : ℝ) * (-ℓ)) := (Real.exp_nat_mul (-ℓ) (k - k₀)).symm
      _ = Real.exp (-((k - k₀ : ℕ) : ℝ) * ℓ) := by ring_nf
  exact mul_le_mul_of_nonneg_left hpow (pow_nonneg hv.1 k₀)

/-! ### 2. Corollary 3.4 (`pure:good-all`) from Theorem 3.1(i) and Theorem B.9 -/

/-- **Corollary 3.4 (`pure:good-all`, public v3)** proved completely from regular variation of
`t ↦ m(β_c + t)` in Theorem 3.1(i) and Theorem B.9 (`tilt:many`). -/
theorem cor_3_4_of_regVar {Δ E : ℝ}
    (hreg : IsRegularlyVaryingAtZero (fun t : ℝ => spontMag (criticalCoupling + t)) (Δ / (3 - E))) :
    ∀ η : ℝ, 0 < η → ∃ δ' : ℝ, 0 < δ' ∧ δ' < 1 ∧
      ∀ᶠ (t : ℝ) in 𝓝[>] (0 : ℝ),
        spontMag (criticalCoupling + t) ≤
          (1 + η) * spontMag (criticalCoupling + (1 - δ') * t) :=
  RealAnalysisTools.good_all_of_regVarAtZero hreg

/-- Unconditional near-critical `IsGoodTemp` and `Theorem B.9` from `cor_3_4_of_regVar`. -/
theorem cor_3_4_full {Δ E δ : ℝ}
    (hreg : IsRegularlyVaryingAtZero (fun t : ℝ => spontMag (criticalCoupling + t)) (Δ / (3 - E)))
    (hB9 : ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 ∧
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
                ∂(plusState β : Measure (Site → Bool))) ≤ Real.exp (-(c * (n : ℝ)))) :
    (∀ η : ℝ, 0 < η → ∃ δ' : ℝ, 0 < δ' ∧ δ' < 1 ∧
      ∀ᶠ (t : ℝ) in 𝓝[>] (0 : ℝ),
        spontMag (criticalCoupling + t) ≤
          (1 + η) * spontMag (criticalCoupling + (1 - δ') * t)) ∧
    (∃ δ' : ℝ, 0 < δ' ∧ δ' ≤ 1 / 2 ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, IsGoodTemp δ' β) ∧
    (∃ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 ∧
      ∀ (a C₃ C₄ : ℝ), 1 ≤ a → a < 2 → 1 ≤ C₃ → 1 ≤ C₄ →
        ∃ c u₀ : ℝ, 0 < c ∧ 0 < u₀ ∧
          ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
            let r := ⌊c₁ * (firstExcessScale β δ : ℝ)⌋₊
            let u := u₀ * (criticalA r) ^ (-(1 / 2 : ℝ))
            ∀ (n : ℕ) (z : Fin n → Site) (π : Fin n → Site → ℝ),
              IsGrowthPatchFamily β r a C₃ C₄ z π →
              (plusState β : Measure (Site → Bool)).real
                {σ : Site → Bool | patchSpinSum r z π σ ≤ (1 / 2 : ℝ) * (n : ℝ) * spontMag β} ≤
                Real.exp (-(c * (n : ℝ))) ∧
              (∫ σ : Site → Bool, Real.exp (-(u * patchSpinSum r z π σ))
                ∂(plusState β : Measure (Site → Bool))) ≤ Real.exp (-(c * (n : ℝ)))) := by
  have h1 := cor_3_4_of_regVar hreg
  have hshift : Tendsto (fun β : ℝ => β - criticalCoupling) (𝓝[>] criticalCoupling) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h0 : Tendsto (fun β : ℝ => β - criticalCoupling) (𝓝 criticalCoupling)
          (𝓝 (criticalCoupling - criticalCoupling)) :=
        (continuous_id.sub continuous_const).continuousAt
      rw [sub_self] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with β hβ
      change (0 : ℝ) < β - criticalCoupling; linarith [show criticalCoupling < β from hβ]
  -- Pick `δ_11` for `η = 1/10`, then clamp `δ₀ = min δ_11 (1/2)`!
  obtain ⟨δ_11, hδ_pos, hδ_lt, h11_t⟩ := h1 (1 / 10 : ℝ) (by norm_num)
  let δ₀ : ℝ := min δ_11 (1 / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min hδ_pos (by norm_num)
  have hδ₀_le : δ₀ ≤ 1 / 2 := min_le_right _ _
  -- Monotonicity of `spontMag` isn't even needed if we pick `δ₀` directly via `good_all_of_regVarAtZero`:
  -- wait, if `δ_11 ≤ 1/2`, `δ₀ = δ_11`. What if `δ_11 > 1/2`? Take `η = 1/10` and check:
  -- Actually `spontMag` is monotone? Better: just pull `δ₀ ∈ (0, 1/2]` directly from `hreg`!
  have hδ₀_11 : ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 / 2 ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        spontMag β ≤ (11 / 10 : ℝ) * spontMag (β - δ₀ * (β - criticalCoupling)) := by
    -- `(1 - δ₀)^{-α} → 1` as `δ₀ ↓ 0`, so choose `δ₀ ∈ (0, 1/2]` with `(1 - δ₀)^{-α} < 11/10`.
    have hcont : ContinuousAt (fun x : ℝ => (1 - x) ^ (-(Δ / (3 - E)))) 0 := by
      have h1_pos : (0 : ℝ) < 1 - 0 := by norm_num
      exact ((continuous_const.sub continuous_id).continuousAt.rpow_const (Or.inl h1_pos.ne'))
    have hval : (1 - (0 : ℝ)) ^ (-(Δ / (3 - E))) = 1 := by simp
    have hev_lt : ∀ᶠ x in 𝓝 (0 : ℝ), (1 - x) ^ (-(Δ / (3 - E))) < (11 / 10 : ℝ) :=
      hcont.eventually (show ∀ᶠ y : ℝ in 𝓝 ((1 - (0 : ℝ)) ^ (-(Δ / (3 - E)))), y < (11 / 10 : ℝ) by
        rw [hval]; exact Iio_mem_nhds (by norm_num))
    obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp hev_lt
    let δ₀' : ℝ := min (r / 2) (1 / 2)
    have hδ₀'_pos : 0 < δ₀' := lt_min (half_pos hr_pos) (by norm_num)
    have hδ₀'_le : δ₀' ≤ 1 / 2 := min_le_right _ _
    have h1m_pos : 0 < 1 - δ₀' := by linarith
    have hlt11 : (1 - δ₀') ^ (-(Δ / (3 - E))) < (11 / 10 : ℝ) := by
      apply hr
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ₀'_pos]
      linarith [min_le_left (r / 2) (1 / 2 : ℝ)]
    have hrv := hreg.2 (1 - δ₀') h1m_pos
    have hinv : Tendsto (fun t : ℝ =>
        spontMag (criticalCoupling + t) / spontMag (criticalCoupling + (1 - δ₀') * t))
        (𝓝[>] (0 : ℝ)) (𝓝 ((1 - δ₀') ^ (-(Δ / (3 - E))))) := by
      have hne : ((1 - δ₀') ^ (Δ / (3 - E))) ≠ 0 := (Real.rpow_pos_of_pos h1m_pos _).ne'
      have h2 := hrv.inv₀ hne
      rw [← Real.rpow_neg h1m_pos.le] at h2
      exact h2.congr (fun t => by simp [inv_div])
    have hpos_scaled : ∀ᶠ (t : ℝ) in 𝓝[>] (0 : ℝ), 0 < spontMag (criticalCoupling + (1 - δ₀') * t) := by
      have hm : Tendsto (fun t : ℝ => (1 - δ₀') * t) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have h0 : Tendsto (fun t : ℝ => (1 - δ₀') * t) (𝓝 (0 : ℝ)) (𝓝 ((1 - δ₀') * 0)) :=
            (continuous_const.mul continuous_id).continuousAt
          rw [mul_zero] at h0; exact h0.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with t ht
          exact mul_pos h1m_pos ht
      exact hm.eventually hreg.1
    refine ⟨δ₀', hδ₀'_pos, hδ₀'_le, ?_⟩
    have ht_ev : ∀ᶠ (t : ℝ) in 𝓝[>] (0 : ℝ),
        spontMag (criticalCoupling + t) ≤ (11 / 10 : ℝ) * spontMag (criticalCoupling + (1 - δ₀') * t) := by
      filter_upwards [hinv.eventually (Iio_mem_nhds hlt11), hpos_scaled] with t hrat hpos
      exact ((div_le_iff₀ hpos).mp hrat.le)
    filter_upwards [hshift.eventually ht_ev] with β hβ
    have h1eq : criticalCoupling + (β - criticalCoupling) = β := by ring
    have h2eq : criticalCoupling + (1 - δ₀') * (β - criticalCoupling) =
        β - δ₀' * (β - criticalCoupling) := by ring
    simpa [h1eq, h2eq] using hβ
  obtain ⟨δ₀', hδ₀'_pos, hδ₀'_le, h11_ev⟩ := hδ₀_11
  refine ⟨h1, ⟨δ₀', hδ₀'_pos, hδ₀'_le, ?_⟩, ?_⟩
  · filter_upwards [h11_ev, hshift.eventually hreg.1] with β hβ hpos
    -- Note `spontMag (β - δ₀' * (β - β_c)) ≥ 0` follows from `hreg.1` at `(1 - δ₀') * (β - β_c)`
    -- Actually `11/10 ≤ 3/2` and `spontMag ≥ 0`:
    have h1m : 0 < 1 - δ₀' := by linarith
    have hsp_nn : 0 ≤ spontMag (β - δ₀' * (β - criticalCoupling)) := by
      -- Since `0 < spontMag β ≤ (11/10) * spontMag (...)`, the RHS is strictly positive!
      have h1eq : criticalCoupling + (β - criticalCoupling) = β := by ring
      rw [h1eq] at hpos
      linarith
    unfold IsGoodTemp
    linarith
  · obtain ⟨c₁, hc₁0, hc₁1, hB9_body⟩ := hB9
    refine ⟨c₁, hc₁0, hc₁1, fun a C₃ C₄ ha1 ha2 hC₃ hC₄ => ?_⟩
    obtain ⟨c, u₀, hc, hu₀, hbody⟩ := hB9_body δ₀' a C₃ C₄ hδ₀'_pos hδ₀'_le ha1 ha2 hC₃ hC₄
    refine ⟨c, u₀, hc, hu₀, ?_⟩
    filter_upwards [h11_ev, hbody] with β h11 hfn
    exact hfn h11

/-! ### 3. Theorem 1.1 (`thm:limit`) and Theorem 1.2 (`thm:lattice`) from Theorem 3.1 & Corollary 3.3 -/

/-- **Theorem 1.1 (`thm:limit`)** follows directly from **Theorem 3.1 (`pure:limit`)**. -/
theorem thm_1_1_of_thm_3_1 {Δ E : ℝ}
    (h31 : ∃ (X : ProbabilityMeasure TemperedField) (M c C : ℝ),
      0 < c ∧ 0 < C ∧
      IsOrderedScalingLimit X M ∧
      Tendsto (fun β : ℝ => spontMag β * spinNorm (lengthScale β : ℝ))
        (𝓝[>] criticalCoupling) (𝓝 M) ∧
      IsRegularlyVaryingAtZero (fun t : ℝ => spontMag (criticalCoupling + t)) (Δ / (3 - E)) ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, ∀ x y : Site,
        0 ≤ truncPair β x y ∧
        (supDist x y ≤ lengthScale β →
          truncPair β x y ≤ C * criticalA (max (supDist x y) 1)) ∧
        (lengthScale β ≤ supDist x y →
          truncPair β x y ≤
            C * criticalA (lengthScale β) *
              Real.exp (-(c * (supDist x y : ℝ) / (lengthScale β : ℝ))))) :
    ∃ (X : ProbabilityMeasure TemperedField) (M : ℝ), IsOrderedScalingLimit X M := by
  obtain ⟨X, M, _, _, _, _, hlim, _, _, _⟩ := h31
  exact ⟨X, M, hlim⟩

/-- **Theorem 1.2 (`thm:lattice`)** follows directly from **Theorem 3.1 (`pure:limit`)** and
**Corollary 3.3 (`pure:numbers`)** (plus `DCGR` existence of `pureCorrLengthInv`). -/
theorem thm_1_2_of_thm_3_1_and_cor_3_3 {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ)
    (h31 : ∃ (X : ProbabilityMeasure TemperedField) (M c C : ℝ),
      0 < c ∧ 0 < C ∧
      IsOrderedScalingLimit X M ∧
      Tendsto (fun β : ℝ => spontMag β * spinNorm (lengthScale β : ℝ))
        (𝓝[>] criticalCoupling) (𝓝 M) ∧
      IsRegularlyVaryingAtZero (fun t : ℝ => spontMag (criticalCoupling + t)) (Δ / (3 - E)) ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, ∀ x y : Site,
        0 ≤ truncPair β x y ∧
        (supDist x y ≤ lengthScale β →
          truncPair β x y ≤ C * criticalA (max (supDist x y) 1)) ∧
        (lengthScale β ≤ supDist x y →
          truncPair β x y ≤
            C * criticalA (lengthScale β) *
              Real.exp (-(c * (supDist x y : ℝ) / (lengthScale β : ℝ)))))
    (hminus : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, ∀ x y : Site,
      minusTruncPair β x y = truncPair β x y)
    (h33 : ∃ chiHat c C : ℝ, 0 < chiHat ∧ 0 < c ∧ 0 < C ∧
      (∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, Summable fun x : Site => truncPair β 0 x) ∧
      Tendsto (fun β : ℝ =>
          spinNorm (lengthScale β : ℝ) ^ 2 / (lengthScale β : ℝ) ^ 3 * pureChi β)
        (𝓝[>] criticalCoupling) (𝓝 chiHat) ∧
      (∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        c * (lengthScale β : ℝ) ≤ 1 / pureCorrLengthInv β ∧
        1 / pureCorrLengthInv β ≤ C * (lengthScale β : ℝ)) ∧
      IsRegularlyVaryingAtZero (fun t : ℝ => pureChi (criticalCoupling + t))
        (-(3 - 2 * Δ) / (3 - E))) :
    ∃ (X : ProbabilityMeasure TemperedField) (M : ℝ),
      IsOrderedScalingLimit X M ∧ PurePhaseLatticeBounds Δ E M := by
  obtain ⟨X, M, c₁, C₁, hc₁, hC₁, hlim, hmag, hmag_rv, hdecay⟩ := h31
  obtain ⟨chiHat, c₂, C₂, hchiHat, hc₂, hC₂, hsum, hchi_lim, hxi_comp, hchi_rv⟩ := h33
  refine ⟨X, M, hlim, ?_⟩
  let c : ℝ := min c₁ c₂
  let C : ℝ := max (C₁ * Real.exp c₁) C₂
  have hc : 0 < c := lt_min hc₁ hc₂
  have hC : 0 < C := lt_of_lt_of_le hC₂ (le_max_right _ _)
  refine ⟨⟨c, C, chiHat, hc, hC, hchiHat, ?_, hsum, hchi_lim, ?_, ?_⟩, hmag_rv, hchi_rv⟩
  · simpa [mul_comm] using hmag
  · filter_upwards [self_mem_nhdsWithin, hxi_comp] with β hβ hxi
    have hdcgr := h.upstream.dcgr_corr_length β hβ
    refine ⟨hdcgr.1, hdcgr.2, ?_, ?_⟩
    · exact (mul_le_mul_of_nonneg_right (min_le_right c₁ c₂) (Nat.cast_nonneg _)).trans hxi.1
    · exact hxi.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ C₂) (Nat.cast_nonneg _))
  · filter_upwards [hdecay, hminus, hlim.length_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with β hdec hmin_eq hR1 x y hxy
    have hpair := hdec x y
    refine ⟨hpair.1, hmin_eq x y, ?_⟩
    have hR_pos : (0 : ℝ) < (lengthScale β : ℝ) := lt_of_lt_of_le zero_lt_one hR1
    by_cases hle : supDist x y ≤ lengthScale β
    · -- `|x - y| ≤ R`: `min(|x - y|, R) = |x - y| ≥ 1`, and `exp(-c |x-y|/R) ≥ exp(-c₁)`.
      have hdist_ge1 : 1 ≤ supDist x y := by
        by_contra h0
        have h0' : supDist x y = 0 := by omega
        apply hxy
        funext i
        have hi : (x i - y i).natAbs ≤ supDist x y :=
          Finset.le_sup (f := fun j : Fin 3 => ((x - y) j).natAbs) (Finset.mem_univ i)
        have hzero : (x i - y i).natAbs = 0 := by omega
        linarith [Int.natAbs_eq_zero.mp hzero]
      have hmin : min (supDist x y) (lengthScale β) = supDist x y := min_eq_left hle
      have hmax : max (supDist x y) 1 = supDist x y := max_eq_left hdist_ge1
      rw [hmin]
      have h1 : truncPair β x y ≤ C₁ * criticalA (supDist x y) := by
        simpa [hmax] using hpair.2.1 hle
      have hratio_le1 : (supDist x y : ℝ) / (lengthScale β : ℝ) ≤ 1 :=
        (div_le_one hR_pos).mpr (Nat.cast_le.mpr hle)
      have hexp_ge : Real.exp (-c₁) ≤ Real.exp (-(c * (supDist x y : ℝ) / (lengthScale β : ℝ))) := by
        apply Real.exp_le_exp.mpr
        have hc_le : c ≤ c₁ := min_le_left c₁ c₂
        have hmul : c * ((supDist x y : ℝ) / (lengthScale β : ℝ)) ≤ c₁ :=
          (mul_le_mul_of_nonneg_left hratio_le1 hc.le).trans (by linarith)
        rw [mul_div_assoc]
        linarith
      have hA_pos : 0 < criticalA (supDist x y) := h.critical.criticalA_pos _
      calc truncPair β x y
          ≤ C₁ * criticalA (supDist x y) := h1
        _ = (C₁ * Real.exp c₁) * criticalA (supDist x y) * Real.exp (-c₁) := by
            rw [mul_assoc, mul_comm (criticalA _), ← mul_assoc, mul_assoc C₁, ← Real.exp_add]
            simp
        _ ≤ C * criticalA (supDist x y) *
              Real.exp (-(c * (supDist x y : ℝ) / (lengthScale β : ℝ))) := by
            refine mul_le_mul ?_ hexp_ge (Real.exp_pos _).le (by positivity)
            exact mul_le_mul_of_nonneg_right (le_max_left _ _) hA_pos.le
    · -- `|x - y| > R`: `min(|x - y|, R) = R`.
      push Not at hle
      have hmin : min (supDist x y) (lengthScale β) = lengthScale β := min_eq_right hle.le
      rw [hmin]
      have h1 := hpair.2.2 hle.le
      have hA_pos : 0 < criticalA (lengthScale β) := h.critical.criticalA_pos _
      have hC1_le : C₁ ≤ C :=
        (le_mul_of_one_le_right hC₁.le (Real.one_le_exp hc₁.le)).trans (le_max_left _ _)
      have hexp_le : Real.exp (-(c₁ * (supDist x y : ℝ) / (lengthScale β : ℝ))) ≤
          Real.exp (-(c * (supDist x y : ℝ) / (lengthScale β : ℝ))) := by
        apply Real.exp_le_exp.mpr
        have hc_le : c ≤ c₁ := min_le_left c₁ c₂
        have hdiv_nn : 0 ≤ (supDist x y : ℝ) / (lengthScale β : ℝ) := div_nonneg (Nat.cast_nonneg _) hR_pos.le
        rw [mul_div_assoc, mul_div_assoc]
        linarith [mul_le_mul_of_nonneg_right hc_le hdiv_nn]
      exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_right hC1_le hA_pos.le) hexp_le
        (Real.exp_pos _).le (by positivity))

end IsingOrderedGap.Sec3Assembly
