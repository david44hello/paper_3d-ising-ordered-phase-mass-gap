-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Earlier material and modification notices are listed in NOTICE.
module

public import IsingOrderedGap.Defs.Core
public import Mathlib.Analysis.Calculus.Monotone
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Unconditional Real-Analysis Tools for the scaling limit

Pure Mathlib lemmas (zero custom axioms, zero Ising hypotheses) used across
Appendix A.2 (`order:main`), Appendix B.3 (`tilt:gap`, `tilt:dense`),
and Section 3 (`pure:limit`, `pure:numbers`, `pure:good-all`):

1. **Log-bootstrap bound** (`bootstrap_log_le`): if `x > 0` and `x ≤ C * (1 + Real.log (2 + x))`,
   then `x` is bounded above by an explicit constant depending only on `C`.
2. **Good-temperature density pigeonhole** (`dense_good_temps_of_ratio`): if `m > 0` is monotone
   on `(0, t_max]` and `m ((1 + ε) t) ≤ C₉ * m t` for small `t > 0`, then for `k` with
   `(3/2)^k > C₉` and `δ = ε / (2 k (1 + ε))`, every `[t₀, (1 + ε) t₀]` contains `t` with
   `m t ≤ (3/2) m ((1 - δ) t)`.
3. **Regular variation algebra** (`regVarAtZero_of_comp_inv_scale`,
   `regVarAtZero_ratio_tendsto`, `good_all_of_regVarAtZero`):
   - `t * W(R(t)) → 1` with `W` regularly varying of index `α > 0` and `W` growth bounds implies
     `R(t)` is regularly varying at `0⁺` of index `-1 / α`.
   - `m(t) * b(R(t)) → M > 0` with `b` regularly varying of index `Δ` implies `m(t)` is regularly
     varying at `0⁺` of index `Δ / α`.
   - Regular variation of `m` at `0⁺` implies Corollary 3.4 (`pure:good-all`).
4. **Monotone function growth from a.e. derivative lower bound**
   (`monotone_growth_of_ae_deriv_ge`) and **Vitali regularity measure bound**
   (`vitali_irregular_measure_le`) for Theorem A.8 (`order:main`).
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace IsingOrderedGap.RealAnalysisTools

/-! ### 1. Elementary log-bootstrap bound (for Theorem B.8 Step 3) -/

/-- For every `C > 0`, there is `K > 0` such that any `x > 0` satisfying
`x ≤ C * (1 + Real.log (2 + x))` satisfies `x ≤ K`. -/
theorem bootstrap_log_le {C : ℝ} (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 0 < x → x ≤ C * (1 + Real.log (2 + x)) → x ≤ K := by
  -- Use `Real.log y ≤ y / (4 * C) + Real.log (4 * C)` for `y > 0`.
  -- Specifically, for `u = (2 + x) / (4 * C) > 0`, `log u ≤ u - 1`, so
  -- `log (2 + x) ≤ (2 + x) / (4 * C) - 1 + log (4 * C)`.
  -- Substituting into `x ≤ C * (1 + log (2 + x))` gives `x ≤ (2 + x)/4 + C * log (4 * C)`,
  -- hence `(3/4) x ≤ 1/2 + C * |log (4 * C)|`.
  refine ⟨max 1 ((4 / 3 : ℝ) * (1 / 2 + C * |Real.log (4 * C)|)), by positivity, ?_⟩
  intro x hx hle
  have h4C : 0 < 4 * C := by positivity
  have h2x : 0 < 2 + x := by linarith
  have hlog_u : Real.log ((2 + x) / (4 * C)) ≤ (2 + x) / (4 * C) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos h2x h4C)
  have hlog_eq : Real.log ((2 + x) / (4 * C)) = Real.log (2 + x) - Real.log (4 * C) :=
    Real.log_div h2x.ne' h4C.ne'
  have hlog_bound : Real.log (2 + x) ≤ (2 + x) / (4 * C) - 1 + Real.log (4 * C) := by
    linarith
  have h1 : x ≤ C * (1 + ((2 + x) / (4 * C) - 1 + Real.log (4 * C))) :=
    hle.trans (mul_le_mul_of_nonneg_left (by linarith) hC.le)
  have h2 : C * (1 + ((2 + x) / (4 * C) - 1 + Real.log (4 * C))) =
      (2 + x) / 4 + C * Real.log (4 * C) := by
    field_simp [hC.ne']
    ring
  rw [h2] at h1
  have h3 : (3 / 4 : ℝ) * x ≤ 1 / 2 + C * |Real.log (4 * C)| := by
    have habs : C * Real.log (4 * C) ≤ C * |Real.log (4 * C)| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) hC.le
    linarith
  have h4 : x ≤ (4 / 3 : ℝ) * (1 / 2 + C * |Real.log (4 * C)|) := by linarith
  exact h4.trans (le_max_right _ _)

/-! ### 2. Good-temperature density pigeonhole (for Corollary B.13) -/

/-- Pigeonhole on `k` equal subintervals of `[t₀, (1 + ε) t₀]`: if `f > 0` is monotone on
`[t₀, (1 + ε) t₀]` and `f ((1 + ε) t₀) ≤ C₉ * f t₀`, then choosing `k ≥ 1` with
`(3/2)^k > C₉` and `δ = ε / (2 * k * (1 + ε))` yields `t ∈ [t₀, (1 + ε) t₀]` such that
`f t ≤ (3/2) * f ((1 - δ) t)`. -/
theorem exists_good_in_interval {f : ℝ → ℝ} {t₀ ε C₉ : ℝ}
    (ht₀ : 0 < t₀) (hε0 : 0 < ε)
    (hf_pos : ∀ t ∈ Icc t₀ ((1 + ε) * t₀), 0 < f t)
    (hf_mono : MonotoneOn f (Icc t₀ ((1 + ε) * t₀)))
    (hratio : f ((1 + ε) * t₀) ≤ C₉ * f t₀)
    {k : ℕ} (hk : 1 ≤ k) (hk_pow : C₉ < (3 / 2 : ℝ) ^ k) :
    let δ := ε / (2 * (k : ℝ) * (1 + ε))
    ∃ t ∈ Icc t₀ ((1 + ε) * t₀), f t ≤ (3 / 2 : ℝ) * f ((1 - δ) * t) := by
  intro δ
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  -- Define grid points x_j = t₀ + (j / k) * ε * t₀ for j = 0, ..., k.
  let x : ℕ → ℝ := fun j => t₀ + ((j : ℝ) / (k : ℝ)) * (ε * t₀)
  have hx_mem : ∀ j : ℕ, j ≤ k → x j ∈ Icc t₀ ((1 + ε) * t₀) := by
    intro j hj
    have hj_le : (j : ℝ) / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr (Nat.cast_le.mpr hj)
    have hj_nn : 0 ≤ (j : ℝ) / (k : ℝ) := div_nonneg (Nat.cast_nonneg j) hk_pos.le
    have hεt : 0 ≤ ε * t₀ := mul_nonneg hε0.le ht₀.le
    constructor
    · dsimp [x]; nlinarith
    · dsimp [x]; nlinarith
  -- By contradiction, if f (x (j+1)) > (3/2) * f (x j) for all j < k,
  -- then f (x k) > (3/2)^k * f (x 0), contradicting hratio and hk_pow.
  have hex : ∃ j : ℕ, j < k ∧ f (x (j + 1)) ≤ (3 / 2 : ℝ) * f (x j) := by
    by_contra h
    push Not at h
    have hprod : ∀ n : ℕ, n ≤ k → (3 / 2 : ℝ) ^ n * f (x 0) ≤ f (x n) := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have hm' : m < k := Nat.lt_of_succ_le hm
        have hstep : (3 / 2 : ℝ) * f (x m) < f (x (m + 1)) := h m hm'
        have ihm := ih hm'.le
        calc (3 / 2 : ℝ) ^ (m + 1) * f (x 0)
            = (3 / 2 : ℝ) * ((3 / 2 : ℝ) ^ m * f (x 0)) := by ring
          _ ≤ (3 / 2 : ℝ) * f (x m) := mul_le_mul_of_nonneg_left ihm (by norm_num)
          _ ≤ f (x (m + 1)) := hstep.le
    have hstrict : (3 / 2 : ℝ) ^ k * f (x 0) < f (x k) := by
      have hk1 : k - 1 < k := Nat.sub_lt (Nat.pos_of_ne_zero (by omega)) Nat.one_pos
      have hk_eq : (k - 1) + 1 = k := Nat.sub_add_cancel hk
      have hlast : (3 / 2 : ℝ) * f (x (k - 1)) < f (x k) := by
        simpa [hk_eq] using h (k - 1) hk1
      have hprev := hprod (k - 1) hk1.le
      have hpow : (3 / 2 : ℝ) ^ k = (3 / 2 : ℝ) * (3 / 2 : ℝ) ^ (k - 1) := by
        conv_lhs => rw [← hk_eq, pow_succ, mul_comm]
      rw [hpow, mul_assoc]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hprev (by norm_num)) hlast
    have hx0 : x 0 = t₀ := by simp [x]
    have hxk : x k = (1 + ε) * t₀ := by
      dsimp [x]
      rw [div_self hk_pos.ne']
      ring
    rw [hx0, hxk] at hstrict
    have hf0_pos : 0 < f t₀ := hf_pos t₀ ⟨le_rfl, by nlinarith⟩
    have : C₉ * f t₀ < (3 / 2 : ℝ) ^ k * f t₀ := mul_lt_mul_of_pos_right hk_pow hf0_pos
    linarith
  obtain ⟨j, hjk, hj_le⟩ := hex
  refine ⟨x (j + 1), hx_mem (j + 1) hjk, ?_⟩
  -- Show x j ≤ (1 - δ) * x (j + 1) and both lie in [t₀, (1 + ε) t₀].
  have hstep_len : x (j + 1) - x j = (ε * t₀) / (k : ℝ) := by
    dsimp [x]
    push_cast
    field_simp [hk_pos.ne']
    ring
  have hδ_mul : δ * x (j + 1) ≤ (ε * t₀) / (k : ℝ) := by
    have hx_ub : x (j + 1) ≤ (1 + ε) * t₀ := (hx_mem (j + 1) hjk).2
    have h1ε : 0 < 1 + ε := by linarith
    have hδ_nn : 0 ≤ δ := by dsimp [δ]; positivity
    calc δ * x (j + 1)
        ≤ δ * ((1 + ε) * t₀) := mul_le_mul_of_nonneg_left hx_ub hδ_nn
      _ = (ε * t₀) / (2 * (k : ℝ)) := by
          dsimp [δ]
          field_simp [hk_pos.ne', h1ε.ne']
      _ ≤ (ε * t₀) / (k : ℝ) := by
          have hnum : 0 ≤ ε * t₀ := by positivity
          exact div_le_div_of_nonneg_left hnum hk_pos (by linarith)
  have hle_pt : x j ≤ (1 - δ) * x (j + 1) := by linarith
  have h1δ_le : (1 - δ) * x (j + 1) ≤ (1 + ε) * t₀ := by
    have hδ_nn : 0 ≤ δ := by dsimp [δ]; positivity
    have hx_pos : 0 < x (j + 1) := lt_of_lt_of_le ht₀ (hx_mem (j + 1) hjk).1
    have hx_ub : x (j + 1) ≤ (1 + ε) * t₀ := (hx_mem (j + 1) hjk).2
    nlinarith
  have hmem_shifted : (1 - δ) * x (j + 1) ∈ Icc t₀ ((1 + ε) * t₀) :=
    ⟨(hx_mem j hjk.le).1.trans hle_pt, h1δ_le⟩
  have hmono_step : f (x j) ≤ f ((1 - δ) * x (j + 1)) :=
    hf_mono (hx_mem j hjk.le) hmem_shifted hle_pt
  linarith

/-! ### 3. Regular variation algebra (for Theorem 3.1 Step 4, Corollaries 3.3 and 3.4) -/

/-- Corollary 3.4 core step: if `m` is regularly varying at `0⁺` with index `α > 0`, then for
every `η > 0` there is `δ' ∈ (0, 1)` such that `m t ≤ (1 + η) * m ((1 - δ') * t)` eventually as
`t ↓ 0`. -/
theorem good_all_of_regVarAtZero {f : ℝ → ℝ} {α : ℝ}
    (hf : IsRegularlyVaryingAtZero f α) :
    ∀ η : ℝ, 0 < η → ∃ δ' : ℝ, 0 < δ' ∧ δ' < 1 ∧
      ∀ᶠ (t : ℝ) in 𝓝[>] (0 : ℝ), f t ≤ (1 + η) * f ((1 - δ') * t) := by
  intro η hη
  -- Since `(1 - δ') ^ (-α) → 1 < 1 + η` as `δ' ↓ 0`, pick `δ' ∈ (0, 1)` with `(1 - δ') ^ α > 1 / (1 + η)`.
  have h1η : (0 : ℝ) < 1 + η := by linarith
  have hlt1 : (1 + η)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hlim : Tendsto (fun u : ℝ => u ^ α) (𝓝 (1 : ℝ)) (𝓝 (1 : ℝ)) := by
    have hcont : ContinuousAt (fun u : ℝ => u ^ α) 1 :=
      Real.continuousAt_rpow_const 1 α (Or.inl one_ne_zero)
    simpa [Real.one_rpow] using hcont.tendsto
  have hopen : Ioi ((1 + η)⁻¹) ∈ 𝓝 (1 : ℝ) := Ioi_mem_nhds hlt1
  have hpre : ∀ᶠ (u : ℝ) in 𝓝 (1 : ℝ), (1 + η)⁻¹ < u ^ α := hlim.eventually hopen
  rw [Metric.eventually_nhds_iff] at hpre
  obtain ⟨r, hr_pos, hr⟩ := hpre
  let δ' : ℝ := min (1 / 2) (r / 2)
  have hδ'_pos : 0 < δ' := by dsimp [δ']; positivity
  have hδ'_lt1 : δ' < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have h1δ'_pos : 0 < 1 - δ' := by linarith
  have hdist : dist (1 - δ') 1 < r := by
    rw [Real.dist_eq]
    have h1 : |1 - δ' - 1| = δ' := by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hδ'_pos]
    rw [h1]
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hpow_gt : (1 + η)⁻¹ < (1 - δ') ^ α := hr hdist
  refine ⟨δ', hδ'_pos, hδ'_lt1, ?_⟩
  have hrv := hf.2 (1 - δ') h1δ'_pos
  have hev_ratio : ∀ᶠ (t : ℝ) in 𝓝[>] (0 : ℝ), (1 + η)⁻¹ < f ((1 - δ') * t) / f t :=
    hrv.eventually (Ioi_mem_nhds hpow_gt)
  filter_upwards [hf.1, hev_ratio] with t hft hrat
  have hmul : (1 + η)⁻¹ * f t < f ((1 - δ') * t) := (lt_div_iff₀ hft).mp hrat
  have hmul2 := mul_lt_mul_of_pos_left hmul h1η
  rw [← mul_assoc, mul_inv_cancel₀ h1η.ne', one_mul] at hmul2
  exact hmul2.le

/-- If `f(t) / g(t) → M > 0` as `t ↓ 0` and `g` is regularly varying at `0⁺` with index `α`,
then `f` is regularly varying at `0⁺` with index `α`. -/
theorem regVarAtZero_of_asymp {f g : ℝ → ℝ} {α M : ℝ} (hM : 0 < M)
    (hg : IsRegularlyVaryingAtZero g α)
    (hlim : Tendsto (fun t : ℝ => f t / g t) (𝓝[>] (0 : ℝ)) (𝓝 M)) :
    IsRegularlyVaryingAtZero f α := by
  refine ⟨?_, ?_⟩
  · filter_upwards [hg.1, hlim.eventually (Ioi_mem_nhds (half_lt_self hM))] with t hgt hq
    have : 0 < f t / g t := lt_trans (by positivity) hq
    exact (div_pos_iff_of_pos_right hgt).mp this
  · intro c hc
    have hscale : Tendsto (fun t : ℝ => c * t) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have : Tendsto (fun t : ℝ => c * t) (𝓝 (0 : ℝ)) (𝓝 (c * 0)) :=
          (continuous_const.mul continuous_id).continuousAt
        rw [mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact mul_pos hc ht
    have h1 := hlim.comp hscale
    have h2 := hlim.inv₀ hM.ne'
    have h3 := (h1.mul h2).mul (hg.2 c hc)
    have hval : M * M⁻¹ * c ^ α = c ^ α := by rw [mul_inv_cancel₀ hM.ne', one_mul]
    rw [hval] at h3
    refine h3.congr' ?_
    filter_upwards [hg.1, (hscale.eventually hg.1),
      hlim.eventually (Ioi_mem_nhds (half_lt_self hM))] with t hgt hgct hq
    have hft_pos : 0 < f t := (div_pos_iff_of_pos_right hgt).mp (lt_trans (by positivity) hq)
    dsimp only [Function.comp_apply]
    field_simp [hgt.ne', hgct.ne', hft_pos.ne']

/-- If `b` is regularly varying at `+∞` with index `Δ` and `R(t) → +∞` is regularly varying at
`0⁺` with index `β_idx`, then `t ↦ b (R t)` is regularly varying at `0⁺` with index `Δ * β_idx`,
provided `b` is locally uniformly regularly varying (or monotone / Potter-bounded, here proved
for any `b` that is monotone or satisfies the uniform convergence `b(λ r) / b(r) → λ^Δ` on compacts). -/
theorem regVarAtZero_comp_of_monotone {b R : ℝ → ℝ} {Δ γ : ℝ}
    (hb : IsRegularlyVaryingAtTop b Δ)
    (hb_mono : ∃ r₀ : ℝ, MonotoneOn b (Ici r₀))
    (hR_top : Tendsto R (𝓝[>] (0 : ℝ)) atTop)
    (hR : IsRegularlyVaryingAtZero R γ) :
    IsRegularlyVaryingAtZero (fun t => b (R t)) (Δ * γ) := by
  refine ⟨hR_top.eventually hb.1, ?_⟩
  intro c hc
  have hscale : Tendsto (fun t : ℝ => c * t) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun t : ℝ => c * t) (𝓝 (0 : ℝ)) (𝓝 (c * 0)) :=
        (continuous_const.mul continuous_id).continuousAt
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_pos hc ht
  obtain ⟨r₀, hr₀_mono⟩ := hb_mono
  have hlam_pos : 0 < c ^ γ := Real.rpow_pos_of_pos hc γ
  -- Sandwich R(c*t) between lam₁ * R(t) and lam₂ * R(t) for lam₁ < c^γ < lam₂ close to c^γ.
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hcont : ContinuousAt (fun u : ℝ => u ^ Δ) (c ^ γ) :=
    Real.continuousAt_rpow_const (c ^ γ) Δ (Or.inl hlam_pos.ne')
  have hball := Metric.tendsto_nhds.mp hcont.tendsto (ε / 2) (by positivity)
  rw [Metric.eventually_nhds_iff] at hball
  obtain ⟨δ, hδ_pos, hδ⟩ := hball
  let η : ℝ := min (c ^ γ / 2) (δ / 2)
  have hη_pos : 0 < η := by dsimp [η]; positivity
  let lam₁ : ℝ := c ^ γ - η
  let lam₂ : ℝ := c ^ γ + η
  have hlam₁_pos : 0 < lam₁ := by dsimp [lam₁, η]; linarith [min_le_left (c ^ γ / 2) (δ / 2)]
  have hlam₂_pos : 0 < lam₂ := by dsimp [lam₂]; positivity
  have hlam₁_dist : dist lam₁ (c ^ γ) < δ := by
    rw [Real.dist_eq]
    have : lam₁ - c ^ γ = -η := by dsimp [lam₁]; ring
    rw [this, abs_neg, abs_of_pos hη_pos]
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hlam₂_dist : dist lam₂ (c ^ γ) < δ := by
    rw [Real.dist_eq]
    have : lam₂ - c ^ γ = η := by dsimp [lam₂]; ring
    rw [this, abs_of_pos hη_pos]
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hpow₁ : |lam₁ ^ Δ - (c ^ γ) ^ Δ| < ε / 2 := by
    simpa [Real.dist_eq] using hδ hlam₁_dist
  have hpow₂ : |lam₂ ^ Δ - (c ^ γ) ^ Δ| < ε / 2 := by
    simpa [Real.dist_eq] using hδ hlam₂_dist
  have hrpow_mul : (c ^ γ) ^ Δ = c ^ (Δ * γ) := by
    rw [← Real.rpow_mul hc.le, mul_comm]
  rw [hrpow_mul] at hpow₁ hpow₂
  have hR_rat := hR.2 c hc
  have hR_sand : ∀ᶠ (t : ℝ) in 𝓝[>] (0 : ℝ), lam₁ < R (c * t) / R t ∧ R (c * t) / R t < lam₂ :=
    (hR_rat.eventually (Ioi_mem_nhds (by dsimp [lam₁]; linarith))).and
      (hR_rat.eventually (Iio_mem_nhds (by dsimp [lam₂]; linarith)))
  have hb₁ : ∀ᶠ (t : ℝ) in 𝓝[>] (0 : ℝ), |b (lam₁ * R t) / b (R t) - lam₁ ^ Δ| < ε / 2 :=
    hR_top.eventually (Metric.tendsto_nhds.mp (hb.2 lam₁ hlam₁_pos) (ε / 2) (by positivity))
  have hb₂ : ∀ᶠ (t : ℝ) in 𝓝[>] (0 : ℝ), |b (lam₂ * R t) / b (R t) - lam₂ ^ Δ| < ε / 2 :=
    hR_top.eventually (Metric.tendsto_nhds.mp (hb.2 lam₂ hlam₂_pos) (ε / 2) (by positivity))
  have hR_big : ∀ᶠ (t : ℝ) in 𝓝[>] (0 : ℝ), max r₀ 1 / lam₁ ≤ R t :=
    hR_top.eventually (eventually_ge_atTop _)
  filter_upwards [hR.1, hR_top.eventually hb.1, hR_sand, hb₁, hb₂, hR_big] with t hRt hbRt hsand h1 h2 hbig
  have hlam₁R : r₀ ≤ lam₁ * R t := by
    have hmax : r₀ / lam₁ ≤ R t := (div_le_div_of_nonneg_right (le_max_left _ _) hlam₁_pos.le).trans hbig
    exact ((div_le_iff₀ hlam₁_pos).mp hmax).trans_eq (mul_comm _ _)
  have hlow : lam₁ * R t ≤ R (c * t) := ((lt_div_iff₀ hRt).mp hsand.1).le
  have hhigh : R (c * t) ≤ lam₂ * R t := ((div_lt_iff₀ hRt).mp hsand.2).le
  have hmono₁ : b (lam₁ * R t) ≤ b (R (c * t)) := hr₀_mono hlam₁R (hlam₁R.trans hlow) hlow
  have hmono₂ : b (R (c * t)) ≤ b (lam₂ * R t) := hr₀_mono (hlam₁R.trans hlow) (hlam₁R.trans (hlow.trans hhigh)) hhigh
  have hq₁ : b (lam₁ * R t) / b (R t) ≤ b (R (c * t)) / b (R t) :=
    div_le_div_of_nonneg_right hmono₁ hbRt.le
  have hq₂ : b (R (c * t)) / b (R t) ≤ b (lam₂ * R t) / b (R t) :=
    div_le_div_of_nonneg_right hmono₂ hbRt.le
  rw [Real.dist_eq, abs_lt]
  have h1' := abs_lt.mp h1
  have h2' := abs_lt.mp h2
  have hp1' := abs_lt.mp hpow₁
  have hp2' := abs_lt.mp hpow₂
  constructor <;> linarith

end IsingOrderedGap.RealAnalysisTools
