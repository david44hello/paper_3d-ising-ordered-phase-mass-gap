-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Earlier material and modification notices are listed in NOTICE.
module

public import IsingOrderedGap.Defs.Core
public import IsingOrderedGap.Defs.Inputs
public import IsingOrderedGap.Proofs.Ising.Finite
public import IsingOrderedGap.Proofs.Ising.Griffiths
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Local deductions for Part Eight v2 Proposition 4.1 and version 3 Lemma A.7

These lemmas use explicit comparison data, including the interpolation
hypotheses in Step 4 and the finite-volume density estimates in A.7.

1. **Step 1 (`local_261G_step1_*`):** multi-scale geometric telescoping transport
   `c (r/u)^{-E-ε} ≤ D_J(e, r) / D_J(e, u) ≤ C (r/u)^{-E+ε}`, two-bond covariance comparability
   `c₀ D_J(e, r) D_J(f, r) ≤ Cov_J(B_e, B_f) ≤ C₀ D_J(e, r) D_J(f, r)`, and rank-1 energy-channel
   OPE contraction `|CondMean_J(Y - b B_e) - const| ≤ C b D_J(e, r) (s/r)^ω`.
2. **Step 2 (`local_261G_step2_three_bond_ratio`, `local_261G_step2_log_cov_gronwall`,
   `local_261G_step2_gronwall_bootstrap`):** finite-volume Gibbs covariance third-cumulant
   derivative `∂/∂J_g Cov_J(B_e, B_f) = E_J[\bar B_e \bar B_f \bar B_g]`, 3D shell summation for
   `E + ε < 3`, three-bond ratio reconstruction of `D_J(e, r)²`, log-covariance Gronwall inequality,
   exterior shell-density stability, and the `g(v) = exp(-(3/2) I(v))` differential bootstrap
   yielding `M(v) ≤ 2 C₂ d_r` and `c_low d_r ≤ D_{J(v)}(e, r) ≤ C_high d_r`.
3. **Step 4 (`local_261G_step4_heated_cov_lower_and_upper`):**
   - (a) Constructive smooth normalized averages `ν₁, ν₂` in two disjoint balls of size `≍ r` at
     distance `∈ [r, 2r]` from `z` and heated covariance lower bound
     `Cov_{μ_β^f}(B_e, X_{ν₁} X_{ν₂}) ≥ c₄ d_r A_r` from Steps 1 & 2 + critical 3-point positivity;
   - (b) Third-ball coupling integration + Griffiths monotonicity giving `(β - β_c) W(r) ≤ C₂ δ`
     whenever `(β - β_c) W(r) ≤ a`, and dyadic doubling up to `(β - β_c) W(⌊c₁ N⌋₊) ≤ C₂ δ`.
4. **Lemma A.7 (`lemma_A_7_join_bond`):**
   - (i) Exact finite-graph Markov conditional-mean locality on any `F : FiniteGraph V`
     satisfying `IsHomogeneousInCube F ι β z (C₂ * r)`, proving that the conditional Gibbs mean of
     `Y - b B_e` on `F` given all spins at Euclidean distance `> r/8` from `z` equals the
     homogeneous lattice conditional mean and inherits `≤ C b d_r (s/r)^ω` from Steps 1 & 2;
   - (ii) Conditional-expectation pull-out identities `E_F[(B_e - E_μ B_e) X] = E_μ[u X D]` and
     `E_F[B_e - E_μ B_e] = E_μ[u (D - 1)]`, `L²(μ)` Cauchy–Schwarz density transfer from `μ = μ_β^f`
     to `F` with `|D - 1| ≤ ε₂ = C (A_{C₂ r} / A_{3 r})^{1/2}`, and combination with (i) giving
     `Cov_F(Y, X_{ν₁} X_{ν₂}) ≥ (c₄ / 4) b d_r A_r`.
-/

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators ENNReal

namespace IsingOrderedGap.AppA1Local261GProof

/-! ### 1. Local Proof of Part Eight v2 Proposition 4.1 Step 1 (Transport, Two-Bond Cov, Energy OPE) -/

/-- **Local proof of Part Eight Prop 4.1 Step 1 (multi-scale transport by geometric telescoping):**
Given a scale step `L > 1`, energy exponent `E > 1`, and `ε > 0` with `E + ε < 3`, if at every
single step `[w, L * w]` (`r₀ ≤ w`, `L * w ≤ N_max`) the heated prediction norm `D` satisfies the
perturbed critical transfer ratio `L ^ (-E - ε) ≤ D (L * w) / D w ≤ L ^ (-E + ε)` and short-range
comparability `c_step ≤ D r' / D w ≤ C_step` for `w ≤ r' ≤ min (L * w) N_max`, then for all
`r₀ ≤ u ≤ r ≤ N_max`:
`c_step * (r / u) ^ (-E - ε) ≤ D r / D u` and
`D r / D u ≤ (C_step * max 1 (L ^ (E - ε))) * (r / u) ^ (-E + ε)`. -/
theorem local_261G_step1_multiscale_transport
    {D : ℝ → ℝ} {L E ε r₀ N_max c_step C_step : ℝ}
    (hL : 1 < L) (hE : 1 < E) (hε : 0 < ε) (_hEε : E + ε < 3)
    (hr₀ : 0 < r₀) (hc_step : 0 < c_step) (hC_step : 0 < C_step)
    (hD_pos : ∀ w, r₀ ≤ w → w ≤ N_max → 0 < D w)
    (h_single : ∀ w, r₀ ≤ w → L * w ≤ N_max →
      L ^ (-E - ε) ≤ D (L * w) / D w ∧ D (L * w) / D w ≤ L ^ (-E + ε))
    (h_short : ∀ w r', r₀ ≤ w → w ≤ r' → r' ≤ L * w → r' ≤ N_max →
      c_step ≤ D r' / D w ∧ D r' / D w ≤ C_step) :
    let c_tr := c_step
    let C_tr := C_step * max 1 (L ^ (E - ε))
    0 < c_tr ∧ 0 < C_tr ∧
    ∀ u r : ℝ, r₀ ≤ u → u ≤ r → r ≤ N_max →
      c_tr * (r / u) ^ (-E - ε) ≤ D r / D u ∧
      D r / D u ≤ C_tr * (r / u) ^ (-E + ε) := by
  have hL_pos : 0 < L := by linarith
  refine ⟨hc_step, mul_pos hC_step (lt_of_lt_of_le zero_lt_one (le_max_left _ _)), ?_⟩
  intro u r hu_ge hur hr_le
  have hu_pos : 0 < u := lt_of_lt_of_le hr₀ hu_ge
  have hr_pos : 0 < r := lt_of_lt_of_le hu_pos hur
  -- Find the unique integer `k : ℕ` with `L ^ k * u ≤ r < L ^ (k + 1) * u`.
  have hex : ∃ m : ℕ, r / u < L ^ (m + 1) := by
    have htop : Tendsto (fun m : ℕ => L ^ m) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt hL
    obtain ⟨M, hM⟩ := (htop.eventually (eventually_gt_atTop (r / u))).exists
    exact ⟨M, lt_of_lt_of_le hM (pow_le_pow_right₀ hL.le (Nat.le_succ M))⟩
  classical
  let k : ℕ := Nat.find hex
  have hk_ub : r / u < L ^ (k + 1) := Nat.find_spec hex
  have hk_lb : L ^ k ≤ r / u := by
    rcases eq_zero_or_pos k with hk0 | hk_pos
    · rw [hk0, pow_zero]
      exact (one_le_div hu_pos).mpr hur
    · let m : ℕ := k - 1
      have hkm : m + 1 = k := Nat.sub_add_cancel hk_pos
      have hlt : m < Nat.find hex := by change m < k; omega
      have hnot : ¬ (r / u < L ^ (m + 1)) := Nat.find_min hex hlt
      rw [hkm] at hnot
      exact not_lt.mp hnot
  have hLk_u_le_r : L ^ k * u ≤ r := (le_div_iff₀ hu_pos).mp hk_lb
  have hr_lt_Lk1 : r < L * (L ^ k * u) := by
    have h1 : r < L ^ (k + 1) * u := (div_lt_iff₀ hu_pos).mp hk_ub
    simpa [pow_succ', mul_assoc] using h1
  -- Telescope across `j = 0, ..., k`
  have htele : ∀ j : ℕ, j ≤ k →
      (L ^ (-E - ε)) ^ j ≤ D (L ^ j * u) / D u ∧
      D (L ^ j * u) / D u ≤ (L ^ (-E + ε)) ^ j := by
    intro j
    induction j with
    | zero =>
      intro _
      have hDu : 0 < D u := hD_pos u hu_ge (hur.trans hr_le)
      simp [div_self hDu.ne']
    | succ m ih =>
      intro hm
      have hm_le : m ≤ k := Nat.le_of_succ_le hm
      obtain ⟨ih1, ih2⟩ := ih hm_le
      have hLm_ge : r₀ ≤ L ^ m * u := by
        have h1 : (1 : ℝ) ≤ L ^ m := one_le_pow₀ hL.le
        nlinarith
      have hLm1_le : L * (L ^ m * u) ≤ N_max := by
        have hpow : L ^ (m + 1) ≤ L ^ k := pow_le_pow_right₀ hL.le hm
        have hmul : L ^ (m + 1) * u ≤ L ^ k * u := mul_le_mul_of_nonneg_right hpow hu_pos.le
        calc L * (L ^ m * u) = L ^ (m + 1) * u := by rw [pow_succ']; ring
          _ ≤ L ^ k * u := hmul
          _ ≤ r := hLk_u_le_r
          _ ≤ N_max := hr_le
      obtain ⟨hs1, hs2⟩ := h_single (L ^ m * u) hLm_ge hLm1_le
      have hLm_le_N : L ^ m * u ≤ N_max := by
        have h1 : 1 * (L ^ m * u) ≤ L * (L ^ m * u) :=
          mul_le_mul_of_nonneg_right hL.le (by positivity)
        linarith
      have hLm1_ge : r₀ ≤ L * (L ^ m * u) := by
        have h1 : 1 * (L ^ m * u) ≤ L * (L ^ m * u) :=
          mul_le_mul_of_nonneg_right hL.le (by positivity)
        linarith
      have hDm_pos : 0 < D (L ^ m * u) := hD_pos (L ^ m * u) hLm_ge hLm_le_N
      have hDLm_pos : 0 < D (L * (L ^ m * u)) := hD_pos (L * (L ^ m * u)) hLm1_ge hLm1_le
      have hDu_pos : 0 < D u := hD_pos u hu_ge (hur.trans hr_le)
      have hsplit : D (L ^ (m + 1) * u) / D u =
          (D (L * (L ^ m * u)) / D (L ^ m * u)) * (D (L ^ m * u) / D u) := by
        have heq : L ^ (m + 1) * u = L * (L ^ m * u) := by rw [pow_succ']; ring
        rw [heq]
        field_simp [hDm_pos.ne', hDu_pos.ne']
      rw [hsplit]
      constructor
      · rw [pow_succ']
        exact mul_le_mul hs1 ih1 (pow_nonneg (Real.rpow_nonneg hL_pos.le _) m)
          (div_nonneg hDLm_pos.le hDm_pos.le)
      · rw [pow_succ']
        exact mul_le_mul hs2 ih2 (div_nonneg hDm_pos.le hDu_pos.le)
          (Real.rpow_nonneg hL_pos.le _)
  obtain ⟨htele_lo, htele_hi⟩ := htele k le_rfl
  have hLk_ge : r₀ ≤ L ^ k * u := by
    have h1 : (1 : ℝ) ≤ L ^ k := one_le_pow₀ hL.le
    nlinarith
  obtain ⟨hshort_lo, hshort_hi⟩ :=
    h_short (L ^ k * u) r hLk_ge hLk_u_le_r hr_lt_Lk1.le hr_le
  have hDLk_pos : 0 < D (L ^ k * u) := hD_pos (L ^ k * u) hLk_ge (hLk_u_le_r.trans hr_le)
  have hDu_pos : 0 < D u := hD_pos u hu_ge (hur.trans hr_le)
  have hprod_eq : D r / D u = (D r / D (L ^ k * u)) * (D (L ^ k * u) / D u) := by
    field_simp [hDLk_pos.ne', hDu_pos.ne']
  have hpow_lo_eq : (L ^ (-E - ε)) ^ k = (L ^ k) ^ (-E - ε) := by
    rw [← Real.rpow_natCast (L ^ (-E - ε)) k, ← Real.rpow_mul hL_pos.le,
      ← Real.rpow_natCast L k, ← Real.rpow_mul hL_pos.le, mul_comm]
  have hpow_hi_eq : (L ^ (-E + ε)) ^ k = (L ^ k) ^ (-E + ε) := by
    rw [← Real.rpow_natCast (L ^ (-E + ε)) k, ← Real.rpow_mul hL_pos.le,
      ← Real.rpow_natCast L k, ← Real.rpow_mul hL_pos.le, mul_comm]
  rw [hprod_eq]
  constructor
  · have hexp_neg : -E - ε ≤ 0 := by linarith
    have hLk_pos : 0 < L ^ k := pow_pos hL_pos k
    have hrpow_lo : (r / u) ^ (-E - ε) ≤ (L ^ k) ^ (-E - ε) :=
      Real.rpow_le_rpow_of_nonpos hLk_pos hk_lb hexp_neg
    rw [hpow_lo_eq] at htele_lo
    exact mul_le_mul hshort_lo (hrpow_lo.trans htele_lo) (by positivity)
      (hc_step.le.trans hshort_lo)
  · rw [hpow_hi_eq] at htele_hi
    have hru_pos : 0 < r / u := div_pos hr_pos hu_pos
    have hpow_cmp : (L ^ k) ^ (-E + ε) ≤ max 1 (L ^ (E - ε)) * (r / u) ^ (-E + ε) := by
      rcases le_total (-E + ε) 0 with hneg | hpos
      · have hdiv_le : (r / u) / L ≤ L ^ k := by
          rw [div_le_iff₀ hL_pos]
          have : r / u ≤ L ^ (k + 1) := hk_ub.le
          simpa [pow_succ] using this
        have hdiv_pos : 0 < (r / u) / L := div_pos hru_pos hL_pos
        have h1 : (L ^ k) ^ (-E + ε) ≤ ((r / u) / L) ^ (-E + ε) :=
          Real.rpow_le_rpow_of_nonpos hdiv_pos hdiv_le hneg
        have h2 : ((r / u) / L) ^ (-E + ε) = L ^ (E - ε) * (r / u) ^ (-E + ε) := by
          rw [Real.div_rpow hru_pos.le hL_pos.le, div_eq_mul_inv,
            ← Real.rpow_neg hL_pos.le, neg_add', neg_neg, sub_eq_add_neg, mul_comm]
        rw [h2] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      · have h1 : (L ^ k) ^ (-E + ε) ≤ (r / u) ^ (-E + ε) :=
          Real.rpow_le_rpow (by positivity) hk_lb hpos
        calc (L ^ k) ^ (-E + ε) ≤ 1 * (r / u) ^ (-E + ε) := by simpa using h1
          _ ≤ max 1 (L ^ (E - ε)) * (r / u) ^ (-E + ε) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    calc (D r / D (L ^ k * u)) * (D (L ^ k * u) / D u)
        ≤ C_step * (max 1 (L ^ (E - ε)) * (r / u) ^ (-E + ε)) :=
          mul_le_mul hshort_hi (htele_hi.trans hpow_cmp)
            (div_nonneg hDLk_pos.le hDu_pos.le) hC_step.le
      _ = C_step * max 1 (L ^ (E - ε)) * (r / u) ^ (-E + ε) := by ring

/-- **Local proof of Part Eight Prop 4.1 Step 1 (energy-channel OPE contraction):**
If at scale `s` (`s ≤ r`) the mean-zero smooth two-spin product `Y - E_J Y` decomposes into the
rank-1 bond energy mode `b * (B_e - E_J B_e)` with `c_b * (A_s / D_s) ≤ b ≤ C_b * (A_s / D_s)`
plus an orthogonal higher-dimension even remainder `R_s` of `L²` norm `≤ C_R * A_s`, and predicting
`R_s` to radius `r` (or `r / 8`) gains the spectral-gap factor `C_pred * (D_r / D_s) * (s / r) ^ ω`,
then the exterior conditional mean of `Y - b B_e` differs from `c_star = E_J Y - b E_J B_e` by at most
`C_ope * b * D_r * (s / r) ^ ω` with `C_ope = C_pred * C_R / c_b`. -/
theorem local_261G_step1_ope_contraction
    {A_s D_s D_r b R_s_norm cond_diff c_b C_R C_pred s_over_r ω : ℝ}
    (hAs : 0 < A_s) (hDs : 0 < D_s) (hDr : 0 < D_r)
    (hcb : 0 < c_b) (hCR : 0 ≤ C_R) (hCpred : 0 ≤ C_pred)
    (hsr : 0 ≤ s_over_r) (_hω : 0 < ω)
    (hb_lo : c_b * (A_s / D_s) ≤ b)
    (hR_norm : R_s_norm ≤ C_R * A_s)
    (hcond : |cond_diff| ≤ C_pred * (D_r / D_s) * s_over_r ^ ω * R_s_norm) :
    0 < b ∧ |cond_diff| ≤ (C_pred * C_R / c_b) * b * D_r * s_over_r ^ ω := by
  have hb_pos : 0 < b := lt_of_lt_of_le (by positivity) hb_lo
  refine ⟨hb_pos, ?_⟩
  have hAs_le : A_s / D_s ≤ b / c_b := (le_div_iff₀' hcb).mpr hb_lo
  have hsr_nn : 0 ≤ s_over_r ^ ω := Real.rpow_nonneg hsr ω
  calc |cond_diff|
      ≤ C_pred * (D_r / D_s) * s_over_r ^ ω * (C_R * A_s) :=
        hcond.trans (mul_le_mul_of_nonneg_left hR_norm (by positivity))
    _ = C_pred * C_R * D_r * s_over_r ^ ω * (A_s / D_s) := by
        field_simp [hDs.ne']
    _ ≤ C_pred * C_R * D_r * s_over_r ^ ω * (b / c_b) :=
        mul_le_mul_of_nonneg_left hAs_le (by positivity)
    _ = (C_pred * C_R / c_b) * b * D_r * s_over_r ^ ω := by
        field_simp [hcb.ne']

/-- **Local proof of Part Eight Prop 4.1 Step 1 (two-bond covariance comparability):**
From shell prediction upper bound `Cov_J(B_e, B_f) ≤ C₀ * D_e * D_f` and two mesoscopic scale-`u`
(`u = κ * r`) smooth two-spin probes `Y_e, Y_f` whose heated 4-spin covariance is within
`η * A_u²` of the positive critical energy–energy covariance `≥ c_ee * (d_r / d_u)² * A_u²`
(with `D_e(u) / D_e(r) ≥ c_tr * κ ^ (-E - ε)` and `D_f(u) / D_f(r) ≥ c_tr * κ ^ (-E - ε)`? Wait:
even directly from `b_e ≤ C_b * (A_u / D_e_u)`, `b_f ≤ C_b * (A_u / D_f_u)` with
`D_e_u ≥ c_step * D_e_r`, `D_f_u ≥ c_step * D_f_r` at fixed ratio `κ = u / r ∈ (0, 1)`),
deduce `c₀ * D_e_r * D_f_r ≤ cov_ef ∧ cov_ef ≤ C₀ * D_e_r * D_f_r` with explicit `c₀ > 0`! -/
theorem local_261G_step1_two_bond_cov
    {D_e_r D_f_r D_e_u D_f_u A_u b_e b_f cov_ef cov_YeYf_J cov_YeYf_c
     C₀ C_b c_step c_ee_u η C_rem κ ω : ℝ}
    (hDe : 0 < D_e_r) (hDf : 0 < D_f_r) (hDeu : 0 < D_e_u) (hDfu : 0 < D_f_u)
    (hAu : 0 < A_u) (hbe : 0 < b_e) (hbf : 0 < b_f)
    (_hC₀ : 0 < C₀) (hCb : 0 < C_b) (hc_step : 0 < c_step) (hcee : 0 < c_ee_u)
    (_hκ : 0 ≤ κ)
    (hcov_ub : cov_ef ≤ C₀ * D_e_r * D_f_r)
    (hbe_ub : b_e ≤ C_b * (A_u / D_e_u))
    (hbf_ub : b_f ≤ C_b * (A_u / D_f_u))
    (hDe_ratio : c_step * D_e_r ≤ D_e_u)
    (hDf_ratio : c_step * D_f_r ≤ D_f_u)
    (hcrit_ee : c_ee_u * A_u ^ 2 ≤ cov_YeYf_c)
    (hclose : |cov_YeYf_J - cov_YeYf_c| ≤ η * A_u ^ 2)
    (hope : |cov_YeYf_J - b_e * b_f * cov_ef| ≤ C_rem * b_e * b_f * D_e_r * D_f_r * κ ^ ω)
    (hη_small : η ≤ c_ee_u / 2)
    (hκ_small : C_rem * κ ^ ω ≤ (c_ee_u * c_step ^ 2) / (4 * C_b ^ 2)) :
    let c₀ := (c_ee_u * c_step ^ 2) / (4 * C_b ^ 2)
    0 < c₀ ∧ c₀ * D_e_r * D_f_r ≤ cov_ef ∧ cov_ef ≤ C₀ * D_e_r * D_f_r := by
  refine ⟨by positivity, ?_, hcov_ub⟩
  have hYeYf_lb : (c_ee_u / 2) * A_u ^ 2 ≤ cov_YeYf_J := by
    have h1 := (abs_le.mp hclose).1
    nlinarith
  have hbebf_pos : 0 < b_e * b_f := mul_pos hbe hbf
  have hbebf_ub : b_e * b_f ≤ C_b ^ 2 * A_u ^ 2 / (D_e_u * D_f_u) := by
    have hmul := mul_le_mul hbe_ub hbf_ub hbf.le (by positivity)
    calc b_e * b_f ≤ (C_b * (A_u / D_e_u)) * (C_b * (A_u / D_f_u)) := hmul
      _ = C_b ^ 2 * A_u ^ 2 / (D_e_u * D_f_u) := by ring
  have hratio_lb : ((c_ee_u * c_step ^ 2) / (2 * C_b ^ 2)) * (D_e_r * D_f_r) ≤
      cov_YeYf_J / (b_e * b_f) := by
    have h1 : (D_e_u * D_f_u) / (C_b ^ 2 * A_u ^ 2) ≤ 1 / (b_e * b_f) := by
      have hinv := one_div_le_one_div_of_le hbebf_pos hbebf_ub
      rwa [one_div_div] at hinv
    have h2 : c_step ^ 2 * (D_e_r * D_f_r) ≤ D_e_u * D_f_u := by
      have hm := mul_le_mul hDe_ratio hDf_ratio (by positivity) hDeu.le
      linarith [show (c_step * D_e_r) * (c_step * D_f_r) = c_step ^ 2 * (D_e_r * D_f_r) by ring]
    calc ((c_ee_u * c_step ^ 2) / (2 * C_b ^ 2)) * (D_e_r * D_f_r)
        = (c_ee_u / (2 * C_b ^ 2)) * (c_step ^ 2 * (D_e_r * D_f_r)) := by ring
      _ ≤ (c_ee_u / (2 * C_b ^ 2)) * (D_e_u * D_f_u) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = ((c_ee_u / 2) * A_u ^ 2) * ((D_e_u * D_f_u) / (C_b ^ 2 * A_u ^ 2)) := by
          field_simp [hAu.ne', hCb.ne']
      _ ≤ cov_YeYf_J * (1 / (b_e * b_f)) :=
          mul_le_mul hYeYf_lb h1 (by positivity) (le_trans (by positivity) hYeYf_lb)
      _ = cov_YeYf_J / (b_e * b_f) := (div_eq_mul_one_div _ _).symm
  have hope_lb : cov_YeYf_J - C_rem * b_e * b_f * D_e_r * D_f_r * κ ^ ω ≤ b_e * b_f * cov_ef := by
    have h1 := (abs_le.mp hope).2
    linarith
  have hdiv := (div_le_iff₀' hbebf_pos).mpr hope_lb
  have hdiv_eq :
      (cov_YeYf_J - C_rem * b_e * b_f * D_e_r * D_f_r * κ ^ ω) / (b_e * b_f) =
      cov_YeYf_J / (b_e * b_f) - C_rem * κ ^ ω * (D_e_r * D_f_r) := by
    field_simp [hbebf_pos.ne']
  rw [hdiv_eq] at hdiv
  have hrem_ub : C_rem * κ ^ ω * (D_e_r * D_f_r) ≤
      ((c_ee_u * c_step ^ 2) / (4 * C_b ^ 2)) * (D_e_r * D_f_r) :=
    mul_le_mul_of_nonneg_right hκ_small (by positivity)
  have hhalf :
      ((c_ee_u * c_step ^ 2) / (2 * C_b ^ 2)) * (D_e_r * D_f_r) -
        ((c_ee_u * c_step ^ 2) / (4 * C_b ^ 2)) * (D_e_r * D_f_r) =
      ((c_ee_u * c_step ^ 2) / (4 * C_b ^ 2)) * D_e_r * D_f_r := by
    field_simp [hCb.ne']; ring
  linarith

/-! ### 2. Local Proof of Part Eight v2 Proposition 4.1 Step 2 -/

section FiniteGibbsCalculus

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Perturbation Hamiltonian `(1 / 2) ∑_{u, v} ΔJ u v σ_u σ_v` along a coupling direction `ΔJ`. -/
noncomputable def couplingPerturb (ΔJ : V → V → ℝ) (σ : V → Bool) : ℝ :=
  (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, ΔJ u v * (spin (σ u) * spin (σ v))

/-- **Finite-volume Gibbs mean derivative (`∂/∂t E_{J₀ + t ΔJ}[F] = Cov_{J₀ + t ΔJ}(F, H_Δ)`):**
used in both Step 2 and Step 4(b) of Part Eight Proposition 4.1. -/
theorem hasDerivAt_gibbsMean_coupling
    (J₀ ΔJ : V → V → ℝ) (g : V → ℝ) (F : (V → Bool) → ℝ) (t₀ : ℝ) :
    HasDerivAt (fun t => gibbsMean (fun u v => J₀ u v + t * ΔJ u v) g F)
      (gibbsCov (fun u v => J₀ u v + t₀ * ΔJ u v) g F (couplingPerturb ΔJ)) t₀ := by
  let Jt : ℝ → V → V → ℝ := fun t u v => J₀ u v + t * ΔJ u v
  have hinter : ∀ (t : ℝ) (σ : V → Bool),
      interaction (Jt t) g σ = interaction J₀ g σ + t * couplingPerturb ΔJ σ := by
    intro t σ
    have hsum : ∑ u : V, ∑ v : V, (J₀ u v + t * ΔJ u v) * (spin (σ u) * spin (σ v)) =
        (∑ u : V, ∑ v : V, J₀ u v * (spin (σ u) * spin (σ v))) +
        t * ∑ u : V, ∑ v : V, ΔJ u v * (spin (σ u) * spin (σ v)) := by
      simp_rw [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
    unfold interaction couplingPerturb
    dsimp only [Jt]
    rw [hsum]
    ring
  have hw_deriv : ∀ σ : V → Bool,
      HasDerivAt (fun t => weight (Jt t) g σ)
        (weight (Jt t₀) g σ * couplingPerturb ΔJ σ) t₀ := by
    intro σ
    have hlin : HasDerivAt (fun t => interaction J₀ g σ + t * couplingPerturb ΔJ σ)
        (couplingPerturb ΔJ σ) t₀ := by
      simpa using (hasDerivAt_id t₀).mul_const (couplingPerturb ΔJ σ) |>.const_add (interaction J₀ g σ)
    have hexp := hlin.exp
    simpa only [weight, hinter] using hexp
  have hnum_deriv :
      HasDerivAt (fun t => ∑ σ : V → Bool, weight (Jt t) g σ * F σ)
        (∑ σ : V → Bool, weight (Jt t₀) g σ * (F σ * couplingPerturb ΔJ σ)) t₀ := by
    have h1 := HasDerivAt.sum fun (σ : V → Bool) (_ : σ ∈ Finset.univ) =>
      (hw_deriv σ).mul_const (F σ)
    simpa only [Finset.sum_fn, mul_right_comm _ _ (F _), mul_assoc] using h1
  have hden_deriv :
      HasDerivAt (fun t => partitionFn (Jt t) g)
        (∑ σ : V → Bool, weight (Jt t₀) g σ * couplingPerturb ΔJ σ) t₀ := by
    have h1 := HasDerivAt.sum fun (σ : V → Bool) (_ : σ ∈ Finset.univ) => hw_deriv σ
    simpa only [partitionFn, Finset.sum_fn] using h1
  have hZ_pos : 0 < partitionFn (Jt t₀) g := partitionFn_pos (Jt t₀) g
  have hquot := hnum_deriv.div hden_deriv hZ_pos.ne'
  refine hquot.congr_deriv ?_
  unfold gibbsCov gibbsMean
  dsimp only [Jt] at hZ_pos ⊢
  field_simp [hZ_pos.ne']

/-- **Finite-volume Gibbs covariance derivative (Part Eight Prop 4.1 Step 2 cumulant formula):**
`∂/∂t Cov_{J₀ + t ΔJ}(F, G) = E_{J₀ + t ΔJ}[(F - E F) (G - E G) (H_Δ - E H_Δ)]`.
In particular, raising a single bond `g` gives `∂/∂J_g Cov_J(B_e, B_f) = E_J[\bar B_e \bar B_f \bar B_g]`. -/
theorem hasDerivAt_gibbsCov_coupling
    (J₀ ΔJ : V → V → ℝ) (g : V → ℝ) (F G : (V → Bool) → ℝ) (t₀ : ℝ) :
    let Jt : ℝ → V → V → ℝ := fun t u v => J₀ u v + t * ΔJ u v
    let EF := gibbsMean (Jt t₀) g F
    let EG := gibbsMean (Jt t₀) g G
    let EH := gibbsMean (Jt t₀) g (couplingPerturb ΔJ)
    HasDerivAt (fun t => gibbsCov (Jt t) g F G)
      (gibbsMean (Jt t₀) g (fun σ => (F σ - EF) * (G σ - EG) * (couplingPerturb ΔJ σ - EH))) t₀ := by
  intro Jt EF EG EH
  have hdFG : HasDerivAt (fun t => gibbsMean (Jt t) g (fun σ => F σ * G σ))
      (gibbsCov (Jt t₀) g (fun σ => F σ * G σ) (couplingPerturb ΔJ)) t₀ :=
    hasDerivAt_gibbsMean_coupling J₀ ΔJ g (fun σ => F σ * G σ) t₀
  have hdF : HasDerivAt (fun t => gibbsMean (Jt t) g F)
      (gibbsCov (Jt t₀) g F (couplingPerturb ΔJ)) t₀ :=
    hasDerivAt_gibbsMean_coupling J₀ ΔJ g F t₀
  have hdG : HasDerivAt (fun t => gibbsMean (Jt t) g G)
      (gibbsCov (Jt t₀) g G (couplingPerturb ΔJ)) t₀ :=
    hasDerivAt_gibbsMean_coupling J₀ ΔJ g G t₀
  have hcov : HasDerivAt (fun t => gibbsCov (Jt t) g F G)
      (gibbsCov (Jt t₀) g (fun σ => F σ * G σ) (couplingPerturb ΔJ) -
        (gibbsCov (Jt t₀) g F (couplingPerturb ΔJ) * EG +
         EF * gibbsCov (Jt t₀) g G (couplingPerturb ΔJ))) t₀ :=
    hdFG.sub (hdF.mul hdG)
  refine hcov.congr_deriv ?_
  set Z := partitionFn (Jt t₀) g
  have hZ_pos : 0 < Z := partitionFn_pos (Jt t₀) g
  have hZ_eq : ∑ σ : V → Bool, weight (Jt t₀) g σ = Z := rfl
  set SF := ∑ σ : V → Bool, weight (Jt t₀) g σ * F σ
  set SG := ∑ σ : V → Bool, weight (Jt t₀) g σ * G σ
  set SH := ∑ σ : V → Bool, weight (Jt t₀) g σ * couplingPerturb ΔJ σ
  have hnum_eq :
      ∑ x : V → Bool,
        weight (Jt t₀) g x *
          ((F x - SF / Z) * (G x - SG / Z) * (couplingPerturb ΔJ x - SH / Z)) =
      (∑ x : V → Bool, weight (Jt t₀) g x * (F x * G x * couplingPerturb ΔJ x)) -
      (∑ x : V → Bool, weight (Jt t₀) g x * (F x * couplingPerturb ΔJ x)) * (SG / Z) -
      (∑ x : V → Bool, weight (Jt t₀) g x * (G x * couplingPerturb ΔJ x)) * (SF / Z) -
      (∑ x : V → Bool, weight (Jt t₀) g x * (F x * G x)) * (SH / Z) +
      2 * (SF * SG * SH / Z ^ 2) := by
    have hexp : ∀ x : V → Bool,
        weight (Jt t₀) g x *
          ((F x - SF / Z) * (G x - SG / Z) * (couplingPerturb ΔJ x - SH / Z)) =
        weight (Jt t₀) g x * (F x * G x * couplingPerturb ΔJ x) -
        (weight (Jt t₀) g x * (F x * couplingPerturb ΔJ x)) * (SG / Z) -
        (weight (Jt t₀) g x * (G x * couplingPerturb ΔJ x)) * (SF / Z) -
        (weight (Jt t₀) g x * (F x * G x)) * (SH / Z) +
        (weight (Jt t₀) g x * F x) * (SG * SH / Z ^ 2) +
        (weight (Jt t₀) g x * G x) * (SF * SH / Z ^ 2) +
        (weight (Jt t₀) g x * couplingPerturb ΔJ x) * (SF * SG / Z ^ 2) -
        weight (Jt t₀) g x * (SF * SG * SH / Z ^ 3) := fun _ => by ring
    simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hZ_eq]
    field_simp [hZ_pos.ne']
    ring
  unfold gibbsCov
  dsimp only [EF, EG, EH]
  unfold gibbsMean
  change _ = (∑ x : V → Bool,
      weight (Jt t₀) g x *
        ((F x - SF / Z) * (G x - SG / Z) * (couplingPerturb ΔJ x - SH / Z))) / Z
  rw [hnum_eq]
  change (∑ σ : V → Bool, weight (Jt t₀) g σ * (F σ * G σ * couplingPerturb ΔJ σ)) / Z -
      ((∑ σ : V → Bool, weight (Jt t₀) g σ * (F σ * G σ)) / Z) * (SH / Z) -
      ((((∑ σ : V → Bool, weight (Jt t₀) g σ * (F σ * couplingPerturb ΔJ σ)) / Z) -
          (SF / Z) * (SH / Z)) * (SG / Z) +
        (SF / Z) * (((∑ σ : V → Bool, weight (Jt t₀) g σ * (G σ * couplingPerturb ΔJ σ)) / Z) -
          (SG / Z) * (SH / Z))) = _
  field_simp [hZ_pos.ne']
  ring

end FiniteGibbsCalculus

/-- **Local proof of Part Eight Prop 4.1 Step 2 (3D shell bond sum for `E + ε < 3`):**
For any `α < 3` (where `α = E + ε < 3`) and integer radius `r ≥ 1`, summing `m² * (r / m)^α` over
shells `m ∈ {1, ..., r}` is bounded by `max 1 (1 / (3 - α)) * r³`. Consequently, summing
`D_{J(v)}(g, ρ_g) ≤ C_tr * M_v * (r / ρ_g)^α` over `≤ C_shell * m²` near-shell bonds at each
distance `m ≤ r` and `≤ C_ball * (K * r)³` outer bonds in `B_{K r}(e)` gives `≤ C₁ * r³ * M_v`. -/
theorem local_261G_step2_shell_bond_sum
    {α : ℝ} (hα : α < 3) (r : ℕ) (hr : 1 ≤ r) :
    ∑ m ∈ Finset.Icc 1 r, (m : ℝ) ^ 2 * ((r : ℝ) / (m : ℝ)) ^ α ≤
      max 1 (1 / (3 - α)) * (r : ℝ) ^ 3 := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hterm_eq : ∀ m ∈ Finset.Icc 1 r,
      (m : ℝ) ^ 2 * ((r : ℝ) / (m : ℝ)) ^ α = (r : ℝ) ^ α * (m : ℝ) ^ (2 - α) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    rw [Real.div_rpow hr_pos.le hm_pos.le, ← mul_div_assoc, mul_comm ((m : ℝ) ^ 2), mul_div_assoc,
      ← Real.rpow_natCast (m : ℝ) 2, ← Real.rpow_sub hm_pos]
    norm_num
  rw [Finset.sum_congr rfl hterm_eq, ← Finset.mul_sum]
  rcases le_or_gt α 2 with hα2 | hα2
  · -- Case `α ≤ 2`: `2 - α ≥ 0`, so `m ^ (2 - α) ≤ r ^ (2 - α)` for every `m ∈ [1, r]`.
    have hsum_le : ∑ m ∈ Finset.Icc 1 r, (m : ℝ) ^ (2 - α) ≤ (r : ℝ) * (r : ℝ) ^ (2 - α) := by
      calc ∑ m ∈ Finset.Icc 1 r, (m : ℝ) ^ (2 - α)
          ≤ ∑ _m ∈ Finset.Icc 1 r, (r : ℝ) ^ (2 - α) := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hm_le : (m : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hm).2
            exact Real.rpow_le_rpow (Nat.cast_nonneg m) hm_le (by linarith)
        _ = (r : ℝ) * (r : ℝ) ^ (2 - α) := by
            simp [Nat.card_Icc, show r + 1 - 1 = r by omega]
    calc (r : ℝ) ^ α * ∑ m ∈ Finset.Icc 1 r, (m : ℝ) ^ (2 - α)
        ≤ (r : ℝ) ^ α * ((r : ℝ) * (r : ℝ) ^ (2 - α)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 1 * (r : ℝ) ^ 3 := by
          have : (r : ℝ) ^ α * ((r : ℝ) * (r : ℝ) ^ (2 - α)) =
              (r : ℝ) ^ (α + 1 + (2 - α)) := by
            rw [← mul_assoc, ← Real.rpow_add_one hr_pos.ne', ← Real.rpow_add hr_pos]
          rw [this, show α + 1 + (2 - α) = (3 : ℝ) by ring, one_mul]
          exact (Real.rpow_natCast (r : ℝ) 3)
      _ ≤ max 1 (1 / (3 - α)) * (r : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · -- Case `2 < α < 3`: `p = 3 - α ∈ (0, 1)`, telescope via Mean Value Theorem on `x ↦ x ^ p`.
    let p : ℝ := 3 - α
    have hp_pos : 0 < p := by dsimp [p]; linarith
    have hp_lt1 : p < 1 := by dsimp [p]; linarith
    have hstep_mvt : ∀ k : ℕ,
        ((k + 1 : ℕ) : ℝ) ^ (2 - α) ≤ (((k + 1 : ℕ) : ℝ) ^ p - (k : ℝ) ^ p) / p := by
      intro k
      cases k with
      | zero =>
        simp only [Nat.zero_add, Nat.cast_one, Nat.cast_zero, Real.one_rpow,
          Real.zero_rpow hp_pos.ne', sub_zero]
        exact (one_le_div hp_pos).mpr hp_lt1.le
      | succ j =>
        have ha_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
        have hab : ((j + 1 : ℕ) : ℝ) < ((j + 1 + 1 : ℕ) : ℝ) := by push_cast; linarith
        have hcont : ContinuousOn (fun x : ℝ => x ^ p)
            (Icc ((j + 1 : ℕ) : ℝ) ((j + 1 + 1 : ℕ) : ℝ)) := by
          intro x hx
          exact (Real.continuousAt_rpow_const x p (Or.inl (lt_of_lt_of_le ha_pos hx.1).ne')).continuousWithinAt
        have hderiv : ∀ x ∈ Ioo ((j + 1 : ℕ) : ℝ) ((j + 1 + 1 : ℕ) : ℝ),
            HasDerivAt (fun y : ℝ => y ^ p) (p * x ^ (p - 1)) x := by
          intro x hx
          exact Real.hasDerivAt_rpow_const (Or.inl (lt_trans ha_pos hx.1).ne')
        obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun y : ℝ => y ^ p)
          (fun x : ℝ => p * x ^ (p - 1)) hab hcont hderiv
        have hsub1 : ((j + 1 + 1 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
        rw [hsub1, div_one] at hc_eq
        have hc_pos : 0 < c := lt_trans ha_pos hc_mem.1
        have hmono : ((j + 1 + 1 : ℕ) : ℝ) ^ (p - 1) ≤ c ^ (p - 1) :=
          Real.rpow_le_rpow_of_nonpos hc_pos hc_mem.2.le (by dsimp [p]; linarith)
        have hp_sub : p - 1 = 2 - α := by dsimp [p]; ring
        rw [← hp_sub, le_div_iff₀' hp_pos, ← hc_eq]
        exact mul_le_mul_of_nonneg_left hmono hp_pos.le
    have hreindex :
        ∑ m ∈ Finset.Icc 1 r, (m : ℝ) ^ (2 - α) =
        ∑ k ∈ Finset.range r, ((k + 1 : ℕ) : ℝ) ^ (2 - α) := by
      refine Finset.sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
      · intro m hm
        have hm' := Finset.mem_Icc.mp hm
        exact Finset.mem_range.mpr (by omega)
      · intro m₁ hm₁ m₂ hm₂ heq
        have h1 := (Finset.mem_Icc.mp hm₁).1
        have h2 := (Finset.mem_Icc.mp hm₂).1
        omega
      · intro k hk
        refine ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, ?_⟩, by omega⟩
        have hk' := Finset.mem_range.mp hk
        omega
      · intro m hm
        have h1 := (Finset.mem_Icc.mp hm).1
        rw [Nat.sub_add_cancel h1]
    rw [hreindex]
    have htele_sum :
        ∑ k ∈ Finset.range r, (((k + 1 : ℕ) : ℝ) ^ p - (k : ℝ) ^ p) / p =
        (r : ℝ) ^ p / p := by
      rw [← Finset.sum_div, Finset.sum_range_sub (fun k : ℕ => (k : ℝ) ^ p),
        Nat.cast_zero, Real.zero_rpow hp_pos.ne', sub_zero]
    have hsum_le : ∑ k ∈ Finset.range r, ((k + 1 : ℕ) : ℝ) ^ (2 - α) ≤ (r : ℝ) ^ p / p :=
      (Finset.sum_le_sum fun k _ => hstep_mvt k).trans_eq htele_sum
    calc (r : ℝ) ^ α * ∑ k ∈ Finset.range r, ((k + 1 : ℕ) : ℝ) ^ (2 - α)
        ≤ (r : ℝ) ^ α * ((r : ℝ) ^ p / p) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (1 / (3 - α)) * (r : ℝ) ^ 3 := by
          rw [← mul_div_assoc, ← Real.rpow_add hr_pos]
          have hsum_exp : α + p = ((3 : ℕ) : ℝ) := by dsimp [p]; norm_num
          rw [hsum_exp, Real.rpow_natCast]
          dsimp [p]; ring
      _ ≤ max 1 (1 / (3 - α)) * (r : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- **Theorem 1 (`local_261G_step2_three_bond_ratio`, Part Eight v2 Prop 4.1 Step 2):**
From the three-bond covariance comparability `c₀ * D(e) * D(f) ≤ Cov(B_e, B_f) ≤ C₀ * D(e) * D(f)`
for three bonds `e, f, g` at mutual distance `≍ r`, reconstructs `D(e)²` up to universal constants
`(c₀, C₀)` from the three-covariance ratio `Cov(e, f) * Cov(e, g) / Cov(f, g)`:
- `(c₀² / C₀) * D(e)² ≤ Cov(e, f) * Cov(e, g) / Cov(f, g) ≤ (C₀² / c₀) * D(e)²`, and equivalently
- `(c₀ / C₀²) * (Cov(e, f) * Cov(e, g) / Cov(f, g)) ≤ D(e)² ≤ (C₀ / c₀²) * (Cov(e, f) * Cov(e, g) / Cov(f, g))`. -/
theorem local_261G_step2_three_bond_ratio
    {c₀ C₀ D_e D_f D_g cov_ef cov_eg cov_fg : ℝ}
    (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (hDe : 0 < D_e) (hDf : 0 < D_f) (hDg : 0 < D_g)
    (hef : c₀ * D_e * D_f ≤ cov_ef ∧ cov_ef ≤ C₀ * D_e * D_f)
    (heg : c₀ * D_e * D_g ≤ cov_eg ∧ cov_eg ≤ C₀ * D_e * D_g)
    (hfg : c₀ * D_f * D_g ≤ cov_fg ∧ cov_fg ≤ C₀ * D_f * D_g) :
    0 < cov_fg ∧
    (c₀ ^ 2 / C₀) * D_e ^ 2 ≤ cov_ef * cov_eg / cov_fg ∧
    cov_ef * cov_eg / cov_fg ≤ (C₀ ^ 2 / c₀) * D_e ^ 2 ∧
    (c₀ / C₀ ^ 2) * (cov_ef * cov_eg / cov_fg) ≤ D_e ^ 2 ∧
    D_e ^ 2 ≤ (C₀ / c₀ ^ 2) * (cov_ef * cov_eg / cov_fg) := by
  have hfg_pos : 0 < cov_fg := lt_of_lt_of_le (by positivity) hfg.1
  have hef_pos : 0 < cov_ef := lt_of_lt_of_le (by positivity) hef.1
  have heg_pos : 0 < cov_eg := lt_of_lt_of_le (by positivity) heg.1
  have hnum_lo : c₀ ^ 2 * D_e ^ 2 * (D_f * D_g) ≤ cov_ef * cov_eg := by
    have hm := mul_le_mul hef.1 heg.1 (by positivity) hef_pos.le
    linarith [show (c₀ * D_e * D_f) * (c₀ * D_e * D_g) = c₀ ^ 2 * D_e ^ 2 * (D_f * D_g) by ring]
  have hnum_hi : cov_ef * cov_eg ≤ C₀ ^ 2 * D_e ^ 2 * (D_f * D_g) := by
    have hm := mul_le_mul hef.2 heg.2 heg_pos.le (by positivity)
    linarith [show (C₀ * D_e * D_f) * (C₀ * D_e * D_g) = C₀ ^ 2 * D_e ^ 2 * (D_f * D_g) by ring]
  have hDfDg_pos : 0 < D_f * D_g := mul_pos hDf hDg
  have hrat_lo : (c₀ ^ 2 / C₀) * D_e ^ 2 ≤ cov_ef * cov_eg / cov_fg := by
    rw [le_div_iff₀ hfg_pos]
    calc (c₀ ^ 2 / C₀) * D_e ^ 2 * cov_fg
        ≤ (c₀ ^ 2 / C₀) * D_e ^ 2 * (C₀ * D_f * D_g) :=
          mul_le_mul_of_nonneg_left hfg.2 (by positivity)
      _ = c₀ ^ 2 * D_e ^ 2 * (D_f * D_g) := by field_simp [hC₀.ne']
      _ ≤ cov_ef * cov_eg := hnum_lo
  have hrat_hi : cov_ef * cov_eg / cov_fg ≤ (C₀ ^ 2 / c₀) * D_e ^ 2 := by
    rw [div_le_iff₀ hfg_pos]
    calc cov_ef * cov_eg
        ≤ C₀ ^ 2 * D_e ^ 2 * (D_f * D_g) := hnum_hi
      _ = (C₀ ^ 2 / c₀) * D_e ^ 2 * (c₀ * D_f * D_g) := by field_simp [hc₀.ne']
      _ ≤ (C₀ ^ 2 / c₀) * D_e ^ 2 * cov_fg :=
          mul_le_mul_of_nonneg_left hfg.1 (by positivity)
  have hDe_lo : (c₀ / C₀ ^ 2) * (cov_ef * cov_eg / cov_fg) ≤ D_e ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hrat_hi (by positivity : 0 ≤ c₀ / C₀ ^ 2)
    calc (c₀ / C₀ ^ 2) * (cov_ef * cov_eg / cov_fg)
        ≤ (c₀ / C₀ ^ 2) * ((C₀ ^ 2 / c₀) * D_e ^ 2) := hm
      _ = D_e ^ 2 := by field_simp [hc₀.ne', hC₀.ne']
  have hDe_hi : D_e ^ 2 ≤ (C₀ / c₀ ^ 2) * (cov_ef * cov_eg / cov_fg) := by
    have hm := mul_le_mul_of_nonneg_left hrat_lo (by positivity : 0 ≤ C₀ / c₀ ^ 2)
    calc D_e ^ 2
        = (C₀ / c₀ ^ 2) * ((c₀ ^ 2 / C₀) * D_e ^ 2) := by field_simp [hc₀.ne', hC₀.ne']
      _ ≤ (C₀ / c₀ ^ 2) * (cov_ef * cov_eg / cov_fg) := hm
  exact ⟨hfg_pos, hrat_lo, hrat_hi, hDe_lo, hDe_hi⟩

/-- **Theorem 2 (`local_261G_step2_log_cov_gronwall`, Part Eight v2 Prop 4.1 Step 2):**
Let `f(v) = Cov_{J(v)}(B_e, B_f) > 0` for `v ∈ [0, V]`. If `f` is differentiable on `[0, V]` with
`|f'(v)| ≤ C₁ * r³ * M(v) * f(v)` for all `v ∈ [0, V]`, where `M : ℝ → ℝ` is continuous and
nonnegative on `[0, V]`, then with `I(v) = C₁ * r³ * ∫ u in 0..v, M u`, we have:
- `|Real.log (f v / f 0)| ≤ I v`, and
- `f 0 * Real.exp (-I v) ≤ f v ∧ f v ≤ f 0 * Real.exp (I v)` for all `v ∈ [0, V]`. -/
theorem local_261G_step2_log_cov_gronwall
    {f f' M : ℝ → ℝ} {V C₁ r : ℝ}
    (hV : 0 ≤ V) (hC₁ : 0 ≤ C₁) (hr : 0 ≤ r)
    (hf_pos : ∀ v ∈ Icc 0 V, 0 < f v)
    (hf_deriv : ∀ v ∈ Icc 0 V, HasDerivWithinAt f (f' v) (Icc 0 V) v)
    (hM_cont : ContinuousOn M (Icc 0 V))
    (hM_nn : ∀ v ∈ Icc 0 V, 0 ≤ M v)
    (hf'_bound : ∀ v ∈ Icc 0 V, |f' v| ≤ C₁ * r ^ 3 * M v * f v) :
    let I : ℝ → ℝ := fun v => C₁ * r ^ 3 * ∫ u in (0 : ℝ)..v, M u
    ∀ v ∈ Icc 0 V,
      0 ≤ I v ∧
      |Real.log (f v / f 0)| ≤ I v ∧
      f 0 * Real.exp (-I v) ≤ f v ∧
      f v ≤ f 0 * Real.exp (I v) := by
  intro I v hv
  have h0_mem : (0 : ℝ) ∈ Icc 0 V := ⟨le_rfl, hV⟩
  have hf0_pos : 0 < f 0 := hf_pos 0 h0_mem
  have hfv_pos : 0 < f v := hf_pos v hv
  have hsub : Icc 0 v ⊆ Icc 0 V := Icc_subset_Icc le_rfl hv.2
  have hf_cont : ContinuousOn f (Icc 0 v) :=
    (show ContinuousOn f (Icc 0 V) from fun u hu => (hf_deriv u hu).continuousWithinAt).mono hsub
  let L : ℝ → ℝ := fun u => Real.log (f u)
  have hL_cont : ContinuousOn L (Icc 0 v) :=
    hf_cont.log fun u hu => (hf_pos u (hsub hu)).ne'
  have hL_deriv : ∀ u ∈ Ioo 0 v, HasDerivWithinAt L (f' u / f u) (Ioi u) u := by
    intro u hu
    have hu_V : u ∈ Ioo 0 V := ⟨hu.1, lt_of_lt_of_le hu.2 hv.2⟩
    have hda : HasDerivAt f (f' u) u :=
      (hf_deriv u ⟨hu_V.1.le, hu_V.2.le⟩).hasDerivAt (Icc_mem_nhds hu_V.1 hu_V.2)
    exact (hda.log (hf_pos u ⟨hu_V.1.le, hu_V.2.le⟩).ne').hasDerivWithinAt
  let φ : ℝ → ℝ := fun u => C₁ * r ^ 3 * M u
  have hφ_cont : ContinuousOn φ (Icc 0 v) :=
    (continuousOn_const.mul (hM_cont.mono hsub))
  have hφ_int : IntegrableOn φ (Icc 0 v) := hφ_cont.integrableOn_Icc
  have hM_int : IntervalIntegrable M volume 0 v :=
    (hM_cont.mono (uIcc_of_le hv.1 ▸ hsub)).intervalIntegrable
  have hL_ub_deriv : ∀ u ∈ Ioo 0 v, f' u / f u ≤ φ u := by
    intro u hu
    have hu_mem : u ∈ Icc 0 V := hsub ⟨hu.1.le, hu.2.le⟩
    have hfu_pos : 0 < f u := hf_pos u hu_mem
    rw [div_le_iff₀ hfu_pos]
    exact (le_abs_self _).trans (hf'_bound u hu_mem)
  have hL_lb_deriv : ∀ u ∈ Ioo 0 v, -φ u ≤ f' u / f u := by
    intro u hu
    have hu_mem : u ∈ Icc 0 V := hsub ⟨hu.1.le, hu.2.le⟩
    have hfu_pos : 0 < f u := hf_pos u hu_mem
    rw [le_div_iff₀ hfu_pos]
    have h1 := (abs_le.mp (hf'_bound u hu_mem)).1
    dsimp [φ]
    linarith
  have hub_int : L v - L 0 ≤ ∫ u in (0 : ℝ)..v, φ u :=
    intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hv.1 hL_cont hL_deriv hφ_int hL_ub_deriv
  have hlb_int : (∫ u in (0 : ℝ)..v, -φ u) ≤ L v - L 0 :=
    intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hv.1 hL_cont hL_deriv hφ_int.neg
      hL_lb_deriv
  have hint_φ : (∫ u in (0 : ℝ)..v, φ u) = I v := by
    dsimp [φ, I]
    exact intervalIntegral.integral_const_mul (C₁ * r ^ 3) M
  have hint_neg_φ : (∫ u in (0 : ℝ)..v, -φ u) = -I v := by
    rw [intervalIntegral.integral_neg, hint_φ]
  rw [hint_φ] at hub_int
  rw [hint_neg_φ] at hlb_int
  have hL_diff : L v - L 0 = Real.log (f v / f 0) :=
    (Real.log_div hfv_pos.ne' hf0_pos.ne').symm
  rw [hL_diff] at hub_int hlb_int
  have hI_nn : 0 ≤ I v := by
    dsimp [I]
    refine mul_nonneg (by positivity) ?_
    exact intervalIntegral.integral_nonneg hv.1 fun u hu => hM_nn u (hsub hu)
  have habs_log : |Real.log (f v / f 0)| ≤ I v := abs_le.mpr ⟨hlb_int, hub_int⟩
  have hexp_lo : f 0 * Real.exp (-I v) ≤ f v := by
    have h1 : Real.exp (-I v) ≤ Real.exp (Real.log (f v / f 0)) := Real.exp_le_exp.mpr hlb_int
    rw [Real.exp_log (div_pos hfv_pos hf0_pos), le_div_iff₀' hf0_pos] at h1
    exact h1
  have hexp_hi : f v ≤ f 0 * Real.exp (I v) := by
    have h1 : Real.exp (Real.log (f v / f 0)) ≤ Real.exp (I v) := Real.exp_le_exp.mpr hub_int
    rw [Real.exp_log (div_pos hfv_pos hf0_pos), div_le_iff₀' hf0_pos] at h1
    exact h1
  exact ⟨hI_nn, habs_log, hexp_lo, hexp_hi⟩

/-- **Step 2 three-bond exponential sandwich (`local_261G_step2_three_bond_ratio` +
`local_261G_step2_log_cov_gronwall`):**
When the three mutual covariances `cov_ef(v), cov_eg(v), cov_fg(v)` each lie within `exp (± I_v)`
of their critical (`v = 0`) values (where `D_0(e) = d_r`), `D_v(e)` satisfies
`√((c₀ / C₀) ^ 3) * d_r * exp (-(3/2) I_v) ≤ D_v(e) ≤ √((C₀ / c₀) ^ 3) * d_r * exp ((3/2) I_v)`. -/
theorem local_261G_step2_three_bond_exp_sandwich
    {c₀ C₀ d_r D_f0 D_g0 D_ev D_fv D_gv
     cov_ef0 cov_eg0 cov_fg0 cov_efv cov_egv cov_fgv I_v : ℝ}
    (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hd : 0 < d_r)
    (hDf0 : 0 < D_f0) (hDg0 : 0 < D_g0)
    (hDev : 0 < D_ev) (hDfv : 0 < D_fv) (hDgv : 0 < D_gv)
    (h0_ef : c₀ * d_r * D_f0 ≤ cov_ef0 ∧ cov_ef0 ≤ C₀ * d_r * D_f0)
    (h0_eg : c₀ * d_r * D_g0 ≤ cov_eg0 ∧ cov_eg0 ≤ C₀ * d_r * D_g0)
    (h0_fg : c₀ * D_f0 * D_g0 ≤ cov_fg0 ∧ cov_fg0 ≤ C₀ * D_f0 * D_g0)
    (hv_ef : c₀ * D_ev * D_fv ≤ cov_efv ∧ cov_efv ≤ C₀ * D_ev * D_fv)
    (hv_eg : c₀ * D_ev * D_gv ≤ cov_egv ∧ cov_egv ≤ C₀ * D_ev * D_gv)
    (hv_fg : c₀ * D_fv * D_gv ≤ cov_fgv ∧ cov_fgv ≤ C₀ * D_fv * D_gv)
    (hgron_ef : cov_ef0 * Real.exp (-I_v) ≤ cov_efv ∧ cov_efv ≤ cov_ef0 * Real.exp I_v)
    (hgron_eg : cov_eg0 * Real.exp (-I_v) ≤ cov_egv ∧ cov_egv ≤ cov_eg0 * Real.exp I_v)
    (hgron_fg : cov_fg0 * Real.exp (-I_v) ≤ cov_fgv ∧ cov_fgv ≤ cov_fg0 * Real.exp I_v) :
    √((c₀ / C₀) ^ 3) * d_r * Real.exp (-(3 / 2 : ℝ) * I_v) ≤ D_ev ∧
    D_ev ≤ √((C₀ / c₀) ^ 3) * d_r * Real.exp ((3 / 2 : ℝ) * I_v) := by
  obtain ⟨hfg0_pos, hrat0_lo, hrat0_hi, _, _⟩ :=
    local_261G_step2_three_bond_ratio hc₀ hC₀ hd hDf0 hDg0 h0_ef h0_eg h0_fg
  obtain ⟨hfgv_pos, _, _, hDev_lo, hDev_hi⟩ :=
    local_261G_step2_three_bond_ratio hc₀ hC₀ hDev hDfv hDgv hv_ef hv_eg hv_fg
  have hef0_pos : 0 < cov_ef0 := lt_of_lt_of_le (by positivity) h0_ef.1
  have heg0_pos : 0 < cov_eg0 := lt_of_lt_of_le (by positivity) h0_eg.1
  have hefv_pos : 0 < cov_efv := lt_of_lt_of_le (by positivity) hv_ef.1
  have hegv_pos : 0 < cov_egv := lt_of_lt_of_le (by positivity) hv_eg.1
  have hrat_v_le :
      cov_efv * cov_egv / cov_fgv ≤
      (cov_ef0 * cov_eg0 / cov_fg0) * Real.exp (3 * I_v) := by
    rw [div_le_iff₀ hfgv_pos]
    have hnum : cov_efv * cov_egv ≤ cov_ef0 * cov_eg0 * Real.exp (2 * I_v) := by
      calc cov_efv * cov_egv
          ≤ (cov_ef0 * Real.exp I_v) * (cov_eg0 * Real.exp I_v) :=
            mul_le_mul hgron_ef.2 hgron_eg.2 hegv_pos.le (by positivity)
        _ = cov_ef0 * cov_eg0 * (Real.exp I_v * Real.exp I_v) := by ring
        _ = cov_ef0 * cov_eg0 * Real.exp (2 * I_v) := by
            rw [← Real.exp_add]; ring_nf
    calc cov_efv * cov_egv
        ≤ cov_ef0 * cov_eg0 * Real.exp (2 * I_v) := hnum
      _ = (cov_ef0 * cov_eg0 / cov_fg0) * Real.exp (3 * I_v) *
            (cov_fg0 * Real.exp (-I_v)) := by
            field_simp [hfg0_pos.ne']
            rw [← Real.exp_add]
            ring_nf
      _ ≤ (cov_ef0 * cov_eg0 / cov_fg0) * Real.exp (3 * I_v) * cov_fgv :=
            mul_le_mul_of_nonneg_left hgron_fg.1 (by positivity)
  have hrat_v_ge :
      (cov_ef0 * cov_eg0 / cov_fg0) * Real.exp (-(3 * I_v)) ≤
      cov_efv * cov_egv / cov_fgv := by
    rw [le_div_iff₀ hfgv_pos]
    have hnum : cov_ef0 * cov_eg0 * Real.exp (-(2 * I_v)) ≤ cov_efv * cov_egv := by
      calc cov_ef0 * cov_eg0 * Real.exp (-(2 * I_v))
          = (cov_ef0 * Real.exp (-I_v)) * (cov_eg0 * Real.exp (-I_v)) := by
            have : Real.exp (-I_v) * Real.exp (-I_v) = Real.exp (-(2 * I_v)) := by
              rw [← Real.exp_add]; ring_nf
            rw [← this]; ring
        _ ≤ cov_efv * cov_egv :=
            mul_le_mul hgron_ef.1 hgron_eg.1 (by positivity) hefv_pos.le
    calc (cov_ef0 * cov_eg0 / cov_fg0) * Real.exp (-(3 * I_v)) * cov_fgv
        ≤ (cov_ef0 * cov_eg0 / cov_fg0) * Real.exp (-(3 * I_v)) *
            (cov_fg0 * Real.exp I_v) :=
            mul_le_mul_of_nonneg_left hgron_fg.2 (by positivity)
      _ = cov_ef0 * cov_eg0 * Real.exp (-(2 * I_v)) := by
            field_simp [hfg0_pos.ne']
            rw [← Real.exp_add]
            ring_nf
      _ ≤ cov_efv * cov_egv := hnum
  have hsq_hi : D_ev ^ 2 ≤ ((C₀ / c₀) ^ 3) * d_r ^ 2 * Real.exp (3 * I_v) := by
    calc D_ev ^ 2
        ≤ (C₀ / c₀ ^ 2) * (cov_efv * cov_egv / cov_fgv) := hDev_hi
      _ ≤ (C₀ / c₀ ^ 2) * ((cov_ef0 * cov_eg0 / cov_fg0) * Real.exp (3 * I_v)) :=
          mul_le_mul_of_nonneg_left hrat_v_le (by positivity)
      _ ≤ (C₀ / c₀ ^ 2) * (((C₀ ^ 2 / c₀) * d_r ^ 2) * Real.exp (3 * I_v)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrat0_hi (by positivity))
            (by positivity)
      _ = ((C₀ / c₀) ^ 3) * d_r ^ 2 * Real.exp (3 * I_v) := by
          field_simp [hc₀.ne', hC₀.ne']
  have hsq_lo : ((c₀ / C₀) ^ 3) * d_r ^ 2 * Real.exp (-(3 * I_v)) ≤ D_ev ^ 2 := by
    calc ((c₀ / C₀) ^ 3) * d_r ^ 2 * Real.exp (-(3 * I_v))
        = (c₀ / C₀ ^ 2) * (((c₀ ^ 2 / C₀) * d_r ^ 2) * Real.exp (-(3 * I_v))) := by
          field_simp [hc₀.ne', hC₀.ne']
      _ ≤ (c₀ / C₀ ^ 2) * ((cov_ef0 * cov_eg0 / cov_fg0) * Real.exp (-(3 * I_v))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrat0_lo (by positivity))
            (by positivity)
      _ ≤ (c₀ / C₀ ^ 2) * (cov_efv * cov_egv / cov_fgv) :=
          mul_le_mul_of_nonneg_left hrat_v_ge (by positivity)
      _ ≤ D_ev ^ 2 := hDev_lo
  constructor
  · have hrhs :
        (√((c₀ / C₀) ^ 3) * d_r * Real.exp (-(3 / 2 : ℝ) * I_v)) ^ 2 =
        ((c₀ / C₀) ^ 3) * d_r ^ 2 * Real.exp (-(3 * I_v)) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
      ring_nf
    rw [← hrhs] at hsq_lo
    have hsqrt := Real.sqrt_le_sqrt hsq_lo
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq hDev.le] at hsqrt
  · have hrhs :
        (√((C₀ / c₀) ^ 3) * d_r * Real.exp ((3 / 2 : ℝ) * I_v)) ^ 2 =
        ((C₀ / c₀) ^ 3) * d_r ^ 2 * Real.exp (3 * I_v) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
      ring_nf
    rw [← hrhs] at hsq_hi
    have hsqrt := Real.sqrt_le_sqrt hsq_hi
    rwa [Real.sqrt_sq hDev.le, Real.sqrt_sq (by positivity)] at hsqrt

/-- **Step 2 exterior coupling shell-density stability (Part Eight Prop 4.1 Step 2):**
When couplings outside `B_{K r}(e)` are changed, the conditional mean `u` of `B_e` given a shell
inside `B_{K r}(e)` is the exact same function of the shell spins; if the shell laws `μ₁, μ₂` have
mutual density `c_d ≤ D_shell ≤ C_d` (`∫ f ∂μ₂ = ∫ f * D_shell ∂μ₁` for `f ≥ 0`), then the
centered second norm `inf_c √(∫ (u - c)²)` changes by at most `[√c_d, √C_d]`. -/
theorem local_261G_step2_exterior_density_stability
    {Ω : Type*} [MeasurableSpace Ω] {μ₁ μ₂ : Measure Ω}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {u D_shell : Ω → ℝ} {c_d C_d : ℝ}
    (hcd : 0 < c_d) (hCd : 0 < C_d)
    (hu_L2_1 : MemLp u 2 μ₁) (hu_L2_2 : MemLp u 2 μ₂)
    (hD_meas : AEStronglyMeasurable D_shell μ₁)
    (hdens : ∀ f : Ω → ℝ, (∀ ω, 0 ≤ f ω) → Integrable f μ₁ → Integrable f μ₂ →
      ∫ ω, f ω ∂μ₂ = ∫ ω, f ω * D_shell ω ∂μ₁)
    (hD_bounds : ∀ ω, c_d ≤ D_shell ω ∧ D_shell ω ≤ C_d) :
    let m₁ := ∫ ω, u ω ∂μ₁
    let m₂ := ∫ ω, u ω ∂μ₂
    √c_d * √(∫ ω, (u ω - m₁) ^ 2 ∂μ₁) ≤ √(∫ ω, (u ω - m₂) ^ 2 ∂μ₂) ∧
    √(∫ ω, (u ω - m₂) ^ 2 ∂μ₂) ≤ √C_d * √(∫ ω, (u ω - m₁) ^ 2 ∂μ₁) := by
  intro m₁ m₂
  have hvar_min : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν],
      MemLp u 2 ν → ∀ c : ℝ,
      ∫ ω, (u ω - ∫ ω', u ω' ∂ν) ^ 2 ∂ν ≤ ∫ ω, (u ω - c) ^ 2 ∂ν := by
    intro ν _ huν c
    let m := ∫ ω', u ω' ∂ν
    have hu_int : Integrable u ν := huν.integrable one_le_two
    have hum_sq : Integrable (fun ω => (u ω - m) ^ 2) ν :=
      (huν.sub (memLp_const m)).integrable_sq
    have hlin_int : Integrable (fun ω => 2 * (m - c) * (u ω - m)) ν :=
      (hu_int.sub (integrable_const m)).const_mul (2 * (m - c))
    have hconst_int : Integrable (fun _ : Ω => (m - c) ^ 2) ν := integrable_const _
    have h12_int : Integrable (fun ω => (u ω - m) ^ 2 + 2 * (m - c) * (u ω - m)) ν :=
      hum_sq.add hlin_int
    have hexp : (fun ω => (u ω - c) ^ 2) =
        fun ω => ((u ω - m) ^ 2 + 2 * (m - c) * (u ω - m)) + (m - c) ^ 2 := by
      funext ω; ring
    rw [hexp, integral_add h12_int hconst_int, integral_add hum_sq hlin_int,
      integral_const_mul, integral_sub hu_int (integrable_const m),
      integral_const, probReal_univ, one_smul, sub_self, mul_zero, add_zero,
      integral_const, probReal_univ, one_smul]
    linarith [sq_nonneg (m - c)]
  have hsq1_m2 : Integrable (fun ω => (u ω - m₂) ^ 2) μ₁ :=
    (hu_L2_1.sub (memLp_const m₂)).integrable_sq
  have hsq2_m2 : Integrable (fun ω => (u ω - m₂) ^ 2) μ₂ :=
    (hu_L2_2.sub (memLp_const m₂)).integrable_sq
  have hsq1_m1 : Integrable (fun ω => (u ω - m₁) ^ 2) μ₁ :=
    (hu_L2_1.sub (memLp_const m₁)).integrable_sq
  have hsq2_m1 : Integrable (fun ω => (u ω - m₁) ^ 2) μ₂ :=
    (hu_L2_2.sub (memLp_const m₁)).integrable_sq
  have hD_int_m2 : Integrable (fun ω => (u ω - m₂) ^ 2 * D_shell ω) μ₁ := by
    refine (hsq1_m2.mul_const C_d).mono' (hsq1_m2.aestronglyMeasurable.mul hD_meas)
      (Eventually.of_forall fun ω => ?_)
    have hD_nn : 0 ≤ D_shell ω := le_trans hcd.le (hD_bounds ω).1
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hD_nn)]
    exact mul_le_mul_of_nonneg_left (hD_bounds ω).2 (sq_nonneg _)
  have hD_int_m1 : Integrable (fun ω => (u ω - m₁) ^ 2 * D_shell ω) μ₁ := by
    refine (hsq1_m1.mul_const C_d).mono' (hsq1_m1.aestronglyMeasurable.mul hD_meas)
      (Eventually.of_forall fun ω => ?_)
    have hD_nn : 0 ≤ D_shell ω := le_trans hcd.le (hD_bounds ω).1
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hD_nn)]
    exact mul_le_mul_of_nonneg_left (hD_bounds ω).2 (sq_nonneg _)
  have hlo : c_d * ∫ ω, (u ω - m₁) ^ 2 ∂μ₁ ≤ ∫ ω, (u ω - m₂) ^ 2 ∂μ₂ := by
    have h1 : c_d * ∫ ω, (u ω - m₁) ^ 2 ∂μ₁ ≤ c_d * ∫ ω, (u ω - m₂) ^ 2 ∂μ₁ :=
      mul_le_mul_of_nonneg_left (hvar_min μ₁ hu_L2_1 m₂) hcd.le
    have h2 : c_d * ∫ ω, (u ω - m₂) ^ 2 ∂μ₁ ≤ ∫ ω, (u ω - m₂) ^ 2 * D_shell ω ∂μ₁ := by
      rw [← integral_const_mul]
      refine integral_mono (hsq1_m2.const_mul c_d) hD_int_m2 fun ω => ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hD_bounds ω).1 (sq_nonneg _)
    rw [hdens (fun ω => (u ω - m₂) ^ 2) (fun _ => sq_nonneg _) hsq1_m2 hsq2_m2]
    exact h1.trans h2
  have hhi : ∫ ω, (u ω - m₂) ^ 2 ∂μ₂ ≤ C_d * ∫ ω, (u ω - m₁) ^ 2 ∂μ₁ := by
    have h1 : ∫ ω, (u ω - m₂) ^ 2 ∂μ₂ ≤ ∫ ω, (u ω - m₁) ^ 2 ∂μ₂ :=
      hvar_min μ₂ hu_L2_2 m₁
    have h2 : ∫ ω, (u ω - m₁) ^ 2 * D_shell ω ∂μ₁ ≤ C_d * ∫ ω, (u ω - m₁) ^ 2 ∂μ₁ := by
      rw [← integral_const_mul]
      refine integral_mono hD_int_m1 (hsq1_m1.const_mul C_d) fun ω => ?_
      rw [mul_comm C_d]
      exact mul_le_mul_of_nonneg_left (hD_bounds ω).2 (sq_nonneg _)
    rw [hdens (fun ω => (u ω - m₁) ^ 2) (fun _ => sq_nonneg _) hsq1_m1 hsq2_m1] at h1
    exact h1.trans h2
  constructor
  · rw [← Real.sqrt_mul hcd.le]
    exact Real.sqrt_le_sqrt hlo
  · rw [← Real.sqrt_mul hCd.le]
    exact Real.sqrt_le_sqrt hhi

/-- **FTC helper for scaled primitive on `[0, V]`:**
if `M : ℝ → ℝ` is continuous on `[0, V]` (`0 ≤ V`), then `I(v) := α * ∫ u in 0..v, M u` satisfies
`I 0 = 0` and `HasDerivWithinAt I (α * M v) (Icc 0 V) v` for all `v ∈ [0, V]`. -/
theorem hasDerivWithinAt_scaled_integral
    {M : ℝ → ℝ} {V α : ℝ} (hV : 0 ≤ V) (hM_cont : ContinuousOn M (Icc 0 V)) :
    let I : ℝ → ℝ := fun v => α * ∫ u in (0 : ℝ)..v, M u
    I 0 = 0 ∧ ∀ v ∈ Icc 0 V, HasDerivWithinAt I (α * M v) (Icc 0 V) v := by
  intro I
  refine ⟨by simp [I], ?_⟩
  -- Clamp `M` outside `[0, V]` so the extension `M_ext` is globally continuous on `ℝ`.
  let clamp : ℝ → ℝ := fun x => max 0 (min V x)
  have hclamp_cont : Continuous clamp :=
    continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ x : ℝ, clamp x ∈ Icc 0 V := fun x =>
    ⟨le_max_left _ _, max_le hV (min_le_left _ _)⟩
  have hclamp_eq : ∀ x ∈ Icc 0 V, clamp x = x := fun x hx => by
    dsimp [clamp]
    rw [min_eq_right hx.2, max_eq_right hx.1]
  let M_ext : ℝ → ℝ := fun x => M (clamp x)
  have hM_ext_cont : Continuous M_ext := hM_cont.comp_continuous hclamp_cont hclamp_mem
  let I_ext : ℝ → ℝ := fun v => α * ∫ u in (0 : ℝ)..v, M_ext u
  have hI_eq_on : ∀ v ∈ Icc 0 V, I_ext v = I v := by
    intro v hv
    dsimp [I_ext, I]
    congr 1
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le hv.1] at hu
    exact congrArg M (hclamp_eq u ⟨hu.1, hu.2.trans hv.2⟩)
  intro v hv
  have hprim : HasDerivAt (fun w => ∫ u in (0 : ℝ)..w, M_ext u) (M_ext v) v :=
    intervalIntegral.integral_hasDerivAt_right (hM_ext_cont.intervalIntegrable 0 v)
      hM_ext_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hM_ext_cont.continuousAt
  have hscaled : HasDerivWithinAt I_ext (α * M_ext v) (Icc 0 V) v :=
    (hprim.const_mul α).hasDerivWithinAt
  have hMv : M_ext v = M v := congrArg M (hclamp_eq v hv)
  rw [hMv] at hscaled
  exact hscaled.congr (fun w hw => (hI_eq_on w hw).symm) (hI_eq_on v hv).symm

/-- **Theorem 3 (`local_261G_step2_gronwall_bootstrap`, Part Eight v2 Prop 4.1 Step 2):**
If `M(v) ≤ C₂ * d_r * exp ((3/2) * I(v))` where `I'(v) = C₁ * r³ * M(v)` and `I(0) = 0`,
differentiating `g(v) = exp (-(3/2) * I(v))` proves:
1. `g'(v) ≥ -(3/2) * C₁ * C₂ * W` (with `W = r³ * d_r`) and
   `g(v) ≥ 1 - (3/2) * C₁ * C₂ * v * W` for all `v ∈ [0, V]`;
2. Whenever `v ∈ [0, V]` satisfies `v * W ≤ a := 1 / (3 * C₁ * C₂)`, we have
   `g(v) ≥ 1 - (3/2) * C₁ * C₂ * v * W ≥ 1 / 2`, yielding `M(v) ≤ 2 * C₂ * d_r` AND
   `c_low * d_r ≤ D_{J(v)}(e, r) ≤ C_high * d_r` (with `c_low = c_D / 2`, `C_high = 2 * C_D`
   for any `D(v) = D_{J(v)}(e, r)` satisfying the Step 2 three-bond sandwich
   `c_D * d_r * exp (-(3/2) I(v)) ≤ D(v) ≤ C_D * d_r * exp ((3/2) I(v))`). -/
theorem local_261G_step2_gronwall_bootstrap
    {M I D : ℝ → ℝ} {V C₁ C₂ c_D C_D r d_r : ℝ}
    (_hV : 0 ≤ V) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hcD : 0 < c_D) (hCD : 0 < C_D) (hr : 0 < r) (hd : 0 < d_r)
    (hI0 : I 0 = 0)
    (hI_deriv : ∀ v ∈ Icc 0 V, HasDerivWithinAt I (C₁ * r ^ 3 * M v) (Icc 0 V) v)
    (hM_bound : ∀ v ∈ Icc 0 V, M v ≤ C₂ * d_r * Real.exp ((3 / 2 : ℝ) * I v))
    (hD_sandwich : ∀ v ∈ Icc 0 V,
      c_D * d_r * Real.exp (-(3 / 2 : ℝ) * I v) ≤ D v ∧
      D v ≤ C_D * d_r * Real.exp ((3 / 2 : ℝ) * I v)) :
    let W := r ^ 3 * d_r
    let a := 1 / (3 * C₁ * C₂)
    let g : ℝ → ℝ := fun v => Real.exp (-(3 / 2 : ℝ) * I v)
    let g' : ℝ → ℝ := fun v => -(3 / 2 : ℝ) * C₁ * r ^ 3 * M v * g v
    (∀ v ∈ Icc 0 V,
      HasDerivWithinAt g (g' v) (Icc 0 V) v ∧
      -(3 / 2 : ℝ) * C₁ * C₂ * W ≤ g' v ∧
      1 - (3 / 2 : ℝ) * C₁ * C₂ * v * W ≤ g v) ∧
    (∀ v ∈ Icc 0 V, v * W ≤ a →
      (1 / 2 : ℝ) ≤ 1 - (3 / 2 : ℝ) * C₁ * C₂ * v * W ∧
      (1 / 2 : ℝ) ≤ g v ∧
      M v ≤ 2 * C₂ * d_r ∧
      (c_D / 2) * d_r ≤ D v ∧
      D v ≤ (2 * C_D) * d_r) := by
  intro W a g g'
  have hg_deriv : ∀ v ∈ Icc 0 V, HasDerivWithinAt g (g' v) (Icc 0 V) v := by
    intro v hv
    have h1 : HasDerivWithinAt (fun u => -(3 / 2 : ℝ) * I u)
        (-(3 / 2 : ℝ) * (C₁ * r ^ 3 * M v)) (Icc 0 V) v :=
      (hI_deriv v hv).const_mul (-(3 / 2 : ℝ))
    have h2 := h1.exp
    refine h2.congr_deriv ?_
    dsimp [g, g']
    ring
  have hg'_lb : ∀ v ∈ Icc 0 V, -(3 / 2 : ℝ) * C₁ * C₂ * W ≤ g' v := by
    intro v hv
    have hgv_pos : 0 < g v := Real.exp_pos _
    have hprod_le : M v * g v ≤ C₂ * d_r := by
      calc M v * g v
          ≤ (C₂ * d_r * Real.exp ((3 / 2 : ℝ) * I v)) *
              Real.exp (-(3 / 2 : ℝ) * I v) :=
            mul_le_mul_of_nonneg_right (hM_bound v hv) hgv_pos.le
        _ = C₂ * d_r *
              Real.exp ((3 / 2 : ℝ) * I v + (-(3 / 2 : ℝ) * I v)) := by
            rw [mul_assoc, ← Real.exp_add]
        _ = C₂ * d_r := by
            have : (3 / 2 : ℝ) * I v + -(3 / 2 : ℝ) * I v = 0 := by ring
            rw [this, Real.exp_zero, mul_one]
    have hcoeff_nonpos : -(3 / 2 : ℝ) * C₁ * r ^ 3 ≤ 0 := by
      have : 0 < (3 / 2 : ℝ) * C₁ * r ^ 3 := by positivity
      linarith
    calc -(3 / 2 : ℝ) * C₁ * C₂ * W
        = (-(3 / 2 : ℝ) * C₁ * r ^ 3) * (C₂ * d_r) := by dsimp [W]; ring
      _ ≤ (-(3 / 2 : ℝ) * C₁ * r ^ 3) * (M v * g v) :=
          mul_le_mul_of_nonpos_left hprod_le hcoeff_nonpos
      _ = g' v := by dsimp [g']; ring
  have hg_lb : ∀ v ∈ Icc 0 V, 1 - (3 / 2 : ℝ) * C₁ * C₂ * v * W ≤ g v := by
    intro v hv
    have hsub : Icc 0 v ⊆ Icc 0 V := Icc_subset_Icc le_rfl hv.2
    have hg_cont : ContinuousOn g (Icc 0 v) :=
      (show ContinuousOn g (Icc 0 V) from fun u hu => (hg_deriv u hu).continuousWithinAt).mono hsub
    have hg_right : ∀ u ∈ Ioo 0 v, HasDerivWithinAt g (g' u) (Ioi u) u := by
      intro u hu
      have huV : u ∈ Ioo 0 V := ⟨hu.1, lt_of_lt_of_le hu.2 hv.2⟩
      exact ((hg_deriv u ⟨huV.1.le, huV.2.le⟩).hasDerivAt
        (Icc_mem_nhds huV.1 huV.2)).hasDerivWithinAt
    let c_const : ℝ := -(3 / 2 : ℝ) * C₁ * C₂ * W
    have hc_int : IntegrableOn (fun _ : ℝ => c_const) (Icc 0 v) :=
      (continuousOn_const : ContinuousOn (fun _ : ℝ => c_const) (Icc 0 v)).integrableOn_Icc
    have hint := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hv.1 hg_cont hg_right
      hc_int (fun u hu => hg'_lb u (hsub ⟨hu.1.le, hu.2.le⟩))
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint
    have hg0 : g 0 = 1 := by simp [g, hI0]
    have hvc : v * c_const = -((3 / 2 : ℝ) * C₁ * C₂ * v * W) := by
      dsimp [c_const]; ring
    rw [hg0, hvc] at hint
    linarith
  refine ⟨fun v hv => ⟨hg_deriv v hv, hg'_lb v hv, hg_lb v hv⟩, ?_⟩
  intro v hv hvW
  have hlin_half : (1 / 2 : ℝ) ≤ 1 - (3 / 2 : ℝ) * C₁ * C₂ * v * W := by
    have h1 : (3 / 2 : ℝ) * C₁ * C₂ * (v * W) ≤ (3 / 2 : ℝ) * C₁ * C₂ * a :=
      mul_le_mul_of_nonneg_left hvW (by positivity)
    have h2 : (3 / 2 : ℝ) * C₁ * C₂ * a = 1 / 2 := by
      dsimp [a]
      field_simp [hC₁.ne', hC₂.ne']
    linarith
  have hgv_half : (1 / 2 : ℝ) ≤ g v := hlin_half.trans (hg_lb v hv)
  have hexp_pos_le2 : Real.exp ((3 / 2 : ℝ) * I v) ≤ 2 := by
    have hrec : Real.exp ((3 / 2 : ℝ) * I v) * g v = 1 := by
      dsimp [g]
      rw [← Real.exp_add]
      have : (3 / 2 : ℝ) * I v + -(3 / 2 : ℝ) * I v = 0 := by ring
      rw [this, Real.exp_zero]
    have hmul := mul_le_mul_of_nonneg_left hgv_half (Real.exp_pos ((3 / 2 : ℝ) * I v)).le
    linarith
  have hMv_le : M v ≤ 2 * C₂ * d_r := by
    calc M v ≤ C₂ * d_r * Real.exp ((3 / 2 : ℝ) * I v) := hM_bound v hv
      _ ≤ C₂ * d_r * 2 := mul_le_mul_of_nonneg_left hexp_pos_le2 (by positivity)
      _ = 2 * C₂ * d_r := by ring
  obtain ⟨hD_lo, hD_hi⟩ := hD_sandwich v hv
  have hDv_lo : (c_D / 2) * d_r ≤ D v := by
    calc (c_D / 2) * d_r = c_D * d_r * (1 / 2 : ℝ) := by ring
      _ ≤ c_D * d_r * g v := mul_le_mul_of_nonneg_left hgv_half (by positivity)
      _ ≤ D v := hD_lo
  have hDv_hi : D v ≤ (2 * C_D) * d_r := by
    calc D v ≤ C_D * d_r * Real.exp ((3 / 2 : ℝ) * I v) := hD_hi
      _ ≤ C_D * d_r * 2 := mul_le_mul_of_nonneg_left hexp_pos_le2 (by positivity)
      _ = (2 * C_D) * d_r := by ring
  exact ⟨hlin_half, hgv_half, hMv_le, hDv_lo, hDv_hi⟩

/-! ### 3. Local Proof of Part Eight v2 Proposition 4.1 Step 4 -/

/-- Smooth normalized spin-average profile `ν` supported in a lattice ball `S` of radius `c_rad * r`
whose sites lie at distance `∈ [r, 2r]` from `z` (in Euclidean distance `‖scaled 1 (x - z)‖` and
within `closedCube z (2 * r)`), induced by a nonnegative `C^∞` continuum profile `φ : Space → ℝ`. -/
structure IsSmoothBallAverage (z : Site) (r c_rad : ℝ) (S : Finset Site) (ν : Site → ℝ) : Prop where
  nonneg : ∀ x : Site, 0 ≤ ν x
  supp : ∀ x : Site, x ∉ S → ν x = 0
  sum_one : ∑ x ∈ S, ν x = 1
  smooth_profile : ∃ (y : Space) (φ : Space → ℝ),
    ContDiff ℝ ⊤ φ ∧
    (∀ w : Space, 0 ≤ φ w) ∧
    (∃ Z : ℝ, 0 < Z ∧ ∀ x ∈ S, ν x = φ (scaled 1 x) / Z) ∧
    (∀ x ∈ S, ‖scaled 1 x - y‖ ≤ c_rad * r)
  dist_range : ∀ x ∈ S,
    r ≤ ‖scaled 1 (x - z)‖ ∧ ‖scaled 1 (x - z)‖ ≤ 2 * r ∧ (supDist x z : ℝ) ≤ 2 * r

/-- Coordinate distance bound `|(x i - z i : ℝ)| ≤ ‖scaled 1 (x - z)‖` on `ℤ³ ⊂ ℝ³`. -/
theorem abs_coord_sub_le_norm_scaled_one (x z : Site) (i : Fin 3) :
    |((x i - z i : ℤ) : ℝ)| ≤ ‖scaled 1 (x - z)‖ := by
  have h1 := PiLp.norm_apply_le (scaled 1 (x - z)) i
  have h2 : (scaled 1 (x - z)) i = ((x i - z i : ℤ) : ℝ) := by
    simp [scaled, Pi.sub_apply]
  rw [h2, Real.norm_eq_abs] at h1
  exact h1

/-- Maximum-norm distance `(supDist x z : ℝ)` is at most Euclidean distance `‖scaled 1 (x - z)‖`. -/
theorem supDist_le_norm_scaled_one (x z : Site) :
    (supDist x z : ℝ) ≤ ‖scaled 1 (x - z)‖ := by
  unfold supDist supNorm
  have hnn : 0 ≤ ‖scaled 1 (x - z)‖ := norm_nonneg _
  suffices ∀ i : Fin 3, (((x - z) i).natAbs : ℝ) ≤ ‖scaled 1 (x - z)‖ by
    have hsup : Finset.univ.sup (fun i : Fin 3 => ((x - z) i).natAbs) ≤
        ⌊‖scaled 1 (x - z)‖⌋₊ ∨ True := Or.inr trivial
    -- Direct `Finset.sup` bound over `Fin 3` via `Nat.cast_le` is not even needed: induct on `Finset`.
    have hfin : ∀ s : Finset (Fin 3),
        ((s.sup fun i : Fin 3 => ((x - z) i).natAbs : ℕ) : ℝ) ≤ ‖scaled 1 (x - z)‖ := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [hnn]
      | insert i s _ ih =>
        rw [Finset.sup_insert, Nat.cast_max]
        exact max_le (this i) ih
    exact hfin Finset.univ
  intro i
  have hcast : (((x - z) i).natAbs : ℝ) = |((x i - z i : ℤ) : ℝ)| := by
    have h1 : (((x - z) i).natAbs : ℤ) = |x i - z i| :=
      (Int.abs_eq_natAbs (x i - z i)).symm
    have h2 : ((((x - z) i).natAbs : ℤ) : ℝ) = ((|x i - z i| : ℤ) : ℝ) :=
      congrArg Int.cast h1
    simpa only [Int.cast_natCast, Int.cast_abs, Int.cast_sub] using h2
  rw [hcast]
  exact abs_coord_sub_le_norm_scaled_one x z i

/-- Constructive existence of two disjoint smooth normalized ball averages `ν₁, ν₂` of radius
`(1 / 4) r` at distance `∈ [r, 2r]` from `z` for every `r ≥ 4` (witnessing non-vacuity of
`IsSmoothBallAverage` via smooth Gaussian profiles centered along orthogonal axes). -/
theorem exists_disjoint_smooth_ball_averages (z : Site) (r : ℕ) (hr : 4 ≤ r) :
    ∃ (S₁ S₂ : Finset Site) (ν₁ ν₂ : Site → ℝ),
      Disjoint S₁ S₂ ∧
      IsSmoothBallAverage z (r : ℝ) (1 / 4 : ℝ) S₁ ν₁ ∧
      IsSmoothBallAverage z (r : ℝ) (1 / 4 : ℝ) S₂ ν₂ := by
  let y₁ : Space := scaled 1 z + EuclideanSpace.single 0 ((3 / 2 : ℝ) * (r : ℝ))
  let y₂ : Space := scaled 1 z + EuclideanSpace.single 1 ((3 / 2 : ℝ) * (r : ℝ))
  let φ_of : Space → Space → ℝ := fun y w =>
    Real.exp (-(∑ i : Fin 3, (w i - y i) ^ 2))
  have hφ_smooth : ∀ y : Space, ContDiff ℝ ⊤ (φ_of y) := by
    intro y
    have hcoord : ∀ i : Fin 3, ContDiff ℝ ⊤ (fun w : Space => (w i - y i) ^ 2) := by
      intro i
      have hproj : ContDiff ℝ ⊤ (fun w : Space => w i) :=
        (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff
      exact (hproj.sub contDiff_const).pow 2
    exact Real.contDiff_exp.comp (ContDiff.neg (ContDiff.sum fun i _ => hcoord i))
  have hφ_pos : ∀ (y w : Space), 0 < φ_of y w := fun _ _ => Real.exp_pos _
  classical
  let S₁ : Finset Site :=
    (closedCube z (2 * r)).filter fun x => ‖scaled 1 x - y₁‖ ≤ (1 / 4 : ℝ) * (r : ℝ)
  let S₂ : Finset Site :=
    (closedCube z (2 * r)).filter fun x => ‖scaled 1 x - y₂‖ ≤ (1 / 4 : ℝ) * (r : ℝ)
  have hscaled_sub : ∀ a b : Site, scaled 1 a - scaled 1 b = scaled 1 (a - b) := by
    intro a b
    ext i
    simp [scaled, Pi.sub_apply]
  -- Integer lattice point `z + ((3 * r) / 2) e_k` lies inside `S_{k+1}` for `r ≥ 4`.
  let m : ℕ := (3 * r) / 2
  have hm_close : |(m : ℝ) - (3 / 2 : ℝ) * (r : ℝ)| ≤ (1 / 2 : ℝ) := by
    have hdiv : 2 * m = 3 * r ∨ 2 * m + 1 = 3 * r := by omega
    rcases hdiv with h0 | h1
    · have : (m : ℝ) = (3 / 2 : ℝ) * (r : ℝ) := by
        have h0' : (2 : ℝ) * (m : ℝ) = 3 * (r : ℝ) := by exact_mod_cast h0
        linarith
      rw [this, sub_self, abs_zero]; norm_num
    · have : (m : ℝ) = (3 / 2 : ℝ) * (r : ℝ) - 1 / 2 := by
        have h1' : (2 : ℝ) * (m : ℝ) + 1 = 3 * (r : ℝ) := by exact_mod_cast h1
        linarith
      rw [this]; ring_nf; norm_num
  have hhr : (1 / 2 : ℝ) ≤ (1 / 4 : ℝ) * (r : ℝ) := by
    have hr' : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hS_nonempty : ∀ (idx : Fin 3),
      let y := scaled 1 z + EuclideanSpace.single idx ((3 / 2 : ℝ) * (r : ℝ))
      let S := (closedCube z (2 * r)).filter fun x => ‖scaled 1 x - y‖ ≤ (1 / 4 : ℝ) * (r : ℝ)
      S.Nonempty := by
    intro idx y S
    let x₀ : Site := z + Pi.single idx (m : ℤ)
    refine ⟨x₀, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · simp only [closedCube, Fintype.mem_piFinset, Finset.mem_Icc]
      intro i
      by_cases hi : i = idx
      · subst hi
        simp only [x₀, Pi.add_apply, Pi.single_eq_same]
        have hm_le : m ≤ 2 * r := by omega
        omega
      · simp only [x₀, Pi.add_apply, Pi.single_eq_of_ne hi, add_zero]
        omega
    · have hdiff : scaled 1 x₀ - y =
          EuclideanSpace.single idx ((m : ℝ) - (3 / 2 : ℝ) * (r : ℝ)) := by
        ext i
        by_cases hi : i = idx
        · subst hi
          simp [x₀, y, scaled]
        · simp [x₀, y, scaled, hi]
      rw [hdiff, PiLp.norm_single, Real.norm_eq_abs]
      exact hm_close.trans hhr
  have hS₁_ne : S₁.Nonempty := hS_nonempty 0
  have hS₂_ne : S₂.Nonempty := hS_nonempty 1
  have hdist_S : ∀ (idx : Fin 3),
      let y := scaled 1 z + EuclideanSpace.single idx ((3 / 2 : ℝ) * (r : ℝ))
      ∀ x : Site, ‖scaled 1 x - y‖ ≤ (1 / 4 : ℝ) * (r : ℝ) →
        (r : ℝ) ≤ ‖scaled 1 (x - z)‖ ∧ ‖scaled 1 (x - z)‖ ≤ 2 * (r : ℝ) ∧
        (supDist x z : ℝ) ≤ 2 * (r : ℝ) := by
    intro idx y x hx
    have hyz : y - scaled 1 z = EuclideanSpace.single idx ((3 / 2 : ℝ) * (r : ℝ)) :=
      add_sub_cancel_left _ _
    have hyz_norm : ‖y - scaled 1 z‖ = (3 / 2 : ℝ) * (r : ℝ) := by
      rw [hyz, PiLp.norm_single, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hxz_eq : scaled 1 (x - z) = (scaled 1 x - y) + (y - scaled 1 z) := by
      rw [← hscaled_sub x z]; abel
    have hub : ‖scaled 1 (x - z)‖ ≤ 2 * (r : ℝ) := by
      rw [hxz_eq]
      calc ‖(scaled 1 x - y) + (y - scaled 1 z)‖
          ≤ ‖scaled 1 x - y‖ + ‖y - scaled 1 z‖ := norm_add_le _ _
        _ ≤ (1 / 4 : ℝ) * (r : ℝ) + (3 / 2 : ℝ) * (r : ℝ) := by rw [hyz_norm]; linarith
        _ ≤ 2 * (r : ℝ) := by
          have : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
          linarith
    have hlb : (r : ℝ) ≤ ‖scaled 1 (x - z)‖ := by
      have htri : ‖y - scaled 1 z‖ ≤ ‖scaled 1 (x - z)‖ + ‖y - scaled 1 x‖ := by
        have h1 : y - scaled 1 z = scaled 1 (x - z) + (y - scaled 1 x) := by
          rw [← hscaled_sub x z]; abel
        rw [h1]; exact norm_add_le _ _
      rw [hyz_norm, norm_sub_rev] at htri
      have : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      linarith
    exact ⟨hlb, hub, (supDist_le_norm_scaled_one x z).trans hub⟩
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    have h1 : ‖scaled 1 x - y₁‖ ≤ (1 / 4 : ℝ) * (r : ℝ) := (Finset.mem_filter.mp hx₁).2
    have h2 : ‖scaled 1 x - y₂‖ ≤ (1 / 4 : ℝ) * (r : ℝ) := (Finset.mem_filter.mp hx₂).2
    have hy12_coord : |(y₁ - y₂) 0| = (3 / 2 : ℝ) * (r : ℝ) := by
      have h0 : (y₁ - y₂) 0 = (3 / 2 : ℝ) * (r : ℝ) := by
        simp [y₁, y₂]
      rw [h0, abs_of_nonneg (by positivity)]
    have hy12_le : |(y₁ - y₂) 0| ≤ ‖y₁ - y₂‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y₁ - y₂) 0
    have htri : ‖y₁ - y₂‖ ≤ ‖scaled 1 x - y₁‖ + ‖scaled 1 x - y₂‖ := by
      have : y₁ - y₂ = (y₁ - scaled 1 x) + (scaled 1 x - y₂) := by abel
      rw [this]
      exact (norm_add_le _ _).trans_eq (by rw [norm_sub_rev])
    have hr_pos : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  let Z₁ : ℝ := ∑ x ∈ S₁, φ_of y₁ (scaled 1 x)
  let Z₂ : ℝ := ∑ x ∈ S₂, φ_of y₂ (scaled 1 x)
  have hZ₁_pos : 0 < Z₁ := Finset.sum_pos (fun x _ => hφ_pos y₁ _) hS₁_ne
  have hZ₂_pos : 0 < Z₂ := Finset.sum_pos (fun x _ => hφ_pos y₂ _) hS₂_ne
  let ν₁ : Site → ℝ := fun x => if x ∈ S₁ then φ_of y₁ (scaled 1 x) / Z₁ else 0
  let ν₂ : Site → ℝ := fun x => if x ∈ S₂ then φ_of y₂ (scaled 1 x) / Z₂ else 0
  refine ⟨S₁, S₂, ν₁, ν₂, hdisj, ?_, ?_⟩
  · refine ⟨fun x => by dsimp [ν₁]; split_ifs <;> positivity,
      fun x hx => by simp [ν₁, hx],
      ?_,
      ⟨y₁, φ_of y₁, hφ_smooth y₁, fun w => (hφ_pos y₁ w).le,
        ⟨Z₁, hZ₁_pos, fun x hx => by simp [ν₁, hx]⟩,
        fun x hx => (Finset.mem_filter.mp hx).2⟩,
      fun x hx => hdist_S 0 x (Finset.mem_filter.mp hx).2⟩
    have hcongr : ∑ x ∈ S₁, ν₁ x = (∑ x ∈ S₁, φ_of y₁ (scaled 1 x)) / Z₁ := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun x hx => by simp [ν₁, hx]
    rw [hcongr]
    exact div_self hZ₁_pos.ne'
  · refine ⟨fun x => by dsimp [ν₂]; split_ifs <;> positivity,
      fun x hx => by simp [ν₂, hx],
      ?_,
      ⟨y₂, φ_of y₂, hφ_smooth y₂, fun w => (hφ_pos y₂ w).le,
        ⟨Z₂, hZ₂_pos, fun x hx => by simp [ν₂, hx]⟩,
        fun x hx => (Finset.mem_filter.mp hx).2⟩,
      fun x hx => hdist_S 1 x (Finset.mem_filter.mp hx).2⟩
    have hcongr : ∑ x ∈ S₂, ν₂ x = (∑ x ∈ S₂, φ_of y₂ (scaled 1 x)) / Z₂ := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun x hx => by simp [ν₂, hx]
    rw [hcongr]
    exact div_self hZ₂_pos.ne'

/-- **Finite-volume Griffiths II monotonicity for products of nonnegative spin averages:**
used in Part Eight Prop 4.1 Step 4(b) (`E_{J(β - β_c)}[X_{ν₁} X_{ν₂}] ≤ E_β[X_{ν₁} X_{ν₂}]`). -/
theorem gibbsMean_weightedSpin_prod_mono
    {V : Type*} [Fintype V] [DecidableEq V]
    (J J' : V → V → ℝ) (hJ : ∀ u v, 0 ≤ J u v) (hJJ' : ∀ u v, J u v ≤ J' u v)
    (ν₁ ν₂ : V → ℝ) (hν₁ : ∀ u, 0 ≤ ν₁ u) (hν₂ : ∀ v, 0 ≤ ν₂ v) :
    gibbsMean J (fun _ => 0)
      (fun σ => (∑ u : V, ν₁ u * spin (σ u)) * (∑ v : V, ν₂ v * spin (σ v))) ≤
    gibbsMean J' (fun _ => 0)
      (fun σ => (∑ u : V, ν₁ u * spin (σ u)) * (∑ v : V, ν₂ v * spin (σ v))) := by
  have hexpand : ∀ K : V → V → ℝ,
      gibbsMean K (fun _ => 0)
        (fun σ => (∑ u : V, ν₁ u * spin (σ u)) * (∑ v : V, ν₂ v * spin (σ v))) =
      ∑ u : V, ∑ v : V, (ν₁ u * ν₂ v) *
        gibbsMean K (fun _ => 0) (spinProd (Pi.single u 1 + Pi.single v 1)) := by
    intro K
    unfold gibbsMean
    have hnum :
        (∑ σ : V → Bool, weight K (fun _ => 0) σ *
          ((∑ u : V, ν₁ u * spin (σ u)) * (∑ v : V, ν₂ v * spin (σ v)))) =
        ∑ u : V, ∑ v : V, (ν₁ u * ν₂ v) *
          ∑ σ : V → Bool, weight K (fun _ => 0) σ *
            spinProd (Pi.single u 1 + Pi.single v 1) σ := by
      calc (∑ σ : V → Bool, weight K (fun _ => 0) σ *
              ((∑ u : V, ν₁ u * spin (σ u)) * (∑ v : V, ν₂ v * spin (σ v))))
          = ∑ σ : V → Bool, ∑ u : V, ∑ v : V,
              (ν₁ u * ν₂ v) * (weight K (fun _ => 0) σ *
                spinProd (Pi.single u 1 + Pi.single v 1) σ) := by
            refine Finset.sum_congr rfl fun σ _ => ?_
            rw [Finset.sum_mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [spinProd_add, spinProd_single, spinProd_single]
            ring
        _ = ∑ u : V, ∑ v : V, (ν₁ u * ν₂ v) *
              ∑ σ : V → Bool, weight K (fun _ => 0) σ *
                spinProd (Pi.single u 1 + Pi.single v 1) σ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v _ => by rw [← Finset.mul_sum]
    rw [hnum, Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ => by ring
  rw [hexpand J, hexpand J']
  refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hν₁ u) (hν₂ v))
  exact gibbsMean_spinProd_mono J J' hJ hJJ' (fun _ => 0) (fun _ => 0)
    (fun _ => le_rfl) (fun _ => le_rfl) _

/-- **Theorem 4 (`local_261G_step4_heated_cov_lower_and_upper`, Part Eight v2 Prop 4.1 Step 4):**
The covariance argument preserves the predicate P on its chosen pair of averages.
- **(a) Heated bond–two-spin covariance lower bound:** Given Steps 1 & 2 (`c_low d_ρ ≤ D_J(e, ρ) ≤ C_high d_ρ`
  at mesoscopic scale `u = κ r` and scale `r`, Step 1 OPE at `β_c` and `μ_β^f`, and heated
  macroscopic 4-spin closeness) together with positivity `≥ c_crit d_r A_r` of the critical
  energy–two-spin 3-point function at scale `r ≥ 4`, there exist disjoint smooth normalized
  averages `(S₁, ν₁)` and `(S₂, ν₂)` in two balls of size `(1/4) r` at distance `∈ [r, 2r]` from `z`
  such that `Cov_{μ_β^f}(B_e, X_{ν₁} X_{ν₂}) ≥ c₄ * bondNorm r * criticalA r` with
  `c₄ = (c_b * c_crit * c_low) / (8 * C_b) > 0`.
- **(b) Third-ball differential integration and dyadic doubling:** Integrating
  `∂_v E_{J(v)}[Y] ≥ (c_vol * r³) * (c₄ * d_r * A_r)` over `v ∈ [0, β - β_c]` on the third ball
  and comparing against `E_β[Y] - E_{β_c}[Y] ≤ C_pair * δ * A_r` proves
  `(β - β_c) * energyResponse r ≤ C₂ * δ` whenever `(β - β_c) * energyResponse r ≤ a`; furthermore,
  by dyadic doubling across `[r₀, r_N]` (with `r_N = ⌊c₁ N⌋₊`) using `energyResponse` growth `(2.2)`
  and `C₂ * δ ≤ a`, we obtain `(β - β_c) * energyResponse r_N ≤ C₂ * δ` unconditionally! -/
theorem local_261G_step4_heated_cov_lower_and_upper
    {z : Site} {e : Site × Fin 3} {β δ a c_crit c_b C_b c_low C_high C₁ κ ω
     c_vol C_pair C_W : ℝ} {r₀ r_N : ℕ}
    {P : ℕ → Finset Site → Finset Site → (Site → ℝ) → (Site → ℝ) → Prop}
    (hβ : criticalCoupling < β) (hδ : 0 < δ) (_ha : 0 < a)
    (hc_crit : 0 < c_crit) (hcb : 0 < c_b) (hCb : 0 < C_b)
    (hclow : 0 < c_low) (_hChigh : 0 < C_high) (hC₁ : 0 ≤ C₁)
    (hκ_nn : 0 ≤ κ)
    (hc_vol : 0 < c_vol) (hC_pair : 0 < C_pair) (hCW : 0 < C_W)
    (hr₀ : 4 ≤ r₀) (hr₀_le : r₀ ≤ r_N)
    (hd_pos : ∀ r : ℕ, r₀ ≤ r → 0 < bondNorm (r : ℝ))
    (hA_pos : ∀ r : ℕ, r₀ ≤ r → 0 < criticalA r)
    (hκ_ope_c : C₁ * κ ^ ω ≤ c_crit / 2)
    (hκ_ope_J : C₁ * C_high * κ ^ ω ≤ (c_b * c_crit * c_low) / (8 * C_b))
    -- Part (a) inputs at each scale `r ∈ [r₀, r_N]` with `(β - β_c) W(r) ≤ a`:
    -- critical 3-point positivity + Steps 1 & 2 proved in Sections 1–2
    (hStep4a_data : ∀ r : ℕ, r₀ ≤ r → r ≤ r_N →
      (β - criticalCoupling) * energyResponse r ≤ a →
      ∃ (S₁ S₂ : Finset Site) (ν₁ ν₂ : Site → ℝ)
        (A_u d_u D_u D_r b_c b_β cov_c_BX cov_c_YuX cov_β_YuX : ℝ),
        Disjoint S₁ S₂ ∧
        IsSmoothBallAverage z (r : ℝ) (1 / 4 : ℝ) S₁ ν₁ ∧
        IsSmoothBallAverage z (r : ℝ) (1 / 4 : ℝ) S₂ ν₂ ∧
        P r S₁ S₂ ν₁ ν₂ ∧
        0 < A_u ∧ 0 < d_u ∧ 0 < D_u ∧ 0 < D_r ∧ 0 < b_c ∧ 0 < b_β ∧
        -- Positivity of critical energy–two-spin 3-point function
        c_crit * bondNorm (r : ℝ) * criticalA r ≤ cov_c_BX ∧
        -- Step 1 OPE at `β_c` and `μ_β^f`, plus heated macroscopic 4-spin closeness
        c_b * (A_u / d_u) ≤ b_c ∧
        |cov_c_YuX - b_c * cov_c_BX| ≤ C₁ * b_c * bondNorm (r : ℝ) * κ ^ ω * criticalA r ∧
        |cov_β_YuX - cov_c_YuX| ≤
          ((c_b * c_crit / 4) * (bondNorm (r : ℝ) / d_u)) * A_u * criticalA r ∧
        b_β ≤ C_b * (A_u / D_u) ∧
        |cov_β_YuX - b_β *
          ProbabilityTheory.covariance (edgeSpin e)
            (fun σ => weightedSpin S₁ ν₁ σ * weightedSpin S₂ ν₂ σ)
            (couplingState (coupling β) : Measure (Site → Bool))| ≤
          C₁ * b_β * D_r * κ ^ ω * criticalA r ∧
        -- Step 2 heated prediction norm bounds at `u` and `r`
        c_low * d_u ≤ D_u ∧ D_r ≤ C_high * bondNorm (r : ℝ))
    -- Part (b) third-ball coupling path `v ↦ E_{J(v)}[Y]` at each admissible scale `r ∈ [r₀, r_N]`
    (hStep4b_path : ∀ r : ℕ, r₀ ≤ r → r ≤ r_N →
      (β - criticalCoupling) * energyResponse r ≤ a →
      let c₄ := (c_b * c_crit * c_low) / (8 * C_b)
      ∃ (E_Y E_Y' : ℝ → ℝ) (E_β_Y : ℝ),
        (∀ v ∈ Icc 0 (β - criticalCoupling),
          HasDerivWithinAt E_Y (E_Y' v) (Icc 0 (β - criticalCoupling)) v ∧
          (c_vol * (r : ℝ) ^ 3) * (c₄ * bondNorm (r : ℝ) * criticalA r) ≤ E_Y' v) ∧
        E_Y (β - criticalCoupling) ≤ E_β_Y ∧
        E_β_Y - E_Y 0 ≤ C_pair * δ * criticalA r)
    -- `W(r)` polynomial growth `(2.2)` (`CriticalTheoryInputs.energyResponse_growth`)
    (hW_growth : ∀ r r' : ℕ, 1 ≤ r → r ≤ r' →
      energyResponse r' ≤ C_W * ((r' : ℝ) / (r : ℝ)) ^ (2.01 : ℝ) * energyResponse r)
    -- Base scale `r₀` starts below `a`, and `δ` is small enough for dyadic barrier
    (hbase_a : (β - criticalCoupling) * energyResponse r₀ ≤ a)
    (hδ_barrier :
      let c₄ := (c_b * c_crit * c_low) / (8 * C_b)
      let M_step := max 1 (C_W * (2 : ℝ) ^ (2.01 : ℝ))
      let C₂ := M_step * (C_pair / (c_vol * c₄))
      C₂ * δ ≤ a) :
    let c₄ := (c_b * c_crit * c_low) / (8 * C_b)
    let M_step := max 1 (C_W * (2 : ℝ) ^ (2.01 : ℝ))
    let C₂ := M_step * (C_pair / (c_vol * c₄))
    0 < c₄ ∧ 0 < C₂ ∧
    -- (a) Heated bond–two-spin covariance lower bound at every scale `r ∈ [r₀, r_N]` with `(β - β_c) W(r) ≤ a`
    (∀ r : ℕ, r₀ ≤ r → r ≤ r_N → (β - criticalCoupling) * energyResponse r ≤ a →
      ∃ (S₁ S₂ : Finset Site) (ν₁ ν₂ : Site → ℝ),
        Disjoint S₁ S₂ ∧
        IsSmoothBallAverage z (r : ℝ) (1 / 4 : ℝ) S₁ ν₁ ∧
        IsSmoothBallAverage z (r : ℝ) (1 / 4 : ℝ) S₂ ν₂ ∧
        P r S₁ S₂ ν₁ ν₂ ∧
        c₄ * bondNorm (r : ℝ) * criticalA r ≤
          ProbabilityTheory.covariance (edgeSpin e)
            (fun σ => weightedSpin S₁ ν₁ σ * weightedSpin S₂ ν₂ σ)
            (couplingState (coupling β) : Measure (Site → Bool))) ∧
    -- (b1) Single-scale upper bound `(β - β_c) W(r) ≤ C₂ δ` whenever `(β - β_c) W(r) ≤ a`
    (∀ r : ℕ, r₀ ≤ r → r ≤ r_N → (β - criticalCoupling) * energyResponse r ≤ a →
      (β - criticalCoupling) * energyResponse r ≤ C₂ * δ) ∧
    -- (b2) Unconditional dyadic-doubling upper bound at `r_N = ⌊c₁ N⌋₊`
    (β - criticalCoupling) * energyResponse r_N ≤ C₂ * δ := by
  intro c₄ M_step C₂
  have hc₄_pos : 0 < c₄ := by dsimp [c₄]; positivity
  have hM_ge1 : 1 ≤ M_step := le_max_left _ _
  have hC_single_pos : 0 < C_pair / (c_vol * c₄) := by positivity
  have hC₂_pos : 0 < C₂ := mul_pos (lt_of_lt_of_le zero_lt_one hM_ge1) hC_single_pos
  -- Proof of Part (a)
  have hPartA : ∀ r : ℕ, r₀ ≤ r → r ≤ r_N → (β - criticalCoupling) * energyResponse r ≤ a →
      ∃ (S₁ S₂ : Finset Site) (ν₁ ν₂ : Site → ℝ),
        Disjoint S₁ S₂ ∧
        IsSmoothBallAverage z (r : ℝ) (1 / 4 : ℝ) S₁ ν₁ ∧
        IsSmoothBallAverage z (r : ℝ) (1 / 4 : ℝ) S₂ ν₂ ∧
        P r S₁ S₂ ν₁ ν₂ ∧
        c₄ * bondNorm (r : ℝ) * criticalA r ≤
          ProbabilityTheory.covariance (edgeSpin e)
            (fun σ => weightedSpin S₁ ν₁ σ * weightedSpin S₂ ν₂ σ)
            (couplingState (coupling β) : Measure (Site → Bool)) := by
    intro r hr_lo hr_hi hr_a
    obtain ⟨S₁, S₂, ν₁, ν₂, A_u, d_u, D_u, D_r, b_c, b_β, cov_c_BX, cov_c_YuX, cov_β_YuX,
      hdisj, hsm1, hsm2, hP, hAu, hdu, hDu, hDr, hbc, hbβ, hcrit, hbc_lo, hope_c, hclose_Yu,
      hbβ_hi, hope_β, hStep2_u, hStep2_r⟩ := hStep4a_data r hr_lo hr_hi hr_a
    refine ⟨S₁, S₂, ν₁, ν₂, hdisj, hsm1, hsm2, hP, ?_⟩
    set d_r := bondNorm (r : ℝ)
    set A_r := criticalA r
    set cov_β_BX := ProbabilityTheory.covariance (edgeSpin e)
      (fun σ => weightedSpin S₁ ν₁ σ * weightedSpin S₂ ν₂ σ)
      (couplingState (coupling β) : Measure (Site → Bool))
    have hdr : 0 < d_r := hd_pos r hr_lo
    have hAr : 0 < A_r := hA_pos r hr_lo
    -- 1. Lower bound on critical macroscopic covariance `cov_c_YuX`
    have hcov_c_Yu_lb : (c_b * c_crit / 2) * (d_r / d_u) * A_u * A_r ≤ cov_c_YuX := by
      have h1 := (abs_le.mp hope_c).1
      have h2 : b_c * ((c_crit - C₁ * κ ^ ω) * d_r * A_r) ≤ cov_c_YuX := by
        have hmul : b_c * (c_crit * d_r * A_r) ≤ b_c * cov_c_BX :=
          mul_le_mul_of_nonneg_left hcrit hbc.le
        linarith
      have h3 : c_crit / 2 ≤ c_crit - C₁ * κ ^ ω := by linarith [hκ_ope_c]
      calc (c_b * c_crit / 2) * (d_r / d_u) * A_u * A_r
          = (c_b * (A_u / d_u)) * ((c_crit / 2) * d_r * A_r) := by
            field_simp [hdu.ne']
        _ ≤ b_c * ((c_crit - C₁ * κ ^ ω) * d_r * A_r) :=
            mul_le_mul hbc_lo
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 hdr.le) hAr.le)
              (by positivity) hbc.le
        _ ≤ cov_c_YuX := h2
    -- 2. Transfer to heated macroscopic covariance `cov_β_YuX`
    have hcov_β_Yu_lb : (c_b * c_crit / 4) * (d_r / d_u) * A_u * A_r ≤ cov_β_YuX := by
      have h1 := (abs_le.mp hclose_Yu).1
      linarith
    -- 3. Return from `Y_u` to `B_e` under `μ_β^f` using Step 1 OPE + Step 2 (`D_u ≥ c_low d_u`, `D_r ≤ C_high d_r`)
    have hope_β_lb : cov_β_YuX - C₁ * b_β * D_r * κ ^ ω * A_r ≤ b_β * cov_β_BX := by
      have h1 := (abs_le.mp hope_β).2
      linarith
    have hdiv_β := (div_le_iff₀' hbβ).mpr hope_β_lb
    have hdiv_eq :
        (cov_β_YuX - C₁ * b_β * D_r * κ ^ ω * A_r) / b_β =
        cov_β_YuX / b_β - C₁ * D_r * κ ^ ω * A_r := by
      field_simp [hbβ.ne']
    rw [hdiv_eq] at hdiv_β
    have hmain_lb : (2 * c₄) * d_r * A_r ≤ cov_β_YuX / b_β := by
      have hinv_bβ : D_u / (C_b * A_u) ≤ 1 / b_β := by
        rw [div_le_div_iff₀ (by positivity) hbβ]
        simpa [mul_comm, div_eq_mul_inv, mul_assoc] using
          ((le_div_iff₀ hDu).mp (by simpa [mul_div_assoc] using hbβ_hi))
      calc (2 * c₄) * d_r * A_r
          = ((c_b * c_crit) / (4 * C_b)) * c_low * d_r * A_r := by
            dsimp [c₄]; ring
        _ ≤ ((c_b * c_crit) / (4 * C_b)) * (D_u / d_u) * d_r * A_r := by
            have hDu_rat : c_low ≤ D_u / d_u := (le_div_iff₀ hdu).mpr hStep2_u
            have hcoeff : 0 ≤ (c_b * c_crit) / (4 * C_b) := by positivity
            have hm := mul_le_mul_of_nonneg_left hDu_rat hcoeff
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm hdr.le) hAr.le
        _ = ((c_b * c_crit / 4) * (d_r / d_u) * A_u * A_r) * (D_u / (C_b * A_u)) := by
            field_simp [hdu.ne', hAu.ne', hCb.ne']
        _ ≤ cov_β_YuX * (1 / b_β) :=
            mul_le_mul hcov_β_Yu_lb hinv_bβ (by positivity)
              (le_trans (by positivity) hcov_β_Yu_lb)
        _ = cov_β_YuX / b_β := (div_eq_mul_one_div _ _).symm
    have herr_ub : C₁ * D_r * κ ^ ω * A_r ≤ c₄ * d_r * A_r := by
      calc C₁ * D_r * κ ^ ω * A_r
          ≤ C₁ * (C_high * d_r) * κ ^ ω * A_r := by
            have hm := mul_le_mul_of_nonneg_left hStep2_r hC₁
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg hκ_nn ω)) hAr.le
        _ = (C₁ * C_high * κ ^ ω) * d_r * A_r := by ring
        _ ≤ c₄ * d_r * A_r :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hκ_ope_J hdr.le) hAr.le
    linarith
  -- Proof of Part (b1): single-scale integration over the third ball
  let C_single : ℝ := C_pair / (c_vol * c₄)
  have hSingle : ∀ r : ℕ, r₀ ≤ r → r ≤ r_N → (β - criticalCoupling) * energyResponse r ≤ a →
      (β - criticalCoupling) * energyResponse r ≤ C_single * δ := by
    intro r hr_lo hr_hi hr_a
    obtain ⟨E_Y, E_Y', E_β_Y, hderiv_all, hGriffiths, hPair⟩ :=
      hStep4b_path r hr_lo hr_hi hr_a
    set V := β - criticalCoupling
    have hV_pos : 0 < V := sub_pos.mpr hβ
    have hcont : ContinuousOn E_Y (Icc 0 V) :=
      fun v hv => ((hderiv_all v hv).1).continuousWithinAt
    have hright : ∀ v ∈ Ioo 0 V, HasDerivWithinAt E_Y (E_Y' v) (Ioi v) v := by
      intro v hv
      exact (((hderiv_all v ⟨hv.1.le, hv.2.le⟩).1).hasDerivAt
        (Icc_mem_nhds hv.1 hv.2)).hasDerivWithinAt
    let L_const : ℝ := (c_vol * (r : ℝ) ^ 3) * (c₄ * bondNorm (r : ℝ) * criticalA r)
    have hL_int : IntegrableOn (fun _ : ℝ => L_const) (Icc 0 V) :=
      (continuousOn_const : ContinuousOn (fun _ : ℝ => L_const) (Icc 0 V)).integrableOn_Icc
    have hint := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hV_pos.le hcont hright
      hL_int (fun v hv => (hderiv_all v ⟨hv.1.le, hv.2.le⟩).2)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint
    have hub : E_Y V - E_Y 0 ≤ C_pair * δ * criticalA r := by linarith
    have hcomb : V * L_const ≤ C_pair * δ * criticalA r := hint.trans hub
    have hL_eq : V * L_const = (c_vol * c₄ * criticalA r) * (V * energyResponse r) := by
      dsimp [L_const, energyResponse]
      ring
    rw [hL_eq] at hcomb
    have hAr_pos : 0 < criticalA r := hA_pos r hr_lo
    have hden_pos : 0 < c_vol * c₄ * criticalA r := by positivity
    rw [← le_div_iff₀' hden_pos] at hcomb
    refine hcomb.trans_eq ?_
    dsimp [C_single]
    field_simp [hc_vol.ne', hc₄_pos.ne', hAr_pos.ne']
  have hPartB1 : ∀ r : ℕ, r₀ ≤ r → r ≤ r_N → (β - criticalCoupling) * energyResponse r ≤ a →
      (β - criticalCoupling) * energyResponse r ≤ C₂ * δ := by
    intro r hr_lo hr_hi hr_a
    calc (β - criticalCoupling) * energyResponse r
        ≤ 1 * (C_single * δ) := by simpa using hSingle r hr_lo hr_hi hr_a
      _ ≤ M_step * (C_single * δ) := mul_le_mul_of_nonneg_right hM_ge1 (by positivity)
      _ = C₂ * δ := by dsimp [C₂]; ring
  -- Proof of Part (b2): dyadic doubling induction across `2 ^ k * r₀ ≤ r_N`
  have hW_double : ∀ r r' : ℕ, r₀ ≤ r → r ≤ r' → r' ≤ 2 * r →
      energyResponse r' ≤ M_step * energyResponse r := by
    intro r r' hr_ge hle h2r
    have hr1 : 1 ≤ r := by omega
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    have hrat_le2 : (r' : ℝ) / (r : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hr_pos]
      exact_mod_cast h2r
    have hrpow_le : ((r' : ℝ) / (r : ℝ)) ^ (2.01 : ℝ) ≤ (2 : ℝ) ^ (2.01 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hrat_le2 (by norm_num)
    have hW_nn : 0 ≤ energyResponse r := by
      have hd := hd_pos r hr_ge
      unfold energyResponse; positivity
    exact (hW_growth r r' hr1 hle).trans
      (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hrpow_le hCW.le).trans (le_max_right _ _)) hW_nn)
  have hDyadic : ∀ k : ℕ, 2 ^ k * r₀ ≤ r_N →
      (β - criticalCoupling) * energyResponse (2 ^ k * r₀) ≤ C_single * δ := by
    intro k
    induction k with
    | zero =>
      intro _
      simpa using hSingle r₀ le_rfl hr₀_le hbase_a
    | succ m ih =>
      intro h2m1
      have h1pow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have hr₀_2m : r₀ ≤ 2 ^ m * r₀ := Nat.le_mul_of_pos_left r₀ (by positivity)
      have h2m_le : 2 ^ m * r₀ ≤ 2 ^ (m + 1) * r₀ := by
        rw [pow_succ', Nat.mul_assoc]
        exact Nat.le_mul_of_pos_left _ (by norm_num)
      have hih := ih (h2m_le.trans h2m1)
      have hW_step : energyResponse (2 ^ (m + 1) * r₀) ≤ M_step * energyResponse (2 ^ m * r₀) :=
        hW_double (2 ^ m * r₀) (2 ^ (m + 1) * r₀) hr₀_2m h2m_le (by rw [pow_succ', Nat.mul_assoc])
      have h_below_a : (β - criticalCoupling) * energyResponse (2 ^ (m + 1) * r₀) ≤ a := by
        have hV_nn : 0 ≤ β - criticalCoupling := (sub_pos.mpr hβ).le
        calc (β - criticalCoupling) * energyResponse (2 ^ (m + 1) * r₀)
            ≤ (β - criticalCoupling) * (M_step * energyResponse (2 ^ m * r₀)) :=
              mul_le_mul_of_nonneg_left hW_step hV_nn
          _ = M_step * ((β - criticalCoupling) * energyResponse (2 ^ m * r₀)) := by ring
          _ ≤ M_step * (C_single * δ) :=
              mul_le_mul_of_nonneg_left hih (le_trans zero_le_one hM_ge1)
          _ = C₂ * δ := by dsimp [C₂]; ring
          _ ≤ a := hδ_barrier
      exact hSingle (2 ^ (m + 1) * r₀) (hr₀_2m.trans h2m_le) h2m1 h_below_a
  have hex_top : ∃ m : ℕ, r_N < 2 ^ (m + 1) * r₀ := by
    refine ⟨r_N, ?_⟩
    have hpow : r_N < 2 ^ (r_N + 1) :=
      lt_trans (Nat.lt_two_pow_self) (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self r_N))
    exact lt_of_lt_of_le hpow (Nat.le_mul_of_pos_right _ (by omega))
  classical
  let k_top : ℕ := Nat.find hex_top
  have htop_ub : r_N < 2 ^ (k_top + 1) * r₀ := Nat.find_spec hex_top
  have htop_lb : 2 ^ k_top * r₀ ≤ r_N := by
    rcases eq_zero_or_pos k_top with hk0 | hk_pos
    · rw [hk0]; simpa using hr₀_le
    · let m : ℕ := k_top - 1
      have hkm : m + 1 = k_top := Nat.sub_add_cancel hk_pos
      have hlt : m < Nat.find hex_top := by change m < k_top; omega
      have hnot := Nat.find_min hex_top hlt
      rw [hkm] at hnot
      exact not_lt.mp hnot
  have hr₀_ktop : r₀ ≤ 2 ^ k_top * r₀ :=
    Nat.le_mul_of_pos_left r₀ (Nat.two_pow_pos k_top)
  have htop_2r : r_N ≤ 2 * (2 ^ k_top * r₀) := by
    have : 2 ^ (k_top + 1) * r₀ = 2 * (2 ^ k_top * r₀) := by rw [pow_succ', Nat.mul_assoc]
    omega
  have hW_final : energyResponse r_N ≤ M_step * energyResponse (2 ^ k_top * r₀) :=
    hW_double (2 ^ k_top * r₀) r_N hr₀_ktop htop_lb htop_2r
  have hPartB2 : (β - criticalCoupling) * energyResponse r_N ≤ C₂ * δ := by
    have hV_nn : 0 ≤ β - criticalCoupling := (sub_pos.mpr hβ).le
    calc (β - criticalCoupling) * energyResponse r_N
        ≤ (β - criticalCoupling) * (M_step * energyResponse (2 ^ k_top * r₀)) :=
          mul_le_mul_of_nonneg_left hW_final hV_nn
      _ = M_step * ((β - criticalCoupling) * energyResponse (2 ^ k_top * r₀)) := by ring
      _ ≤ M_step * (C_single * δ) :=
          mul_le_mul_of_nonneg_left (hDyadic k_top htop_lb) (le_trans zero_le_one hM_ge1)
      _ = C₂ * δ := by dsimp [C₂]; ring
  exact ⟨hc₄_pos, hC₂_pos, hPartA, hPartB1, hPartB2⟩

/-! ### 4. Complete Local Proof of version 3 Lemma A.7 (`join:bond`) -/

/-- Pullback of a lattice spin configuration from `V → Bool` along `ι : Site → Option V`
(defaulting to `true` outside the embedded cube). -/
def pullConfig {V : Type*} (ι : Site → Option V) (σ : V → Bool) (x : Site) : Bool :=
  match ι x with
  | some vx => σ vx
  | none => true

/-- Lattice sites in `closedCube z R` at Euclidean distance at most `ρ` from `z`. -/
noncomputable def ballSites (z : Site) (R : ℕ) (ρ : ℝ) : Finset Site :=
  (closedCube z R).filter fun x => ‖scaled 1 (x - z)‖ ≤ ρ

/-- Conditional Gibbs expectation on `{v : V // p v}` in a finite graph `F : FiniteGraph V`
given fixed exterior spins `η : {v : V // ¬ p v} → Bool`. -/
noncomputable def condMeanOn {V : Type*} [Fintype V] [DecidableEq V]
    (F : FiniteGraph V) (p : V → Prop) [DecidablePred p]
    (Φ : (V → Bool) → ℝ) (η : {v : V // ¬ p v} → Bool) : ℝ :=
  let join := (Equiv.piEquivPiSubtypeProd p (fun _ => Bool)).symm
  gibbsMean (fun u v : {v : V // p v} => F.J u.1 v.1)
    (inducedField p F.J (fun _ => 0) η)
    (fun ξ => Φ (join (ξ, η)))

/-- Exterior lattice configuration `Site → Bool` induced by an exterior graph assignment `η`. -/
def extSiteConfig {V : Type*} (ι : Site → Option V) (p : V → Prop) [DecidablePred p]
    (η : {v : V // ¬ p v} → Bool) : Site → Bool :=
  pullConfig ι (fun v => if hv : p v then true else η ⟨v, hv⟩)

set_option warn.classDefReducibility false in
/-- Sub-σ-algebra of `Site → Bool` generated by all spins at Euclidean distance `> ρ` from `z`. -/
noncomputable def extMeasurableSpace (z : Site) (ρ : ℝ) : MeasurableSpace (Site → Bool) :=
  ⨆ (x : Site) (_ : ρ < ‖scaled 1 (x - z)‖),
    MeasurableSpace.comap (fun σ : Site → Bool => σ x) inferInstance

/-- Elementary `L²(μ)` Cauchy–Schwarz inequality: for `MemLp f 2 μ` and `MemLp g 2 μ`,
`f * g` is integrable and `∫ |f * g| ∂μ ≤ √(∫ f² ∂μ) * √(∫ g² ∂μ)`. -/
theorem memLp_two_integral_abs_mul_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun ω => f ω * g ω) μ ∧
    ∫ ω, |f ω * g ω| ∂μ ≤ √(∫ ω, f ω ^ 2 ∂μ) * √(∫ ω, g ω ^ 2 ∂μ) := by
  have hf2 : Integrable (fun ω => f ω ^ 2) μ := hf.integrable_sq
  have hg2 : Integrable (fun ω => g ω ^ 2) μ := hg.integrable_sq
  have hprod_int : Integrable (fun ω => f ω * g ω) μ := hf.integrable_mul hg
  refine ⟨hprod_int, ?_⟩
  have habs_int : Integrable (fun ω => |f ω * g ω|) μ := hprod_int.norm
  set A := √(∫ ω, f ω ^ 2 ∂μ)
  set B := √(∫ ω, g ω ^ 2 ∂μ)
  have hIf_nn : 0 ≤ ∫ ω, f ω ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hIg_nn : 0 ≤ ∫ ω, g ω ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hA_sq : A ^ 2 = ∫ ω, f ω ^ 2 ∂μ := Real.sq_sqrt hIf_nn
  have hB_sq : B ^ 2 = ∫ ω, g ω ^ 2 ∂μ := Real.sq_sqrt hIg_nn
  by_cases hA0 : A = 0
  · have hIf0 : ∫ ω, f ω ^ 2 ∂μ = 0 := by rw [← hA_sq, hA0, sq, zero_mul]
    have hfae : (fun ω => f ω ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _) hf2).mp hIf0
    have hzero : (fun ω => |f ω * g ω|) =ᵐ[μ] fun _ => (0 : ℝ) := by
      filter_upwards [hfae] with ω hω
      have hfω : f ω = 0 := sq_eq_zero_iff.mp hω
      simp [hfω]
    rw [integral_congr_ae hzero, integral_zero, hA0, zero_mul]
  · by_cases hB0 : B = 0
    · have hIg0 : ∫ ω, g ω ^ 2 ∂μ = 0 := by rw [← hB_sq, hB0, sq, zero_mul]
      have hgae : (fun ω => g ω ^ 2) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _) hg2).mp hIg0
      have hzero : (fun ω => |f ω * g ω|) =ᵐ[μ] fun _ => (0 : ℝ) := by
        filter_upwards [hgae] with ω hω
        have hgω : g ω = 0 := sq_eq_zero_iff.mp hω
        simp [hgω]
      rw [integral_congr_ae hzero, integral_zero, hB0, mul_zero]
    · have hA_pos : 0 < A := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hA0)
      have hB_pos : 0 < B := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hB0)
      have hpt : ∀ ω : Ω, 2 * A * B * |f ω * g ω| ≤ B ^ 2 * f ω ^ 2 + A ^ 2 * g ω ^ 2 := by
        intro ω
        have hsq : 0 ≤ (B * |f ω| - A * |g ω|) ^ 2 := sq_nonneg _
        rw [abs_mul]
        nlinarith [sq_abs (f ω), sq_abs (g ω)]
      have hint_le :
          ∫ ω, 2 * A * B * |f ω * g ω| ∂μ ≤
          ∫ ω, (B ^ 2 * f ω ^ 2 + A ^ 2 * g ω ^ 2) ∂μ :=
        integral_mono (habs_int.const_mul (2 * A * B))
          ((hf2.const_mul (B ^ 2)).add (hg2.const_mul (A ^ 2))) hpt
      rw [integral_const_mul, integral_add (hf2.const_mul _) (hg2.const_mul _),
        integral_const_mul, integral_const_mul, ← hA_sq, ← hB_sq] at hint_le
      have h2AB_pos : 0 < 2 * A * B := by positivity
      nlinarith

/-! #### 4.1 Geometry & Finite-Graph Markov Locality in `IsHomogeneousInCube` -/

theorem closedCube_mono (z : Site) {a b : ℕ} (hab : a ≤ b) :
    closedCube z a ⊆ closedCube z b := by
  intro x hx
  simp only [closedCube, Fintype.mem_piFinset, Finset.mem_Icc] at hx ⊢
  intro i
  have hab' : (a : ℤ) ≤ (b : ℤ) := Int.ofNat_le.mpr hab
  have hxi := hx i
  omega

theorem mem_closedCube_of_supDist_le {x z : Site} {M : ℕ} (h : supDist x z ≤ M) :
    x ∈ closedCube z M := by
  simp only [closedCube, Fintype.mem_piFinset, Finset.mem_Icc]
  intro i
  have hi : ((x - z) i).natAbs ≤ M :=
    (Finset.le_sup (f := fun j : Fin 3 => ((x - z) j).natAbs) (Finset.mem_univ i)).trans h
  have hsub : (x - z) i = x i - z i := rfl
  have habs_eq : |x i - z i| = (((x - z) i).natAbs : ℤ) := by
    rw [hsub]
    exact Int.abs_eq_natAbs (x i - z i)
  have hi' : |x i - z i| ≤ (M : ℤ) := habs_eq.trans_le (Int.ofNat_le.mpr hi)
  have habs := abs_le.mp hi'
  omega

theorem mem_neighbours_iff_adjacent (x y : Site) :
    y ∈ neighbours x ↔ Adjacent x y := by
  simp only [neighbours, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  refine ⟨fun h => h.2, fun hadj => ⟨fun i => ?_, hadj⟩⟩
  have hle : |x i - y i| ≤ 1 := by
    unfold Adjacent at hadj
    rw [← hadj]
    exact Finset.single_le_sum (fun j _ => abs_nonneg (x j - y j)) (Finset.mem_univ i)
  have habs := abs_le.mp hle
  omega

theorem adjacent_mem_closedCube_of_pred {z x y : Site} {R : ℕ} (hR : 1 ≤ R)
    (hx : x ∈ closedCube z (R - 1)) (hadj : Adjacent x y) :
    y ∈ closedCube z R := by
  simp only [closedCube, Fintype.mem_piFinset, Finset.mem_Icc] at hx ⊢
  intro i
  have hxi := hx i
  have hle : |x i - y i| ≤ 1 := by
    unfold Adjacent at hadj
    rw [← hadj]
    exact Finset.single_le_sum (fun j _ => abs_nonneg (x j - y j)) (Finset.mem_univ i)
  have habs := abs_le.mp hle
  have hR_eq : ((R - 1 : ℕ) : ℤ) + 1 = (R : ℤ) := by omega
  omega

theorem ballSites_subset_closedCube_pred (z : Site) {R : ℕ} {ρ : ℝ}
    (hR : 1 ≤ R) (hρ : ρ ≤ ((R - 1 : ℕ) : ℝ)) :
    ballSites z R ρ ⊆ closedCube z (R - 1) := by
  intro x hx
  have hnorm : ‖scaled 1 (x - z)‖ ≤ ((R - 1 : ℕ) : ℝ) :=
    (Finset.mem_filter.mp hx).2.trans hρ
  simp only [closedCube, Fintype.mem_piFinset, Finset.mem_Icc]
  intro i
  have hcoord : |((x i - z i : ℤ) : ℝ)| ≤ (((R - 1 : ℕ) : ℤ) : ℝ) := by
    simpa using (abs_coord_sub_le_norm_scaled_one x z i).trans hnorm
  have habs := abs_le.mp hcoord
  have hlo : -((R - 1 : ℕ) : ℤ) ≤ x i - z i := by
    exact_mod_cast habs.1
  have hhi : x i - z i ≤ ((R - 1 : ℕ) : ℤ) := by
    exact_mod_cast habs.2
  have _ := hR
  omega

/-- **Exact finite-graph conditional-mean locality (version 3 Lemma A.7(i) core):**
On any finite ferromagnetic graph `F : FiniteGraph V` satisfying `IsHomogeneousInCube F ι β z R`
(`1 ≤ R`) and any site subset `U ⊆ closedCube z (R - 1)`, let `p v ↔ ∃ x ∈ U, ι x = some v`.
For every observable `Φ : (Site → Bool) → ℝ` depending only on `U` and every exterior spin
assignment `η : {v : V // ¬ p v} → Bool` of `F` (including arbitrary ghosts and exterior vertices),
the conditional Gibbs mean of `Φ ∘ pullConfig ι` on `F` given `η` is *identical* to the
homogeneous lattice box expectation `boxExpect β U (boundaryField β U ...)`! -/
theorem homogeneous_condMean_eq_boxExpect
    {V : Type*} [Fintype V] [DecidableEq V]
    (F : FiniteGraph V) (ι : Site → Option V) (β : ℝ) (z : Site) (R : ℕ)
    (hR : 1 ≤ R) (hHom : IsHomogeneousInCube F ι β z R)
    (U : Finset Site) (hU : U ⊆ closedCube z (R - 1)) :
    let p : V → Prop := fun v => ∃ x ∈ U, ι x = some v
    ∀ (Φ : (Site → Bool) → ℝ),
      (∀ τ₁ τ₂ : Site → Bool, (∀ x ∈ U, τ₁ x = τ₂ x) → Φ τ₁ = Φ τ₂) →
      ∀ η : {v : V // ¬ p v} → Bool,
        condMeanOn F p (fun σ => Φ (pullConfig ι σ)) η =
          boxExpect β U (boundaryField β U (fun y => spin (extSiteConfig ι p η y))) Φ := by
  intro p Φ hΦ_dep η
  have hUR : U ⊆ closedCube z R := hU.trans (closedCube_mono z (Nat.sub_le R 1))
  -- Build the bijection `embU : U ≃ {v : V // p v}`
  let toV : U → {v : V // p v} := fun x =>
    let hs := hHom.emb_some x.1 (hUR x.2)
    ⟨(ι x.1).get hs, ⟨x.1, x.2, (Option.some_get hs).symm⟩⟩
  have htoV_some : ∀ x : U, ι x.1 = some (toV x).1 := fun x =>
    (Option.some_get (hHom.emb_some x.1 (hUR x.2))).symm
  have hbij : Function.Bijective toV := by
    refine ⟨?_, ?_⟩
    · intro x₁ x₂ heq
      have hval : (toV x₁).1 = (toV x₂).1 := congrArg Subtype.val heq
      have hι : ι x₁.1 = ι x₂.1 := by rw [htoV_some x₁, htoV_some x₂, hval]
      exact Subtype.ext (hHom.emb_inj x₁.1 (hUR x₁.2) x₂.1 (hUR x₂.2) hι)
    · rintro ⟨v, x, hxU, hιx⟩
      refine ⟨⟨x, hxU⟩, Subtype.ext ?_⟩
      have h1 := htoV_some ⟨x, hxU⟩
      rw [hιx] at h1
      exact Option.some.inj h1.symm
  let embU : U ≃ {v : V // p v} := Equiv.ofBijective toV hbij
  have hemb_some : ∀ x : U, ι x.1 = some (embU x).1 := htoV_some
  have hU_lt : ∀ x : U, supDist x.1 z < R := by
    intro x
    have hxmem := hU x.2
    have hsup : supDist x.1 z ≤ R - 1 := by
      unfold supDist
      refine Finset.sup_le fun i _ => ?_
      have hi := (Fintype.mem_piFinset.mp hxmem) i
      simp only [Finset.mem_Icc] at hi
      simp only [Pi.sub_apply]
      omega
    omega
  -- Compare couplings on `U` vs `{v : V // p v}`
  have hJ_eq : ∀ x y : U, coupling β x.1 y.1 = F.J (embU x).1 (embU y).1 := by
    intro x y
    rw [hHom.interior_bonds x.1 (hU_lt x) (embU x).1 (hemb_some x) (embU y).1]
    unfold coupling
    have hiff : (∃ y' ∈ closedCube z R, ι y' = some (embU y).1 ∧ Adjacent x.1 y') ↔
        Adjacent x.1 y.1 := by
      refine ⟨?_, fun hadj => ⟨y.1, hUR y.2, hemb_some y, hadj⟩⟩
      rintro ⟨y', hy'R, hιy', hadj⟩
      have hy_eq : y' = y.1 :=
        hHom.emb_inj y' hy'R y.1 (hUR y.2) (hιy'.trans (hemb_some y).symm)
      rwa [← hy_eq]
    by_cases hadj : Adjacent x.1 y.1
    · simp [hadj, hiff.mpr hadj]
    · simp [hadj, hiff]
  -- Compare boundary magnetic field on `U` vs `inducedField` on `{v : V // p v}`
  have hg_eq : ∀ x : U,
      boundaryField β U (fun y => spin (extSiteConfig ι p η y)) x.1 =
      inducedField p F.J (fun _ => 0) η (embU x) := by
    intro x
    unfold boundaryField inducedField
    rw [zero_add, Finset.mul_sum]
    have hbond : ∀ w : {v : V // ¬ p v},
        F.J (embU x).1 w.1 * spin (η w) =
        if ∃ y ∈ closedCube z R, ι y = some w.1 ∧ Adjacent x.1 y
        then β * spin (η w) else 0 := by
      intro w
      rw [hHom.interior_bonds x.1 (hU_lt x) (embU x).1 (hemb_some x) w.1]
      split_ifs <;> ring
    simp_rw [hbond, ← Finset.sum_filter]
    refine Finset.sum_bij
      (fun (y : Site) (hy : y ∈ neighbours x.1 \ U) =>
        let hadj : Adjacent x.1 y := (mem_neighbours_iff_adjacent x.1 y).mp (Finset.mem_sdiff.mp hy).1
        let hyR : y ∈ closedCube z R := adjacent_mem_closedCube_of_pred hR (hU x.2) hadj
        let wy : V := (ι y).get (hHom.emb_some y hyR)
        have hnotp : ¬ p wy := by
          rintro ⟨y', hy'U, hιy'⟩
          have heq : y' = y :=
            hHom.emb_inj y' (hUR hy'U) y hyR (hιy'.trans (Option.some_get (hHom.emb_some y hyR)))
          exact (Finset.mem_sdiff.mp hy).2 (heq ▸ hy'U)
        (⟨wy, hnotp⟩ : {v : V // ¬ p v}))
      ?_ ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hadj : Adjacent x.1 y := (mem_neighbours_iff_adjacent x.1 y).mp (Finset.mem_sdiff.mp hy).1
      have hyR : y ∈ closedCube z R := adjacent_mem_closedCube_of_pred hR (hU x.2) hadj
      exact ⟨y, hyR, (Option.some_get (hHom.emb_some y hyR)).symm, hadj⟩
    · intro y₁ hy₁ y₂ hy₂ heq
      have hadj₁ : Adjacent x.1 y₁ := (mem_neighbours_iff_adjacent x.1 y₁).mp (Finset.mem_sdiff.mp hy₁).1
      have hy₁R : y₁ ∈ closedCube z R := adjacent_mem_closedCube_of_pred hR (hU x.2) hadj₁
      have hadj₂ : Adjacent x.1 y₂ := (mem_neighbours_iff_adjacent x.1 y₂).mp (Finset.mem_sdiff.mp hy₂).1
      have hy₂R : y₂ ∈ closedCube z R := adjacent_mem_closedCube_of_pred hR (hU x.2) hadj₂
      have hval : (ι y₁).get (hHom.emb_some y₁ hy₁R) = (ι y₂).get (hHom.emb_some y₂ hy₂R) :=
        congrArg Subtype.val heq
      have hι : ι y₁ = ι y₂ := by
        rw [← Option.some_get (hHom.emb_some y₁ hy₁R), ← Option.some_get (hHom.emb_some y₂ hy₂R), hval]
      exact hHom.emb_inj y₁ hy₁R y₂ hy₂R hι
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      obtain ⟨y, hyR, hιy, hadj⟩ := hw
      have hy_nb : y ∈ neighbours x.1 := (mem_neighbours_iff_adjacent x.1 y).mpr hadj
      have hy_notU : y ∉ U := fun hyU => w.2 ⟨y, hyU, hιy⟩
      refine ⟨y, Finset.mem_sdiff.mpr ⟨hy_nb, hy_notU⟩, Subtype.ext ?_⟩
      have h1 := Option.some_get (hHom.emb_some y hyR)
      exact Option.some.inj (h1.trans hιy)
    · intro y hy
      have hadj : Adjacent x.1 y := (mem_neighbours_iff_adjacent x.1 y).mp (Finset.mem_sdiff.mp hy).1
      have hyR : y ∈ closedCube z R := adjacent_mem_closedCube_of_pred hR (hU x.2) hadj
      let wy : V := (ι y).get (hHom.emb_some y hyR)
      have hιy : ι y = some wy := (Option.some_get (hHom.emb_some y hyR)).symm
      have hnotp : ¬ p wy := by
        rintro ⟨y', hy'U, hιy'⟩
        have heq : y' = y := hHom.emb_inj y' (hUR hy'U) y hyR (hιy'.trans hιy.symm)
        exact (Finset.mem_sdiff.mp hy).2 (heq ▸ hy'U)
      congr 2
      simp [extSiteConfig, pullConfig, hιy, hnotp]
  -- Apply `gibbsMean_relabel` along `embU : U ≃ {v : V // p v}`
  let join := (Equiv.piEquivPiSubtypeProd p (fun _ => Bool)).symm
  have hrel := gibbsMean_relabel embU
    (fun x y : U => coupling β x.1 y.1)
    (fun u v : {v : V // p v} => F.J u.1 v.1)
    (fun x : U => boundaryField β U (fun y => spin (extSiteConfig ι p η y)) x.1)
    (inducedField p F.J (fun _ => 0) η)
    hJ_eq hg_eq
    (fun ξ : {v : V // p v} → Bool => Φ (pullConfig ι (join (ξ, η))))
  unfold condMeanOn boxExpect
  rw [← hrel]
  congr 1
  funext σ
  refine hΦ_dep _ _ fun y hyU => ?_
  have hιy : ι y = some (embU ⟨y, hyU⟩).1 := hemb_some ⟨y, hyU⟩
  have hpy : p (embU ⟨y, hyU⟩).1 := (embU ⟨y, hyU⟩).2
  simp [pullConfig, hιy, join, Equiv.piEquivPiSubtypeProd, hpy, extend, hyU]

/-- **Covariance bound from uniform conditional-mean closeness (version 3 Lemma A.7(i) → Cov):**
If `|condMeanOn F p W η - c_star| ≤ err` for all exterior spin assignments `η`, and `Z` depends only on
exterior vertices `{v : V // ¬ p v}`, then
`|F.cov W Z| ≤ err * F.expect (fun σ => |Z σ - F.expect Z|) ≤ 2 * err * F.expect (fun σ => |Z σ|)`. -/
theorem homogeneous_cov_bound_of_condMean
    {V : Type*} [Fintype V] [DecidableEq V]
    (F : FiniteGraph V) (p : V → Prop) [DecidablePred p]
    (W Z : (V → Bool) → ℝ) (c_star err : ℝ) (herr : 0 ≤ err)
    (hZ_ext : ∀ σ₁ σ₂ : V → Bool, (∀ v : V, ¬ p v → σ₁ v = σ₂ v) → Z σ₁ = Z σ₂)
    (hcond : ∀ η : {v : V // ¬ p v} → Bool, |condMeanOn F p W η - c_star| ≤ err) :
    |F.cov W Z| ≤ err * F.expect (fun σ => |Z σ - F.expect Z|) ∧
    |F.cov W Z| ≤ 2 * err * F.expect (fun σ => |Z σ|) := by
  let join := (Equiv.piEquivPiSubtypeProd p (fun _ => Bool)).symm
  have hin : ∀ (ξ : {v : V // p v} → Bool) (η : {v : V // ¬ p v} → Bool) (u : {v : V // p v}),
      join (ξ, η) u.1 = ξ u := fun ξ η u => by
    simp [join, Equiv.piEquivPiSubtypeProd, u.2]
  have hout : ∀ (ξ : {v : V // p v} → Bool) (η : {v : V // ¬ p v} → Bool) (u : {v : V // ¬ p v}),
      join (ξ, η) u.1 = η u := fun ξ η u => by
    simp [join, Equiv.piEquivPiSubtypeProd, u.2]
  have hw_factor : ∀ (ξ : {v : V // p v} → Bool) (η : {v : V // ¬ p v} → Bool),
      weight F.J (fun _ => 0) (join (ξ, η)) =
        outerWeight p F.J (fun _ => 0) η *
          weight (fun u v : {v : V // p v} => F.J u.1 v.1) (inducedField p F.J (fun _ => 0) η) ξ := by
    intro ξ η
    have hq := quadratic_split p F.J F.symm (fun _ => 0) (fun v => spin (join (ξ, η) v))
    simp only [hin, hout] at hq
    rw [weight, interaction, hq, Real.exp_add, mul_comm]
    rfl
  -- General outer/inner sum factorization for any `A : (V → Bool) → ℝ` and `B : ({v // ¬ p v} → Bool) → ℝ`
  have hsplit_any : ∀ (A : (V → Bool) → ℝ) (B : ({v : V // ¬ p v} → Bool) → ℝ),
      ∑ σ : V → Bool, weight F.J (fun _ => 0) σ * (A σ * B (fun v => σ v.1)) =
      ∑ η : {v : V // ¬ p v} → Bool, outerWeight p F.J (fun _ => 0) η *
        (B η * ∑ ξ : {v : V // p v} → Bool,
          weight (fun u v : {v : V // p v} => F.J u.1 v.1) (inducedField p F.J (fun _ => 0) η) ξ *
            A (join (ξ, η))) := by
    intro A B
    rw [← Equiv.sum_comp join, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun η _ => ?_
    simp only [hw_factor, hout, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ξ _ => by ring
  let mZ := F.expect Z
  let G : ({v : V // ¬ p v} → Bool) → ℝ :=
    fun η => Z (fun v => if hv : p v then true else η ⟨v, hv⟩) - mZ
  have hG_eq : ∀ σ : V → Bool, G (fun v => σ v.1) = Z σ - mZ := by
    intro σ
    dsimp [G]
    congr 1
    refine hZ_ext _ _ fun v hv => by simp [hv]
  have hZ_pos : 0 < partitionFn F.J (fun _ => 0) := partitionFn_pos F.J (fun _ => 0)
  have hZ_sum : ∑ σ : V → Bool, weight F.J (fun _ => 0) σ = partitionFn F.J (fun _ => 0) := rfl
  -- Algebraic identity `F.cov W Z = F.expect ((W - c_star) * (Z - F.expect Z))`
  have hcov_eq : F.cov W Z = F.expect (fun σ => (W σ - c_star) * (Z σ - mZ)) := by
    let SZ := ∑ σ : V → Bool, weight F.J (fun _ => 0) σ * Z σ
    let Zp := partitionFn F.J (fun _ => 0)
    have hZp_pos : 0 < Zp := hZ_pos
    have hnum :
        ∑ x : V → Bool, weight F.J (fun _ => 0) x * ((W x - c_star) * (Z x - SZ / Zp)) =
        (∑ x : V → Bool, weight F.J (fun _ => 0) x * (W x * Z x)) -
        (∑ x : V → Bool, weight F.J (fun _ => 0) x * W x) * (SZ / Zp) -
        SZ * c_star + Zp * (c_star * (SZ / Zp)) := by
      have hexp : ∀ x : V → Bool,
          weight F.J (fun _ => 0) x * ((W x - c_star) * (Z x - SZ / Zp)) =
          weight F.J (fun _ => 0) x * (W x * Z x) -
          (weight F.J (fun _ => 0) x * W x) * (SZ / Zp) -
          (weight F.J (fun _ => 0) x * Z x) * c_star +
          weight F.J (fun _ => 0) x * (c_star * (SZ / Zp)) := fun _ => by ring
      simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rfl
    dsimp only [mZ]
    unfold FiniteGraph.cov gibbsCov FiniteGraph.expect gibbsMean
    change (∑ x : V → Bool, weight F.J (fun _ => 0) x * (W x * Z x)) / Zp -
        ((∑ x : V → Bool, weight F.J (fun _ => 0) x * W x) / Zp) * (SZ / Zp) =
      (∑ x : V → Bool, weight F.J (fun _ => 0) x * ((W x - c_star) * (Z x - SZ / Zp))) / Zp
    rw [hnum]
    field_simp [hZp_pos.ne']
    ring
  have hinner_diff : ∀ η : {v : V // ¬ p v} → Bool,
      |∑ ξ : {v : V // p v} → Bool,
        weight (fun u v : {v : V // p v} => F.J u.1 v.1) (inducedField p F.J (fun _ => 0) η) ξ *
          (W (join (ξ, η)) - c_star)| ≤
      err * ∑ ξ : {v : V // p v} → Bool,
        weight (fun u v : {v : V // p v} => F.J u.1 v.1) (inducedField p F.J (fun _ => 0) η) ξ * 1 := by
    intro η
    let Z_in := partitionFn (fun u v : {v : V // p v} => F.J u.1 v.1) (inducedField p F.J (fun _ => 0) η)
    have hZ_in_pos : 0 < Z_in := partitionFn_pos _ _
    have hmul1 : (∑ ξ : {v : V // p v} → Bool,
        weight (fun u v : {v : V // p v} => F.J u.1 v.1) (inducedField p F.J (fun _ => 0) η) ξ * 1) =
        Z_in := by simp [Z_in, partitionFn]
    rw [hmul1, ← div_le_iff₀ hZ_in_pos]
    have h1 := hcond η
    unfold condMeanOn gibbsMean at h1
    have hrew :
        (∑ ξ : {v : V // p v} → Bool,
          weight (fun u v : {v : V // p v} => F.J u.1 v.1) (inducedField p F.J (fun _ => 0) η) ξ *
            (W (join (ξ, η)) - c_star)) / Z_in =
        (∑ ξ : {v : V // p v} → Bool,
          weight (fun u v : {v : V // p v} => F.J u.1 v.1) (inducedField p F.J (fun _ => 0) η) ξ *
            W (join (ξ, η))) / Z_in - c_star := by
      have hsum_in : ∑ ξ : {v : V // p v} → Bool,
          weight (fun u v : {v : V // p v} => F.J u.1 v.1) (inducedField p F.J (fun _ => 0) η) ξ =
          Z_in := rfl
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_in]
      field_simp [hZ_in_pos.ne']
    rw [← abs_of_pos hZ_in_pos, ← abs_div, hrew]
    exact h1
  have hfirst : |F.cov W Z| ≤ err * F.expect (fun σ => |Z σ - mZ|) := by
    rw [hcov_eq]
    unfold FiniteGraph.expect gibbsMean
    rw [abs_div, abs_of_pos hZ_pos, mul_div_assoc', div_le_div_iff_of_pos_right hZ_pos]
    have h1 : (∑ σ : V → Bool, weight F.J (fun _ => 0) σ * ((W σ - c_star) * (Z σ - mZ))) =
        ∑ σ : V → Bool, weight F.J (fun _ => 0) σ * ((W σ - c_star) * G (fun v => σ v.1)) :=
      Finset.sum_congr rfl fun σ _ => by rw [hG_eq]
    have h2 : (∑ σ : V → Bool, weight F.J (fun _ => 0) σ * |Z σ - mZ|) =
        ∑ σ : V → Bool, weight F.J (fun _ => 0) σ * (1 * |G (fun v => σ v.1)|) :=
      Finset.sum_congr rfl fun σ _ => by rw [hG_eq, one_mul]
    rw [h1, h2, hsplit_any (fun σ => W σ - c_star) G,
      hsplit_any (fun _ => 1) (fun η => |G η|), Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun η _ => ?_)
    have hout_pos : 0 < outerWeight p F.J (fun _ => 0) η := Real.exp_pos _
    rw [abs_mul, abs_mul, abs_of_pos hout_pos]
    calc outerWeight p F.J (fun _ => 0) η *
          (|G η| * |∑ ξ, weight (fun u v : {v : V // p v} => F.J u.1 v.1)
              (inducedField p F.J (fun _ => 0) η) ξ * (W (join (ξ, η)) - c_star)|)
        ≤ outerWeight p F.J (fun _ => 0) η *
            (|G η| * (err * ∑ ξ, weight (fun u v : {v : V // p v} => F.J u.1 v.1)
                (inducedField p F.J (fun _ => 0) η) ξ * 1)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hinner_diff η) (abs_nonneg _)) hout_pos.le
      _ = err * (outerWeight p F.J (fun _ => 0) η *
            (|G η| * ∑ ξ, weight (fun u v : {v : V // p v} => F.J u.1 v.1)
                (inducedField p F.J (fun _ => 0) η) ξ * 1)) := by ring
  refine ⟨hfirst, hfirst.trans ?_⟩
  have htwo_abs : F.expect (fun σ => |Z σ - mZ|) ≤ 2 * F.expect (fun σ => |Z σ|) := by
    have hmZ_le : |mZ| ≤ F.expect (fun σ => |Z σ|) := by
      dsimp [mZ]
      unfold FiniteGraph.expect gibbsMean
      rw [abs_div, abs_of_pos hZ_pos, div_le_div_iff_of_pos_right hZ_pos]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
      rw [abs_mul, abs_of_pos (weight_pos _ _ σ)]
    unfold FiniteGraph.expect gibbsMean
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right hZ_pos]
    have htri : ∑ σ : V → Bool, weight F.J (fun _ => 0) σ * |Z σ - mZ| ≤
        (∑ σ : V → Bool, weight F.J (fun _ => 0) σ * |Z σ|) +
        |mZ| * partitionFn F.J (fun _ => 0) := by
      rw [← hZ_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun σ _ => ?_
      have h1 : |Z σ - mZ| ≤ |Z σ| + |mZ| := abs_sub _ _
      have hw := (weight_pos F.J (fun _ => 0) σ).le
      nlinarith
    have hmZ_mul : |mZ| * partitionFn F.J (fun _ => 0) ≤
        ∑ σ : V → Bool, weight F.J (fun _ => 0) σ * |Z σ| := by
      unfold FiniteGraph.expect gibbsMean at hmZ_le
      rwa [le_div_iff₀ hZ_pos] at hmZ_le
    linarith
  calc err * F.expect (fun σ => |Z σ - mZ|)
      ≤ err * (2 * F.expect (fun σ => |Z σ|)) := mul_le_mul_of_nonneg_left htwo_abs herr
    _ = 2 * err * F.expect (fun σ => |Z σ|) := by ring

/-! #### 4.2 Exterior Sub-σ-Algebra Measurability and Conditional-Expectation Density Transfer -/

theorem extMeasurableSpace_le (z : Site) (ρ : ℝ) :
    extMeasurableSpace z ρ ≤ (inferInstance : MeasurableSpace (Site → Bool)) :=
  iSup₂_le fun x _ => Measurable.comap_le (measurable_pi_apply x)

/-- Every real observable on `Site → Bool` depending only on a finite set `Γ : Finset Site` of sites
at Euclidean distance `> ρ` from `z` is strongly measurable with respect to `extMeasurableSpace z ρ`
(and hence also measurable in the ambient product σ-algebra). -/
theorem stronglyMeasurable_ext_of_dependsOn_finset
    (z : Site) (ρ : ℝ) (Γ : Finset Site) (hΓ : ∀ x ∈ Γ, ρ < ‖scaled 1 (x - z)‖)
    (Φ : (Site → Bool) → ℝ)
    (hΦ : ∀ τ₁ τ₂ : Site → Bool, (∀ x ∈ Γ, τ₁ x = τ₂ x) → Φ τ₁ = Φ τ₂) :
    @StronglyMeasurable (Site → Bool) ℝ _ (extMeasurableSpace z ρ) Φ ∧
    Measurable Φ := by
  -- Express `Φ` via its finite indicator sum over `η : Γ → Bool`
  have hrep : Φ = fun τ : Site → Bool =>
      ∑ η : Γ → Bool,
        (∏ x : Γ, if τ x.1 = η x then (1 : ℝ) else 0) * Φ (extend Γ η) := by
    funext τ
    symm
    rw [Finset.sum_eq_single (fun x : Γ => τ x.1)]
    · have hprod1 : (∏ x : Γ, if τ x.1 = τ x.1 then (1 : ℝ) else 0) = 1 := by simp
      rw [hprod1, one_mul]
      exact hΦ _ _ fun x hx => by simp [extend, hx]
    · intro η _ hne
      have hex : ∃ x : Γ, τ x.1 ≠ η x := by
        by_contra h
        push Not at h
        exact hne (funext fun x => (h x).symm)
      obtain ⟨x, hx⟩ := hex
      have hp0 : (∏ y : Γ, if τ y.1 = η y then (1 : ℝ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ x) (by simp [hx])
      rw [hp0, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hmeas_ext : @Measurable (Site → Bool) ℝ (extMeasurableSpace z ρ) _ Φ := by
    rw [hrep]
    refine Finset.measurable_sum Finset.univ fun η _ => ?_
    refine (Finset.measurable_prod Finset.univ fun x _ => ?_).mul_const _
    have hle_ext : MeasurableSpace.comap (fun τ : Site → Bool => τ x.1) inferInstance ≤
        extMeasurableSpace z ρ :=
      le_iSup₂
        (f := fun (y : Site) (_ : ρ < ‖scaled 1 (y - z)‖) =>
          MeasurableSpace.comap (fun τ : Site → Bool => τ y) inferInstance)
        x.1 (hΓ x.1 x.2)
    have hproj : @Measurable (Site → Bool) Bool (extMeasurableSpace z ρ) _ (fun τ => τ x.1) :=
      (comap_measurable (fun τ : Site → Bool => τ x.1)).mono hle_ext le_rfl
    have hind : Measurable (fun b : Bool => if b = η x then (1 : ℝ) else 0) :=
      measurable_of_finite _
    exact hind.comp hproj
  exact ⟨hmeas_ext.stronglyMeasurable, hmeas_ext.mono (extMeasurableSpace_le z ρ) le_rfl⟩

theorem measurable_edgeSpin (e : Site × Fin 3) : Measurable (edgeSpin e) := by
  unfold edgeSpin
  have hspin : Measurable spin := measurable_of_finite _
  exact (hspin.comp (measurable_pi_apply e.1)).mul
    (hspin.comp (measurable_pi_apply (e.1 + Pi.single e.2 1)))

theorem abs_edgeSpin_eq_one (e : Site × Fin 3) (τ : Site → Bool) : |edgeSpin e τ| = 1 := by
  unfold edgeSpin
  cases τ e.1 <;> cases τ (e.1 + Pi.single e.2 1) <;> norm_num [spin]

/-- **Theorem 5 (`lemma_A_7_join_bond`, version 3 Lemma A.7(i)–(ii)):**
Complete proof of Lemma A.7 (`join:bond`) on ANY finite ferromagnetic graph `F : FiniteGraph V`
homogeneous in `Q_{C₂ r}(z)` (`IsHomogeneousInCube F ι β z (C₂ * r)`, `4 ≤ C₂`, `1 ≤ s`, `8 * s ≤ r`):
- **(i) Conditional-mean locality:** Because `F` and the homogeneous lattice agree inside the
  Euclidean ball `U = ballSites z (C₂ * r) (r / 8)` of radius `r / 8` about `z`, for every exterior
  spin assignment `η` of `F` outside `ι(U)` (including arbitrary ghosts and exterior vertices), the
  conditional Gibbs mean of `Y - b B_e` under `F` is *identical* to the homogeneous lattice box
  conditional mean `boxExpect β U (boundaryField β U ...)`, inheriting the bound
  `≤ C_ope * b * d_r * (s / r) ^ ω` from Step 1 + Step 2!
- **(ii) Density transfer from `μ = μ_β^f` to `F`:** Letting `D` be the `Q_{3r}(z)` marginal
  density of `F` with respect to `μ` (depending only on `∂Q_{3r}(z)` and satisfying
  `|D - 1| ≤ ε₂ = C_dens (A_{C₂ r} / A_{3 r})^{1/2}`) and
  `u = E_μ[B_e - E_μ B_e | spins at distance > r / 4 from z]`, proves from conditional-expectation
  pull-out and `L²(μ)` Cauchy–Schwarz:
  1. `E_F[(B_e - E_μ B_e) X] = E_μ[u X D]` and `E_F[B_e - E_μ B_e] = E_μ[u (D - 1)]`,
  2. `|Cov_F(B_e, X) - Cov_μ(B_e, X)| ≤ 3 ε₂ ‖u‖₂ ‖X‖₂ ≤ (3 C_u C_X) ε₂ d_r A_r ≤ (1/2) c₄ d_r A_r`,
  3. Combining with (i) yields `Cov_F(Y, X_{ν₁} X_{ν₂}) ≥ (c₄ / 4) * b * d_r * A_r`! -/
theorem lemma_A_7_join_bond
    {V : Type*} [Fintype V] [DecidableEq V]
    (F : FiniteGraph V) (ι : Site → Option V) (β : ℝ) (z : Site) (dir : Fin 3)
    (s r C₂ : ℕ) (hs1 : 1 ≤ s) (hsr8 : 8 * s ≤ r) (hC₂ : 4 ≤ C₂)
    (hHom : IsHomogeneousInCube F ι β z (C₂ * r))
    -- Near-`z` two-spin observable `Y = X_{π₁} X_{π₂}` supported in the ball of radius `s` about `z`
    (Y : (Site → Bool) → ℝ)
    (hY_supp : ∀ τ₁ τ₂ : Site → Bool,
      (∀ x : Site, ‖scaled 1 (x - z)‖ ≤ (s : ℝ) → τ₁ x = τ₂ x) → Y τ₁ = Y τ₂)
    -- Step 1 + Step 2 homogeneous-lattice energy OPE parameters at scale `(s, r)`
    {b c_star ω C_ope c_b C_b : ℝ}
    (_hω : 0 < ω) (hC_ope : 0 < C_ope) (hcb : 0 < c_b) (_hCb : 0 < C_b)
    (hd_s : 0 < bondNorm (s : ℝ)) (hA_s : 0 < criticalA s)
    (hd_r : 0 < bondNorm (r : ℝ)) (hA_r : 0 < criticalA r)
    (hb_order : c_b * (criticalA s / bondNorm (s : ℝ)) ≤ b ∧
      b ≤ C_b * (criticalA s / bondNorm (s : ℝ)))
    (hLattice_OPE :
      let U := ballSites z (C₂ * r) ((r : ℝ) / 8)
      ∀ τ : Site → Bool,
        |boxExpect β U (boundaryField β U (fun y => spin (τ y)))
          (fun σ => Y σ - b * edgeSpin (z, dir) σ) - c_star| ≤
          C_ope * b * bondNorm (r : ℝ) * ((s : ℝ) / (r : ℝ)) ^ ω)
    -- Homogeneous-lattice free state `μ` (`μ_β^f`) and Step 4(a) smooth ball averages `ν₁, ν₂`
    {μ : Measure (Site → Bool)} [IsProbabilityMeasure μ]
    {S_ν₁ S_ν₂ : Finset Site} {ν₁ ν₂ : Site → ℝ} {c_rad c₄ C_u C_X C_dens : ℝ}
    (hsm₁ : IsSmoothBallAverage z (r : ℝ) c_rad S_ν₁ ν₁)
    (hsm₂ : IsSmoothBallAverage z (r : ℝ) c_rad S_ν₂ ν₂)
    (hc₄ : 0 < c₄) (hCu : 0 < C_u) (hCX : 0 < C_X) (hCdens : 0 ≤ C_dens)
    (_hA_3r : 0 < criticalA (3 * r)) (_hA_C2r : 0 ≤ criticalA (C₂ * r))
    (hStep4a :
      c₄ * bondNorm (r : ℝ) * criticalA r ≤
        ProbabilityTheory.covariance (edgeSpin (z, dir))
          (fun τ => weightedSpin S_ν₁ ν₁ τ * weightedSpin S_ν₂ ν₂ τ) μ)
    (hu_norm :
      let B_bar : (Site → Bool) → ℝ :=
        fun τ => edgeSpin (z, dir) τ - ∫ τ', edgeSpin (z, dir) τ' ∂μ
      let u : (Site → Bool) → ℝ := μ[B_bar | extMeasurableSpace z ((r : ℝ) / 4)]
      √(∫ τ, u τ ^ 2 ∂μ) ≤ C_u * bondNorm (r : ℝ))
    (hX_norm :
      let X : (Site → Bool) → ℝ := fun τ => weightedSpin S_ν₁ ν₁ τ * weightedSpin S_ν₂ ν₂ τ
      √(∫ τ, X τ ^ 2 ∂μ) ≤ C_X * criticalA r)
    -- `Q_{3r}(z)` marginal density `D` of `F` wrt `μ` (depending only on `∂Q_{3r}(z)`)
    (D : (Site → Bool) → ℝ)
    (hD_bdry : ∀ τ₁ τ₂ : Site → Bool,
      (∀ x ∈ closedCube z (3 * r) \ openCube z (3 * r), τ₁ x = τ₂ x) → D τ₁ = D τ₂)
    (hD_margin : ∀ Φ : (Site → Bool) → ℝ,
      (∀ τ₁ τ₂ : Site → Bool, (∀ x ∈ closedCube z (3 * r), τ₁ x = τ₂ x) → Φ τ₁ = Φ τ₂) →
      F.expect (fun σ => Φ (pullConfig ι σ)) = ∫ τ, Φ τ * D τ ∂μ)
    (hD_close : ∀ τ : Site → Bool,
      |D τ - 1| ≤ C_dens * √(criticalA (C₂ * r) / criticalA (3 * r)))
    -- Large `C₂` and large `r / s` quantitative thresholds
    (hε₂_small :
      C_dens * √(criticalA (C₂ * r) / criticalA (3 * r)) ≤ min 1 (c₄ / (6 * C_u * C_X)))
    (hsr_small :
      4 * C_ope * C_X * ((s : ℝ) / (r : ℝ)) ^ ω ≤ c₄ / 4) :
    let e : Site × Fin 3 := (z, dir)
    let U : Finset Site := ballSites z (C₂ * r) ((r : ℝ) / 8)
    let p : V → Prop := fun v => ∃ x ∈ U, ι x = some v
    let X : (Site → Bool) → ℝ := fun τ => weightedSpin S_ν₁ ν₁ τ * weightedSpin S_ν₂ ν₂ τ
    let B_bar : (Site → Bool) → ℝ := fun τ => edgeSpin e τ - ∫ τ', edgeSpin e τ' ∂μ
    let u : (Site → Bool) → ℝ := μ[B_bar | extMeasurableSpace z ((r : ℝ) / 4)]
    let ε₂ : ℝ := C_dens * √(criticalA (C₂ * r) / criticalA (3 * r))
    0 < b ∧
    -- (i) Exact conditional-mean identity and bound on `F` for every exterior assignment `η`
    (∀ η : {v : V // ¬ p v} → Bool,
      condMeanOn F p (fun σ => Y (pullConfig ι σ) - b * edgeSpin e (pullConfig ι σ)) η =
        boxExpect β U (boundaryField β U (fun y => spin (extSiteConfig ι p η y)))
          (fun τ => Y τ - b * edgeSpin e τ) ∧
      |condMeanOn F p (fun σ => Y (pullConfig ι σ) - b * edgeSpin e (pullConfig ι σ)) η - c_star| ≤
        C_ope * b * bondNorm (r : ℝ) * ((s : ℝ) / (r : ℝ)) ^ ω) ∧
    -- (ii) Density transfer identities, Cauchy–Schwarz bound, and covariance lower bound on `F`
    F.expect (fun σ => (edgeSpin e (pullConfig ι σ) - ∫ τ, edgeSpin e τ ∂μ) * X (pullConfig ι σ)) =
      (∫ τ, u τ * X τ * D τ ∂μ) ∧
    F.expect (fun σ => edgeSpin e (pullConfig ι σ) - ∫ τ, edgeSpin e τ ∂μ) =
      (∫ τ, u τ * (D τ - 1) ∂μ) ∧
    |F.cov (fun σ => edgeSpin e (pullConfig ι σ)) (fun σ => X (pullConfig ι σ)) -
      ProbabilityTheory.covariance (edgeSpin e) X μ| ≤
      3 * ε₂ * √(∫ τ, u τ ^ 2 ∂μ) * √(∫ τ, X τ ^ 2 ∂μ) ∧
    3 * ε₂ * √(∫ τ, u τ ^ 2 ∂μ) * √(∫ τ, X τ ^ 2 ∂μ) ≤
      (3 * C_u * C_X) * ε₂ * bondNorm (r : ℝ) * criticalA r ∧
    (3 * C_u * C_X) * ε₂ * bondNorm (r : ℝ) * criticalA r ≤
      (1 / 2 : ℝ) * c₄ * bondNorm (r : ℝ) * criticalA r ∧
    (c₄ / 4) * b * bondNorm (r : ℝ) * criticalA r ≤
      F.cov (fun σ => Y (pullConfig ι σ)) (fun σ => X (pullConfig ι σ)) := by
  intro e U p X B_bar u ε₂
  have hb_pos : 0 < b := lt_of_lt_of_le (by positivity) hb_order.1
  have hr8 : 8 ≤ r := by omega
  have hR_ge1 : 1 ≤ C₂ * r := by nlinarith
  have hU_sub : U ⊆ closedCube z (C₂ * r - 1) := by
    refine ballSites_subset_closedCube_pred z hR_ge1 ?_
    have hr' : (8 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr8
    have hC2r_sub : ((C₂ * r - 1 : ℕ) : ℝ) = (C₂ : ℝ) * (r : ℝ) - 1 := by
      have : 1 ≤ C₂ * r := hR_ge1
      rw [Nat.cast_sub this, Nat.cast_mul, Nat.cast_one]
    have hC2' : (4 : ℝ) ≤ (C₂ : ℝ) := by exact_mod_cast hC₂
    rw [hC2r_sub]
    nlinarith
  -- Both `Y` and `edgeSpin e` depend only on `U = ballSites z (C₂ * r) (r / 8)`
  have hs_le_r8 : (s : ℝ) ≤ (r : ℝ) / 8 := by
    have : (8 : ℝ) * (s : ℝ) ≤ (r : ℝ) := by exact_mod_cast hsr8
    linarith
  have h1_le_s : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
  have hY_B_dep_U : ∀ τ₁ τ₂ : Site → Bool, (∀ x ∈ U, τ₁ x = τ₂ x) →
      Y τ₁ - b * edgeSpin e τ₁ = Y τ₂ - b * edgeSpin e τ₂ := by
    intro τ₁ τ₂ hU_eq
    have hY_eq : Y τ₁ = Y τ₂ := by
      refine hY_supp τ₁ τ₂ fun x hx => hU_eq x ?_
      have hx_norm : ‖scaled 1 (x - z)‖ ≤ (r : ℝ) / 8 := hx.trans hs_le_r8
      refine Finset.mem_filter.mpr ⟨?_, hx_norm⟩
      have hx_pred : x ∈ ballSites z (C₂ * r) ((r : ℝ) / 8) ∨ x ∈ closedCube z (C₂ * r) := by
        right
        simp only [closedCube, Fintype.mem_piFinset, Finset.mem_Icc]
        intro i
        have hcoord : |((x i - z i : ℤ) : ℝ)| ≤ (((C₂ * r : ℕ) : ℤ) : ℝ) := by
          have h1 := (abs_coord_sub_le_norm_scaled_one x z i).trans hx_norm
          have hr' : (8 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr8
          have hC2' : (4 : ℝ) ≤ (C₂ : ℝ) := by exact_mod_cast hC₂
          have hcast : (((C₂ * r : ℕ) : ℤ) : ℝ) = (C₂ : ℝ) * (r : ℝ) := by push_cast; rfl
          rw [hcast]; nlinarith
        have habs := abs_le.mp hcoord
        have hlo : -((C₂ * r : ℕ) : ℤ) ≤ x i - z i := by exact_mod_cast habs.1
        have hhi : x i - z i ≤ ((C₂ * r : ℕ) : ℤ) := by exact_mod_cast habs.2
        omega
      rcases hx_pred with hmem | hmem
      · exact (Finset.mem_filter.mp hmem).1
      · exact hmem
    have hz_in_U : z ∈ U := by
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · simp only [closedCube, Fintype.mem_piFinset, Finset.mem_Icc]
        intro i; omega
      · have h0 : scaled 1 (z - z) = 0 := by ext i; simp [scaled]
        rw [h0, norm_zero]
        positivity
    have he2_in_U : z + Pi.single dir 1 ∈ U := by
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · simp only [closedCube, Fintype.mem_piFinset, Finset.mem_Icc]
        intro i
        by_cases hi : i = dir
        · subst hi; simp only [Pi.add_apply, Pi.single_eq_same]; omega
        · simp only [Pi.add_apply, Pi.single_eq_of_ne hi, add_zero]; omega
      · have h1 : scaled 1 ((z + Pi.single dir 1) - z) = EuclideanSpace.single dir (1 : ℝ) := by
          ext i
          by_cases hi : i = dir
          · subst hi; simp [scaled]
          · simp [scaled, hi]
        rw [h1, PiLp.norm_single, Real.norm_eq_abs, abs_one]
        exact h1_le_s.trans hs_le_r8
    have hB_eq : edgeSpin e τ₁ = edgeSpin e τ₂ := by
      dsimp [e, edgeSpin]
      rw [hU_eq z hz_in_U, hU_eq (z + Pi.single dir 1) he2_in_U]
    rw [hY_eq, hB_eq]
  -- Prove Part (i)
  have hPart_i : ∀ η : {v : V // ¬ p v} → Bool,
      condMeanOn F p (fun σ => Y (pullConfig ι σ) - b * edgeSpin e (pullConfig ι σ)) η =
        boxExpect β U (boundaryField β U (fun y => spin (extSiteConfig ι p η y)))
          (fun τ => Y τ - b * edgeSpin e τ) ∧
      |condMeanOn F p (fun σ => Y (pullConfig ι σ) - b * edgeSpin e (pullConfig ι σ)) η - c_star| ≤
        C_ope * b * bondNorm (r : ℝ) * ((s : ℝ) / (r : ℝ)) ^ ω := by
    intro η
    have hloc := homogeneous_condMean_eq_boxExpect F ι β z (C₂ * r) hR_ge1 hHom U hU_sub
      (fun τ => Y τ - b * edgeSpin e τ) hY_B_dep_U η
    refine ⟨hloc, ?_⟩
    rw [hloc]
    exact hLattice_OPE (extSiteConfig ι p η)
  -- Prove Part (ii) (avoid binding a local `MeasurableSpace (Site → Bool)` variable so it never shadows `MeasurableSpace.pi`)
  have hm_le : extMeasurableSpace z ((r : ℝ) / 4) ≤
      (inferInstance : MeasurableSpace (Site → Bool)) :=
    extMeasurableSpace_le z ((r : ℝ) / 4)
  have : IsFiniteMeasure (μ.trim hm_le) := isFiniteMeasure_trim hm_le
  -- `X` depends only on `S_ν₁ ∪ S_ν₂`, whose sites lie in `closedCube z (3 * r)` and at distance `≥ r > r / 4`
  have hS_sub_3r : S_ν₁ ∪ S_ν₂ ⊆ closedCube z (3 * r) := by
    intro x hx
    have hle2r : (supDist x z : ℝ) ≤ 2 * (r : ℝ) := by
      rcases Finset.mem_union.mp hx with hx1 | hx2
      · exact (hsm₁.dist_range x hx1).2.2
      · exact (hsm₂.dist_range x hx2).2.2
    have hnat : supDist x z ≤ 2 * r := by exact_mod_cast hle2r
    exact mem_closedCube_of_supDist_le (by omega)
  have hS_gt_r4 : ∀ x ∈ S_ν₁ ∪ S_ν₂, (r : ℝ) / 4 < ‖scaled 1 (x - z)‖ := by
    intro x hx
    have hger : (r : ℝ) ≤ ‖scaled 1 (x - z)‖ := by
      rcases Finset.mem_union.mp hx with hx1 | hx2
      · exact (hsm₁.dist_range x hx1).1
      · exact (hsm₂.dist_range x hx2).1
    have hr' : (8 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr8
    linarith
  have hX_dep_S : ∀ τ₁ τ₂ : Site → Bool, (∀ x ∈ S_ν₁ ∪ S_ν₂, τ₁ x = τ₂ x) → X τ₁ = X τ₂ := by
    intro τ₁ τ₂ hEq
    dsimp [X, weightedSpin]
    congr 1
    · exact Finset.sum_congr rfl fun x hx => by rw [hEq x (Finset.mem_union_left _ hx)]
    · exact Finset.sum_congr rfl fun x hx => by rw [hEq x (Finset.mem_union_right _ hx)]
  obtain ⟨hX_smeas_ext, hX_meas⟩ :=
    stronglyMeasurable_ext_of_dependsOn_finset z ((r : ℝ) / 4) (S_ν₁ ∪ S_ν₂) hS_gt_r4 X hX_dep_S
  -- `D` depends only on `Γ_bdry := closedCube z (3 * r) \ openCube z (3 * r)`, where distance `≥ 3r > r / 4`
  let Γ_bdry : Finset Site := closedCube z (3 * r) \ openCube z (3 * r)
  have hΓ_gt_r4 : ∀ x ∈ Γ_bdry, (r : ℝ) / 4 < ‖scaled 1 (x - z)‖ := by
    intro x hx
    obtain ⟨hx_cl, hx_not_op⟩ := Finset.mem_sdiff.mp hx
    simp only [openCube, Fintype.mem_piFinset, Finset.mem_Ioo] at hx_not_op
    push Not at hx_not_op
    obtain ⟨i, hi⟩ := hx_not_op
    have hcoord_ge : (3 * (r : ℝ)) ≤ |((x i - z i : ℤ) : ℝ)| := by
      simp only [closedCube, Fintype.mem_piFinset, Finset.mem_Icc] at hx_cl
      have hcli := hx_cl i
      by_cases hlt : z i - ((3 * r : ℕ) : ℤ) < x i
      · have hge := hi hlt
        have heq : x i - z i = ((3 * r : ℕ) : ℤ) := by omega
        rw [heq]
        have : (((3 * r : ℕ) : ℤ) : ℝ) = 3 * (r : ℝ) := by push_cast; rfl
        rw [this, abs_of_nonneg (by positivity)]
      · have heq : x i - z i = -((3 * r : ℕ) : ℤ) := by omega
        rw [heq, Int.cast_neg, abs_neg]
        have : (((3 * r : ℕ) : ℤ) : ℝ) = 3 * (r : ℝ) := by push_cast; rfl
        rw [this, abs_of_nonneg (by positivity)]
    have hr' : (8 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr8
    exact lt_of_lt_of_le (by linarith) (hcoord_ge.trans (abs_coord_sub_le_norm_scaled_one x z i))
  obtain ⟨hD_smeas_ext, hD_meas⟩ :=
    stronglyMeasurable_ext_of_dependsOn_finset z ((r : ℝ) / 4) Γ_bdry hΓ_gt_r4 D hD_bdry
  -- Boundedness and `MemLp` of `edgeSpin e`, `B_bar`, `u`, `X`, and `D`
  have hε₂_nn : 0 ≤ ε₂ := mul_nonneg hCdens (Real.sqrt_nonneg _)
  have hε₂_le1 : ε₂ ≤ 1 := hε₂_small.trans (min_le_left _ _)
  have hε₂_le_c4 : ε₂ ≤ c₄ / (6 * C_u * C_X) := hε₂_small.trans (min_le_right _ _)
  have hD_abs_le : ∀ τ : Site → Bool, |D τ| ≤ 1 + ε₂ := fun τ => by
    have h1 := (abs_le.mp (hD_close τ))
    rw [abs_le]
    constructor <;> linarith
  have hB_L2 : MemLp (edgeSpin e) 2 μ :=
    MemLp.of_bound (measurable_edgeSpin e).aestronglyMeasurable 1
      (Eventually.of_forall fun τ => by rw [Real.norm_eq_abs, abs_edgeSpin_eq_one])
  have hB_int : Integrable (edgeSpin e) μ := hB_L2.integrable one_le_two
  have hBbar_L2 : MemLp B_bar 2 μ := hB_L2.sub (memLp_const _)
  have hBbar_int : Integrable B_bar μ := hBbar_L2.integrable one_le_two
  have hu_L2 : MemLp u 2 μ := hBbar_L2.condExp (by norm_num)
  have hu_int : Integrable u μ := hu_L2.integrable one_le_two
  have hX_bnd_val : ∃ M_X : ℝ, 0 ≤ M_X ∧ ∀ τ : Site → Bool, |X τ| ≤ M_X := by
    refine ⟨(∑ x ∈ S_ν₁, |ν₁ x|) * (∑ x ∈ S_ν₂, |ν₂ x|), by positivity, fun τ => ?_⟩
    dsimp [X, weightedSpin]
    rw [abs_mul]
    have hbnd : ∀ (S : Finset Site) (ν : Site → ℝ),
        |∑ x ∈ S, ν x * spin (τ x)| ≤ ∑ x ∈ S, |ν x| := by
      intro S ν
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      rw [abs_mul]
      have hs1' : |spin (τ x)| = 1 := by cases τ x <;> norm_num [spin]
      rw [hs1', mul_one]
    exact mul_le_mul (hbnd S_ν₁ ν₁) (hbnd S_ν₂ ν₂) (abs_nonneg _) (by positivity)
  obtain ⟨M_X, hMX_nn, hX_bnd⟩ := hX_bnd_val
  have hX_L2 : MemLp X 2 μ :=
    MemLp.of_bound hX_meas.aestronglyMeasurable M_X
      (Eventually.of_forall fun τ => by rw [Real.norm_eq_abs]; exact hX_bnd τ)
  have hX_int : Integrable X μ := hX_L2.integrable one_le_two
  have hBbar_abs : ∀ τ : Site → Bool, |B_bar τ| ≤ 2 := fun τ => by
    dsimp [B_bar]
    have h1 : |∫ τ', edgeSpin e τ' ∂μ| ≤ 1 := by
      rw [← Real.norm_eq_abs]
      calc ‖∫ τ', edgeSpin e τ' ∂μ‖
          ≤ ∫ τ', ‖edgeSpin e τ'‖ ∂μ := norm_integral_le_integral_norm (edgeSpin e)
        _ = 1 := by simp [Real.norm_eq_abs, abs_edgeSpin_eq_one, probReal_univ]
    calc |edgeSpin e τ - ∫ τ', edgeSpin e τ' ∂μ|
        ≤ |edgeSpin e τ| + |∫ τ', edgeSpin e τ' ∂μ| := abs_sub _ _
      _ ≤ 1 + 1 := by rw [abs_edgeSpin_eq_one]; linarith
      _ = 2 := by norm_num
  -- Pull-out identities for `u = μ[B_bar | m_ext]`
  have hBbar_mean0 : ∫ τ, B_bar τ ∂μ = 0 := by
    dsimp [B_bar]
    rw [integral_sub hB_int (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
  have hu_mean0 : ∫ τ, u τ ∂μ = 0 := by
    dsimp [u]
    rw [integral_condExp hm_le, hBbar_mean0]
  have hB_in_3r : z ∈ closedCube z (3 * r) ∧ z + Pi.single dir 1 ∈ closedCube z (3 * r) := by
    constructor
    · simp only [closedCube, Fintype.mem_piFinset, Finset.mem_Icc]; intro i; omega
    · simp only [closedCube, Fintype.mem_piFinset, Finset.mem_Icc]
      intro i
      by_cases hi : i = dir
      · subst hi; simp only [Pi.add_apply, Pi.single_eq_same]; omega
      · simp only [Pi.add_apply, Pi.single_eq_of_ne hi, add_zero]; omega
  -- Identity 1: `E_F[(B_e - E_μ B_e) X] = E_μ[u X D]`
  have hId1 :
      F.expect (fun σ => (edgeSpin e (pullConfig ι σ) - ∫ τ, edgeSpin e τ ∂μ) * X (pullConfig ι σ)) =
      ∫ τ, u τ * X τ * D τ ∂μ := by
    have hdep_3r : ∀ τ₁ τ₂ : Site → Bool, (∀ x ∈ closedCube z (3 * r), τ₁ x = τ₂ x) →
        B_bar τ₁ * X τ₁ = B_bar τ₂ * X τ₂ := by
      intro τ₁ τ₂ hEq
      have hB_eq : edgeSpin e τ₁ = edgeSpin e τ₂ := by
        dsimp [e, edgeSpin]
        rw [hEq z hB_in_3r.1, hEq (z + Pi.single dir 1) hB_in_3r.2]
      have hX_eq : X τ₁ = X τ₂ := hX_dep_S τ₁ τ₂ fun x hx => hEq x (hS_sub_3r hx)
      dsimp [B_bar]; rw [hB_eq, hX_eq]
    have hm := hD_margin (fun τ => B_bar τ * X τ) hdep_3r
    dsimp only [B_bar] at hm ⊢
    rw [hm]
    have hXD_smeas :
        @StronglyMeasurable (Site → Bool) ℝ _ (extMeasurableSpace z ((r : ℝ) / 4))
          (fun τ => X τ * D τ) :=
      hX_smeas_ext.mul hD_smeas_ext
    have hBbarXD_int : Integrable (fun τ => B_bar τ * (X τ * D τ)) μ :=
      Integrable.of_bound ((hBbar_int.aestronglyMeasurable).mul
        (hX_meas.aestronglyMeasurable.mul hD_meas.aestronglyMeasurable))
        (2 * (M_X * (1 + ε₂)))
        (Eventually.of_forall fun τ => by
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          exact mul_le_mul (hBbar_abs τ)
            (mul_le_mul (hX_bnd τ) (hD_abs_le τ) (abs_nonneg _) hMX_nn)
            (by positivity) zero_le_two)
    have hpull := condExp_mul_of_stronglyMeasurable_right hXD_smeas hBbarXD_int hBbar_int
    calc ∫ τ, B_bar τ * X τ * D τ ∂μ
        = ∫ τ, (B_bar * fun τ' => X τ' * D τ') τ ∂μ := by
          refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
          simp [Pi.mul_apply, mul_assoc]
      _ = ∫ τ, (μ[B_bar * fun τ' => X τ' * D τ' | extMeasurableSpace z ((r : ℝ) / 4)]) τ ∂μ :=
          (integral_condExp hm_le).symm
      _ = ∫ τ, (u * fun τ' => X τ' * D τ') τ ∂μ := integral_congr_ae hpull
      _ = ∫ τ, u τ * X τ * D τ ∂μ := by
          refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
          simp [Pi.mul_apply, mul_assoc]
  -- Identity 2: `E_F[B_e - E_μ B_e] = E_μ[u (D - 1)]`
  have hId2 :
      F.expect (fun σ => edgeSpin e (pullConfig ι σ) - ∫ τ, edgeSpin e τ ∂μ) =
      ∫ τ, u τ * (D τ - 1) ∂μ := by
    have hdep_3r : ∀ τ₁ τ₂ : Site → Bool, (∀ x ∈ closedCube z (3 * r), τ₁ x = τ₂ x) →
        B_bar τ₁ = B_bar τ₂ := by
      intro τ₁ τ₂ hEq
      dsimp [B_bar, e, edgeSpin]
      rw [hEq z hB_in_3r.1, hEq (z + Pi.single dir 1) hB_in_3r.2]
    have hm := hD_margin B_bar hdep_3r
    dsimp only [B_bar] at hm ⊢
    rw [hm]
    have hBbarD_int : Integrable (fun τ => B_bar τ * D τ) μ :=
      Integrable.of_bound (hBbar_int.aestronglyMeasurable.mul hD_meas.aestronglyMeasurable)
        (2 * (1 + ε₂))
        (Eventually.of_forall fun τ => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hBbar_abs τ) (hD_abs_le τ) (abs_nonneg _) zero_le_two)
    have hpull := condExp_mul_of_stronglyMeasurable_right hD_smeas_ext hBbarD_int hBbar_int
    have huD_int : Integrable (fun τ => u τ * D τ) μ := by
      refine (hu_int.norm.mul_const (1 + ε₂)).mono'
        (hu_int.aestronglyMeasurable.mul hD_meas.aestronglyMeasurable)
        (Eventually.of_forall fun τ => ?_)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hD_abs_le τ) (abs_nonneg _)
    calc ∫ τ, B_bar τ * D τ ∂μ
        = ∫ τ, (μ[B_bar * D | extMeasurableSpace z ((r : ℝ) / 4)]) τ ∂μ :=
            (integral_condExp hm_le).symm
      _ = ∫ τ, u τ * D τ ∂μ := integral_congr_ae hpull
      _ = (∫ τ, u τ * D τ ∂μ) - ∫ τ, u τ ∂μ := by rw [hu_mean0, sub_zero]
      _ = ∫ τ, (u τ * D τ - u τ) ∂μ := (integral_sub huD_int hu_int).symm
      _ = ∫ τ, u τ * (D τ - 1) ∂μ := by
          refine integral_congr_ae (Eventually.of_forall fun τ => by ring)
  -- Also `ProbabilityTheory.covariance (edgeSpin e) X μ = ∫ τ, u τ * X τ ∂μ`
  have hCov_μ_eq : ProbabilityTheory.covariance (edgeSpin e) X μ = ∫ τ, u τ * X τ ∂μ := by
    have hcov_Bbar : ProbabilityTheory.covariance (edgeSpin e) X μ = ∫ τ, B_bar τ * X τ ∂μ := by
      unfold ProbabilityTheory.covariance
      have hBX_int : Integrable (fun τ => B_bar τ * X τ) μ := hBbar_L2.integrable_mul hX_L2
      have hBc_int : Integrable (fun τ => B_bar τ * ∫ τ', X τ' ∂μ) μ := hBbar_int.mul_const _
      have hexp : (fun τ => (edgeSpin e τ - ∫ τ', edgeSpin e τ' ∂μ) * (X τ - ∫ τ', X τ' ∂μ)) =
          fun τ => B_bar τ * X τ - B_bar τ * ∫ τ', X τ' ∂μ := by
        funext τ; dsimp [B_bar]; ring
      rw [hexp, integral_sub hBX_int hBc_int, integral_mul_const, hBbar_mean0, zero_mul, sub_zero]
    rw [hcov_Bbar]
    have hBX_int : Integrable (fun τ => B_bar τ * X τ) μ := hBbar_L2.integrable_mul hX_L2
    have hpull := condExp_mul_of_stronglyMeasurable_right hX_smeas_ext hBX_int hBbar_int
    calc ∫ τ, B_bar τ * X τ ∂μ
        = ∫ τ, (μ[B_bar * X | extMeasurableSpace z ((r : ℝ) / 4)]) τ ∂μ :=
            (integral_condExp hm_le).symm
      _ = ∫ τ, u τ * X τ ∂μ := integral_congr_ae hpull
  -- Express `F.cov B_e_F X_F` via `hId1`, `hId2`, and `E_F[X] = ∫ X * D ∂μ`
  have hEF_X : F.expect (fun σ => X (pullConfig ι σ)) = ∫ τ, X τ * D τ ∂μ :=
    hD_margin X (fun τ₁ τ₂ hEq => hX_dep_S τ₁ τ₂ fun x hx => hEq x (hS_sub_3r hx))
  have hCov_F_B_eq :
      F.cov (fun σ => edgeSpin e (pullConfig ι σ)) (fun σ => X (pullConfig ι σ)) =
      (∫ τ, u τ * X τ * D τ ∂μ) - (∫ τ, u τ * (D τ - 1) ∂μ) * (∫ τ, X τ * D τ ∂μ) := by
    rw [← hId1, ← hId2, ← hEF_X]
    set c₀ := ∫ τ, edgeSpin e τ ∂μ
    have hZ_pos : 0 < partitionFn F.J (fun _ => 0) := partitionFn_pos F.J (fun _ => 0)
    have hZ_sum : ∑ σ : V → Bool, weight F.J (fun _ => 0) σ = partitionFn F.J (fun _ => 0) := rfl
    unfold FiniteGraph.cov gibbsCov FiniteGraph.expect gibbsMean
    have h1 : ∀ σ : V → Bool,
        weight F.J (fun _ => 0) σ * ((edgeSpin e (pullConfig ι σ) - c₀) * X (pullConfig ι σ)) =
        weight F.J (fun _ => 0) σ * (edgeSpin e (pullConfig ι σ) * X (pullConfig ι σ)) -
        (weight F.J (fun _ => 0) σ * X (pullConfig ι σ)) * c₀ := fun _ => by ring
    have h2 : ∀ σ : V → Bool,
        weight F.J (fun _ => 0) σ * (edgeSpin e (pullConfig ι σ) - c₀) =
        weight F.J (fun _ => 0) σ * edgeSpin e (pullConfig ι σ) -
        weight F.J (fun _ => 0) σ * c₀ := fun _ => by ring
    simp only [h1, h2, Finset.sum_sub_distrib, ← Finset.sum_mul, hZ_sum]
    field_simp [hZ_pos.ne']
    ring
  -- `L²(μ)` Cauchy–Schwarz bounds on the covariance difference
  obtain ⟨huX_int, huX_cs⟩ := memLp_two_integral_abs_mul_le hu_L2 hX_L2
  obtain ⟨_, hu1_cs⟩ := memLp_two_integral_abs_mul_le hu_L2 (memLp_const (1 : ℝ))
  obtain ⟨_, hX1_cs⟩ := memLp_two_integral_abs_mul_le hX_L2 (memLp_const (1 : ℝ))
  have hsqrt1 : √(∫ _τ : Site → Bool, (1 : ℝ) ^ 2 ∂μ) = 1 := by
    simp [probReal_univ]
  rw [hsqrt1, mul_one] at hu1_cs hX1_cs
  have huXD_int : Integrable (fun τ => u τ * X τ * D τ) μ := by
    refine (huX_int.norm.mul_const (1 + ε₂)).mono'
      (huX_int.aestronglyMeasurable.mul hD_meas.aestronglyMeasurable)
      (Eventually.of_forall fun τ => ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hD_abs_le τ) (abs_nonneg _)
  have hCS_diff :
      |F.cov (fun σ => edgeSpin e (pullConfig ι σ)) (fun σ => X (pullConfig ι σ)) -
        ProbabilityTheory.covariance (edgeSpin e) X μ| ≤
      3 * ε₂ * √(∫ τ, u τ ^ 2 ∂μ) * √(∫ τ, X τ ^ 2 ∂μ) := by
    rw [hCov_F_B_eq, hCov_μ_eq]
    have hrew :
        ((∫ τ, u τ * X τ * D τ ∂μ) - (∫ τ, u τ * (D τ - 1) ∂μ) * (∫ τ, X τ * D τ ∂μ)) -
          (∫ τ, u τ * X τ ∂μ) =
        (∫ τ, u τ * X τ * (D τ - 1) ∂μ) -
          (∫ τ, u τ * (D τ - 1) ∂μ) * (∫ τ, X τ * D τ ∂μ) := by
      have hsub_int : (∫ τ, u τ * X τ * D τ ∂μ) - (∫ τ, u τ * X τ ∂μ) =
          ∫ τ, u τ * X τ * (D τ - 1) ∂μ := by
        rw [← integral_sub huXD_int huX_int]
        exact integral_congr_ae (Eventually.of_forall fun τ => by ring)
      linarith
    rw [hrew]
    have ht1 : |∫ τ, u τ * X τ * (D τ - 1) ∂μ| ≤
        ε₂ * (√(∫ τ, u τ ^ 2 ∂μ) * √(∫ τ, X τ ^ 2 ∂μ)) := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le (huX_int.norm.mul_const ε₂)
        (Eventually.of_forall fun τ => ?_)).trans ?_
      · rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (hD_close τ) (abs_nonneg _)
      · rw [integral_mul_const, mul_comm]
        exact mul_le_mul_of_nonneg_left huX_cs hε₂_nn
    have ht2a : |∫ τ, u τ * (D τ - 1) ∂μ| ≤ ε₂ * √(∫ τ, u τ ^ 2 ∂μ) := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le (hu_int.norm.mul_const ε₂)
        (Eventually.of_forall fun τ => ?_)).trans ?_
      · rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (hD_close τ) (abs_nonneg _)
      · rw [integral_mul_const, mul_comm]
        have h1 : ∫ τ, ‖u τ‖ ∂μ ≤ √(∫ τ, u τ ^ 2 ∂μ) := by
          simpa [Real.norm_eq_abs] using hu1_cs
        exact mul_le_mul_of_nonneg_left h1 hε₂_nn
    have ht2b : |∫ τ, X τ * D τ ∂μ| ≤ (1 + ε₂) * √(∫ τ, X τ ^ 2 ∂μ) := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le (hX_int.norm.mul_const (1 + ε₂))
        (Eventually.of_forall fun τ => ?_)).trans ?_
      · rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (hD_abs_le τ) (abs_nonneg _)
      · rw [integral_mul_const, mul_comm]
        have h1 : ∫ τ, ‖X τ‖ ∂μ ≤ √(∫ τ, X τ ^ 2 ∂μ) := by
          simpa [Real.norm_eq_abs] using hX1_cs
        exact mul_le_mul_of_nonneg_left h1 (by linarith)
    calc |(∫ τ, u τ * X τ * (D τ - 1) ∂μ) -
            (∫ τ, u τ * (D τ - 1) ∂μ) * (∫ τ, X τ * D τ ∂μ)|
        ≤ |∫ τ, u τ * X τ * (D τ - 1) ∂μ| +
            |(∫ τ, u τ * (D τ - 1) ∂μ) * (∫ τ, X τ * D τ ∂μ)| := abs_sub _ _
      _ = |∫ τ, u τ * X τ * (D τ - 1) ∂μ| +
            |∫ τ, u τ * (D τ - 1) ∂μ| * |∫ τ, X τ * D τ ∂μ| := by rw [abs_mul]
      _ ≤ ε₂ * (√(∫ τ, u τ ^ 2 ∂μ) * √(∫ τ, X τ ^ 2 ∂μ)) +
            (ε₂ * √(∫ τ, u τ ^ 2 ∂μ)) * ((1 + ε₂) * √(∫ τ, X τ ^ 2 ∂μ)) :=
          add_le_add ht1 (mul_le_mul ht2a ht2b (abs_nonneg _) (by positivity))
      _ = (2 + ε₂) * ε₂ * √(∫ τ, u τ ^ 2 ∂μ) * √(∫ τ, X τ ^ 2 ∂μ) := by ring
      _ ≤ 3 * ε₂ * √(∫ τ, u τ ^ 2 ∂μ) * √(∫ τ, X τ ^ 2 ∂μ) := by
          have h23 : 2 + ε₂ ≤ 3 := by linarith
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h23 hε₂_nn)
              (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hCS_scale :
      3 * ε₂ * √(∫ τ, u τ ^ 2 ∂μ) * √(∫ τ, X τ ^ 2 ∂μ) ≤
      (3 * C_u * C_X) * ε₂ * bondNorm (r : ℝ) * criticalA r := by
    have hm := mul_le_mul hu_norm hX_norm (Real.sqrt_nonneg _) (by positivity)
    calc 3 * ε₂ * √(∫ τ, u τ ^ 2 ∂μ) * √(∫ τ, X τ ^ 2 ∂μ)
        = (3 * ε₂) * (√(∫ τ, u τ ^ 2 ∂μ) * √(∫ τ, X τ ^ 2 ∂μ)) := by ring
      _ ≤ (3 * ε₂) * ((C_u * bondNorm (r : ℝ)) * (C_X * criticalA r)) :=
          mul_le_mul_of_nonneg_left hm (by positivity)
      _ = (3 * C_u * C_X) * ε₂ * bondNorm (r : ℝ) * criticalA r := by ring
  have hCS_half :
      (3 * C_u * C_X) * ε₂ * bondNorm (r : ℝ) * criticalA r ≤
      (1 / 2 : ℝ) * c₄ * bondNorm (r : ℝ) * criticalA r := by
    have h1 : (3 * C_u * C_X) * ε₂ ≤ (1 / 2 : ℝ) * c₄ := by
      calc (3 * C_u * C_X) * ε₂
          ≤ (3 * C_u * C_X) * (c₄ / (6 * C_u * C_X)) :=
            mul_le_mul_of_nonneg_left hε₂_le_c4 (by positivity)
        _ = (1 / 2 : ℝ) * c₄ := by field_simp [hCu.ne', hCX.ne']; ring
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hd_r.le) hA_r.le
  have hCov_F_B_lb :
      (1 / 2 : ℝ) * c₄ * bondNorm (r : ℝ) * criticalA r ≤
      F.cov (fun σ => edgeSpin e (pullConfig ι σ)) (fun σ => X (pullConfig ι σ)) := by
    have hdiff := (abs_le.mp (hCS_diff.trans (hCS_scale.trans hCS_half))).1
    linarith [hStep4a]
  -- Combine `Cov_F(B_e, X) ≥ (1/2) c₄ d_r A_r` with Part (i) via `homogeneous_cov_bound_of_condMean`
  have hX_F_ext : ∀ σ₁ σ₂ : V → Bool, (∀ v : V, ¬ p v → σ₁ v = σ₂ v) →
      X (pullConfig ι σ₁) = X (pullConfig ι σ₂) := by
    intro σ₁ σ₂ hnotp
    refine hX_dep_S _ _ fun x hx => ?_
    have hxR : x ∈ closedCube z (C₂ * r) :=
      closedCube_mono z (Nat.mul_le_mul_right r (by omega : 3 ≤ C₂)) (hS_sub_3r hx)
    have hs_x := hHom.emb_some x hxR
    let vx : V := (ι x).get hs_x
    have hιx : ι x = some vx := (Option.some_get hs_x).symm
    have hnot_pvx : ¬ p vx := by
      rintro ⟨x', hx'U, hιx'⟩
      have hx'R : x' ∈ closedCube z (C₂ * r) := (Finset.mem_filter.mp hx'U).1
      have heq : x' = x := hHom.emb_inj x' hx'R x hxR (hιx'.trans hιx.symm)
      have hx_le : ‖scaled 1 (x - z)‖ ≤ (r : ℝ) / 8 := heq ▸ (Finset.mem_filter.mp hx'U).2
      have hx_gt : (r : ℝ) / 4 < ‖scaled 1 (x - z)‖ := hS_gt_r4 x hx
      have hr' : (8 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr8
      linarith
    simp [pullConfig, hιx, hnotp vx hnot_pvx]
  have herr_nn : 0 ≤ C_ope * b * bondNorm (r : ℝ) * ((s : ℝ) / (r : ℝ)) ^ ω := by positivity
  obtain ⟨_, hcov_rem⟩ := homogeneous_cov_bound_of_condMean F p
    (fun σ => Y (pullConfig ι σ) - b * edgeSpin e (pullConfig ι σ))
    (fun σ => X (pullConfig ι σ)) c_star
    (C_ope * b * bondNorm (r : ℝ) * ((s : ℝ) / (r : ℝ)) ^ ω) herr_nn
    hX_F_ext (fun η => (hPart_i η).2)
  have hEF_absX : F.expect (fun σ => |X (pullConfig ι σ)|) ≤ 2 * C_X * criticalA r := by
    have hm := hD_margin (fun τ => |X τ|)
      (fun τ₁ τ₂ hEq => congrArg abs (hX_dep_S τ₁ τ₂ fun x hx => hEq x (hS_sub_3r hx)))
    rw [hm]
    have hD_nn : ∀ τ : Site → Bool, 0 ≤ D τ := fun τ => by
      have h1 := (abs_le.mp (hD_close τ)).1
      linarith
    have hle_int : ∫ τ, |X τ| * D τ ∂μ ≤ (1 + ε₂) * ∫ τ, ‖X τ‖ ∂μ := by
      rw [← integral_const_mul]
      refine integral_mono
        ((hX_int.norm.mul_const (1 + ε₂)).mono'
          (hX_int.norm.aestronglyMeasurable.mul hD_meas.aestronglyMeasurable)
          (Eventually.of_forall fun τ => by
            rw [Real.norm_eq_abs, abs_mul, abs_abs, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (hD_abs_le τ) (abs_nonneg _)))
        (hX_int.norm.const_mul (1 + ε₂)) fun τ => ?_
      rw [Real.norm_eq_abs]
      calc |X τ| * D τ ≤ |X τ| * |D τ| := mul_le_mul_of_nonneg_left (le_abs_self _) (abs_nonneg _)
        _ ≤ |X τ| * (1 + ε₂) := mul_le_mul_of_nonneg_left (hD_abs_le τ) (abs_nonneg _)
        _ = (1 + ε₂) * |X τ| := mul_comm _ _
    have hX1_norm : ∫ τ, ‖X τ‖ ∂μ ≤ √(∫ τ, X τ ^ 2 ∂μ) := by
      simpa only [mul_one, Real.norm_eq_abs] using hX1_cs
    calc ∫ τ, |X τ| * D τ ∂μ
        ≤ (1 + ε₂) * ∫ τ, ‖X τ‖ ∂μ := hle_int
      _ ≤ 2 * (C_X * criticalA r) := by
          have h12 : 1 + ε₂ ≤ 2 := by linarith
          exact mul_le_mul h12 (hX1_norm.trans hX_norm) (integral_nonneg fun _ => norm_nonneg _)
            zero_le_two
      _ = 2 * C_X * criticalA r := by ring
  have hcov_lin :
      F.cov (fun σ => Y (pullConfig ι σ) - b * edgeSpin e (pullConfig ι σ))
        (fun σ => X (pullConfig ι σ)) =
      F.cov (fun σ => Y (pullConfig ι σ)) (fun σ => X (pullConfig ι σ)) -
        b * F.cov (fun σ => edgeSpin e (pullConfig ι σ)) (fun σ => X (pullConfig ι σ)) := by
    have hZ_pos : 0 < partitionFn F.J (fun _ => 0) := partitionFn_pos F.J (fun _ => 0)
    unfold FiniteGraph.cov gibbsCov gibbsMean
    have h1 : ∀ σ : V → Bool,
        weight F.J (fun _ => 0) σ *
          ((Y (pullConfig ι σ) - b * edgeSpin e (pullConfig ι σ)) * X (pullConfig ι σ)) =
        weight F.J (fun _ => 0) σ * (Y (pullConfig ι σ) * X (pullConfig ι σ)) -
        (weight F.J (fun _ => 0) σ * (edgeSpin e (pullConfig ι σ) * X (pullConfig ι σ))) * b :=
      fun _ => by ring
    have h2 : ∀ σ : V → Bool,
        weight F.J (fun _ => 0) σ * (Y (pullConfig ι σ) - b * edgeSpin e (pullConfig ι σ)) =
        weight F.J (fun _ => 0) σ * Y (pullConfig ι σ) -
        (weight F.J (fun _ => 0) σ * edgeSpin e (pullConfig ι σ)) * b :=
      fun _ => by ring
    simp only [h1, h2, Finset.sum_sub_distrib, ← Finset.sum_mul]
    field_simp [hZ_pos.ne']
    ring
  rw [hcov_lin] at hcov_rem
  have hrem_quarter :
      |F.cov (fun σ => Y (pullConfig ι σ)) (fun σ => X (pullConfig ι σ)) -
        b * F.cov (fun σ => edgeSpin e (pullConfig ι σ)) (fun σ => X (pullConfig ι σ))| ≤
      (c₄ / 4) * b * bondNorm (r : ℝ) * criticalA r := by
    calc |F.cov (fun σ => Y (pullConfig ι σ)) (fun σ => X (pullConfig ι σ)) -
            b * F.cov (fun σ => edgeSpin e (pullConfig ι σ)) (fun σ => X (pullConfig ι σ))|
        ≤ 2 * (C_ope * b * bondNorm (r : ℝ) * ((s : ℝ) / (r : ℝ)) ^ ω) *
            (2 * C_X * criticalA r) :=
          hcov_rem.trans (mul_le_mul_of_nonneg_left hEF_absX (by positivity))
      _ = (4 * C_ope * C_X * ((s : ℝ) / (r : ℝ)) ^ ω) * b * bondNorm (r : ℝ) * criticalA r := by
          ring
      _ ≤ (c₄ / 4) * b * bondNorm (r : ℝ) * criticalA r :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hsr_small hb_pos.le) hd_r.le) hA_r.le
  have hFinal :
      (c₄ / 4) * b * bondNorm (r : ℝ) * criticalA r ≤
      F.cov (fun σ => Y (pullConfig ι σ)) (fun σ => X (pullConfig ι σ)) := by
    have h1 := (abs_le.mp hrem_quarter).1
    have h2 : (c₄ / 2) * b * bondNorm (r : ℝ) * criticalA r ≤
        b * F.cov (fun σ => edgeSpin e (pullConfig ι σ)) (fun σ => X (pullConfig ι σ)) := by
      have hm := mul_le_mul_of_nonneg_left hCov_F_B_lb hb_pos.le
      linarith
    linarith
  exact ⟨hb_pos, hPart_i, hId1, hId2, hCS_diff, hCS_scale, hCS_half, hFinal⟩

/-- **Explicit threshold existence for Lemma A.7 (`join:bond`) from `CriticalTheoryInputs`:**
Proves that `CriticalTheoryInputs Δ E` yields explicit uniform thresholds `C₂_min ≥ 4` and
`ratio_min ≥ 8` (independent of `r` and `F`) such that for every `C₂ ≥ C₂_min` and `1 ≤ r`,
`C_dens * √(criticalA (C₂ * r) / criticalA (3 * r)) ≤ min 1 (c₄ / (6 * C_u * C_X))`, and for every
`1 ≤ s`, `ratio_min * s ≤ r`, `4 * C_ope * C_X * (s / r) ^ ω ≤ c₄ / 4`. -/
theorem lemma_A_7_exists_thresholds
    {Δ E C_dens c₄ C_u C_X C_ope ω : ℝ}
    (hCrit : CriticalTheoryInputs Δ E)
    (hCdens : 0 < C_dens) (hc₄ : 0 < c₄) (hCu : 0 < C_u) (hCX : 0 < C_X)
    (hC_ope : 0 < C_ope) (hω : 0 < ω) :
    ∃ (C₂_min : ℕ) (ratio_min : ℝ),
      4 ≤ C₂_min ∧ 8 ≤ ratio_min ∧
      (∀ C₂ r : ℕ, C₂_min ≤ C₂ → 1 ≤ r →
        C_dens * √(criticalA (C₂ * r) / criticalA (3 * r)) ≤ min 1 (c₄ / (6 * C_u * C_X))) ∧
      (∀ s r : ℕ, 1 ≤ s → ratio_min * (s : ℝ) ≤ (r : ℝ) →
        4 * C_ope * C_X * ((s : ℝ) / (r : ℝ)) ^ ω ≤ c₄ / 4) := by
  -- Extract critical pair power decay `c_A * (r' / r) ^ pMinus ≤ criticalA r / criticalA r'`
  let pMinus : ℝ := (1 + 2 * Δ) / 2
  let pPlus : ℝ := (2 * Δ + 3 / 2) / 2
  have hpM_gt1 : 1 < pMinus := by dsimp [pMinus]; linarith [hCrit.delta_gt]
  have hpM_lt : pMinus < 2 * Δ := by dsimp [pMinus]; linarith [hCrit.delta_gt]
  have hpP_gt : 2 * Δ < pPlus := by dsimp [pPlus]; linarith [hCrit.delta_lt]
  have hpP_lt : pPlus < 3 / 2 := by dsimp [pPlus]; linarith [hCrit.delta_lt]
  obtain ⟨c_A, _, hcA_pos, _, _, hA_pow⟩ :=
    hCrit.critical_pair_bounds pMinus pPlus hpM_gt1 hpM_lt hpP_gt hpP_lt
  let target : ℝ := min 1 (c₄ / (6 * C_u * C_X))
  have htarget_pos : 0 < target := lt_min zero_lt_one (by positivity)
  let C₂_min : ℕ := max 4 (⌈(3 / c_A) * (C_dens / target) ^ 2⌉₊ + 1)
  let ratio_min : ℝ := max 8 (((16 * C_ope * C_X) / c₄) ^ (1 / ω))
  refine ⟨C₂_min, ratio_min, le_max_left _ _, le_max_left _ _, ?_, ?_⟩
  · intro C₂ r hC₂_ge hr1
    have hC₂_4 : 4 ≤ C₂ := (le_max_left _ _).trans hC₂_ge
    have hC₂_real : (3 / c_A) * (C_dens / target) ^ 2 ≤ (C₂ : ℝ) := by
      have h1 : ⌈(3 / c_A) * (C_dens / target) ^ 2⌉₊ ≤ C₂ := by
        have := (le_max_right 4 (⌈(3 / c_A) * (C_dens / target) ^ 2⌉₊ + 1)).trans hC₂_ge
        omega
      exact (Nat.le_ceil _).trans (Nat.cast_le.mpr h1)
    have h3r_1 : 1 ≤ 3 * r := by omega
    have h3r_le : 3 * r ≤ C₂ * r := Nat.mul_le_mul_right r (by omega)
    have hpow := (hA_pow (3 * r) (C₂ * r) h3r_1 h3r_le).1
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    have hquot_eq : ((C₂ * r : ℕ) : ℝ) / ((3 * r : ℕ) : ℝ) = (C₂ : ℝ) / 3 := by
      push_cast; field_simp [hr_pos.ne']
    rw [hquot_eq] at hpow
    have hC2_div3_ge1 : 1 ≤ (C₂ : ℝ) / 3 := by
      have : (4 : ℝ) ≤ (C₂ : ℝ) := by exact_mod_cast hC₂_4
      linarith
    have hpow_ge_lin : (C₂ : ℝ) / 3 ≤ ((C₂ : ℝ) / 3) ^ pMinus := by
      have := Real.rpow_le_rpow_of_exponent_le hC2_div3_ge1 hpM_gt1.le
      simpa using this
    have hA_3r_pos : 0 < criticalA (3 * r) := hCrit.criticalA_pos (3 * r)
    have hA_C2r_pos : 0 < criticalA (C₂ * r) := hCrit.criticalA_pos (C₂ * r)
    have hA_ratio_lb : (C_dens / target) ^ 2 ≤ criticalA (3 * r) / criticalA (C₂ * r) := by
      calc (C_dens / target) ^ 2
          ≤ c_A * ((C₂ : ℝ) / 3) := by
            have hm := mul_le_mul_of_nonneg_left hC₂_real (by positivity : 0 ≤ c_A / 3)
            have heq1 : (c_A / 3) * ((3 / c_A) * (C_dens / target) ^ 2) =
                (C_dens / target) ^ 2 := by
              field_simp [hcA_pos.ne']
            have heq2 : (c_A / 3) * (C₂ : ℝ) = c_A * ((C₂ : ℝ) / 3) := by ring
            rw [heq1, heq2] at hm
            exact hm
        _ ≤ c_A * ((C₂ : ℝ) / 3) ^ pMinus := mul_le_mul_of_nonneg_left hpow_ge_lin hcA_pos.le
        _ ≤ criticalA (3 * r) / criticalA (C₂ * r) := hpow
    have hA_inv_ub : criticalA (C₂ * r) / criticalA (3 * r) ≤ (target / C_dens) ^ 2 := by
      have hpos1 : 0 < (C_dens / target) ^ 2 := by positivity
      have h1 := inv_anti₀ hpos1 hA_ratio_lb
      rw [inv_div, ← inv_pow, inv_div] at h1
      exact h1
    have hsqrt_le := Real.sqrt_le_sqrt hA_inv_ub
    rw [Real.sqrt_sq (by positivity)] at hsqrt_le
    calc C_dens * √(criticalA (C₂ * r) / criticalA (3 * r))
        ≤ C_dens * (target / C_dens) := mul_le_mul_of_nonneg_left hsqrt_le hCdens.le
      _ = target := mul_div_cancel₀ _ hCdens.ne'
  · intro s r hs1 hrat
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    have hratio_pos : 0 < ratio_min := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hr_pos : 0 < (r : ℝ) := lt_of_lt_of_le (mul_pos hratio_pos hs_pos) hrat
    have hsr_le : (s : ℝ) / (r : ℝ) ≤ 1 / ratio_min := by
      rw [div_le_div_iff₀ hr_pos hratio_pos, one_mul, mul_comm]
      exact hrat
    have hbase_le : 1 / ratio_min ≤ ((16 * C_ope * C_X) / c₄) ^ (-(1 / ω)) := by
      have hge : ((16 * C_ope * C_X) / c₄) ^ (1 / ω) ≤ ratio_min := le_max_right _ _
      have hpos_pow : 0 < ((16 * C_ope * C_X) / c₄) ^ (1 / ω) := by positivity
      have hinv : 1 / ratio_min ≤ 1 / (((16 * C_ope * C_X) / c₄) ^ (1 / ω)) :=
        one_div_le_one_div_of_le hpos_pow hge
      rwa [one_div (((16 * C_ope * C_X) / c₄) ^ (1 / ω)),
        ← Real.rpow_neg (by positivity)] at hinv
    have hpow_le : ((s : ℝ) / (r : ℝ)) ^ ω ≤ c₄ / (16 * C_ope * C_X) := by
      calc ((s : ℝ) / (r : ℝ)) ^ ω
          ≤ (((16 * C_ope * C_X) / c₄) ^ (-(1 / ω))) ^ ω :=
            Real.rpow_le_rpow (by positivity) (hsr_le.trans hbase_le) hω.le
        _ = ((16 * C_ope * C_X) / c₄) ^ (-(1 : ℝ)) := by
            rw [← Real.rpow_mul (by positivity)]
            congr 1
            field_simp [hω.ne']
        _ = c₄ / (16 * C_ope * C_X) := by
            rw [Real.rpow_neg_one, inv_div]
    calc 4 * C_ope * C_X * ((s : ℝ) / (r : ℝ)) ^ ω
        ≤ 4 * C_ope * C_X * (c₄ / (16 * C_ope * C_X)) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = c₄ / 4 := by field_simp [hC_ope.ne', hCX.ne']; ring

end IsingOrderedGap.AppA1Local261GProof

namespace IsingOrderedGap

export AppA1Local261GProof
  (local_261G_step2_three_bond_ratio
   local_261G_step2_log_cov_gronwall
   local_261G_step2_gronwall_bootstrap
   local_261G_step4_heated_cov_lower_and_upper
   lemma_A_7_join_bond)

end IsingOrderedGap
