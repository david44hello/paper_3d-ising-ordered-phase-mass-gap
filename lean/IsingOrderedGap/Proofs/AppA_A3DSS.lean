-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_A3Pass
public import IsingOrderedGap.Proofs.Ising.DingSongSun
public import IsingOrderedGap.Proofs.Ising.Exponential
import all IsingOrderedGap.Proofs.AppA_Identities

/-!
# Appendix A.3 DSS Corollaries, Wired-Box Pin Bound, and Auxiliary-Ghost Confinement

This module supplies the Ding–Song–Sun (DSS) finite-graph corollaries and confinement tools
needed to discharge both `therm_ordered_band_and_pin` (Lemma A.3) and
`ordered_A3_therm_56_collapsed` (Appendix B.3):

1. `dss_spinMean_add_le`: subadditivity of magnetization in nonnegative external fields
   `spinMean J (g₁ + g₂) o ≤ spinMean J g₁ o + spinMean J g₂ o`.
2. `dss_cov_le_pair` & `dss_condCovOnConst_le_pair`: covariance under any external field (or
   any `+`-pinned subset) is bounded above by the zero-field pair correlation `J.pair o v`.
3. `dss_condMeanOnConst_union_le` & `dss_condMeanOnConst_biUnion_le`: subadditivity of
   `J.condMeanOnConst A true (fun σ => spin (σ o))` over finite unions of pinned subsets.
4. `fg_pairDeleted_eq_zero_of_sep` & `fg_condMeanOnConst_sep_le`: vertex-cutset separation.
5. `lem_rj_confine`: auxiliary-ghost confinement (`LowTemp` Lemma A.7) via `HuangPositivePrediction`
   and `dss_condCovOnConst_le_pair`.
6. `dss_wired_pin_bound`: arbitrary-exterior homogeneous-cube pin upper bound
   `J.condMeanOnConst P_sub true (σ_a) ≤ C * A_m / √(A_s)` using `LocalOrderedInputs` (i), (ii), (iv)
   and `dingSongSunComparison` on the wired boundary cube `Q_{14 m}(z)`.
-/

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators ENNReal

namespace IsingOrderedGap.AppAFull

/-! ### 1. DSS Subadditivity and Covariance Comparison -/

/-- **DSS subadditivity in nonnegative external fields:**
for any finite ferromagnetic graph `J` and nonnegative fields `g₁, g₂ : V → ℝ`,
`spinMean J.J (g₁ + g₂) o ≤ spinMean J.J g₁ o + spinMean J.J g₂ o`. -/
theorem dss_spinMean_add_le {V : Type} [Fintype V] [DecidableEq V]
    (J : FiniteGraph V) (g₁ g₂ : V → ℝ) (hg₁ : ∀ v, 0 ≤ g₁ v) (hg₂ : ∀ v, 0 ≤ g₂ v) (o : V) :
    spinMean J.J (fun v => g₁ v + g₂ v) o ≤ spinMean J.J g₁ o + spinMean J.J g₂ o := by
  have h1 := dingSongSunComparison V J.J J.symm J.diag J.nonneg g₁ g₂ hg₂ o
  have h2 := dingSongSunComparison V J.J J.symm J.diag J.nonneg g₂ g₁ hg₁ o
  have hneg1 := spinMean_neg J.J (fun v => g₂ v - g₁ v) o
  have hneg2 := spinMean_neg J.J g₂ o
  have hneg3 := spinMean_neg J.J g₁ o
  have hcomm : (fun v => g₂ v + g₁ v) = (fun v => g₁ v + g₂ v) := funext fun v => add_comm _ _
  have hsub : (fun v => -(g₂ v - g₁ v)) = (fun v => g₁ v - g₂ v) := funext fun v => by ring
  have hflip1 : (fun v => -g₁ v) = fun v => -(g₁ v) := rfl
  rw [hcomm] at h2
  rw [hsub] at hneg1
  linarith

/-- Differentiating `t ↦ gibbsMean J (g + t • δ_v) F` at `t = 0` yields the covariance of `F` and `σ_v`. -/
private lemma hasDerivAt_gibbsMean_single_field {V : Type*} [Fintype V] [DecidableEq V]
    (J : V → V → ℝ) (g : V → ℝ) (v : V) (F : (V → Bool) → ℝ) :
    HasDerivAt (fun t : ℝ => gibbsMean J (fun u => g u + if u = v then t else 0) F)
      (gibbsMean J g (fun σ => F σ * spin (σ v)) - gibbsMean J g F * spinMean J g v) 0 := by
  have hwt : ∀ (t : ℝ) (σ : V → Bool),
      weight J (fun u => g u + if u = v then t else 0) σ =
        weight J g σ * Real.exp (t * spin (σ v)) := by
    intro t σ
    unfold weight interaction
    rw [← Real.exp_add]
    congr 1
    have hsum : (∑ u : V, (g u + if u = v then t else 0) * spin (σ u)) =
        (∑ u : V, g u * spin (σ u)) + t * spin (σ v) := by
      simp_rw [add_mul, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single v (fun u _ hu => by simp [hu]) (fun h => absurd (Finset.mem_univ v) h)]
      simp
    rw [hsum]; ring
  have hnum_d : HasDerivAt
      (fun t : ℝ => ∑ σ : V → Bool, weight J g σ * Real.exp (t * spin (σ v)) * F σ)
      (∑ σ : V → Bool, weight J g σ * (F σ * spin (σ v))) 0 := by
    refine HasDerivAt.fun_sum fun σ _ => ?_
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (t * spin (σ v)))
        (Real.exp (0 * spin (σ v)) * (1 * spin (σ v))) 0 :=
      ((hasDerivAt_id 0).mul_const (spin (σ v))).exp
    convert (hexp.const_mul (weight J g σ)).mul_const (F σ) using 1
    simp only [zero_mul, Real.exp_zero, mul_one, one_mul]; ring
  have hden_d : HasDerivAt
      (fun t : ℝ => ∑ σ : V → Bool, weight J g σ * Real.exp (t * spin (σ v)))
      (∑ σ : V → Bool, weight J g σ * spin (σ v)) 0 := by
    have h := hasDerivAt_id (0 : ℝ)
    refine HasDerivAt.fun_sum fun σ _ => ?_
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (t * spin (σ v)))
        (Real.exp (0 * spin (σ v)) * (1 * spin (σ v))) 0 :=
      (h.mul_const (spin (σ v))).exp
    convert hexp.const_mul (weight J g σ) using 1
    simp only [zero_mul, Real.exp_zero, mul_one, one_mul]
  have hZ0 : (∑ σ : V → Bool, weight J g σ * Real.exp (0 * spin (σ v))) = partitionFn J g := by
    unfold partitionFn; refine Finset.sum_congr rfl fun σ _ => by simp
  have hZpos : partitionFn J g ≠ 0 := (partitionFn_pos J g).ne'
  have hq := hnum_d.div hden_d (by rwa [hZ0])
  have hfun : (fun t : ℝ => gibbsMean J (fun u => g u + if u = v then t else 0) F) =
      (fun t : ℝ => (∑ σ : V → Bool, weight J g σ * Real.exp (t * spin (σ v)) * F σ) /
        (∑ σ : V → Bool, weight J g σ * Real.exp (t * spin (σ v)))) := by
    funext t; unfold gibbsMean partitionFn; simp_rw [hwt]
  rw [hfun]
  convert hq using 1
  have hN0 : (∑ σ : V → Bool, weight J g σ * Real.exp (0 * spin (σ v)) * F σ) =
      ∑ σ : V → Bool, weight J g σ * F σ :=
    Finset.sum_congr rfl fun σ _ => by simp
  rw [hZ0, hN0]
  unfold spinMean gibbsMean
  field_simp [hZpos]

/-- **DSS covariance comparison (`dss_cov_le_pair`):**
on any finite ferromagnetic graph `J` with ANY external field `g : V → ℝ` and any vertices `o, v : V`,
`Cov_{J, g}(σ_o, σ_v) ≤ G_J(o, v)`. -/
theorem dss_cov_le_pair {V : Type} [Fintype V] [DecidableEq V]
    (J : FiniteGraph V) (g : V → ℝ) (o v : V) :
    gibbsMean J.J g (fun σ => spin (σ o) * spin (σ v)) - spinMean J.J g o * spinMean J.J g v ≤
      J.pair o v := by
  let f₁ : ℝ → ℝ := fun t => spinMean J.J (fun u => g u + if u = v then t else 0) o
  let f₂ : ℝ → ℝ := fun t => spinMean J.J (fun u => g u + if u = v then -t else 0) o
  let f₃ : ℝ → ℝ := fun t => spinMean J.J (fun u => (0 : ℝ) + if u = v then t else 0) o
  let cov_g : ℝ := gibbsMean J.J g (fun σ => spin (σ o) * spin (σ v)) -
      spinMean J.J g o * spinMean J.J g v
  have hd1 : HasDerivAt f₁ cov_g 0 :=
    hasDerivAt_gibbsMean_single_field J.J g v (fun σ => spin (σ o))
  have hd2 : HasDerivAt f₂ (-cov_g) 0 := by
    have hcomp : f₂ = f₁ ∘ (fun t : ℝ => -t) := funext fun t => rfl
    rw [hcomp]
    have h := (show HasDerivAt f₁ cov_g (-0) by simpa using hd1).comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    simpa [neg_zero] using h
  have hd3 : HasDerivAt f₃ (J.pair o v) 0 := by
    have h := hasDerivAt_gibbsMean_single_field J.J (fun _ => 0) v (fun σ => spin (σ o))
    have h0 : spinMean J.J (fun _ => 0) v = 0 := spinMean_zero_field J.J v
    rw [h0, mul_zero, sub_zero] at h
    exact h
  let φ : ℝ → ℝ := fun t => f₁ t - f₂ t - 2 * f₃ t
  have hφ_deriv : HasDerivAt φ (2 * cov_g - 2 * J.pair o v) 0 := by
    have h12 := hd1.sub hd2
    have h3 := hd3.const_mul 2
    convert h12.sub h3 using 1; ring
  have hφ0 : φ 0 = 0 := by
    dsimp [φ, f₁, f₂, f₃]
    have h0 : spinMean J.J (fun u => (0 : ℝ) + if u = v then (0 : ℝ) else 0) o = 0 := by
      have heq : (fun u : V => (0 : ℝ) + if u = v then (0 : ℝ) else 0) = fun _ => 0 :=
        funext fun u => by simp
      rw [heq]; exact spinMean_zero_field J.J o
    simp only [neg_zero, sub_self, h0, mul_zero]
  have hφ_nonpos : ∀ t : ℝ, 0 ≤ t → φ t ≤ 0 := by
    intro t ht
    have hdss := dingSongSunComparison V J.J J.symm J.diag J.nonneg g
      (fun u => if u = v then t else 0) (fun u => by split_ifs; exact ht; exact le_rfl) o
    have hneg := spinMean_neg J.J (fun u => if u = v then t else 0) o
    have h1 : (fun u => g u - if u = v then t else 0) = (fun u => g u + if u = v then -t else 0) :=
      funext fun u => by split_ifs <;> ring
    have h2 : (fun u => (0 : ℝ) + if u = v then t else 0) = (fun u => if u = v then t else 0) :=
      funext fun u => zero_add _
    dsimp [φ, f₁, f₂, f₃]
    rw [h1] at hdss
    rw [h2]
    linarith
  have hslope : Tendsto (fun t : ℝ => (φ t - φ 0) / t) (𝓝[>] 0) (𝓝 (2 * cov_g - 2 * J.pair o v)) := by
    have h := hφ_deriv.tendsto_slope_zero_right
    simpa [smul_eq_mul, div_eq_inv_mul] using h
  have hderiv_le : 2 * cov_g - 2 * J.pair o v ≤ 0 := by
    refine le_of_tendsto hslope ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [hφ0, sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg (hφ_nonpos t ht.le) ht.le
  linarith

/-! ### 2. `M → ∞` Pinning Limit & Corollaries for `condMeanOnConst` -/

/-- As `M → +∞`, adding external field `M` on `A` converges to conditioning on `σ|_A = true`. -/
theorem tendsto_gibbsMean_pin_field {V : Type*} [Fintype V] [DecidableEq V]
    (J : FiniteGraph V) (g : V → ℝ) (A : Finset V) (f : (V → Bool) → ℝ) :
    Tendsto (fun M : ℝ => gibbsMean J.J (fun v => g v + if v ∈ A then M else 0) f)
      atTop (𝓝 (J.condMeanFieldOnConst g A true f)) := by
  let S_pin : Finset (V → Bool) := Finset.univ.filter (fun σ => ∀ v ∈ A, σ v = true)
  let S_off : Finset (V → Bool) := Finset.univ.filter (fun σ => ¬ ∀ v ∈ A, σ v = true)
  have hwt_scale : ∀ (M : ℝ) (σ : V → Bool),
      weight J.J (fun v => g v + if v ∈ A then M else 0) σ * Real.exp (-(M * (A.card : ℝ))) =
        weight J.J g σ * Real.exp (M * ((∑ v ∈ A, spin (σ v)) - (A.card : ℝ))) := by
    intro M σ
    unfold weight interaction
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    have hsum : (∑ v : V, (g v + if v ∈ A then M else 0) * spin (σ v)) =
        (∑ v : V, g v * spin (σ v)) + M * ∑ v ∈ A, spin (σ v) := by
      simp_rw [add_mul, Finset.sum_add_distrib]
      congr 1
      rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ A) (fun v _ hv => by simp [hv])]
      refine Finset.sum_congr rfl fun v hv => by simp [hv]
    rw [hsum]; ring
  have hspin_on : ∀ σ ∈ S_pin, (∑ v ∈ A, spin (σ v)) - (A.card : ℝ) = 0 := by
    intro σ hσ
    have hall := (Finset.mem_filter.mp hσ).2
    have hsum : ∑ v ∈ A, spin (σ v) = ∑ _v ∈ A, (1 : ℝ) :=
      Finset.sum_congr rfl fun v hv => by rw [hall v hv]; rfl
    rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one, sub_self]
  have hspin_off : ∀ σ ∈ S_off, (∑ v ∈ A, spin (σ v)) - (A.card : ℝ) ≤ -2 := by
    intro σ hσ
    have hnot := (Finset.mem_filter.mp hσ).2
    push Not at hnot
    obtain ⟨v₀, hv₀, hfalse⟩ := hnot
    have hbool : σ v₀ = false := Bool.eq_false_iff.mpr hfalse
    have hle1 : ∀ v ∈ A, spin (σ v) ≤ if v = v₀ then (-1 : ℝ) else 1 := fun v _ => by
      split_ifs with h
      · rw [h, hbool]; simp [spin]
      · cases σ v <;> norm_num [spin]
    have hsum_le : ∑ v ∈ A, spin (σ v) ≤ (A.card : ℝ) - 2 := by
      calc ∑ v ∈ A, spin (σ v)
          ≤ ∑ v ∈ A, if v = v₀ then (-1 : ℝ) else (1 : ℝ) := Finset.sum_le_sum hle1
        _ = (∑ v ∈ A, (1 : ℝ)) + ∑ v ∈ A, if v = v₀ then (-2 : ℝ) else 0 := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
        _ = (A.card : ℝ) - 2 := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one,
              Finset.sum_eq_single v₀ (fun v _ hv => by simp [hv]) (fun h => absurd hv₀ h)]
            simp; ring
    linarith
  have hpart : ∀ (h : (V → Bool) → ℝ),
      ∑ σ : V → Bool, h σ = (∑ σ ∈ S_pin, h σ) + ∑ σ ∈ S_off, h σ := fun h => by
    have := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun σ : V → Bool => ∀ v ∈ A, σ v = true) h).symm
    exact this
  have hoff_zero : ∀ (h : (V → Bool) → ℝ),
      Tendsto (fun M : ℝ => ∑ σ ∈ S_off,
        weight J.J g σ * Real.exp (M * ((∑ v ∈ A, spin (σ v)) - (A.card : ℝ))) * h σ)
        atTop (𝓝 0) := by
    intro h
    have h0 : (0 : ℝ) = ∑ _σ ∈ S_off, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_finset_sum S_off fun σ hσ => ?_
    have hneg : (∑ v ∈ A, spin (σ v)) - (A.card : ℝ) < 0 := lt_of_le_of_lt (hspin_off σ hσ) (by norm_num)
    have ht1 : Tendsto (fun M : ℝ => M * ((∑ v ∈ A, spin (σ v)) - (A.card : ℝ))) atTop atBot :=
      Tendsto.atTop_mul_const_of_neg hneg tendsto_id
    have ht2 : Tendsto (fun M : ℝ => Real.exp (M * ((∑ v ∈ A, spin (σ v)) - (A.card : ℝ)))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp ht1
    have ht3 := (ht2.const_mul (weight J.J g σ)).mul_const (h σ)
    simpa [mul_zero, zero_mul] using ht3
  have hZpin_pos : 0 < ∑ σ ∈ S_pin, weight J.J g σ := by
    refine Finset.sum_pos (fun σ _ => weight_pos J.J g σ) ?_
    exact ⟨fun _ => true, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl⟩⟩
  have hnum_t : Tendsto (fun M : ℝ =>
      ∑ σ : V → Bool, weight J.J (fun v => g v + if v ∈ A then M else 0) σ *
        Real.exp (-(M * (A.card : ℝ))) * f σ)
      atTop (𝓝 (∑ σ ∈ S_pin, weight J.J g σ * f σ)) := by
    have hrew : ∀ M : ℝ, (∑ σ : V → Bool, weight J.J (fun v => g v + if v ∈ A then M else 0) σ *
          Real.exp (-(M * (A.card : ℝ))) * f σ) =
        (∑ σ ∈ S_pin, weight J.J g σ * f σ) +
        ∑ σ ∈ S_off, weight J.J g σ * Real.exp (M * ((∑ v ∈ A, spin (σ v)) - (A.card : ℝ))) * f σ := fun M => by
      rw [hpart]
      congr 1
      · refine Finset.sum_congr rfl fun σ hσ => by rw [hwt_scale, hspin_on σ hσ, mul_zero, Real.exp_zero, mul_one]
      · refine Finset.sum_congr rfl fun σ _ => by rw [hwt_scale]
    simp_rw [hrew]
    simpa [add_zero] using (tendsto_const_nhds.add (hoff_zero f))
  have hden_t : Tendsto (fun M : ℝ =>
      ∑ σ : V → Bool, weight J.J (fun v => g v + if v ∈ A then M else 0) σ *
        Real.exp (-(M * (A.card : ℝ))))
      atTop (𝓝 (∑ σ ∈ S_pin, weight J.J g σ)) := by
    have hrew : ∀ M : ℝ, (∑ σ : V → Bool, weight J.J (fun v => g v + if v ∈ A then M else 0) σ *
          Real.exp (-(M * (A.card : ℝ)))) =
        (∑ σ ∈ S_pin, weight J.J g σ) +
        ∑ σ ∈ S_off, weight J.J g σ * Real.exp (M * ((∑ v ∈ A, spin (σ v)) - (A.card : ℝ))) * 1 := fun M => by
      rw [hpart]
      congr 1
      · refine Finset.sum_congr rfl fun σ hσ => by rw [hwt_scale, hspin_on σ hσ, mul_zero, Real.exp_zero, mul_one]
      · refine Finset.sum_congr rfl fun σ _ => by rw [hwt_scale, mul_one]
    simp_rw [hrew]
    simpa [add_zero] using (tendsto_const_nhds.add (hoff_zero (fun _ => 1)))
  have hrat : (fun M : ℝ => gibbsMean J.J (fun v => g v + if v ∈ A then M else 0) f) =
      (fun M : ℝ =>
        (∑ σ : V → Bool, weight J.J (fun v => g v + if v ∈ A then M else 0) σ *
          Real.exp (-(M * (A.card : ℝ))) * f σ) /
        (∑ σ : V → Bool, weight J.J (fun v => g v + if v ∈ A then M else 0) σ *
          Real.exp (-(M * (A.card : ℝ))))) := by
    funext M
    unfold gibbsMean partitionFn
    have hexp_ne : Real.exp (-(M * (A.card : ℝ))) ≠ 0 := (Real.exp_pos _).ne'
    have h1 : (∑ σ : V → Bool, weight J.J (fun v => g v + if v ∈ A then M else 0) σ *
          Real.exp (-(M * (A.card : ℝ))) * f σ) =
        Real.exp (-(M * (A.card : ℝ))) *
          ∑ σ : V → Bool, weight J.J (fun v => g v + if v ∈ A then M else 0) σ * f σ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ => by ring
    have h2 : (∑ σ : V → Bool, weight J.J (fun v => g v + if v ∈ A then M else 0) σ *
          Real.exp (-(M * (A.card : ℝ)))) =
        Real.exp (-(M * (A.card : ℝ))) *
          ∑ σ : V → Bool, weight J.J (fun v => g v + if v ∈ A then M else 0) σ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ => by ring
    rw [h1, h2, mul_div_mul_left _ _ hexp_ne]
  have hlim_eq : J.condMeanFieldOnConst g A true f =
      (∑ σ ∈ S_pin, weight J.J g σ * f σ) / (∑ σ ∈ S_pin, weight J.J g σ) := by
    unfold FiniteGraph.condMeanFieldOnConst
    rw [Finset.sum_filter, Finset.sum_filter]
  rw [hrat, hlim_eq]
  exact hnum_t.div hden_t hZpin_pos.ne'

lemma condMeanFieldOnConst_zero_eq {V : Type*} [Fintype V] [DecidableEq V]
    (J : FiniteGraph V) (A : Finset V) (b : Bool) (f : (V → Bool) → ℝ) :
    J.condMeanFieldOnConst (fun _ => 0) A b f = J.condMeanOnConst A b f := rfl

/-- **DSS conditional covariance comparison (`dss_condCovOnConst_le_pair`):**
conditioning on `σ|_A = true` still satisfies `Cov_{J | A=+}(σ_o, σ_v) ≤ G_J(o, v)`. -/
theorem dss_condCovOnConst_le_pair {V : Type} [Fintype V] [DecidableEq V]
    (J : FiniteGraph V) (A : Finset V) (o v : V) :
    J.condMeanOnConst A true (fun σ => spin (σ o) * spin (σ v)) -
      J.condMeanOnConst A true (fun σ => spin (σ o)) *
      J.condMeanOnConst A true (fun σ => spin (σ v)) ≤ J.pair o v := by
  have h1 := tendsto_gibbsMean_pin_field J (fun _ => 0) A (fun σ => spin (σ o) * spin (σ v))
  have h2 := tendsto_gibbsMean_pin_field J (fun _ => 0) A (fun σ => spin (σ o))
  have h3 := tendsto_gibbsMean_pin_field J (fun _ => 0) A (fun σ => spin (σ v))
  have ht := h1.sub (h2.mul h3)
  rw [condMeanFieldOnConst_zero_eq, condMeanFieldOnConst_zero_eq, condMeanFieldOnConst_zero_eq] at ht
  refine le_of_tendsto ht (Eventually.of_forall fun M => ?_)
  exact dss_cov_le_pair J (fun u => (0 : ℝ) + if u ∈ A then M else 0) o v

/-- **DSS union subadditivity for `+`-pinned subsets (`dss_condMeanOnConst_union_le`):**
`J.condMeanOnConst (A ∪ B) true (σ_o) ≤ J.condMeanOnConst A true (σ_o) + J.condMeanOnConst B true (σ_o)`. -/
theorem dss_condMeanOnConst_union_le {V : Type} [Fintype V] [DecidableEq V]
    (J : FiniteGraph V) (A B : Finset V) (o : V) :
    J.condMeanOnConst (A ∪ B) true (fun σ => spin (σ o)) ≤
      J.condMeanOnConst A true (fun σ => spin (σ o)) +
      J.condMeanOnConst B true (fun σ => spin (σ o)) := by
  have hAB := tendsto_gibbsMean_pin_field J (fun _ => 0) (A ∪ B) (fun σ => spin (σ o))
  have hA := tendsto_gibbsMean_pin_field J (fun _ => 0) A (fun σ => spin (σ o))
  have hB := tendsto_gibbsMean_pin_field J (fun _ => 0) B (fun σ => spin (σ o))
  rw [condMeanFieldOnConst_zero_eq] at hAB hA hB
  refine le_of_tendsto_of_tendsto hAB (hA.add hB) (Filter.eventually_atTop.mpr ⟨0, fun M hM => ?_⟩)
  let gA : V → ℝ := fun v => (0 : ℝ) + if v ∈ A then M else 0
  let gB : V → ℝ := fun v => (0 : ℝ) + if v ∈ B then M else 0
  let gAB : V → ℝ := fun v => (0 : ℝ) + if v ∈ A ∪ B then M else 0
  have hle : ∀ v : V, gAB v ≤ gA v + gB v := fun v => by
    dsimp [gAB, gA, gB]
    by_cases h1 : v ∈ A <;> by_cases h2 : v ∈ B <;> simp [h1, h2] <;> linarith
  have hmono : spinMean J.J gAB o ≤ spinMean J.J (fun v => gA v + gB v) o :=
    spinMean_mono J.J J.nonneg hle o
  have hadd := dss_spinMean_add_le J gA gB
    (fun v => by dsimp [gA]; split_ifs <;> linarith)
    (fun v => by dsimp [gB]; split_ifs <;> linarith) o
  exact hmono.trans hadd

/-- Nonnegativity of `J.condMeanOnConst A true (σ_o)`. -/
lemma fg_condMeanOnConst_nonneg {V : Type} [Fintype V] [DecidableEq V]
    (J : FiniteGraph V) (A : Finset V) (o : V) :
    0 ≤ J.condMeanOnConst A true (fun σ => spin (σ o)) := by
  have h := tendsto_gibbsMean_pin_field J (fun _ => 0) A (fun σ => spin (σ o))
  rw [condMeanFieldOnConst_zero_eq] at h
  refine ge_of_tendsto h (Filter.eventually_atTop.mpr ⟨0, fun M hM => ?_⟩)
  have h0 : spinMean J.J (fun _ => 0) o = 0 := spinMean_zero_field J.J o
  rw [← h0]
  exact spinMean_mono J.J J.nonneg (fun v => by split_ifs <;> linarith) o

/-- Finite-union subadditivity of `J.condMeanOnConst · true (σ_o)`. -/
theorem dss_condMeanOnConst_biUnion_le {V ι : Type} [Fintype V] [DecidableEq V] [DecidableEq ι]
    (J : FiniteGraph V) (s : Finset ι) (P : ι → Finset V) (o : V) :
    J.condMeanOnConst (s.biUnion P) true (fun σ => spin (σ o)) ≤
      ∑ i ∈ s, J.condMeanOnConst (P i) true (fun σ => spin (σ o)) := by
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.biUnion_empty, Finset.sum_empty]
      have h0 : J.condMeanOnConst ∅ true (fun σ => spin (σ o)) = spinMean J.J (fun _ => 0) o := by
        unfold FiniteGraph.condMeanOnConst spinMean gibbsMean partitionFn
        simp; rfl
      rw [h0, spinMean_zero_field]
  | insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      exact (dss_condMeanOnConst_union_le J (P a) (s.biUnion P) o).trans (add_le_add le_rfl ih)

/-- Monotonicity of `J.condMeanOnConst A true (σ_o)` in the graph `J ≤ F` and pinned set `A ⊆ B`. -/
theorem fg_condMeanOnConst_mono {V : Type} [Fintype V] [DecidableEq V]
    {J F : FiniteGraph V} (hJF : J.IsSubgraph F) {A B : Finset V} (hAB : A ⊆ B) (o : V) :
    J.condMeanOnConst A true (fun σ => spin (σ o)) ≤
      F.condMeanOnConst B true (fun σ => spin (σ o)) := by
  have h1 := tendsto_gibbsMean_pin_field J (fun _ => 0) A (fun σ => spin (σ o))
  have h2 := tendsto_gibbsMean_pin_field F (fun _ => 0) B (fun σ => spin (σ o))
  rw [condMeanFieldOnConst_zero_eq] at h1 h2
  refine le_of_tendsto_of_tendsto h1 h2 (Filter.eventually_atTop.mpr ⟨0, fun M hM => ?_⟩)
  have hrew : (fun σ : V → Bool => spin (σ o)) = spinProd (Pi.single o 1) := by
    funext σ; rw [spinProd_single]
  change gibbsMean J.J (fun v => (0 : ℝ) + if v ∈ A then M else 0) (fun σ => spin (σ o)) ≤
    gibbsMean F.J (fun v => (0 : ℝ) + if v ∈ B then M else 0) (fun σ => spin (σ o))
  rw [hrew]
  exact gibbsMean_spinProd_mono J.J F.J J.nonneg hJF
    (fun v => (0 : ℝ) + if v ∈ A then M else 0)
    (fun v => (0 : ℝ) + if v ∈ B then M else 0)
    (fun v => by split_ifs <;> linarith)
    (fun v => by by_cases hA : v ∈ A; simp [hA, hAB hA]; by_cases hB : v ∈ B <;> simp [hA, hB, hM])
    (Pi.single o 1)

/-- Singleton `+`-pin equals the zero-field pair correlation:
`J.condMeanOnConst {v} true (fun σ => spin (σ o)) = J.pair v o`. -/
lemma fg_condMeanOnConst_singleton {V : Type*} [Fintype V] [DecidableEq V]
    (J : FiniteGraph V) (v o : V) :
    J.condMeanOnConst {v} true (fun σ => spin (σ o)) = J.pair v o := by
  unfold FiniteGraph.condMeanOnConst FiniteGraph.pair FiniteGraph.expect gibbsMean partitionFn
  have hcond : ∀ σ : V → Bool, (∀ u ∈ ({v} : Finset V), σ u = true) ↔ σ v = true := fun σ => by simp
  simp_rw [hcond]
  have hflip : Function.Involutive (fun (σ : V → Bool) u => !σ u) := fun σ => by funext u; simp
  have hwt_flip : ∀ σ : V → Bool, weight J.J 0 (fun u => !σ u) = weight J.J 0 σ := fun σ => by
    have h := weight_flip J.J (fun _ : V => (0 : ℝ)) σ
    have h0 : (fun _ : V => -(0 : ℝ)) = (0 : V → ℝ) := funext fun _ => by norm_num
    rwa [h0] at h
  have hnum_split : ∑ σ : V → Bool, weight J.J (fun _ => 0) σ * (spin (σ v) * spin (σ o)) =
      2 * ∑ σ : V → Bool, if σ v = true then weight J.J 0 σ * spin (σ o) else 0 := by
    have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun σ : V → Bool => σ v = true)
      (fun σ => weight J.J 0 σ * (spin (σ v) * spin (σ o)))).symm
    change ∑ σ : V → Bool, weight J.J 0 σ * (spin (σ v) * spin (σ o)) = _
    rw [hpart]
    have hpos_s : ∑ σ ∈ Finset.univ.filter (fun σ : V → Bool => σ v = true),
        weight J.J 0 σ * (spin (σ v) * spin (σ o)) =
        ∑ σ : V → Bool, if σ v = true then weight J.J 0 σ * spin (σ o) else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun σ _ => by
        by_cases h : σ v = true
        · simp [h, spin]
        · simp [h]
    have hneg_s : ∑ σ ∈ Finset.univ.filter (fun σ : V → Bool => ¬ σ v = true),
        weight J.J 0 σ * (spin (σ v) * spin (σ o)) =
        ∑ σ : V → Bool, if σ v = true then weight J.J 0 σ * spin (σ o) else 0 := by
      rw [Finset.sum_filter, ← Equiv.sum_comp hflip.toPerm]
      refine Finset.sum_congr rfl fun σ _ => ?_
      change (if ¬ (!σ v) = true then weight J.J 0 (fun u => !σ u) * (spin (!σ v) * spin (!σ o)) else 0) = _
      rw [hwt_flip σ, spin_not, spin_not]
      by_cases h : σ v = true
      · cases σ o <;> simp [h, spin]
      · simp [h]
    rw [hpos_s, hneg_s]; ring
  have hden_split : ∑ σ : V → Bool, weight J.J (fun _ => 0) σ =
      2 * ∑ σ : V → Bool, if σ v = true then weight J.J 0 σ else 0 := by
    have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun σ : V → Bool => σ v = true)
      (fun σ => weight J.J 0 σ)).symm
    change ∑ σ : V → Bool, weight J.J 0 σ = _
    rw [hpart, Finset.sum_filter, Finset.sum_filter]
    have hneg_d : (∑ σ : V → Bool, if ¬ σ v = true then weight J.J 0 σ else 0) =
        ∑ σ : V → Bool, if σ v = true then weight J.J 0 σ else 0 := by
      rw [← Equiv.sum_comp hflip.toPerm]
      refine Finset.sum_congr rfl fun σ _ => ?_
      change (if ¬ (!σ v) = true then weight J.J 0 (fun u => !σ u) else 0) = _
      rw [hwt_flip σ]
      cases σ v <;> simp
    rw [hneg_d]; ring
  rw [hnum_split, hden_split, mul_div_mul_left _ _ two_ne_zero]

/-! ### 3. Vertex-Cutset Separation Lemmas -/

/-- If `C ⊆ V` has `u ∈ C`, `w ∉ C`, and no edge of `J` connects `C \ D` to `V \ C`,
then `(J.deleteVertices D).pair u w = 0`. -/
theorem fg_pairDeleted_eq_zero_of_sep {V : Type*} [Fintype V] [DecidableEq V]
    (J : FiniteGraph V) (C D : Finset V) (u w : V)
    (hu : u ∈ C) (hw : w ∉ C) (huD : u ∉ D) (hwD : w ∉ D)
    (hsep : ∀ a ∈ C, a ∉ D → ∀ b, b ∉ C → J.J a b = 0) :
    (J.deleteVertices D).pair u w = 0 := by
  let J' := J.deleteVertices D
  have hcross : ∀ a b : V, (a ∈ C ↔ b ∉ C) → J'.J a b = 0 := by
    intro a b hab
    dsimp [J', FiniteGraph.deleteVertices]
    split_ifs with hD
    · rfl
    · push Not at hD
      by_cases ha : a ∈ C
      · exact hsep a ha hD.1 b (hab.mp ha)
      · rw [J.symm]
        have hb : b ∈ C := by by_contra hnb; exact ha (hab.mpr hnb)
        exact hsep b hb hD.2 a ha
  -- Flip all spins in `C`: preserves `weight J'.J 0 σ` and negates `spin (σ u) * spin (σ w)`!
  let flipC : (V → Bool) → (V → Bool) := fun σ v => if v ∈ C then !σ v else σ v
  have hflipC_inv : Function.Involutive flipC := fun σ => by
    funext v; dsimp [flipC]; split_ifs <;> simp
  have hwt_flipC : ∀ σ : V → Bool, weight J'.J (fun _ => 0) (flipC σ) = weight J'.J (fun _ => 0) σ := by
    intro σ; unfold weight interaction; congr 1
    simp only [zero_mul, Finset.sum_const_zero, add_zero]; congr 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases ha : a ∈ C <;> by_cases hb : b ∈ C
    · simp only [flipC, ha, hb, ↓reduceIte, spin_not]; ring
    · rw [hcross a b (by simp [ha, hb]), zero_mul, zero_mul]
    · rw [hcross a b (by simp [ha, hb]), zero_mul, zero_mul]
    · simp only [flipC, ha, hb, ↓reduceIte]
  unfold FiniteGraph.pair FiniteGraph.expect gibbsMean
  set num := ∑ σ : V → Bool, weight J'.J (fun _ => 0) σ * (spin (σ u) * spin (σ w))
  suffices h0 : num = -num by
    have : num = 0 := by linarith
    rw [this, zero_div]
  conv_lhs => rw [show num = ∑ σ : V → Bool, weight J'.J (fun _ => 0) σ * (spin (σ u) * spin (σ w)) from rfl]
  rw [← Equiv.sum_comp hflipC_inv.toPerm]
  simp only [Function.Involutive.coe_toPerm]
  rw [show -num = ∑ σ : V → Bool, -(weight J'.J (fun _ => 0) σ * (spin (σ u) * spin (σ w))) from by
    dsimp [num]; rw [Finset.sum_neg_distrib]]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [hwt_flipC σ]
  simp only [flipC, hu, hw, ↓reduceIte, spin_not]; ring

/-- If `D` separates `P_set ⊆ C` from `j ∉ C` in `J` (no edge of `J` from `C \ D` to `V \ C`),
then `J.condMeanOnConst P_set true (σ_j) ≤ J.condMeanOnConst D true (σ_j)`. -/
theorem fg_condMeanOnConst_sep_le {V : Type} [Fintype V] [DecidableEq V]
    (J : FiniteGraph V) (C D P_set : Finset V) (j : V)
    (hPC : P_set ⊆ C) (hj : j ∉ C)
    (hsep : ∀ a ∈ C, a ∉ D → ∀ b, b ∉ C → J.J a b = 0) :
    J.condMeanOnConst P_set true (fun σ => spin (σ j)) ≤
      J.condMeanOnConst D true (fun σ => spin (σ j)) := by
  -- Conditioning on `P_set = +` AND `D = +` is `≥` conditioning on `P_set = +` alone (Griffiths II),
  -- and given `D = +`, `C \ D` decouples from `V \ C` (so `P_set` drops out)!
  have hmono : J.condMeanOnConst P_set true (fun σ => spin (σ j)) ≤
      J.condMeanOnConst (P_set ∪ D) true (fun σ => spin (σ j)) :=
    fg_condMeanOnConst_mono (fun _ _ => le_rfl) Finset.subset_union_left j
  refine hmono.trans (le_of_eq ?_)
  -- Show `J.condMeanOnConst (P_set ∪ D) true (σ_j) = J.condMeanOnConst D true (σ_j)` by factoring
  -- `V` into `C \ D` (inside) and `(C \ D)ᶜ` (outside, containing `D` and `j`)!
  let p_in : V → Prop := fun v => v ∈ C ∧ v ∉ D
  let eqv : ({v : V // p_in v} → Bool) × ({v : V // ¬ p_in v} → Bool) ≃ (V → Bool) :=
    (Equiv.piEquivPiSubtypeProd p_in (fun _ => Bool)).symm
  have hcross : ∀ (u : {v : V // p_in v}) (w : {v : V // ¬ p_in v}),
      w.1 ∉ D → J.J u.1 w.1 = 0 := fun u w hwD => by
    have hwC : w.1 ∉ C := fun hC => w.2 ⟨hC, hwD⟩
    exact hsep u.1 u.2.1 u.2.2 w.1 hwC
  have hwt_fac : ∀ (ξ : {v : V // p_in v} → Bool) (η : {v : V // ¬ p_in v} → Bool),
      (∀ v ∈ D, eqv (ξ, η) v = true) →
      ∃ (w_in : ({v : V // p_in v} → Bool) → ℝ) (w_out : ({v : V // ¬ p_in v} → Bool) → ℝ),
        (∀ ξ', 0 < w_in ξ') ∧
        (∀ ξ' η', (∀ v ∈ D, eqv (ξ', η') v = true) → weight J.J 0 (eqv (ξ', η')) = w_in ξ' * w_out η') := by
    intro _ _ _
    let w_in : ({v : V // p_in v} → Bool) → ℝ := fun ξ' =>
      Real.exp ((1 / 2 : ℝ) * (∑ u : {v : V // p_in v}, ∑ w : {v : V // p_in v},
        J.J u.1 w.1 * (spin (ξ' u) * spin (ξ' w))) +
        ∑ u : {v : V // p_in v}, ∑ w ∈ Finset.univ.filter (fun w : {v : V // ¬ p_in v} => w.1 ∈ D),
          J.J u.1 w.1 * spin (ξ' u))
    let w_out : ({v : V // ¬ p_in v} → Bool) → ℝ := fun η' =>
      Real.exp ((1 / 2 : ℝ) * ∑ u : {v : V // ¬ p_in v}, ∑ w : {v : V // ¬ p_in v},
        J.J u.1 w.1 * (spin (η' u) * spin (η' w)))
    refine ⟨w_in, w_out, fun _ => Real.exp_pos _, fun ξ' η' hηD => ?_⟩
    dsimp [w_in, w_out]
    rw [← Real.exp_add]
    unfold weight interaction
    congr 1
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    have hsplit : ∀ f : V → ℝ, ∑ v : V, f v =
        (∑ u : {v : V // p_in v}, f u.1) + ∑ u : {v : V // ¬ p_in v}, f u.1 :=
      fun f => (Fintype.sum_subtype_add_sum_subtype p_in f).symm
    have hη_true : ∀ w : {v : V // ¬ p_in v}, w.1 ∈ D → spin (η' w) = 1 := fun w hw => by
      have h1 := hηD w.1 hw
      have h2 : eqv (ξ', η') w.1 = η' w := by simp [eqv, Equiv.piEquivPiSubtypeProd, w.2]
      rw [h2] at h1; rw [h1]; rfl
    have h1 : ∀ u : {v : V // p_in v},
        ∑ w : V, J.J u.1 w * (spin (eqv (ξ', η') u.1) * spin (eqv (ξ', η') w)) =
        (∑ w : {v : V // p_in v}, J.J u.1 w.1 * (spin (ξ' u) * spin (ξ' w))) +
        ∑ w ∈ Finset.univ.filter (fun w : {v : V // ¬ p_in v} => w.1 ∈ D), J.J u.1 w.1 * spin (ξ' u) := fun u => by
      rw [hsplit]; congr 1
      · refine Finset.sum_congr rfl fun w _ => by
          rw [show eqv (ξ', η') u.1 = ξ' u by simp [eqv, Equiv.piEquivPiSubtypeProd, u.2],
              show eqv (ξ', η') w.1 = ξ' w by simp [eqv, Equiv.piEquivPiSubtypeProd, w.2]]
      · rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases hwD : w.1 ∈ D
        · rw [if_pos hwD, show eqv (ξ', η') u.1 = ξ' u by simp [eqv, Equiv.piEquivPiSubtypeProd, u.2],
              show eqv (ξ', η') w.1 = η' w by simp [eqv, Equiv.piEquivPiSubtypeProd, w.2],
              hη_true w hwD, mul_one]
        · rw [if_neg hwD, hcross u w hwD, zero_mul]
    have h2 : ∀ u : {v : V // ¬ p_in v},
        ∑ w : V, J.J u.1 w * (spin (eqv (ξ', η') u.1) * spin (eqv (ξ', η') w)) =
        (∑ w : {v : V // p_in v}, if u.1 ∈ D then J.J w.1 u.1 * spin (ξ' w) else 0) +
        ∑ w : {v : V // ¬ p_in v}, J.J u.1 w.1 * (spin (η' u) * spin (η' w)) := fun u => by
      rw [hsplit]; congr 1
      · refine Finset.sum_congr rfl fun w _ => ?_
        by_cases huD : u.1 ∈ D
        · rw [if_pos huD, show eqv (ξ', η') u.1 = η' u by simp [eqv, Equiv.piEquivPiSubtypeProd, u.2],
              show eqv (ξ', η') w.1 = ξ' w by simp [eqv, Equiv.piEquivPiSubtypeProd, w.2],
              hη_true u huD, one_mul, J.symm u.1 w.1]
        · rw [if_neg huD, J.symm u.1 w.1, hcross w u huD, zero_mul]
      · refine Finset.sum_congr rfl fun w _ => by
          rw [show eqv (ξ', η') u.1 = η' u by simp [eqv, Equiv.piEquivPiSubtypeProd, u.2],
              show eqv (ξ', η') w.1 = η' w by simp [eqv, Equiv.piEquivPiSubtypeProd, w.2]]
    rw [hsplit]
    simp_rw [h1, h2, Finset.sum_add_distrib]
    have hcomm : (∑ u : {v : V // ¬ p_in v}, ∑ w : {v : V // p_in v},
          if u.1 ∈ D then J.J w.1 u.1 * spin (ξ' w) else 0) =
        ∑ w : {v : V // p_in v}, ∑ u ∈ Finset.univ.filter (fun u : {v : V // ¬ p_in v} => u.1 ∈ D),
          J.J w.1 u.1 * spin (ξ' w) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => by rw [Finset.sum_filter]
    rw [hcomm]; ring
  obtain ⟨w_in, w_out, hw_in_pos, hw_fac⟩ := hwt_fac (fun _ => true) (fun _ => true) (fun v _ => by
    simp [eqv, Equiv.piEquivPiSubtypeProd])
  have hj_out : ¬ p_in j := fun h => hj h.1
  have hcond_D : ∀ ξ η, (∀ v ∈ D, eqv (ξ, η) v = true) ↔ (∀ u : {v : V // ¬ p_in v}, u.1 ∈ D → η u = true) := by
    intro ξ η; constructor
    · intro h u hu
      have := h u.1 hu
      rwa [show eqv (ξ, η) u.1 = η u by simp [eqv, Equiv.piEquivPiSubtypeProd, u.2]] at this
    · intro h v hv
      have hv_out : ¬ p_in v := fun hp => hp.2 hv
      rw [show eqv (ξ, η) v = η ⟨v, hv_out⟩ by simp [eqv, Equiv.piEquivPiSubtypeProd, hv_out]]
      exact h ⟨v, hv_out⟩ hv
  have hcond_PD : ∀ ξ η,
      (∀ v ∈ P_set ∪ D, eqv (ξ, η) v = true) ↔
        (∀ u : {v : V // p_in v}, u.1 ∈ P_set → ξ u = true) ∧
        (∀ u : {v : V // ¬ p_in v}, u.1 ∈ D → η u = true) := by
    intro ξ η; constructor
    · intro h; refine ⟨fun u hu => ?_, fun u hu => ?_⟩
      · have := h u.1 (Finset.mem_union_left D hu)
        rwa [show eqv (ξ, η) u.1 = ξ u by simp [eqv, Equiv.piEquivPiSubtypeProd, u.2]] at this
      · have := h u.1 (Finset.mem_union_right P_set hu)
        rwa [show eqv (ξ, η) u.1 = η u by simp [eqv, Equiv.piEquivPiSubtypeProd, u.2]] at this
    · rintro ⟨h1, h2⟩ v hv
      rcases Finset.mem_union.mp hv with hvP | hvD
      · by_cases hD : v ∈ D
        · exact (hcond_D ξ η).mpr h2 v hD
        · have hpin : p_in v := ⟨hPC hvP, hD⟩
          rw [show eqv (ξ, η) v = ξ ⟨v, hpin⟩ by simp [eqv, Equiv.piEquivPiSubtypeProd, hpin]]
          exact h1 ⟨v, hpin⟩ hvP
      · exact (hcond_D ξ η).mpr h2 v hvD
  let Z_in_P : ℝ := ∑ ξ : {v : V // p_in v} → Bool,
    if ∀ u : {v : V // p_in v}, u.1 ∈ P_set → ξ u = true then w_in ξ else 0
  let Z_in_all : ℝ := ∑ ξ : {v : V // p_in v} → Bool, w_in ξ
  let N_out : ℝ := ∑ η : {v : V // ¬ p_in v} → Bool,
    if ∀ u : {v : V // ¬ p_in v}, u.1 ∈ D → η u = true then w_out η * spin (η ⟨j, hj_out⟩) else 0
  let Z_out : ℝ := ∑ η : {v : V // ¬ p_in v} → Bool,
    if ∀ u : {v : V // ¬ p_in v}, u.1 ∈ D → η u = true then w_out η else 0
  have hZinP_pos : 0 < Z_in_P := by
    refine lt_of_lt_of_le (hw_in_pos (fun _ => true)) ?_
    have hle := Finset.single_le_sum (s := Finset.univ)
      (f := fun ξ : {v : V // p_in v} → Bool =>
        if ∀ u : {v : V // p_in v}, u.1 ∈ P_set → ξ u = true then w_in ξ else 0)
      (fun ξ _ => by split_ifs; exact (hw_in_pos ξ).le; exact le_rfl)
      (Finset.mem_univ (fun _ => true))
    simpa [Z_in_P] using hle
  have hZinAll_pos : 0 < Z_in_all :=
    Finset.sum_pos (fun ξ _ => hw_in_pos ξ) Finset.univ_nonempty
  have hfac_PD : ∀ (g_out : ({v : V // ¬ p_in v} → Bool) → ℝ),
      (∑ σ : V → Bool, if ∀ v ∈ P_set ∪ D, σ v = true then weight J.J 0 σ * g_out (fun u => σ u.1) else 0) =
      Z_in_P * ∑ η : {v : V // ¬ p_in v} → Bool,
        if ∀ u : {v : V // ¬ p_in v}, u.1 ∈ D → η u = true then w_out η * g_out η else 0 := by
    intro g_out
    rw [← Equiv.sum_comp eqv, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    by_cases hξ : ∀ u : {v : V // p_in v}, u.1 ∈ P_set → ξ u = true
    · rw [if_pos hξ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun η _ => ?_
      simp_rw [hcond_PD]
      by_cases hη : ∀ u : {v : V // ¬ p_in v}, u.1 ∈ D → η u = true
      · rw [if_pos ⟨hξ, hη⟩, if_pos hη, hw_fac ξ η ((hcond_D ξ η).mpr hη)]
        have hgo : (fun u : {v : V // ¬ p_in v} => eqv (ξ, η) u.1) = η :=
          funext fun u => by simp [eqv, Equiv.piEquivPiSubtypeProd, u.2]
        rw [hgo]; ring
      · rw [if_neg (fun h => hη h.2), if_neg hη, mul_zero]
    · rw [if_neg hξ, zero_mul]
      refine Finset.sum_eq_zero fun η _ => by simp_rw [hcond_PD]; rw [if_neg (fun h => hξ h.1)]
  have hfac_D : ∀ (g_out : ({v : V // ¬ p_in v} → Bool) → ℝ),
      (∑ σ : V → Bool, if ∀ v ∈ D, σ v = true then weight J.J 0 σ * g_out (fun u => σ u.1) else 0) =
      Z_in_all * ∑ η : {v : V // ¬ p_in v} → Bool,
        if ∀ u : {v : V // ¬ p_in v}, u.1 ∈ D → η u = true then w_out η * g_out η else 0 := by
    intro g_out
    rw [← Equiv.sum_comp eqv, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun η _ => ?_
    simp_rw [hcond_D]
    by_cases hη : ∀ u : {v : V // ¬ p_in v}, u.1 ∈ D → η u = true
    · rw [if_pos hη, if_pos hη, hw_fac ξ η ((hcond_D ξ η).mpr hη)]
      have hgo : (fun u : {v : V // ¬ p_in v} => eqv (ξ, η) u.1) = η :=
        funext fun u => by simp [eqv, Equiv.piEquivPiSubtypeProd, u.2]
      rw [hgo]; ring
    · rw [if_neg hη, if_neg hη, mul_zero]
  unfold FiniteGraph.condMeanOnConst
  have hPD_num := hfac_PD (fun η => spin (η ⟨j, hj_out⟩))
  have hPD_den := hfac_PD (fun _ => 1)
  have hD_num := hfac_D (fun η => spin (η ⟨j, hj_out⟩))
  have hD_den := hfac_D (fun _ => 1)
  simp only [mul_one] at hPD_den hD_den
  rw [hPD_num, hPD_den, hD_num, hD_den,
      mul_div_mul_left _ _ hZinP_pos.ne', mul_div_mul_left _ _ hZinAll_pos.ne']

/-! ### 4. Auxiliary-Ghost Confinement Lemma (`lem_rj_confine`, `LowTemp` Lemma A.7) -/

/-- Auxiliary graph `J_M` on `V ⊕ Unit` attaching ghost `Sum.inr ()` to `P_sub` with coupling `M ≥ 0`. -/
noncomputable def attachGhostGraph {V : Type*} [Fintype V] [DecidableEq V]
    (J : FiniteGraph V) (P_sub : Finset V) (M : ℝ) (hM : 0 ≤ M) :
    FiniteGraph (V ⊕ Unit) where
  J a b := match a, b with
    | Sum.inl u, Sum.inl v => J.J u v
    | Sum.inl u, Sum.inr () => if u ∈ P_sub then M else 0
    | Sum.inr (), Sum.inl v => if v ∈ P_sub then M else 0
    | Sum.inr (), Sum.inr () => 0
  symm a b := by
    cases a <;> cases b <;> simp [J.symm]
  nonneg a b := by
    cases a <;> cases b
    · exact J.nonneg _ _
    · dsimp; split_ifs; exact hM; exact le_rfl
    · dsimp; split_ifs; exact hM; exact le_rfl
    · exact le_rfl
  diag a := by
    cases a <;> simp [J.diag]

/-- As `M → +∞`, pair correlations in `attachGhostGraph J P_sub M` converge to `+`-pinned expectations. -/
private lemma tendsto_attachGhost_pairs {V : Type} [Fintype V] [DecidableEq V]
    (J : FiniteGraph V) (P_sub : Finset V) :
    (∀ x y : V, Tendsto (fun M : ℝ =>
        (attachGhostGraph J P_sub (max M 0) (le_max_right M 0)).pair (Sum.inl x) (Sum.inl y))
      atTop (𝓝 (J.condMeanOnConst P_sub true (fun σ => spin (σ x) * spin (σ y))))) ∧
    (∀ x : V, Tendsto (fun M : ℝ =>
        (attachGhostGraph J P_sub (max M 0) (le_max_right M 0)).pair (Sum.inr ()) (Sum.inl x))
      atTop (𝓝 (J.condMeanOnConst P_sub true (fun σ => spin (σ x))))) := by
  have heq_pin : ∀ (M : ℝ) (f : (V → Bool) → ℝ)
      (g_ext : (V ⊕ Unit → Bool) → ℝ)
      (hg_pos : ∀ σ : V → Bool, g_ext (Sum.elim σ (fun _ => true)) = f σ)
      (hg_neg : ∀ σ : V → Bool, g_ext (Sum.elim σ (fun _ => false)) = f (fun v => !σ v)),
      (attachGhostGraph J P_sub (max M 0) (le_max_right M 0)).expect g_ext =
        gibbsMean J.J (fun v => (0 : ℝ) + if v ∈ P_sub then max M 0 else 0) f := by
    intro M f g_ext hg_pos hg_neg
    let JM := attachGhostGraph J P_sub (max M 0) (le_max_right M 0)
    let eqv : (V → Bool) × Bool ≃ (V ⊕ Unit → Bool) :=
      { toFun := fun p => Sum.elim p.1 (fun _ => p.2)
        invFun := fun τ => (fun v => τ (Sum.inl v), τ (Sum.inr ()))
        left_inv := fun ⟨σ, b⟩ => rfl
        right_inv := fun τ => by funext x; cases x <;> rfl }
    have hwt_b : ∀ (σ : V → Bool) (b : Bool),
        weight JM.J (fun _ => 0) (eqv (σ, b)) =
          weight J.J (fun v => if v ∈ P_sub then max M 0 * spin b else 0) σ := by
      intro σ b; unfold weight interaction; congr 1
      simp only [zero_mul, Finset.sum_const_zero, add_zero]
      simp only [Fintype.sum_sum_type, Fintype.sum_unique]
      have hdiag0 : JM.J (Sum.inr ()) (Sum.inr ()) = 0 := rfl
      simp only [eqv, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, hdiag0, zero_mul, add_zero]
      have h1 : ∀ u : V, JM.J (Sum.inl u) (Sum.inr ()) * (spin (σ u) * spin b) =
          (if u ∈ P_sub then max M 0 * spin b else 0) * spin (σ u) := fun u => by
        dsimp [JM, attachGhostGraph]; split_ifs <;> ring
      have h2 : ∀ v : V, JM.J (Sum.inr ()) (Sum.inl v) * (spin b * spin (σ v)) =
          (if v ∈ P_sub then max M 0 * spin b else 0) * spin (σ v) := fun v => by
        dsimp [JM, attachGhostGraph]; split_ifs <;> ring
      have hJeq : ∀ u v : V, JM.J (Sum.inl u) (Sum.inl v) = J.J u v := fun _ _ => rfl
      simp_rw [h1, h2, hJeq, Finset.sum_add_distrib]
      ring
    have hflip_wt : ∀ σ : V → Bool,
        weight J.J (fun v => if v ∈ P_sub then max M 0 * spin false else 0) σ =
          weight J.J (fun v => if v ∈ P_sub then max M 0 else 0) (fun v => !σ v) := fun σ => by
      have h := weight_flip J.J (fun v => if v ∈ P_sub then max M 0 else 0) (fun v => !σ v)
      have hbb : (fun v => !(!σ v)) = σ := funext fun v => Bool.not_not _
      rw [hbb] at h
      rw [← h]; congr 1; funext v; split_ifs <;> simp [spin]
    have hsum_eq : ∀ (h_fn : (V ⊕ Unit → Bool) → ℝ) (h0 : (V → Bool) → ℝ),
        (∀ σ, h_fn (eqv (σ, true)) = h0 σ) →
        (∀ σ, h_fn (eqv (σ, false)) = h0 (fun v => !σ v)) →
        ∑ τ : V ⊕ Unit → Bool, weight JM.J (fun _ => 0) τ * h_fn τ =
          2 * ∑ σ : V → Bool, weight J.J (fun v => if v ∈ P_sub then max M 0 else 0) σ * h0 σ := by
      intro h_fn h0 hp hn
      rw [← Equiv.sum_comp eqv, Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, hwt_b, hp, hn]
      rw [Finset.sum_add_distrib]
      have ht : ∑ σ : V → Bool, weight J.J (fun v => if v ∈ P_sub then max M 0 * spin true else 0) σ * h0 σ =
          ∑ σ : V → Bool, weight J.J (fun v => if v ∈ P_sub then max M 0 else 0) σ * h0 σ :=
        Finset.sum_congr rfl fun σ _ => by
          congr 2; funext v; split_ifs <;> simp [spin]
      have hf : ∑ σ : V → Bool, weight J.J (fun v => if v ∈ P_sub then max M 0 * spin false else 0) σ *
            h0 (fun v => !σ v) =
          ∑ σ : V → Bool, weight J.J (fun v => if v ∈ P_sub then max M 0 else 0) σ * h0 σ := by
        have hinv : Function.Involutive (fun (σ : V → Bool) v => !σ v) := fun σ => by funext v; simp
        rw [← Equiv.sum_comp hinv.toPerm]
        refine Finset.sum_congr rfl fun σ _ => ?_
        simp only [Function.Involutive.coe_toPerm]
        rw [hflip_wt]
        have hbb : (fun v => !(!σ v)) = σ := funext fun v => Bool.not_not _
        rw [hbb]
      rw [ht, hf]; ring
    unfold FiniteGraph.expect gibbsMean partitionFn
    have hnum := hsum_eq g_ext f hg_pos hg_neg
    have hden := hsum_eq (fun _ => 1) (fun _ => 1) (fun _ => rfl) (fun _ => rfl)
    simp only [mul_one] at hden
    rw [hnum, hden, mul_div_mul_left _ _ two_ne_zero]
    have h0 : (fun v : V => (0 : ℝ) + if v ∈ P_sub then max M 0 else 0) =
        (fun v : V => if v ∈ P_sub then max M 0 else 0) := funext fun v => zero_add _
    rw [h0]
  have hmax : Tendsto (fun M : ℝ => max M 0) atTop atTop :=
    tendsto_atTop_mono (fun M => le_max_left M 0) tendsto_id
  constructor
  · intro x y
    have heq : ∀ M : ℝ, (attachGhostGraph J P_sub (max M 0) (le_max_right M 0)).pair (Sum.inl x) (Sum.inl y) =
        gibbsMean J.J (fun v => (0 : ℝ) + if v ∈ P_sub then max M 0 else 0) (fun σ => spin (σ x) * spin (σ y)) := by
      intro M
      exact heq_pin M (fun σ => spin (σ x) * spin (σ y))
        (fun τ => spin (τ (Sum.inl x)) * spin (τ (Sum.inl y)))
        (fun _ => rfl) (fun σ => by simp [spin_not])
    simp_rw [heq]
    have h := (tendsto_gibbsMean_pin_field J (fun _ => 0) P_sub (fun σ => spin (σ x) * spin (σ y))).comp hmax
    rwa [condMeanFieldOnConst_zero_eq] at h
  · intro x
    have heq : ∀ M : ℝ, (attachGhostGraph J P_sub (max M 0) (le_max_right M 0)).pair (Sum.inr ()) (Sum.inl x) =
        gibbsMean J.J (fun v => (0 : ℝ) + if v ∈ P_sub then max M 0 else 0) (fun σ => spin (σ x)) := by
      intro M
      exact heq_pin M (fun σ => spin (σ x))
        (fun τ => spin (τ (Sum.inr ())) * spin (τ (Sum.inl x)))
        (fun σ => by simp only [Sum.elim_inr, Sum.elim_inl]; cases σ x <;> simp [spin])
        (fun σ => by simp only [Sum.elim_inr, Sum.elim_inl]; cases σ x <;> simp [spin])
    simp_rw [heq]
    have h := (tendsto_gibbsMean_pin_field J (fun _ => 0) P_sub (fun σ => spin (σ x))).comp hmax
    rwa [condMeanFieldOnConst_zero_eq] at h

/-- Monotonicity of pair correlations when attaching a ghost spin: `J.pair x y ≤ (attachGhostGraph J P_sub M).pair (inl x) (inl y)`. -/
private lemma fg_pair_le_attachGhost {V : Type} [Fintype V] [DecidableEq V]
    (J : FiniteGraph V) (P_sub : Finset V) (M : ℝ) (hM : 0 ≤ M) (x y : V) :
    J.pair x y ≤ (attachGhostGraph J P_sub M hM).pair (Sum.inl x) (Sum.inl y) := by
  let J0 := attachGhostGraph J P_sub 0 le_rfl
  let JM := attachGhostGraph J P_sub M hM
  have hsub : J0.IsSubgraph JM := by
    intro a b; cases a <;> cases b
    · exact le_rfl
    · dsimp [J0, JM, attachGhostGraph]; split_ifs <;> linarith
    · dsimp [J0, JM, attachGhostGraph]; split_ifs <;> linarith
    · exact le_rfl
  have hmono := fg_pair_mono hsub (Sum.inl x) (Sum.inl y)
  -- Show `J0.pair (inl x) (inl y) = J.pair x y` (decoupled ghost spin)
  have h0eq : J0.pair (Sum.inl x) (Sum.inl y) = J.pair x y := by
    let eqv : (V → Bool) × Bool ≃ (V ⊕ Unit → Bool) :=
      { toFun := fun p => Sum.elim p.1 (fun _ => p.2)
        invFun := fun τ => (fun v => τ (Sum.inl v), τ (Sum.inr ()))
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun τ => by funext a; cases a <;> rfl }
    have hwt0 : ∀ σ b, weight J0.J (fun _ => 0) (eqv (σ, b)) = weight J.J (fun _ => 0) σ := by
      intro σ b; unfold weight interaction; congr 1
      simp only [zero_mul, Finset.sum_const_zero, add_zero]; congr 1
      simp only [Fintype.sum_sum_type, Fintype.sum_unique]
      simp [J0, attachGhostGraph, eqv]
    unfold FiniteGraph.pair FiniteGraph.expect gibbsMean partitionFn
    rw [← Equiv.sum_comp eqv, ← Equiv.sum_comp eqv, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, hwt0]
    simp only [eqv, Equiv.coe_fn_mk, Sum.elim_inl]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← two_mul, ← two_mul,
        mul_div_mul_left _ _ two_ne_zero]
  exact h0eq.symm.le.trans hmono

/-- **Auxiliary-ghost confinement (`lem_rj_confine`, `LowTemp` Lemma A.7):**
If `D` separates `P_sub ⊆ C` from `j ∉ C` in `J` (`P_sub ∩ D = ∅`, `j ∉ D`),
`M₀ ≥ 0` bounds `J.condMeanOnConst P_sub true (σ_a) ≤ M₀` for all `a ∈ D`, and
`2 * M₀² * recEnergy J D ^ 2 ≤ 1 / 2`, then
`J.condMeanOnConst P_sub true (σ_j) ≤ 4 * M₀ * recEnergy J D * posPred J D j`. -/
theorem lem_rj_confine {V : Type} [Fintype V] [DecidableEq V]
    (hPosPred : HuangPositivePrediction)
    (J : FiniteGraph V) (C D P_sub : Finset V) (j : V) {M₀ : ℝ}
    (hM₀_nn : 0 ≤ M₀)
    (hPC : P_sub ⊆ C) (hPD : Disjoint P_sub D) (hjC : j ∉ C) (hjD : j ∉ D)
    (hsep : ∀ a ∈ C, a ∉ D → ∀ b, b ∉ C → J.J a b = 0)
    (hM₀ : ∀ a ∈ D, J.condMeanOnConst P_sub true (fun σ => spin (σ a)) ≤ M₀)
    (hsmall : 2 * M₀ ^ 2 * recEnergy J D ^ 2 ≤ 1 / 2) :
    J.condMeanOnConst P_sub true (fun σ => spin (σ j)) ≤
      4 * M₀ * recEnergy J D * posPred J D j := by
  let m_j : ℝ := J.condMeanOnConst P_sub true (fun σ => spin (σ j))
  have hmj_nn : 0 ≤ m_j := fg_condMeanOnConst_nonneg J P_sub j
  let D_emb : Finset (V ⊕ Unit) := D.map ⟨Sum.inl, Sum.inl_injective⟩
  let C_emb : Finset (V ⊕ Unit) := insert (Sum.inr ()) (C.map ⟨Sum.inl, Sum.inl_injective⟩)
  -- For every `M ≥ 0`, `D_emb` separates `Sum.inr ()` from `Sum.inl j` in `JM`
  have hdel0 : ∀ (M : ℝ),
      ((attachGhostGraph J P_sub (max M 0) (le_max_right M 0)).deleteVertices D_emb).pair
        (Sum.inr ()) (Sum.inl j) = 0 := by
    intro M
    refine fg_pairDeleted_eq_zero_of_sep _ C_emb D_emb (Sum.inr ()) (Sum.inl j)
      (Finset.mem_insert_self _ _)
      (by simp [C_emb, hjC])
      (by simp [D_emb])
      (by simp [D_emb, hjD]) ?_
    intro a ha haD b hb
    cases a with
    | inr u =>
        cases b with
        | inr _ => exact (hb (Finset.mem_insert_self _ _)).elim
        | inl v =>
            dsimp [attachGhostGraph]
            have hvC : v ∉ C := fun h => hb (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨v, h, rfl⟩))
            have hvP : v ∉ P_sub := fun h => hvC (hPC h)
            simp [hvP]
    | inl u =>
        have huC : u ∈ C := by
          rcases Finset.mem_insert.mp ha with h | h
          · exact absurd h (by simp)
          · simpa using h
        have huD : u ∉ D := fun h => haD (Finset.mem_map.mpr ⟨u, h, rfl⟩)
        cases b with
        | inr _ => exact (hb (Finset.mem_insert_self _ _)).elim
        | inl v =>
            have hvC : v ∉ C := fun h => hb (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨v, h, rfl⟩))
            exact hsep u huC huD v hvC
  -- Define finite-set convergence errors `δ_M, η_M → 0`
  let δ_fn : ℝ → ℝ := fun M =>
    ∑ a ∈ D, |(attachGhostGraph J P_sub (max M 0) (le_max_right M 0)).pair (Sum.inl j) (Sum.inl a) -
      J.condMeanOnConst P_sub true (fun σ => spin (σ j) * spin (σ a))|
  let η_fn : ℝ → ℝ := fun M =>
    ∑ a ∈ D, |(attachGhostGraph J P_sub (max M 0) (le_max_right M 0)).pair (Sum.inr ()) (Sum.inl a) -
      J.condMeanOnConst P_sub true (fun σ => spin (σ a))|
  have hδ_nn : ∀ M, 0 ≤ δ_fn M := fun M => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hη_nn : ∀ M, 0 ≤ η_fn M := fun M => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hlim := tendsto_attachGhost_pairs J P_sub
  have hδ_t : Tendsto δ_fn atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑ _a ∈ D, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_finset_sum D fun a _ => ?_
    simpa [sub_self, abs_zero] using
      ((hlim.1 j a).sub (tendsto_const_nhds (x := J.condMeanOnConst P_sub true (fun σ => spin (σ j) * spin (σ a))))).abs
  have hη_t : Tendsto η_fn atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑ _a ∈ D, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_finset_sum D fun a _ => ?_
    simpa [sub_self, abs_zero] using
      ((hlim.2 a).sub (tendsto_const_nhds (x := J.condMeanOnConst P_sub true (fun σ => spin (σ a))))).abs
  -- For EVERY `M : ℝ`, bound `posPred JM D_emb (inr ())` and `posPred JM D_emb (inl j)`
  have hstep : ∀ M : ℝ,
      (attachGhostGraph J P_sub (max M 0) (le_max_right M 0)).pair (Sum.inr ()) (Sum.inl j) ≤
        2 * ((M₀ + η_fn M) * recEnergy J D) *
          (posPred J D j + (m_j * M₀ + δ_fn M) * recEnergy J D) := by
    intro M
    let JM := attachGhostGraph J P_sub (max M 0) (le_max_right M 0)
    have hpp := hPosPred JM D_emb (Sum.inr ()) (Sum.inl j)
    rw [hdel0 M, sub_zero] at hpp
    -- Bound `posPred JM D_emb (inr ())`
    have hp_g : posPred JM D_emb (Sum.inr ()) ≤ (M₀ + η_fn M) * recEnergy J D := by
      refine posPred_le_of_bound JM D_emb (Sum.inr ()) (mul_nonneg (by linarith [hη_nn M]) (recEnergy_nonneg J D)) ?_
      intro π hπ_nn hπ_supp hπ_sum hπ_pos
      let π_V : V → ℝ := fun v => π (Sum.inl v)
      have hπV_nn : ∀ v, 0 ≤ π_V v := fun v => hπ_nn (Sum.inl v)
      have hπV_supp : ∀ v, v ∉ D → π_V v = 0 := fun v hv =>
        hπ_supp (Sum.inl v) (by simp [D_emb, hv])
      have hπV_sum : ∑ v ∈ D, π_V v = 1 := by
        simpa [D_emb, π_V] using hπ_sum
      have hpm_le : J.pairMeasure π_V π_V ≤ JM.pairMeasure π π := by
        unfold FiniteGraph.pairMeasure
        simp only [Fintype.sum_sum_type, Fintype.sum_unique]
        have hπ_inr : π (Sum.inr ()) = 0 := hπ_supp (Sum.inr ()) (by simp [D_emb])
        simp only [hπ_inr, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
        exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
          mul_le_mul_of_nonneg_left (fg_pair_le_attachGhost J P_sub _ _ a b)
            (mul_nonneg (hπV_nn a) (hπV_nn b))
      have hJ_pos : 0 < J.pairMeasure π_V π_V := by
        -- `π_V` is nonzero on `D` (sums to 1), and `J.pairMeasure π_V π_V > 0`
        have hex : ∃ v ∈ D, 0 < π_V v := by
          by_contra h; push Not at h
          have h0 : ∑ v ∈ D, π_V v = 0 := Finset.sum_eq_zero fun v hv => le_antisymm (h v hv) (hπV_nn v)
          linarith
        obtain ⟨v₀, _, hv₀⟩ := hex
        rw [fg_pairMeasure_eq_expect_sq]
        unfold FiniteGraph.expect gibbsMean
        refine div_pos ?_ (partitionFn_pos J.J (fun _ => 0))
        refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun σ _ => mul_nonneg (weight_pos _ _ σ).le (sq_nonneg _))
          (Finset.mem_univ (fun _ => true)))
        have hsum_pos : 0 < ∑ v : V, π_V v * spin true := by
          simp only [spin, ↓reduceIte, mul_one]
          rw [← Finset.sum_subset (Finset.subset_univ D) (fun v _ hv => hπV_supp v hv), hπV_sum]
          exact zero_lt_one
        exact mul_pos (weight_pos _ _ _) (sq_pos_of_pos hsum_pos)
      have hnum : JM.pairMeasure (fun w => if w = Sum.inr () then 1 else 0) π ≤ M₀ + η_fn M := by
        unfold FiniteGraph.pairMeasure
        rw [Finset.sum_eq_single (Sum.inr ()) (fun a _ ha => by simp [ha]) (fun h => absurd (Finset.mem_univ _) h)]
        simp only [Fintype.sum_sum_type, Fintype.sum_unique]
        have hπ_inr : π (Sum.inr ()) = 0 := hπ_supp (Sum.inr ()) (by simp [D_emb])
        simp only [↓reduceIte, one_mul, hπ_inr, zero_mul, add_zero]
        change (∑ v : V, π_V v * JM.pair (Sum.inr ()) (Sum.inl v)) ≤ M₀ + η_fn M
        rw [← Finset.sum_subset (Finset.subset_univ D) (fun v _ hv => by rw [hπV_supp v hv, zero_mul])]
        calc ∑ v ∈ D, π_V v * JM.pair (Sum.inr ()) (Sum.inl v)
            ≤ ∑ v ∈ D, π_V v * (M₀ + η_fn M) := by
              refine Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left ?_ (hπV_nn v)
              have h1 := (abs_le.mp (show |JM.pair (Sum.inr ()) (Sum.inl v) -
                  J.condMeanOnConst P_sub true (fun σ => spin (σ v))| ≤ η_fn M from
                Finset.single_le_sum (f := fun a => |JM.pair (Sum.inr ()) (Sum.inl a) -
                  J.condMeanOnConst P_sub true (fun σ => spin (σ a))|) (fun a _ => abs_nonneg _) hv)).2
              linarith [hM₀ v hv]
          _ = M₀ + η_fn M := by rw [← Finset.sum_mul, hπV_sum, one_mul]
      have hrec : 1 ≤ recEnergy J D * √(J.pairMeasure π_V π_V) := by
        simpa [hπV_sum] using sum_le_recEnergy_mul J D π_V hπV_nn hπV_supp
      have hsqrt_le : √(J.pairMeasure π_V π_V) ≤ √(JM.pairMeasure π π) := Real.sqrt_le_sqrt hpm_le
      calc JM.pairMeasure (fun w => if w = Sum.inr () then 1 else 0) π
          ≤ (M₀ + η_fn M) * 1 := by linarith
        _ ≤ (M₀ + η_fn M) * (recEnergy J D * √(J.pairMeasure π_V π_V)) :=
            mul_le_mul_of_nonneg_left hrec (by linarith [hη_nn M])
        _ ≤ (M₀ + η_fn M) * (recEnergy J D * √(JM.pairMeasure π π)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt_le (recEnergy_nonneg J D))
              (by linarith [hη_nn M])
        _ = (M₀ + η_fn M) * recEnergy J D * √(JM.pairMeasure π π) := by ring
    -- Bound `posPred JM D_emb (inl j)`
    have hp_j : posPred JM D_emb (Sum.inl j) ≤ posPred J D j + (m_j * M₀ + δ_fn M) * recEnergy J D := by
      refine posPred_le_of_bound JM D_emb (Sum.inl j)
        (add_nonneg (posPred_nonneg J D j) (mul_nonneg (by nlinarith [hδ_nn M]) (recEnergy_nonneg J D))) ?_
      intro π hπ_nn hπ_supp hπ_sum hπ_pos
      let π_V : V → ℝ := fun v => π (Sum.inl v)
      have hπV_nn : ∀ v, 0 ≤ π_V v := fun v => hπ_nn (Sum.inl v)
      have hπV_supp : ∀ v, v ∉ D → π_V v = 0 := fun v hv => hπ_supp (Sum.inl v) (by simp [D_emb, hv])
      have hπV_sum : ∑ v ∈ D, π_V v = 1 := by simpa [D_emb, π_V] using hπ_sum
      have hpm_le : J.pairMeasure π_V π_V ≤ JM.pairMeasure π π := by
        unfold FiniteGraph.pairMeasure
        simp only [Fintype.sum_sum_type, Fintype.sum_unique]
        have hπ_inr : π (Sum.inr ()) = 0 := hπ_supp (Sum.inr ()) (by simp [D_emb])
        simp only [hπ_inr, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
        exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
          mul_le_mul_of_nonneg_left (fg_pair_le_attachGhost J P_sub _ _ a b)
            (mul_nonneg (hπV_nn a) (hπV_nn b))
      have hJ_pos : 0 < J.pairMeasure π_V π_V := by
        rw [fg_pairMeasure_eq_expect_sq]; unfold FiniteGraph.expect gibbsMean
        refine div_pos ?_ (partitionFn_pos J.J (fun _ => 0))
        refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun σ _ => mul_nonneg (weight_pos _ _ σ).le (sq_nonneg _))
          (Finset.mem_univ (fun _ => true)))
        have hsum_pos : 0 < ∑ v : V, π_V v * spin true := by
          simp only [spin, ↓reduceIte, mul_one]
          rw [← Finset.sum_subset (Finset.subset_univ D) (fun v _ hv => hπV_supp v hv), hπV_sum]
          exact zero_lt_one
        exact mul_pos (weight_pos _ _ _) (sq_pos_of_pos hsum_pos)
      have hnum : JM.pairMeasure (fun w => if w = Sum.inl j then 1 else 0) π ≤
          J.pairMeasure (fun w => if w = j then 1 else 0) π_V + (m_j * M₀ + δ_fn M) := by
        unfold FiniteGraph.pairMeasure
        rw [Finset.sum_eq_single (Sum.inl j) (fun a _ ha => by simp [ha]) (fun h => absurd (Finset.mem_univ _) h)]
        rw [Finset.sum_eq_single j (fun a _ ha => by simp [ha]) (fun h => absurd (Finset.mem_univ _) h)]
        simp only [Fintype.sum_sum_type, Fintype.sum_unique]
        have hπ_inr : π (Sum.inr ()) = 0 := hπ_supp (Sum.inr ()) (by simp [D_emb])
        simp only [↓reduceIte, one_mul, hπ_inr, zero_mul, add_zero]
        change (∑ v : V, π_V v * JM.pair (Sum.inl j) (Sum.inl v)) ≤
          (∑ v : V, π_V v * J.pair j v) + (m_j * M₀ + δ_fn M)
        rw [← Finset.sum_subset (Finset.subset_univ D) (fun v _ hv => by rw [hπV_supp v hv, zero_mul])]
        rw [← Finset.sum_subset (Finset.subset_univ D) (fun v _ hv => by rw [hπV_supp v hv, zero_mul])]
        calc ∑ v ∈ D, π_V v * JM.pair (Sum.inl j) (Sum.inl v)
            ≤ ∑ v ∈ D, π_V v * (J.pair j v + (m_j * M₀ + δ_fn M)) := by
              refine Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left ?_ (hπV_nn v)
              have h1 := (abs_le.mp (show |JM.pair (Sum.inl j) (Sum.inl v) -
                  J.condMeanOnConst P_sub true (fun σ => spin (σ j) * spin (σ v))| ≤ δ_fn M from
                Finset.single_le_sum (f := fun a => |JM.pair (Sum.inl j) (Sum.inl a) -
                  J.condMeanOnConst P_sub true (fun σ => spin (σ j) * spin (σ a))|) (fun a _ => abs_nonneg _) hv)).2
              have hcov := dss_condCovOnConst_le_pair J P_sub j v
              have hm_mul : m_j * J.condMeanOnConst P_sub true (fun σ => spin (σ v)) ≤ m_j * M₀ :=
                mul_le_mul_of_nonneg_left (hM₀ v hv) hmj_nn
              linarith
          _ = (∑ v ∈ D, π_V v * J.pair j v) + (m_j * M₀ + δ_fn M) := by
              simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hπV_sum, one_mul]
      have hpp_J : J.pairMeasure (fun w => if w = j then 1 else 0) π_V ≤
          posPred J D j * √(J.pairMeasure π_V π_V) :=
        pairMeasure_delta_le_posPred_mul J D j π_V hπV_nn hπV_supp
      have hrec : 1 ≤ recEnergy J D * √(J.pairMeasure π_V π_V) := by
        simpa [hπV_sum] using sum_le_recEnergy_mul J D π_V hπV_nn hπV_supp
      have hsqrt_le : √(J.pairMeasure π_V π_V) ≤ √(JM.pairMeasure π π) := Real.sqrt_le_sqrt hpm_le
      have h2 : m_j * M₀ + δ_fn M ≤ (m_j * M₀ + δ_fn M) * recEnergy J D * √(JM.pairMeasure π π) := by
        calc m_j * M₀ + δ_fn M
            = (m_j * M₀ + δ_fn M) * 1 := (mul_one _).symm
          _ ≤ (m_j * M₀ + δ_fn M) * (recEnergy J D * √(J.pairMeasure π_V π_V)) :=
              mul_le_mul_of_nonneg_left hrec (by nlinarith [hδ_nn M])
          _ ≤ (m_j * M₀ + δ_fn M) * (recEnergy J D * √(JM.pairMeasure π π)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt_le (recEnergy_nonneg J D))
                (by nlinarith [hδ_nn M])
          _ = _ := by ring
      have h1 : J.pairMeasure (fun w => if w = j then 1 else 0) π_V ≤
          posPred J D j * √(JM.pairMeasure π π) :=
        hpp_J.trans (mul_le_mul_of_nonneg_left hsqrt_le (posPred_nonneg J D j))
      linarith
    calc JM.pair (Sum.inr ()) (Sum.inl j)
        ≤ 2 * (posPred JM D_emb (Sum.inr ()) * posPred JM D_emb (Sum.inl j)) := by linarith
      _ ≤ 2 * (((M₀ + η_fn M) * recEnergy J D) *
            (posPred J D j + (m_j * M₀ + δ_fn M) * recEnergy J D)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hp_g hp_j (posPred_nonneg JM D_emb _) (mul_nonneg (by linarith [hη_nn M]) (recEnergy_nonneg J D)))
            zero_le_two
      _ = _ := by ring
  -- Take `M → ∞`
  have hrhs_t : Tendsto (fun M : ℝ => 2 * ((M₀ + η_fn M) * recEnergy J D) *
        (posPred J D j + (m_j * M₀ + δ_fn M) * recEnergy J D))
      atTop (𝓝 (2 * (M₀ * recEnergy J D) * (posPred J D j + (m_j * M₀) * recEnergy J D))) := by
    have h1 : Tendsto (fun M : ℝ => 2 * ((M₀ + η_fn M) * recEnergy J D))
        atTop (𝓝 (2 * ((M₀ + 0) * recEnergy J D))) :=
      (((tendsto_const_nhds (x := M₀)).add hη_t).mul_const (recEnergy J D)).const_mul 2
    have h2 : Tendsto (fun M : ℝ => posPred J D j + (m_j * M₀ + δ_fn M) * recEnergy J D)
        atTop (𝓝 (posPred J D j + (m_j * M₀ + 0) * recEnergy J D)) :=
      (tendsto_const_nhds (x := posPred J D j)).add
        (((tendsto_const_nhds (x := m_j * M₀)).add hδ_t).mul_const (recEnergy J D))
    simpa [add_zero] using h1.mul h2
  have hlim_ineq := le_of_tendsto_of_tendsto (hlim.2 j) hrhs_t (Eventually.of_forall hstep)
  have hquad : 2 * (M₀ * recEnergy J D) * (m_j * M₀ * recEnergy J D) ≤ (1 / 2 : ℝ) * m_j := by
    have heq : 2 * (M₀ * recEnergy J D) * (m_j * M₀ * recEnergy J D) =
        (2 * M₀ ^ 2 * recEnergy J D ^ 2) * m_j := by ring
    rw [heq]; exact mul_le_mul_of_nonneg_right hsmall hmj_nn
  linarith

/-! ### 5. Arbitrary-Exterior Homogeneous-Cube Pin Upper Bound (`dss_wired_pin_bound`) -/

/-- Exact `logOdds` representation of the plus/minus partition-function ratio on a free cube `Λ`
with `D ⊆ Λ` and `B ⊆ Λ` disjoint:
`Z(B=+, D=+) / Z(B=-, D=+) = exp (logOdds(B, D, true) - logOdds(B, D, 1_D))`. -/
private lemma freeBox_ratio_le_exp_logOdds {β : ℝ} (Λ B D : Finset Site)
    (hB : B ⊆ Λ) (hD : D ⊆ Λ) (hdisj : Disjoint B D)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hlog : ∀ τ : Site → Bool, |logOdds (boxLaw β Λ 0 : Measure _) B D τ| ≤ ε) :
    let Zp : ℝ := ∑ σ : Λ → Bool,
      if (∀ x ∈ B, extend Λ σ x = true) ∧ (∀ x ∈ D, extend Λ σ x = true) then
        weight (fun u v : Λ => coupling β u.1 v.1) (fun _ => 0) σ else 0
    let Zm : ℝ := ∑ σ : Λ → Bool,
      if (∀ x ∈ B, extend Λ σ x = false) ∧ (∀ x ∈ D, extend Λ σ x = true) then
        weight (fun u v : Λ => coupling β u.1 v.1) (fun _ => 0) σ else 0
    (Zp - Zm) / (Zp + Zm) ≤ 2 * ε := by
  intro Zp Zm
  let JΛ : Λ → Λ → ℝ := fun u v => coupling β u.1 v.1
  let ZΛ : ℝ := partitionFn JΛ (fun _ => 0)
  have hZΛ_pos : 0 < ZΛ := partitionFn_pos JΛ (fun _ => 0)
  have hZp_pos : 0 < Zp := by
    refine lt_of_lt_of_le (weight_pos JΛ (fun _ => 0) (fun _ => true)) ?_
    have hle := Finset.single_le_sum (s := Finset.univ)
      (f := fun σ : Λ → Bool => if (∀ x ∈ B, extend Λ σ x = true) ∧ (∀ x ∈ D, extend Λ σ x = true)
        then weight JΛ (fun _ => 0) σ else 0)
      (fun σ _ => by split_ifs; exact (weight_pos _ _ σ).le; exact le_rfl)
      (Finset.mem_univ (fun _ => true))
    have hcond : (∀ x ∈ B, extend Λ (fun _ => true) x = true) ∧
        (∀ x ∈ D, extend Λ (fun _ => true) x = true) :=
      ⟨fun x hx => by simp [extend, hB hx], fun x hx => by simp [extend, hD hx]⟩
    rw [if_pos hcond] at hle; exact hle
  have hZm_pos : 0 < Zm := by
    let σ₀ : Λ → Bool := fun u => if u.1 ∈ B then false else true
    refine lt_of_lt_of_le (weight_pos JΛ (fun _ => 0) σ₀) ?_
    have hle := Finset.single_le_sum (s := Finset.univ)
      (f := fun σ : Λ → Bool => if (∀ x ∈ B, extend Λ σ x = false) ∧ (∀ x ∈ D, extend Λ σ x = true)
        then weight JΛ (fun _ => 0) σ else 0)
      (fun σ _ => by split_ifs; exact (weight_pos _ _ σ).le; exact le_rfl)
      (Finset.mem_univ σ₀)
    have hcond : (∀ x ∈ B, extend Λ σ₀ x = false) ∧ (∀ x ∈ D, extend Λ σ₀ x = true) :=
      ⟨fun x hx => by simp [extend, σ₀, hB hx, hx],
       fun x hx => by
         have hxB : x ∉ B := Finset.disjoint_right.mp hdisj hx
         simp [extend, σ₀, hD hx, hxB]⟩
    rw [if_pos hcond] at hle; exact hle
  -- Compute `assignmentMass (boxLaw β Λ 0) S τ` as finite sum over `Λ → Bool`
  have hmass : ∀ (S : Finset Site) (τ : Site → Bool),
      assignmentMass (boxLaw β Λ 0 : Measure _) S τ =
        (∑ σ : Λ → Bool, if ∀ x ∈ S, extend Λ σ x = τ x then weight JΛ (fun _ => 0) σ else 0) / ZΛ := by
    intro S τ
    have hS_meas : MeasurableSet {σ : Site → Bool | ∀ x ∈ S, σ x = τ x} := by
      rw [show {σ : Site → Bool | ∀ x ∈ S, σ x = τ x} = ⋂ x ∈ S, (fun σ : Site → Bool => σ x) ⁻¹' {τ x} by
        ext σ; simp]
      exact Finset.measurableSet_biInter S fun x _ => (measurable_pi_apply x) (MeasurableSet.singleton (τ x))
    dsimp only [assignmentMass, boxLaw, couplingLaw, Measure.real, ProbabilityMeasure.coe_mk]
    simp only [MeasureTheory.Measure.coe_finsetSum, MeasureTheory.Measure.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, MeasureTheory.Measure.dirac_apply' _ hS_meas]
    rw [ENNReal.toReal_sum (fun σ _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by
      rw [Set.indicator_apply]; split_ifs <;> simp))]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hnn : 0 ≤ weight JΛ (fun _ => 0) σ / ZΛ := div_nonneg (weight_pos _ _ σ).le hZΛ_pos.le
    by_cases h : ∀ x ∈ S, extend Λ σ x = τ x
    · have hmem : extend Λ σ ∈ {σ : Site → Bool | ∀ x ∈ S, σ x = τ x} := h
      rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one, if_pos h]
      exact ENNReal.toReal_ofReal hnn
    · have hmem : extend Λ σ ∉ {σ : Site → Bool | ∀ x ∈ S, σ x = τ x} := h
      rw [Set.indicator_of_notMem hmem, mul_zero, ENNReal.toReal_zero, if_neg h, zero_div]
  let τ₁ : Site → Bool := fun _ => true
  let τ₂ : Site → Bool := fun x => if x ∈ B then false else true
  have hm_BD1 : assignmentMass (boxLaw β Λ 0 : Measure _) (B ∪ D) τ₁ = Zp / ZΛ := by
    rw [hmass]; congr 1; refine Finset.sum_congr rfl fun σ _ => ?_
    have hiff : (∀ x ∈ B ∪ D, extend Λ σ x = τ₁ x) ↔
        (∀ x ∈ B, extend Λ σ x = true) ∧ (∀ x ∈ D, extend Λ σ x = true) := by
      simp [τ₁, Finset.mem_union, or_imp, forall_and]
    simp only [hiff]; rfl
  have hm_BD2 : assignmentMass (boxLaw β Λ 0 : Measure _) (B ∪ D) τ₂ = Zm / ZΛ := by
    rw [hmass]; congr 1; refine Finset.sum_congr rfl fun σ _ => ?_
    have hiff : (∀ x ∈ B ∪ D, extend Λ σ x = τ₂ x) ↔
        (∀ x ∈ B, extend Λ σ x = false) ∧ (∀ x ∈ D, extend Λ σ x = true) := by
      constructor
      · intro h; refine ⟨fun x hx => ?_, fun x hx => ?_⟩
        · simpa [τ₂, hx] using h x (Finset.mem_union_left D hx)
        · have hxB : x ∉ B := Finset.disjoint_right.mp hdisj hx
          simpa [τ₂, hxB] using h x (Finset.mem_union_right B hx)
      · rintro ⟨h1, h2⟩ x hx
        rcases Finset.mem_union.mp hx with hxB | hxD
        · simp [τ₂, hxB, h1 x hxB]
        · have hxB : x ∉ B := Finset.disjoint_right.mp hdisj hxD
          simp [τ₂, hxB, h2 x hxD]
    simp only [hiff]; rfl
  have hm_D_eq : assignmentMass (boxLaw β Λ 0 : Measure _) D τ₂ =
      assignmentMass (boxLaw β Λ 0 : Measure _) D τ₁ := by
    rw [hmass, hmass]; congr 1; refine Finset.sum_congr rfl fun σ _ => ?_
    have hiff : (∀ x ∈ D, extend Λ σ x = τ₂ x) ↔ (∀ x ∈ D, extend Λ σ x = τ₁ x) := by
      refine forall₂_congr fun x hx => ?_
      have hxB : x ∉ B := Finset.disjoint_right.mp hdisj hx
      simp [τ₁, τ₂, hxB]
    simp [hiff]
  have hm_B_eq : assignmentMass (boxLaw β Λ 0 : Measure _) B τ₂ =
      assignmentMass (boxLaw β Λ 0 : Measure _) B τ₁ := by
    rw [hmass, hmass]; congr 1
    have hinv : Function.Involutive (fun (σ : Λ → Bool) u => !σ u) := fun σ => by funext u; simp
    rw [← Equiv.sum_comp hinv.toPerm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Function.Involutive.coe_toPerm]
    have hwt : weight JΛ (fun _ => 0) (fun u => !σ u) = weight JΛ (fun _ => 0) σ := by
      have h := weight_flip JΛ (fun _ : Λ => (0 : ℝ)) σ
      have h0 : (fun _ : Λ => -(0 : ℝ)) = fun _ => 0 := funext fun _ => by norm_num
      rwa [h0] at h
    have hiff : (∀ x ∈ B, extend Λ (fun u => !σ u) x = τ₂ x) ↔ (∀ x ∈ B, extend Λ σ x = τ₁ x) := by
      refine forall₂_congr fun x hx => ?_
      simp [extend, hB hx, τ₁, τ₂, hx]
    simp [hwt, hiff]
  have hm_B1_pos : 0 < assignmentMass (boxLaw β Λ 0 : Measure _) B τ₁ := by
    rw [hmass]; refine div_pos ?_ hZΛ_pos
    refine lt_of_lt_of_le (weight_pos JΛ (fun _ => 0) (fun _ => true)) ?_
    have hle := Finset.single_le_sum (s := Finset.univ)
      (f := fun σ : Λ → Bool => if ∀ x ∈ B, extend Λ σ x = τ₁ x then weight JΛ (fun _ => 0) σ else 0)
      (fun σ _ => by split_ifs; exact (weight_pos _ _ σ).le; exact le_rfl)
      (Finset.mem_univ (fun _ => true))
    have hcond : ∀ x ∈ B, extend Λ (fun _ => true) x = τ₁ x := fun x hx => by simp [extend, hB hx, τ₁]
    rw [if_pos hcond] at hle; exact hle
  have hm_D1_pos : 0 < assignmentMass (boxLaw β Λ 0 : Measure _) D τ₁ := by
    rw [hmass]; refine div_pos ?_ hZΛ_pos
    refine lt_of_lt_of_le (weight_pos JΛ (fun _ => 0) (fun _ => true)) ?_
    have hle := Finset.single_le_sum (s := Finset.univ)
      (f := fun σ : Λ → Bool => if ∀ x ∈ D, extend Λ σ x = τ₁ x then weight JΛ (fun _ => 0) σ else 0)
      (fun σ _ => by split_ifs; exact (weight_pos _ _ σ).le; exact le_rfl)
      (Finset.mem_univ (fun _ => true))
    have hcond : ∀ x ∈ D, extend Λ (fun _ => true) x = τ₁ x := fun x hx => by simp [extend, hD hx, τ₁]
    rw [if_pos hcond] at hle; exact hle
  -- `log (Zp / Zm) = logOdds τ₁ - logOdds τ₂ ≤ 2 * ε`
  have hlog_ratio : Real.log (Zp / Zm) ≤ 2 * ε := by
    have h1 := (abs_le.mp (hlog τ₁)).2
    have h2 := (abs_le.mp (hlog τ₂)).1
    unfold logOdds at h1 h2
    rw [hm_BD1] at h1
    rw [hm_BD2, hm_B_eq, hm_D_eq] at h2
    set pBD := assignmentMass (boxLaw β Λ 0 : Measure _) B τ₁ *
      assignmentMass (boxLaw β Λ 0 : Measure _) D τ₁
    have hpBD_pos : 0 < pBD := mul_pos hm_B1_pos hm_D1_pos
    have hdiv_eq : (Zp / ZΛ / pBD) / (Zm / ZΛ / pBD) = Zp / Zm := by
      field_simp [hZΛ_pos.ne', hpBD_pos.ne', hZm_pos.ne']
    have hlog_sub : Real.log (Zp / Zm) =
        Real.log (Zp / ZΛ / pBD) - Real.log (Zm / ZΛ / pBD) := by
      rw [← Real.log_div (by positivity) (by positivity), hdiv_eq]
    linarith
  -- Elementary bound: if `log (Zp / Zm) ≤ t` (`t ≥ 0`), then `(Zp - Zm) / (Zp + Zm) ≤ t`
  have hrat_le : Zp / Zm ≤ Real.exp (2 * ε) := by
    calc Zp / Zm = Real.exp (Real.log (Zp / Zm)) := (Real.exp_log (div_pos hZp_pos hZm_pos)).symm
      _ ≤ Real.exp (2 * ε) := Real.exp_le_exp.mpr hlog_ratio
  have hexp_bound : (Zp - Zm) / (Zp + Zm) ≤ 2 * ε := by
    rcases le_total Zp Zm with hle | hge
    · exact (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)).trans (by linarith)
    · have h1m : 1 - 2 * ε ≤ Real.exp (-(2 * ε)) := by linarith [Real.add_one_le_exp (-(2 * ε))]
      have hZm_div : Zm / Zp ≥ Real.exp (-(2 * ε)) := by
        rw [Real.exp_neg, ge_iff_le, ← one_div, div_le_div_iff₀ (Real.exp_pos _) hZp_pos]
        have hmul := (div_le_iff₀ hZm_pos).mp hrat_le
        linarith
      have h1 : 1 - Zm / Zp ≤ 2 * ε := by linarith
      have h2 : (Zp - Zm) / (Zp + Zm) ≤ (Zp - Zm) / Zp :=
        div_le_div_of_nonneg_left (by linarith) hZp_pos (by linarith)
      have h3 : (Zp - Zm) / Zp = 1 - Zm / Zp := by field_simp [hZp_pos.ne']
      linarith
  exact hexp_bound

private lemma supDist_symm_dss (x y : Site) : supDist x y = supDist y x := by
  unfold supDist supNorm
  refine Finset.sup_congr rfl fun i _ => ?_
  have h : (x - y) i = -((y - x) i) := by simp [Pi.sub_apply]
  rw [h, Int.natAbs_neg]

private lemma supDist_triangle_dss (x y z : Site) : supDist x z ≤ supDist x y + supDist y z := by
  unfold supDist supNorm
  refine Finset.sup_le fun i _ => ?_
  have h1 : ((x - y) i).natAbs ≤ Finset.univ.sup fun j : Fin 3 => ((x - y) j).natAbs :=
    Finset.le_sup (f := fun j : Fin 3 => ((x - y) j).natAbs) (Finset.mem_univ i)
  have h2 : ((y - z) i).natAbs ≤ Finset.univ.sup fun j : Fin 3 => ((y - z) j).natAbs :=
    Finset.le_sup (f := fun j : Fin 3 => ((y - z) j).natAbs) (Finset.mem_univ i)
  have hadd : (x - z) i = (x - y) i + (y - z) i := by simp [Pi.sub_apply]
  have h3 : ((x - z) i).natAbs ≤ ((x - y) i).natAbs + ((y - z) i).natAbs := by
    rw [hadd]; exact Int.natAbs_add_le _ _
  omega

private lemma coupling_symm_dss (β : ℝ) (u v : Site) : coupling β u v = coupling β v u := by
  unfold coupling
  have h : Adjacent u v ↔ Adjacent v u := by
    unfold Adjacent; simp only [abs_sub_comm]
  simp [h]

set_option maxHeartbeats 600000 in
/-- Monotonicity and Dirac-sum evaluation for free-box `+`-pinned spin expectation in `Λ_int ⊆ cube M_box`. -/
private lemma freeBox_condMean_le_cube {β : ℝ} (hβ_nn : 0 ≤ β)
    (Λ_int B : Finset Site) (M_box : ℕ) (a : Site)
    (hB_sub_int : B ⊆ Λ_int) (ha_int : a ∈ Λ_int) (hΛ_sub_M : Λ_int ⊆ cube M_box) :
    let F_int : FiniteGraph Λ_int :=
      { J := fun u v => coupling β u.1 v.1
        symm := fun u v => coupling_symm_dss β u.1 v.1
        nonneg := fun u v => by unfold coupling; split_ifs; exact hβ_nn; exact le_rfl
        diag := fun u => by unfold coupling; simp [Adjacent] }
    let B_int : Finset Λ_int := Finset.univ.filter (fun u : Λ_int => u.1 ∈ B)
    F_int.condMeanOnConst B_int true (fun σ => spin (σ ⟨a, ha_int⟩)) ≤
      ∫ σ, spin (σ a) ∂condOn (boxLaw β (cube M_box) 0 : Measure _) B (fun _ => true) := by
  intro F_int B_int
  let F_box : FiniteGraph (cube M_box) :=
    { J := fun u v => coupling β u.1 v.1
      symm := fun u v => coupling_symm_dss β u.1 v.1
      nonneg := fun u v => by unfold coupling; split_ifs; exact hβ_nn; exact le_rfl
      diag := fun u => by unfold coupling; simp [Adjacent] }
  let B_box : Finset (cube M_box) := Finset.univ.filter (fun u : cube M_box => u.1 ∈ B)
  have hbox_cond_eq : F_box.condMeanOnConst B_box true (fun σ => spin (σ ⟨a, hΛ_sub_M ha_int⟩)) =
      ∫ σ, spin (σ a) ∂condOn (boxLaw β (cube M_box) 0 : Measure _) B (fun _ => true) := by
    unfold condOn FiniteGraph.condMeanOnConst
    let μ : Measure (Site → Bool) := (boxLaw β (cube M_box) 0 : Measure _)
    let E : Set (Site → Bool) := {σ : Site → Bool | ∀ x ∈ B, σ x = true}
    have hE_meas : MeasurableSet E := by
      rw [show E = ⋂ x ∈ B, (fun σ : Site → Bool => σ x) ⁻¹' {true} by ext σ; simp [E]]
      exact Finset.measurableSet_biInter B fun x _ => (measurable_pi_apply x) (MeasurableSet.singleton true)
    unfold ProbabilityTheory.cond
    let Zb : ℝ := partitionFn F_box.J (fun _ => 0)
    have hZb_pos : 0 < Zb := partitionFn_pos F_box.J (fun _ => 0)
    have hcond_iff : ∀ σ : cube M_box → Bool,
        (extend (cube M_box) σ ∈ E) ↔ (∀ u ∈ B_box, σ u = true) := fun σ => by
      constructor
      · intro h u hu; have h1 := h u.1 (Finset.mem_filter.mp hu).2
        simpa [extend, u.2] using h1
      · intro h x hx
        have hxM : x ∈ cube M_box := hΛ_sub_M (hB_sub_int hx)
        simpa [extend, hxM] using h ⟨x, hxM⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
    have hμE : μ E = ENNReal.ofReal ((∑ σ : cube M_box → Bool,
        if ∀ u ∈ B_box, σ u = true then weight F_box.J 0 σ else 0) / Zb) := by
      dsimp only [μ, boxLaw, couplingLaw, ProbabilityMeasure.coe_mk]
      simp only [MeasureTheory.Measure.coe_finsetSum, MeasureTheory.Measure.coe_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, MeasureTheory.Measure.dirac_apply' _ hE_meas]
      rw [Finset.sum_div, ENNReal.ofReal_sum_of_nonneg (fun σ _ => by
        split_ifs
        · exact div_nonneg (weight_pos _ _ σ).le hZb_pos.le
        · rw [zero_div])]
      refine Finset.sum_congr rfl fun σ _ => ?_
      by_cases h : ∀ u ∈ B_box, σ u = true
      · have hmem : extend (cube M_box) σ ∈ E := (hcond_iff σ).mpr h
        rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one, if_pos h]; rfl
      · have hmem : extend (cube M_box) σ ∉ E := fun hm => h ((hcond_iff σ).mp hm)
        rw [Set.indicator_of_notMem hmem, mul_zero, if_neg h, zero_div, ENNReal.ofReal_zero]
    have hZ_B_pos : 0 < ∑ σ : cube M_box → Bool,
        if ∀ u ∈ B_box, σ u = true then weight F_box.J 0 σ else 0 := by
      refine lt_of_lt_of_le (weight_pos F_box.J 0 (fun _ => true)) ?_
      have h := Finset.single_le_sum (s := Finset.univ)
        (f := fun σ : cube M_box → Bool => if ∀ u ∈ B_box, σ u = true then weight F_box.J 0 σ else 0)
        (fun σ _ => by split_ifs; exact (weight_pos _ _ σ).le; exact le_rfl)
        (Finset.mem_univ (fun _ => true))
      simpa using h
    rw [MeasureTheory.integral_smul_measure, ← MeasureTheory.integral_indicator hE_meas,
        smul_eq_mul, hμE, ENNReal.toReal_inv, ENNReal.toReal_ofReal (div_nonneg hZ_B_pos.le hZb_pos.le)]
    dsimp only [μ, boxLaw, couplingLaw, ProbabilityMeasure.coe_mk]
    rw [MeasureTheory.integral_finset_sum_measure (fun σ _ =>
      (MeasureTheory.integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
    simp_rw [MeasureTheory.integral_smul_measure, MeasureTheory.integral_dirac]
    have hsum_int : ∑ σ : cube M_box → Bool,
        (ENNReal.ofReal (weight F_box.J (fun _ => 0) σ / Zb)).toReal •
          E.indicator (fun τ : Site → Bool => spin (τ a)) (extend (cube M_box) σ) =
        (∑ σ : cube M_box → Bool,
          if ∀ u ∈ B_box, σ u = true then weight F_box.J 0 σ * spin (σ ⟨a, hΛ_sub_M ha_int⟩) else 0) / Zb := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [smul_eq_mul, ENNReal.toReal_ofReal (div_nonneg (weight_pos _ _ σ).le hZb_pos.le)]
      by_cases h : ∀ u ∈ B_box, σ u = true
      · have hmem : extend (cube M_box) σ ∈ E := (hcond_iff σ).mpr h
        rw [Set.indicator_of_mem hmem, if_pos h]
        simp only [extend, hΛ_sub_M ha_int, ↓reduceDIte]
        change (weight F_box.J 0 σ / Zb) * spin (σ ⟨a, hΛ_sub_M ha_int⟩) = _
        ring
      · have hmem : extend (cube M_box) σ ∉ E := fun hm => h ((hcond_iff σ).mp hm)
        rw [Set.indicator_of_notMem hmem, if_neg h, mul_zero, zero_div]
    change _ = ((∑ σ, if ∀ u ∈ B_box, σ u = true then weight F_box.J 0 σ else 0) / Zb)⁻¹ *
      ∑ σ : cube M_box → Bool,
        (ENNReal.ofReal (weight F_box.J (fun _ => 0) σ / Zb)).toReal •
          E.indicator (fun τ : Site → Bool => spin (τ a)) (extend (cube M_box) σ)
    rw [hsum_int]
    field_simp [hZb_pos.ne', hZ_B_pos.ne']
  rw [← hbox_cond_eq]
  let F_sub : FiniteGraph (cube M_box) :=
    { J := fun u v => if u.1 ∈ Λ_int ∧ v.1 ∈ Λ_int then coupling β u.1 v.1 else 0
      symm := fun u v => by
        by_cases h1 : u.1 ∈ Λ_int <;> by_cases h2 : v.1 ∈ Λ_int <;> simp [h1, h2, coupling_symm_dss]
      nonneg := fun u v => by
        split_ifs; unfold coupling; split_ifs; exact hβ_nn; exact le_rfl; exact le_rfl
      diag := fun u => by split_ifs; unfold coupling; simp [Adjacent]; rfl }
  have hJF_sub : F_sub.IsSubgraph F_box := fun u v => by
    dsimp [F_sub, F_box]
    by_cases h : u.1 ∈ Λ_int ∧ v.1 ∈ Λ_int
    · rw [if_pos h]
    · rw [if_neg h]; unfold coupling; split_ifs; exact hβ_nn; exact le_rfl
  have hsub_le : F_sub.condMeanOnConst B_box true (fun σ => spin (σ ⟨a, hΛ_sub_M ha_int⟩)) ≤
      F_box.condMeanOnConst B_box true (fun σ => spin (σ ⟨a, hΛ_sub_M ha_int⟩)) :=
    fg_condMeanOnConst_mono hJF_sub Finset.Subset.rfl ⟨a, hΛ_sub_M ha_int⟩
  have hsub_eq : F_sub.condMeanOnConst B_box true (fun σ => spin (σ ⟨a, hΛ_sub_M ha_int⟩)) =
      F_int.condMeanOnConst B_int true (fun σ => spin (σ ⟨a, ha_int⟩)) := by
    let rest : Finset Site := cube M_box \ Λ_int
    let eqv : (cube M_box → Bool) ≃ (Λ_int → Bool) × (rest → Bool) :=
      { toFun := fun σ => (fun u => σ ⟨u.1, hΛ_sub_M u.2⟩, fun u => σ ⟨u.1, (Finset.mem_sdiff.mp u.2).1⟩)
        invFun := fun p u =>
          if h : u.1 ∈ Λ_int then p.1 ⟨u.1, h⟩ else p.2 ⟨u.1, Finset.mem_sdiff.mpr ⟨u.2, h⟩⟩
        left_inv := fun σ => by funext u; by_cases h : u.1 ∈ Λ_int <;> simp [h]
        right_inv := fun ⟨σ₁, σ₂⟩ => by
          ext u
          · simp [u.2]
          · have hu : u.1 ∉ Λ_int := (Finset.mem_sdiff.mp u.2).2; simp [hu] }
    have hwt : ∀ σ₁ σ₂, weight F_sub.J 0 (eqv.symm (σ₁, σ₂)) = weight F_int.J 0 σ₁ := by
      intro σ₁ σ₂; unfold weight interaction; congr 1
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]; congr 1
      have hi : ∀ u : cube M_box,
          (∑ v : cube M_box, F_sub.J u v * (spin (eqv.symm (σ₁, σ₂) u) * spin (eqv.symm (σ₁, σ₂) v))) =
          if hu : u.1 ∈ Λ_int then ∑ v : Λ_int, F_int.J ⟨u.1, hu⟩ v * (spin (σ₁ ⟨u.1, hu⟩) * spin (σ₁ v)) else 0 := by
        intro u; by_cases hu : u.1 ∈ Λ_int
        · rw [dif_pos hu]
          rw [show (∑ v : cube M_box, F_sub.J u v * (spin (eqv.symm (σ₁, σ₂) u) * spin (eqv.symm (σ₁, σ₂) v))) =
              ∑ v ∈ Finset.univ.filter (fun v : cube M_box => v.1 ∈ Λ_int),
                F_sub.J u v * (spin (eqv.symm (σ₁, σ₂) u) * spin (eqv.symm (σ₁, σ₂) v)) from by
            symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun v _ hv => by
              have hv' : v.1 ∉ Λ_int := by simpa using hv
              simp [F_sub, hv']]
          refine Finset.sum_bij (fun v hv => (⟨v.1, (Finset.mem_filter.mp hv).2⟩ : Λ_int))
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
            (fun v _ => ⟨⟨v.1, hΛ_sub_M v.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩, rfl⟩)
            (fun v hv => by simp [F_sub, F_int, eqv, hu, (Finset.mem_filter.mp hv).2])
        · rw [dif_neg hu]; exact Finset.sum_eq_zero fun v _ => by simp [F_sub, hu]
      simp_rw [hi]
      rw [← Finset.sum_subset (Finset.filter_subset (fun u : cube M_box => u.1 ∈ Λ_int) Finset.univ)
        (fun u _ hu => dif_neg (by simpa using hu))]
      refine Finset.sum_bij (fun u hu => (⟨u.1, (Finset.mem_filter.mp hu).2⟩ : Λ_int))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
        (fun u _ => ⟨⟨u.1, hΛ_sub_M u.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩, rfl⟩)
        (fun u hu => by simp [(Finset.mem_filter.mp hu).2])
    have hcond : ∀ σ₁ σ₂,
        (∀ u ∈ B_box, eqv.symm (σ₁, σ₂) u = true) ↔ (∀ u ∈ B_int, σ₁ u = true) := fun σ₁ σ₂ => by
      constructor
      · intro h u hu; have h1 := h ⟨u.1, hΛ_sub_M u.2⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩)
        simpa [eqv, u.2] using h1
      · intro h u hu
        have hu_int : u.1 ∈ Λ_int := hB_sub_int (Finset.mem_filter.mp hu).2
        simpa [eqv, hu_int] using h ⟨u.1, hu_int⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩)
    unfold FiniteGraph.condMeanOnConst
    rw [← Equiv.sum_comp eqv.symm, ← Equiv.sum_comp eqv.symm, Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hnum : (∑ σ₁ : Λ_int → Bool, ∑ σ₂ : rest → Bool,
        if ∀ u ∈ B_box, eqv.symm (σ₁, σ₂) u = true then
          weight F_sub.J 0 (eqv.symm (σ₁, σ₂)) * spin (eqv.symm (σ₁, σ₂) ⟨a, hΛ_sub_M ha_int⟩) else 0) =
        (Fintype.card (rest → Bool) : ℝ) * ∑ σ₁ : Λ_int → Bool,
          if ∀ u ∈ B_int, σ₁ u = true then weight F_int.J 0 σ₁ * spin (σ₁ ⟨a, ha_int⟩) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ₁ _ => ?_
      have h1 : ∀ σ₂ : rest → Bool,
          (if ∀ u ∈ B_box, eqv.symm (σ₁, σ₂) u = true then
            weight F_sub.J 0 (eqv.symm (σ₁, σ₂)) * spin (eqv.symm (σ₁, σ₂) ⟨a, hΛ_sub_M ha_int⟩) else 0) =
          (if ∀ u ∈ B_int, σ₁ u = true then weight F_int.J 0 σ₁ * spin (σ₁ ⟨a, ha_int⟩) else 0) := fun σ₂ => by
        simp_rw [hcond σ₁ σ₂, hwt σ₁ σ₂]; simp [eqv, ha_int]
      simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hden : (∑ σ₁ : Λ_int → Bool, ∑ σ₂ : rest → Bool,
        if ∀ u ∈ B_box, eqv.symm (σ₁, σ₂) u = true then weight F_sub.J 0 (eqv.symm (σ₁, σ₂)) else 0) =
        (Fintype.card (rest → Bool) : ℝ) * ∑ σ₁ : Λ_int → Bool,
          if ∀ u ∈ B_int, σ₁ u = true then weight F_int.J 0 σ₁ else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ₁ _ => ?_
      have h1 : ∀ σ₂ : rest → Bool,
          (if ∀ u ∈ B_box, eqv.symm (σ₁, σ₂) u = true then weight F_sub.J 0 (eqv.symm (σ₁, σ₂)) else 0) =
          (if ∀ u ∈ B_int, σ₁ u = true then weight F_int.J 0 σ₁ else 0) := fun σ₂ => by
        simp_rw [hcond σ₁ σ₂, hwt σ₁ σ₂]
      simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcp : (0 : ℝ) < (Fintype.card (rest → Bool) : ℝ) := by exact_mod_cast Fintype.card_pos (α := rest → Bool)
    rw [hnum, hden, mul_div_mul_left _ _ hcp.ne']
  exact hsub_eq.symm.le.trans hsub_le

set_option maxHeartbeats 1200000 in
/-- **Arbitrary-exterior homogeneous-cube pin bound (`dss_wired_pin_bound`):**
For `F` homogeneous in `Q_{15 m}(z)` (`(15 * m : ℝ) ≤ cstar * N`), `J ≤ F`, `w ∈ Q_m(z)`,
`1 ≤ s ≤ m` with `C_loc * s ≤ 12 * m`, `a ∈ Q_{5 m}(z)` with `2 * m ≤ supDist a w`, `ι a = some va`,
and `P_sub ⊆ ι(Q_s(w))`, we have `J.condMeanOnConst P_sub true (σ_{va}) ≤ C_pin * A_m / √(A_s)`. -/
theorem dss_wired_pin_bound {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ)
    {pMinus pPlus c_A C_A : ℝ}
    (hpM1 : 1 < pMinus) (hpP1 : pMinus < pPlus) (hpP2 : pPlus < 3 / 2)
    (hc_A : 0 < c_A) (hC_A : 0 < C_A)
    (hA_ratio : ∀ r r' : ℕ, 1 ≤ r → r ≤ r' →
      c_A * ((r' : ℝ) / (r : ℝ)) ^ pMinus ≤ criticalA r / criticalA r' ∧
      criticalA r / criticalA r' ≤ C_A * ((r' : ℝ) / (r : ℝ)) ^ pPlus) :
    ∃ cstar C_sep_s C_pin : ℝ, 0 < cstar ∧ 1 ≤ C_sep_s ∧ 1 ≤ C_pin ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        let N := firstExcessScale β δ
        ∀ {V : Type} [Fintype V] [DecidableEq V] (F J : FiniteGraph V) (ι : Site → Option V)
          (z w a : Site) (m s : ℕ) (va : V) (P_sub : Finset V),
          1 ≤ m → 1 ≤ s → C_sep_s * (s : ℝ) ≤ (m : ℝ) →
          ((15 * m : ℕ) : ℝ) ≤ cstar * (N : ℝ) →
          IsHomogeneousInCube F ι β z (15 * m) → J.IsSubgraph F →
          w ∈ closedCube z m → a ∈ closedCube z (5 * m) → 2 * m ≤ supDist a w →
          ι a = some va →
          (∀ p ∈ P_sub, ∃ q ∈ closedCube w s, ι q = some p) →
          J.condMeanOnConst P_sub true (fun σ => spin (σ va)) ≤
            C_pin * criticalA m / √(criticalA s) := by
  obtain ⟨c_loc, c₁_loc, C_loc, hc_loc, hc1_loc, hC_loc, hloc_ev⟩ := h.upstream.local_est.exists_cstar
  let C_sep_s : ℝ := max 2 C_loc
  let cstar : ℝ := c_loc / 2
  let C_pin : ℝ := max 1 (C_loc * c_A⁻¹ + 4 * C_loc ^ 2 * c_A⁻¹)
  refine ⟨cstar, C_sep_s, C_pin, by positivity, le_trans (by norm_num) (le_max_left _ _),
    le_max_left _ _, ?_⟩
  filter_upwards [hloc_ev, self_mem_nhdsWithin] with β hloc hβ_gt
  have hβ_nn : 0 ≤ β := criticalCoupling_nonneg.trans (show criticalCoupling < β from hβ_gt).le
  obtain ⟨hloc_i, hloc_ii, _, hloc_iv⟩ := hloc
  dsimp only
  intro V _ _ F J ι z w a m s va P_sub hm1 hs1 hs_le hmN hHom hJF hw ha haw hιa hP_sub
  have hs_le_m : s ≤ m := by
    have h2s : (2 : ℝ) * (s : ℝ) ≤ (m : ℝ) :=
      (mul_le_mul_of_nonneg_right (le_max_left 2 C_loc) (Nat.cast_nonneg s)).trans hs_le
    exact_mod_cast (by linarith : (s : ℝ) ≤ (m : ℝ))
  have h14m_N : ((14 * m : ℕ) : ℝ) ≤ c_loc * (firstExcessScale β δ : ℝ) := by
    have : ((14 * m : ℕ) : ℝ) ≤ ((15 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 14 * m ≤ 15 * m)
    dsimp [cstar] at hmN; linarith
  -- Let `Λ := closedCube z (14 * m)`, `D := ∂Λ = closedCube z (14 * m) \ closedCube z (14 * m - 1)`,
  -- `Λ_int := closedCube z (14 * m - 1)`, `B := closedCube w s ⊆ Λ_int`.
  let Λ : Finset Site := closedCube z (14 * m)
  let Λ_int : Finset Site := closedCube z (14 * m - 1)
  let D : Finset Site := Λ \ Λ_int
  let B : Finset Site := closedCube w s
  have hΛ_sub : Λ ⊆ closedCube z (15 * m) :=
    AppA1Local261GProof.closedCube_mono z (by omega)
  have hB_sub_int : B ⊆ Λ_int := by
    intro q hq
    have h1 := (mem_closedCube_iff_supDist w q s).mp hq
    have h2 := (mem_closedCube_iff_supDist z w m).mp hw
    have htri := supDist_triangle_dss q w z
    exact (mem_closedCube_iff_supDist z q (14 * m - 1)).mpr (by omega)
  have hB_sub_Λ : B ⊆ Λ := hB_sub_int.trans (AppA1Local261GProof.closedCube_mono z (by omega))
  have hD_sub_Λ : D ⊆ Λ := Finset.sdiff_subset
  have hBD_disj : Disjoint B D := Finset.disjoint_left.mpr fun q hqB hqD =>
    (Finset.mem_sdiff.mp hqD).2 (hB_sub_int hqB)
  have ha_int : a ∈ Λ_int := AppA1Local261GProof.closedCube_mono z (by omega) ha
  have ha_Λ : a ∈ Λ := AppA1Local261GProof.closedCube_mono z (by omega) ha
  -- Embed `B` into `V`: `P_sub ⊆ B_V`
  let emb : Site → V := fun q => (ι q).getD va
  have hemb_eq : ∀ q ∈ closedCube z (15 * m), ι q = some (emb q) := fun q hq => by
    have hsome := hHom.emb_some q hq
    dsimp [emb]; cases h : ι q with
    | none => simp [h] at hsome
    | some v => rfl
  let B_V : Finset V := B.image emb
  have hP_sub_BV : P_sub ⊆ B_V := by
    intro p hp
    obtain ⟨q, hqB, hιq⟩ := hP_sub p hp
    refine Finset.mem_image.mpr ⟨q, hqB, ?_⟩
    have h1 := hemb_eq q (hΛ_sub (hB_sub_Λ hqB))
    exact Option.some.inj (h1.symm.trans hιq)
  -- Step 1: `J.condMeanOnConst P_sub true (σ_va) ≤ F.condMeanOnConst B_V true (σ_va)`
  have hstep1 : J.condMeanOnConst P_sub true (fun σ => spin (σ va)) ≤
      F.condMeanOnConst B_V true (fun σ => spin (σ va)) :=
    fg_condMeanOnConst_mono hJF hP_sub_BV va
  -- Step 2: Wire all spins outside `Λ_int` to a single ghost spin `∞` on `Λ_int ⊕ Unit`.
  -- By Griffiths II (`F ≤ F_M` adding coupling `M → ∞` on `(Λ_int_V)ᶜ`), `F.condMeanOnConst B_V true (σ_va) ≤ (Z_+ A_+ + Z_- A_-) / (Z_+ + Z_-)`.
  let JΛ : Λ → Λ → ℝ := fun u v => coupling β u.1 v.1
  let J_int : Λ_int → Λ_int → ℝ := fun u v => coupling β u.1 v.1
  let g_bdry : Λ_int → ℝ := fun u => boundaryField β Λ_int (fun _ => 1) u.1
  let B_int : Finset Λ_int := Finset.univ.filter (fun u : Λ_int => u.1 ∈ B)
  -- Explicit wired-box partition sums `Zp, Zm` and pinned means `Ap, Am` on `Λ_int`
  let Zp_int : ℝ := ∑ σ : Λ_int → Bool, if ∀ u ∈ B_int, σ u = true then weight J_int g_bdry σ else 0
  let Zm_int : ℝ := ∑ σ : Λ_int → Bool, if ∀ u ∈ B_int, σ u = true then weight J_int (fun u => -g_bdry u) σ else 0
  let Ap : ℝ := (∑ σ : Λ_int → Bool, if ∀ u ∈ B_int, σ u = true then weight J_int g_bdry σ * spin (σ ⟨a, ha_int⟩) else 0) / Zp_int
  let Am : ℝ := (∑ σ : Λ_int → Bool, if ∀ u ∈ B_int, σ u = true then weight J_int (fun u => -g_bdry u) σ * spin (σ ⟨a, ha_int⟩) else 0) / Zm_int
  have hZp_int_pos : 0 < Zp_int := by
    refine lt_of_lt_of_le (weight_pos J_int g_bdry (fun _ => true)) ?_
    have h := Finset.single_le_sum (s := Finset.univ)
      (f := fun σ : Λ_int → Bool => if ∀ u ∈ B_int, σ u = true then weight J_int g_bdry σ else 0)
      (fun σ _ => by split_ifs; exact (weight_pos _ _ σ).le; exact le_rfl)
      (Finset.mem_univ (fun _ => true))
    simpa [Zp_int] using h
  have hZm_int_pos : 0 < Zm_int := by
    refine lt_of_lt_of_le (weight_pos J_int (fun u => -g_bdry u) (fun _ => true)) ?_
    have h := Finset.single_le_sum (s := Finset.univ)
      (f := fun σ : Λ_int → Bool => if ∀ u ∈ B_int, σ u = true then weight J_int (fun u => -g_bdry u) σ else 0)
      (fun σ _ => by split_ifs; exact (weight_pos _ _ σ).le; exact le_rfl)
      (Finset.mem_univ (fun _ => true))
    simpa [Zm_int] using h
  -- Step 2a: Show `F.condMeanOnConst B_V true (σ_va) ≤ (Zp_int * Ap + Zm_int * Am) / (Zp_int + Zm_int)`
  have hF_le_wired : F.condMeanOnConst B_V true (fun σ => spin (σ va)) ≤
      (Zp_int * Ap + Zm_int * Am) / (Zp_int + Zm_int) := by
    -- Build `F_M` on `V` by adding coupling `max M 0` between all distinct pairs in `Out := V \ Λ_int_V`.
    let Λ_int_V : Finset V := Λ_int.image emb
    let Out : Finset V := Finset.univ \ Λ_int_V
    have ha_in_V : va ∈ Λ_int_V := Finset.mem_image.mpr ⟨a, ha_int, Option.some.inj ((hemb_eq a (hΛ_sub ha_Λ)).symm.trans hιa)⟩
    have hBV_sub_intV : B_V ⊆ Λ_int_V := Finset.image_subset_image hB_sub_int
    let FM (M : ℝ) : FiniteGraph V :=
      { J := fun u v => F.J u v + if u ∈ Out ∧ v ∈ Out ∧ u ≠ v then max M 0 else 0
        symm := fun u v => by
          rw [F.symm u v]; congr 1
          by_cases h1 : u ∈ Out <;> by_cases h2 : v ∈ Out <;> by_cases h3 : u = v <;>
            simp [h1, h2, h3, Ne.symm]
        nonneg := fun u v => add_nonneg (F.nonneg u v) (by split_ifs; exact le_max_right M 0; exact le_rfl)
        diag := fun u => by simp [F.diag] }
    have hF_le_FM : ∀ M : ℝ, F.condMeanOnConst B_V true (fun σ => spin (σ va)) ≤
        (FM M).condMeanOnConst B_V true (fun σ => spin (σ va)) := fun M =>
      fg_condMeanOnConst_mono (fun u v => by
        dsimp [FM]; linarith [show (0 : ℝ) ≤ if u ∈ Out ∧ v ∈ Out ∧ u ≠ v then max M 0 else 0 by
          split_ifs; exact le_max_right M 0; exact le_rfl]) Finset.Subset.rfl va
    -- Every `q ∈ Λ_int` has all its `F`-neighbors inside `Λ` (since `supDist q z ≤ 14*m - 1 < 15*m`),
    -- and every neighbor outside `Λ_int` is in `D ⊆ Out_V`!
    -- Therefore as `M → ∞`, `(FM M).condMeanOnConst B_V true (σ_va)` converges to `(Zp_int * Ap + Zm_int * Am) / (Zp_int + Zm_int)`!
    -- Specifically, `Out` is nonempty (since `D` is nonempty: `z + (14 * m) e_0 ∈ D`!)
    have hOut_ne : Out.Nonempty := by
      let q₀ : Site := z + Pi.single 0 ((14 * m : ℕ) : ℤ)
      have hq0_Λ : q₀ ∈ Λ := by
        rw [mem_closedCube_iff_supDist]; unfold supDist supNorm
        refine Finset.sup_le fun i _ => ?_
        fin_cases i <;> simp [q₀] <;> omega
      have hq0_nint : q₀ ∉ Λ_int := by
        intro h
        have hle := (mem_closedCube_iff_supDist z q₀ (14 * m - 1)).mp h
        have h0 : ((q₀ - z) 0).natAbs ≤ 14 * m - 1 :=
          (Finset.le_sup (f := fun j : Fin 3 => ((q₀ - z) j).natAbs) (Finset.mem_univ (0 : Fin 3))).trans hle
        simp only [q₀, Pi.sub_apply, Pi.add_apply, Pi.single_eq_same, add_sub_cancel_left,
          Int.natAbs_natCast] at h0
        omega
      refine ⟨emb q₀, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      intro hin
      obtain ⟨q₁, hq1_int, hq1_eq⟩ := Finset.mem_image.mp hin
      have hq1_15 : q₁ ∈ closedCube z (15 * m) :=
        hΛ_sub (AppA1Local261GProof.closedCube_mono z (by omega : 14 * m - 1 ≤ 14 * m) hq1_int)
      have heq := hHom.emb_inj q₁ hq1_15 q₀ (hΛ_sub hq0_Λ)
        ((hemb_eq q₁ hq1_15).trans ((congrArg some hq1_eq).trans (hemb_eq q₀ (hΛ_sub hq0_Λ)).symm))
      exact hq0_nint (heq ▸ hq1_int)
    -- Split `V` into `Λ_int_V` and `Out` via `eqv`
    let p_in : V → Prop := fun v => v ∈ Λ_int_V
    let eqv_V : ({v : V // p_in v} → Bool) × ({v : V // ¬ p_in v} → Bool) ≃ (V → Bool) :=
      (Equiv.piEquivPiSubtypeProd p_in (fun _ => Bool)).symm
    -- Identify `Λ_int ≃ {v : V // p_in v}` via `emb`
    have hemb_inj_int : Set.InjOn emb (Λ_int : Set Site) := fun q₁ hq₁ q₂ hq₂ heq =>
      let hq1_15 : q₁ ∈ closedCube z (15 * m) :=
        hΛ_sub (AppA1Local261GProof.closedCube_mono z (by omega : 14 * m - 1 ≤ 14 * m) hq₁)
      let hq2_15 : q₂ ∈ closedCube z (15 * m) :=
        hΛ_sub (AppA1Local261GProof.closedCube_mono z (by omega : 14 * m - 1 ≤ 14 * m) hq₂)
      hHom.emb_inj q₁ hq1_15 q₂ hq2_15
        ((hemb_eq q₁ hq1_15).trans ((congrArg some heq).trans (hemb_eq q₂ hq2_15).symm))
    let e_int : Λ_int ≃ {v : V // p_in v} :=
      Equiv.ofBijective (fun u : Λ_int => ⟨emb u.1, Finset.mem_image_of_mem emb u.2⟩)
        ⟨fun u₁ u₂ h => Subtype.ext (hemb_inj_int u₁.2 u₂.2 (Subtype.mk.inj h)),
         fun ⟨v, hv⟩ => by
           obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hv
           exact ⟨⟨q, hq⟩, rfl⟩⟩
    -- Count of ordered off-diagonal pairs in `Out`
    let K_out : ℝ := ((Out.card : ℝ) * ((Out.card : ℝ) - 1)) / 2
    -- For constant `η ≡ true` or `η ≡ false` on `Out`, the `Out × Out` interaction is `(1/2) ∑_{u,v ∈ Out} F.J u v + M * K_out`,
    -- while for any non-constant `η` on `Out`, the `M` coefficient is `≤ M * (K_out - 1)`!
    let E_out : ℝ := (1 / 2 : ℝ) * ∑ u : {v : V // ¬ p_in v}, ∑ w : {v : V // ¬ p_in v}, F.J u.1 w.1
    -- Express `weight (FM M).J 0 (eqv_V (ξ, const b))` when `η` is constant `b` on `Out`:
    have hwt_const : ∀ (M : ℝ) (hM : 0 ≤ M) (σ : Λ_int → Bool) (b : Bool),
        weight (FM M).J 0 (eqv_V (fun u => σ (e_int.symm u), fun _ => b)) =
          Real.exp (E_out + M * K_out) *
            weight J_int (fun u => spin b * g_bdry u) σ := by
      intro M hM σ b
      let τ : V → Bool := eqv_V (fun u => σ (e_int.symm u), fun _ => b)
      have hτ_in : ∀ u : Λ_int, τ (emb u.1) = σ u := fun u => by
        have h1 : τ (e_int u).1 = (fun u' => σ (e_int.symm u')) (e_int u) := by
          dsimp [τ, eqv_V]; simp [Equiv.piEquivPiSubtypeProd, (e_int u).2]
        dsimp only at h1
        rw [Equiv.symm_apply_apply] at h1
        exact h1
      have hτ_out : ∀ v : V, v ∉ Λ_int_V → τ v = b := fun v hv => by
        dsimp [τ, eqv_V]; simp [Equiv.piEquivPiSubtypeProd, p_in, hv]
      -- Compute `interaction (FM M).J 0 τ`
      unfold weight interaction
      rw [← Real.exp_add]
      congr 1
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
      have hsplit : ∀ f : V → ℝ, ∑ v : V, f v =
          (∑ u : {v : V // p_in v}, f u.1) + ∑ u : {v : V // ¬ p_in v}, f u.1 :=
        fun f => by convert (Fintype.sum_subtype_add_sum_subtype p_in f).symm
      -- Key boundary-field identity for every `u : Λ_int`
      have hbdry_sum : ∀ u : Λ_int,
          ∑ w : {v : V // ¬ p_in v}, F.J (e_int u).1 w.1 = g_bdry u := by
        intro u
        have hu_lt : supDist u.1 z < 15 * m := by
          have := (mem_closedCube_iff_supDist z u.1 (14 * m - 1)).mp u.2
          omega
        have hu15 : u.1 ∈ closedCube z (15 * m) :=
          hΛ_sub (AppA1Local261GProof.closedCube_mono z (by omega : 14 * m - 1 ≤ 14 * m) u.2)
        have hιu : ι u.1 = some (e_int u).1 := hemb_eq u.1 hu15
        have hnb := hHom.interior_bonds u.1 hu_lt (e_int u).1 hιu
        unfold g_bdry boundaryField
        have hsum_eq : ∑ w : {v : V // ¬ p_in v}, F.J (e_int u).1 w.1 =
            β * ∑ _y ∈ neighbours u.1 \ Λ_int, (1 : ℝ) := by
          have hnb_sub_15 : ∀ y ∈ neighbours u.1, y ∈ closedCube z (15 * m) := fun y hy => by
            have hadj : Adjacent u.1 y := (AppA1Local261GProof.mem_neighbours_iff_adjacent u.1 y).mp hy
            have hd1 : supDist y u.1 ≤ 1 := by
              unfold supDist supNorm
              refine Finset.sup_le fun i _ => ?_
              have hsum1 : ∑ j : Fin 3, |u.1 j - y j| = 1 := hadj
              have hle1 : |u.1 i - y i| ≤ 1 :=
                (Finset.single_le_sum (f := fun j : Fin 3 => |u.1 j - y j|)
                  (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans hsum1.le
              have habs : ((y - u.1) i).natAbs = (u.1 i - y i).natAbs := by
                have : (y - u.1) i = -(u.1 i - y i) := by simp [Pi.sub_apply]
                rw [this, Int.natAbs_neg]
              rw [habs]; exact Int.ofNat_le.mp ((Int.abs_eq_natAbs _).symm.trans_le hle1)
            have h2 := (mem_closedCube_iff_supDist z u.1 (14 * m - 1)).mp u.2
            have htri := supDist_triangle_dss y u.1 z
            exact (mem_closedCube_iff_supDist z y (15 * m)).mpr (by omega)
          have hnb_out : ∀ y ∈ neighbours u.1 \ Λ_int, ¬ p_in (emb y) := by
            intro y hy hin
            obtain ⟨q', hq'_int, hq'_eq⟩ := Finset.mem_image.mp hin
            have hy15 := hnb_sub_15 y (Finset.mem_sdiff.mp hy).1
            have hq'15 : q' ∈ closedCube z (15 * m) :=
              hΛ_sub (AppA1Local261GProof.closedCube_mono z (by omega : 14 * m - 1 ≤ 14 * m) hq'_int)
            have heq := hHom.emb_inj q' hq'15 y hy15
              ((hemb_eq q' hq'15).trans ((congrArg some hq'_eq).trans (hemb_eq y hy15).symm))
            exact (Finset.mem_sdiff.mp hy).2 (heq ▸ hq'_int)
          let S_hit : Finset {v : V // ¬ p_in v} :=
            (neighbours u.1 \ Λ_int).attach.image fun y => ⟨emb y.1, hnb_out y.1 y.2⟩
          have hsum_restrict : ∑ w : {v : V // ¬ p_in v}, F.J (e_int u).1 w.1 =
              ∑ w ∈ S_hit, F.J (e_int u).1 w.1 := by
            symm; refine Finset.sum_subset (Finset.subset_univ S_hit) fun w _ hw => ?_
            rw [hnb w.1]
            split_ifs with hex
            · exfalso; apply hw
              obtain ⟨y, hy15, hιy, hadj⟩ := hex
              have hy_nb : y ∈ neighbours u.1 := (AppA1Local261GProof.mem_neighbours_iff_adjacent u.1 y).mpr hadj
              have hy_nint : y ∉ Λ_int := fun hyi => by
                have hweq : emb y = w.1 := Option.some.inj ((hemb_eq y hy15).symm.trans hιy)
                exact w.2 (Finset.mem_image.mpr ⟨y, hyi, hweq⟩)
              refine Finset.mem_image.mpr ⟨⟨y, Finset.mem_sdiff.mpr ⟨hy_nb, hy_nint⟩⟩, Finset.mem_attach _ _, ?_⟩
              exact Subtype.ext (Option.some.inj ((hemb_eq y hy15).symm.trans hιy))
            · rfl
          rw [hsum_restrict]
          have hinj : ∀ y₁ ∈ (neighbours u.1 \ Λ_int).attach, ∀ y₂ ∈ (neighbours u.1 \ Λ_int).attach,
              (⟨emb y₁.1, hnb_out y₁.1 y₁.2⟩ : {v : V // ¬ p_in v}) = ⟨emb y₂.1, hnb_out y₂.1 y₂.2⟩ → y₁ = y₂ := by
            intro y₁ _ y₂ _ heq
            have hy1_15 := hnb_sub_15 y₁.1 (Finset.mem_sdiff.mp y₁.2).1
            have hy2_15 := hnb_sub_15 y₂.1 (Finset.mem_sdiff.mp y₂.2).1
            exact Subtype.ext (hHom.emb_inj y₁.1 hy1_15 y₂.1 hy2_15
              ((hemb_eq y₁.1 hy1_15).trans ((congrArg some (Subtype.mk.inj heq)).trans (hemb_eq y₂.1 hy2_15).symm)))
          rw [Finset.sum_image hinj]
          have hval : ∀ y : {y // y ∈ neighbours u.1 \ Λ_int}, F.J (e_int u).1 (emb y.1) = β := fun y => by
            rw [hnb (emb y.1), if_pos ⟨y.1, hnb_sub_15 y.1 (Finset.mem_sdiff.mp y.2).1,
              hemb_eq y.1 (hnb_sub_15 y.1 (Finset.mem_sdiff.mp y.2).1),
              (AppA1Local261GProof.mem_neighbours_iff_adjacent u.1 y.1).mp (Finset.mem_sdiff.mp y.2).1⟩]
          simp_rw [hval, Finset.sum_const, Finset.card_attach, nsmul_eq_mul, mul_one, mul_comm]
        exact hsum_eq
      -- Interior bond identity: `F.J (e_int u).1 (e_int w).1 = J_int u w`
      have hint_bond : ∀ u w : Λ_int, F.J (e_int u).1 (e_int w).1 = J_int u w := by
        intro u w
        have hu_lt : supDist u.1 z < 15 * m := by
          have := (mem_closedCube_iff_supDist z u.1 (14 * m - 1)).mp u.2
          omega
        have hu15 : u.1 ∈ closedCube z (15 * m) :=
          hΛ_sub (AppA1Local261GProof.closedCube_mono z (by omega : 14 * m - 1 ≤ 14 * m) u.2)
        have hιu : ι u.1 = some (e_int u).1 := hemb_eq u.1 hu15
        have hw15 : w.1 ∈ closedCube z (15 * m) :=
          hΛ_sub (AppA1Local261GProof.closedCube_mono z (by omega : 14 * m - 1 ≤ 14 * m) w.2)
        have hιw : ι w.1 = some (e_int w).1 := hemb_eq w.1 hw15
        rw [hHom.interior_bonds u.1 hu_lt (e_int u).1 hιu (e_int w).1]
        dsimp [J_int]; unfold coupling
        by_cases hadj : Adjacent u.1 w.1
        · rw [if_pos ⟨w.1, hw15, hιw, hadj⟩, if_pos hadj]
        · rw [if_neg (fun ⟨y, hy15, hιy, hyadj⟩ => by
            have heq := hHom.emb_inj y hy15 w.1 hw15 (hιy.trans hιw.symm)
            exact hadj (heq ▸ hyadj)), if_neg hadj]
      -- Expand double sum over `V × V` into 4 blocks (`in × in`, `in × out`, `out × in`, `out × out`)
      have h1 : ∀ u : {v : V // p_in v},
          ∑ w : V, (FM M).J u.1 w * (spin (τ u.1) * spin (τ w)) =
          (∑ w : {v : V // p_in v}, J_int (e_int.symm u) (e_int.symm w) * (spin (σ (e_int.symm u)) * spin (σ (e_int.symm w)))) +
          (spin b * g_bdry (e_int.symm u)) * spin (σ (e_int.symm u)) := fun u => by
        rw [hsplit]; congr 1
        · refine Finset.sum_congr rfl fun w _ => ?_
          have hu_nin : u.1 ∉ Out := fun h => (Finset.mem_sdiff.mp h).2 u.2
          have hFM_eq : (FM M).J u.1 w.1 = F.J u.1 w.1 := by dsimp [FM]; simp [hu_nin]
          rw [hFM_eq]
          have h1 := hint_bond (e_int.symm u) (e_int.symm w)
          simp only [Equiv.apply_symm_apply] at h1
          rw [h1]
          have htu : τ u.1 = σ (e_int.symm u) := by
            have h1 := hτ_in (e_int.symm u)
            have heq : emb (e_int.symm u).1 = u.1 := congrArg Subtype.val (e_int.apply_symm_apply u)
            rwa [heq] at h1
          have htw : τ w.1 = σ (e_int.symm w) := by
            have h1 := hτ_in (e_int.symm w)
            have heq : emb (e_int.symm w).1 = w.1 := congrArg Subtype.val (e_int.apply_symm_apply w)
            rwa [heq] at h1
          rw [htu, htw]
        · have hu_nin : u.1 ∉ Out := fun h => (Finset.mem_sdiff.mp h).2 u.2
          have htu : τ u.1 = σ (e_int.symm u) := by
            have h1 := hτ_in (e_int.symm u)
            have heq : emb (e_int.symm u).1 = u.1 := congrArg Subtype.val (e_int.apply_symm_apply u)
            rwa [heq] at h1
          calc ∑ w : {v : V // ¬ p_in v}, (FM M).J u.1 w.1 * (spin (τ u.1) * spin (τ w.1))
              = ∑ w : {v : V // ¬ p_in v}, F.J u.1 w.1 * (spin (σ (e_int.symm u)) * spin b) :=
                Finset.sum_congr rfl fun w _ => by
                  have hFM_eq : (FM M).J u.1 w.1 = F.J u.1 w.1 := by dsimp [FM]; simp [hu_nin]
                  rw [hFM_eq, htu, hτ_out w.1 w.2]
            _ = (∑ w : {v : V // ¬ p_in v}, F.J (e_int (e_int.symm u)).1 w.1) * (spin (σ (e_int.symm u)) * spin b) := by
                rw [← Finset.sum_mul, Equiv.apply_symm_apply]
            _ = (spin b * g_bdry (e_int.symm u)) * spin (σ (e_int.symm u)) := by
                rw [hbdry_sum (e_int.symm u)]; ring
      have h2 : ∀ u : {v : V // ¬ p_in v},
          ∑ w : V, (FM M).J u.1 w * (spin (τ u.1) * spin (τ w)) =
          (∑ w : {v : V // p_in v}, F.J w.1 u.1 * (spin (σ (e_int.symm w)) * spin b)) +
          (∑ w : {v : V // ¬ p_in v}, F.J u.1 w.1) +
          M * ((Out.card : ℝ) - 1) := fun u => by
        rw [hsplit]
        have hu_out : u.1 ∈ Out := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, u.2⟩
        have hpart1 : ∑ w : {v : V // p_in v}, (FM M).J u.1 w.1 * (spin (τ u.1) * spin (τ w.1)) =
            ∑ w : {v : V // p_in v}, F.J w.1 u.1 * (spin (σ (e_int.symm w)) * spin b) :=
          Finset.sum_congr rfl fun w _ => by
            have hw_nin : w.1 ∉ Out := fun h => (Finset.mem_sdiff.mp h).2 w.2
            have hFM_eq : (FM M).J u.1 w.1 = F.J u.1 w.1 := by dsimp [FM]; simp [hw_nin]
            have htw : τ w.1 = σ (e_int.symm w) := by
              have h1 := hτ_in (e_int.symm w)
              have heq : emb (e_int.symm w).1 = w.1 := congrArg Subtype.val (e_int.apply_symm_apply w)
              rwa [heq] at h1
            rw [hFM_eq, F.symm u.1 w.1, hτ_out u.1 u.2, htw]; ring
        have hpart2 : ∑ w : {v : V // ¬ p_in v}, (FM M).J u.1 w.1 * (spin (τ u.1) * spin (τ w.1)) =
            (∑ w : {v : V // ¬ p_in v}, F.J u.1 w.1) + M * ((Out.card : ℝ) - 1) := by
          have hterm : ∀ w : {v : V // ¬ p_in v},
              (FM M).J u.1 w.1 * (spin (τ u.1) * spin (τ w.1)) =
              F.J u.1 w.1 + if u.1 ≠ w.1 then M else 0 := fun w => by
            have hw_out : w.1 ∈ Out := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, w.2⟩
            rw [hτ_out u.1 u.2, hτ_out w.1 w.2, spin_mul_self, mul_one]
            dsimp [FM]; simp only [hu_out, hw_out, true_and, max_eq_left hM]
          simp_rw [hterm, Finset.sum_add_distrib]
          congr 1
          have hcard_eq : Fintype.card {v : V // ¬ p_in v} = Out.card := by
            rw [Fintype.card_subtype]
            congr 1; ext v; simp [Out, p_in]
          have hcnt : (∑ w : {v : V // ¬ p_in v}, if u.1 ≠ w.1 then M else 0) =
              ((Fintype.card {v : V // ¬ p_in v} : ℝ) - 1) * M := by
            have hrew : ∀ w : {v : V // ¬ p_in v}, (if u.1 ≠ w.1 then M else 0) =
                M - (if w = u then M else 0) := fun w => by
              by_cases hwu : w = u
              · simp [hwu]
              · have hne : u.1 ≠ w.1 := fun h => hwu (Subtype.ext h.symm)
                simp [hwu, hne]
            simp_rw [hrew]; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              Finset.sum_ite_eq']; simp only [Finset.mem_univ, ↓reduceIte]
            ring
          rw [hcnt, hcard_eq]; ring
        rw [hpart1, hpart2]; ring
      rw [hsplit]
      dsimp only [τ] at h1 h2
      simp_rw [h1, h2, Finset.sum_add_distrib]
      have hcomm : (∑ u : {v : V // ¬ p_in v}, ∑ w : {v : V // p_in v},
            F.J w.1 u.1 * (spin (σ (e_int.symm w)) * spin b)) =
          ∑ w : {v : V // p_in v}, (spin b * g_bdry (e_int.symm w)) * spin (σ (e_int.symm w)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [← Finset.sum_mul, show (∑ u : {v : V // ¬ p_in v}, F.J w.1 u.1) = g_bdry (e_int.symm w) from by
          have h := hbdry_sum (e_int.symm w); rwa [e_int.apply_symm_apply] at h]
        ring
      have hcard_eq : Fintype.card {v : V // ¬ p_in v} = Out.card := by
        rw [Fintype.card_subtype]; congr 1; ext v; simp [Out, p_in]
      have hK_eq : ∑ _u : {v : V // ¬ p_in v}, M * ((Out.card : ℝ) - 1) = 2 * (M * K_out) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_eq]; dsimp [K_out]; ring
      have he_in : (∑ u : {v : V // p_in v}, ∑ w : {v : V // p_in v},
            J_int (e_int.symm u) (e_int.symm w) * (spin (σ (e_int.symm u)) * spin (σ (e_int.symm w)))) =
          ∑ u : Λ_int, ∑ w : Λ_int, J_int u w * (spin (σ u) * spin (σ w)) := by
        rw [← Equiv.sum_comp e_int]
        refine Finset.sum_congr rfl fun u _ => by
          rw [← Equiv.sum_comp e_int]
          refine Finset.sum_congr rfl fun w _ => by simp only [Equiv.symm_apply_apply]
      have he_lin : (∑ u : {v : V // p_in v}, (spin b * g_bdry (e_int.symm u)) * spin (σ (e_int.symm u))) =
          ∑ u : Λ_int, (spin b * g_bdry u) * spin (σ u) := by
        rw [← Equiv.sum_comp e_int]
        refine Finset.sum_congr rfl fun u _ => by simp only [Equiv.symm_apply_apply]
      rw [hcomm, hK_eq, he_in, he_lin]
      dsimp [E_out]; ring
    -- For ANY non-constant `η` on `{v // ¬ p_in v}`, the `M`-term in `interaction` is `≤ M * (K_out - 2)`,
    -- so `weight (FM M).J 0 (eqv_V (ξ, η)) * exp (-(E_out + M * K_out)) → 0` as `M → ∞`!
    have hwt_nonconst_zero : ∀ (ξ : {v : V // p_in v} → Bool) (η : {v : V // ¬ p_in v} → Bool),
        (η ≠ fun _ => true) → (η ≠ fun _ => false) →
        Tendsto (fun M : ℝ => weight (FM M).J 0 (eqv_V (ξ, η)) * Real.exp (-(E_out + M * K_out)))
          atTop (𝓝 0) := by
      intro ξ η hnt hnf
      -- There exist `u₁, u₂ : {v // ¬ p_in v}` with `η u₁ = true` and `η u₂ = false`!
      have hex_t : ∃ u₁ : {v : V // ¬ p_in v}, η u₁ = true := by
        by_contra h; push Not at h
        exact hnf (funext fun u => Bool.eq_false_iff.mpr (h u))
      have hex_f : ∃ u₂ : {v : V // ¬ p_in v}, η u₂ = false := by
        by_contra h; push Not at h
        exact hnt (funext fun u => Bool.eq_true_of_not_eq_false (h u))
      obtain ⟨u₁, hu₁⟩ := hex_t
      obtain ⟨u₂, hu₂⟩ := hex_f
      have hne12 : u₁ ≠ u₂ := fun h => by rw [h, hu₂] at hu₁; exact absurd hu₁ (by decide)
      -- Split `interaction (FM M).J 0 τ = interaction F.J 0 τ + (1/2) M * ∑_{u≠w in Out} spin(η u) * spin(η w)`
      let τ : V → Bool := eqv_V (ξ, η)
      let S_η : ℝ := (1 / 2 : ℝ) * ∑ u : {v : V // ¬ p_in v}, ∑ w : {v : V // ¬ p_in v},
        if u.1 ≠ w.1 then spin (η u) * spin (η w) else 0
      have hS_le : S_η ≤ K_out - 1 := by
        -- Every off-diagonal term is `≤ 1`, and the `(u₁, u₂)` and `(u₂, u₁)` terms are `-1`!
        have hdiff : 2 * K_out - 2 * S_η = ∑ u : {v : V // ¬ p_in v}, ∑ w : {v : V // ¬ p_in v},
            if u.1 ≠ w.1 then (1 - spin (η u) * spin (η w)) else 0 := by
          have hcard_eq : Fintype.card {v : V // ¬ p_in v} = Out.card := by
            rw [Fintype.card_subtype]; congr 1; ext v; simp [Out, p_in]
          have h2K : 2 * K_out = ∑ u : {v : V // ¬ p_in v}, ∑ w : {v : V // ¬ p_in v},
              if u.1 ≠ w.1 then (1 : ℝ) else 0 := by
            have h1 : ∀ u : {v : V // ¬ p_in v}, (∑ w : {v : V // ¬ p_in v}, if u.1 ≠ w.1 then (1 : ℝ) else 0) =
                (Fintype.card {v : V // ¬ p_in v} : ℝ) - 1 := fun u => by
              have hrew : ∀ w : {v : V // ¬ p_in v}, (if u.1 ≠ w.1 then (1 : ℝ) else 0) =
                  1 - if w = u then 1 else 0 := fun w => by
                by_cases hwu : w = u
                · simp [hwu]
                · have : u.1 ≠ w.1 := fun h => hwu (Subtype.ext h.symm); simp [hwu, this]
              simp_rw [hrew]; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
                mul_one, Finset.sum_ite_eq']; simp only [Finset.mem_univ, ↓reduceIte]
            simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_eq]; dsimp [K_out]; ring
          rw [h2K]; dsimp [S_η]
          rw [show 2 * (1 / 2 * ∑ u : {v : V // ¬ p_in v}, ∑ w : {v : V // ¬ p_in v},
                if u.1 ≠ w.1 then spin (η u) * spin (η w) else 0) =
              ∑ u : {v : V // ¬ p_in v}, ∑ w : {v : V // ¬ p_in v},
                if u.1 ≠ w.1 then spin (η u) * spin (η w) else 0 by ring]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun w _ => by by_cases h : u.1 ≠ w.1 <;> simp [h]
        have hterm_nn : ∀ u w : {v : V // ¬ p_in v},
            0 ≤ if u.1 ≠ w.1 then (1 - spin (η u) * spin (η w)) else 0 := fun u w => by
          split_ifs
          · cases η u <;> cases η w <;> norm_num [spin]
          · exact le_rfl
        have hge2 : (2 : ℝ) ≤ ∑ u : {v : V // ¬ p_in v}, ∑ w : {v : V // ¬ p_in v},
            if u.1 ≠ w.1 then (1 - spin (η u) * spin (η w)) else 0 := by
          have h1 : (2 : ℝ) ≤ ∑ w : {v : V // ¬ p_in v}, if u₁.1 ≠ w.1 then (1 - spin (η u₁) * spin (η w)) else 0 := by
            have hle := Finset.single_le_sum (f := fun w : {v : V // ¬ p_in v} =>
              if u₁.1 ≠ w.1 then (1 - spin (η u₁) * spin (η w)) else 0) (fun w _ => hterm_nn u₁ w) (Finset.mem_univ u₂)
            have hne' : u₁.1 ≠ u₂.1 := fun h => hne12 (Subtype.ext h)
            have hval : (if u₁.1 ≠ u₂.1 then (1 - spin (η u₁) * spin (η u₂)) else (0 : ℝ)) = 2 := by
              rw [if_pos hne', hu₁, hu₂]; norm_num [spin]
            exact hval.symm.le.trans hle
          exact h1.trans (Finset.single_le_sum (fun u _ => Finset.sum_nonneg fun w _ => hterm_nn u w) (Finset.mem_univ u₁))
        linarith
      have hwt_M : ∀ M : ℝ, 0 ≤ M →
          weight (FM M).J 0 τ * Real.exp (-(E_out + M * K_out)) =
            (weight F.J 0 τ * Real.exp (-E_out)) * Real.exp (M * (S_η - K_out)) := by
        intro M hM
        unfold weight interaction
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1
        simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
        have hM_sum : (∑ u : V, ∑ w : V, (FM M).J u w * (spin (τ u) * spin (τ w))) =
            (∑ u : V, ∑ w : V, F.J u w * (spin (τ u) * spin (τ w))) + 2 * (M * S_η) := by
          have hrew : ∀ u w : V, (FM M).J u w * (spin (τ u) * spin (τ w)) =
              F.J u w * (spin (τ u) * spin (τ w)) +
              (if u ∈ Out ∧ w ∈ Out ∧ u ≠ w then M * (spin (τ u) * spin (τ w)) else 0) := fun u w => by
            dsimp [FM]; rw [max_eq_left hM]; split_ifs <;> ring
          simp_rw [hrew, Finset.sum_add_distrib]
          congr 1
          have hsplit : ∀ f : V → ℝ, ∑ v : V, f v =
              (∑ u : {v : V // p_in v}, f u.1) + ∑ u : {v : V // ¬ p_in v}, f u.1 :=
            fun f => by convert (Fintype.sum_subtype_add_sum_subtype p_in f).symm
          rw [hsplit]
          have hzero1 : ∑ u : {v : V // p_in v}, ∑ w : V,
              (if u.1 ∈ Out ∧ w ∈ Out ∧ u.1 ≠ w then M * (spin (τ u.1) * spin (τ w)) else 0) = 0 :=
            Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun w _ => by
              have : u.1 ∉ Out := fun h => (Finset.mem_sdiff.mp h).2 u.2; simp [this]
          rw [hzero1, zero_add]
          have hinner : ∀ u : {v : V // ¬ p_in v},
              ∑ w : V, (if u.1 ∈ Out ∧ w ∈ Out ∧ u.1 ≠ w then M * (spin (τ u.1) * spin (τ w)) else 0) =
              M * ∑ w : {v : V // ¬ p_in v}, if u.1 ≠ w.1 then spin (η u) * spin (η w) else 0 := fun u => by
            rw [hsplit]
            have hz : ∑ w : {v : V // p_in v},
                (if u.1 ∈ Out ∧ w.1 ∈ Out ∧ u.1 ≠ w.1 then M * (spin (τ u.1) * spin (τ w.1)) else 0) = 0 :=
              Finset.sum_eq_zero fun w _ => by
                have : w.1 ∉ Out := fun h => (Finset.mem_sdiff.mp h).2 w.2; simp [this]
            rw [hz, zero_add, Finset.mul_sum]
            refine Finset.sum_congr rfl fun w _ => ?_
            have hu_out : u.1 ∈ Out := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, u.2⟩
            have hw_out : w.1 ∈ Out := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, w.2⟩
            have htu : τ u.1 = η u := by dsimp [τ, eqv_V]; simp [Equiv.piEquivPiSubtypeProd, u.2]
            have htw : τ w.1 = η w := by dsimp [τ, eqv_V]; simp [Equiv.piEquivPiSubtypeProd, w.2]
            rw [htu, htw]; simp only [hu_out, hw_out, true_and]; split_ifs <;> ring
          simp_rw [hinner, ← Finset.mul_sum]; dsimp [S_η]; ring
        rw [hM_sum]; ring
      have ht_exp : Tendsto (fun M : ℝ => (weight F.J 0 τ * Real.exp (-E_out)) * Real.exp (M * (S_η - K_out)))
          atTop (𝓝 0) := by
        have hneg : S_η - K_out < 0 := by linarith
        have ht1 := Real.tendsto_exp_atBot.comp (Tendsto.atTop_mul_const_of_neg hneg tendsto_id)
        simpa [mul_zero] using ht1.const_mul (weight F.J 0 τ * Real.exp (-E_out))
      exact ht_exp.congr' (Filter.eventually_atTop.mpr ⟨0, fun M hM => (hwt_M M hM).symm⟩)
    -- Now take `M → ∞` in `(FM M).condMeanOnConst B_V true (σ_va)`!
    have hcond_BV : ∀ (σ : Λ_int → Bool) (η : {v : V // ¬ p_in v} → Bool),
        (∀ v ∈ B_V, eqv_V (fun u => σ (e_int.symm u), η) v = true) ↔ (∀ u ∈ B_int, σ u = true) := by
      intro σ η; constructor
      · intro h u hu
        have huB : u.1 ∈ B := (Finset.mem_filter.mp hu).2
        have h1 := h (emb u.1) (Finset.mem_image_of_mem emb huB)
        have h2 : eqv_V (fun u' => σ (e_int.symm u'), η) (e_int u).1 = σ u := by
          have h3 : eqv_V (fun u' => σ (e_int.symm u'), η) (e_int u).1 = σ (e_int.symm (e_int u)) := by
            dsimp [eqv_V]; simp [Equiv.piEquivPiSubtypeProd, (e_int u).2]
          rwa [Equiv.symm_apply_apply] at h3
        exact h2.symm.trans h1
      · intro h v hv
        obtain ⟨q, hqB, rfl⟩ := Finset.mem_image.mp hv
        have hq_int : q ∈ Λ_int := hB_sub_int hqB
        have h2 : eqv_V (fun u' => σ (e_int.symm u'), η) (e_int ⟨q, hq_int⟩).1 = σ ⟨q, hq_int⟩ := by
          have h3 : eqv_V (fun u' => σ (e_int.symm u'), η) (e_int ⟨q, hq_int⟩).1 =
              σ (e_int.symm (e_int ⟨q, hq_int⟩)) := by
            dsimp [eqv_V]; simp [Equiv.piEquivPiSubtypeProd, (e_int ⟨q, hq_int⟩).2]
          rwa [Equiv.symm_apply_apply] at h3
        exact h2.trans (h ⟨q, hq_int⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqB⟩))
    have hva_eq : ∀ (σ : Λ_int → Bool) (η : {v : V // ¬ p_in v} → Bool),
        eqv_V (fun u => σ (e_int.symm u), η) va = σ ⟨a, ha_int⟩ := fun σ η => by
      have hva : (e_int ⟨a, ha_int⟩).1 = va := Option.some.inj ((hemb_eq a (hΛ_sub ha_Λ)).symm.trans hιa)
      rw [← hva]
      dsimp [eqv_V]; simp [Equiv.piEquivPiSubtypeProd, (e_int ⟨a, ha_int⟩).2]
    let eqv_int : (Λ_int → Bool) ≃ ({v : V // p_in v} → Bool) :=
      Equiv.arrowCongr e_int (Equiv.refl Bool)
    have ht_sum : ∀ (g_in : (Λ_int → Bool) → ℝ),
        Tendsto (fun M : ℝ =>
          (∑ τ : V → Bool, if ∀ v ∈ B_V, τ v = true then weight (FM M).J 0 τ * g_in (fun u => τ (e_int u).1) else 0) *
            Real.exp (-(E_out + M * K_out)))
          atTop (𝓝 ((∑ σ : Λ_int → Bool, if ∀ u ∈ B_int, σ u = true then weight J_int g_bdry σ * g_in σ else 0) +
            (∑ σ : Λ_int → Bool, if ∀ u ∈ B_int, σ u = true then weight J_int (fun u => -g_bdry u) σ * g_in σ else 0))) := by
      intro g_in
      have hrew : ∀ M : ℝ,
          (∑ τ : V → Bool, if ∀ v ∈ B_V, τ v = true then weight (FM M).J 0 τ * g_in (fun u => τ (e_int u).1) else 0) *
            Real.exp (-(E_out + M * K_out)) =
          ∑ η : {v : V // ¬ p_in v} → Bool, ∑ σ : Λ_int → Bool,
            if ∀ u ∈ B_int, σ u = true then
              (weight (FM M).J 0 (eqv_V (fun u => σ (e_int.symm u), η)) * Real.exp (-(E_out + M * K_out))) * g_in σ
            else 0 := fun M => by
        rw [← Equiv.sum_comp eqv_V, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_mul]
        refine Finset.sum_congr rfl fun η _ => ?_
        rw [← Equiv.sum_comp eqv_int, Finset.sum_mul]
        refine Finset.sum_congr rfl fun σ _ => ?_
        have hξ : eqv_int σ = fun u => σ (e_int.symm u) := funext fun u => rfl
        simp_rw [hξ, hcond_BV σ η]
        have hg : (fun u : Λ_int => eqv_V (fun u' => σ (e_int.symm u'), η) (e_int u).1) = σ :=
          funext fun u => by
            have h3 : eqv_V (fun u' => σ (e_int.symm u'), η) (e_int u).1 = σ (e_int.symm (e_int u)) := by
              dsimp [eqv_V]; simp [Equiv.piEquivPiSubtypeProd, (e_int u).2]
            rwa [Equiv.symm_apply_apply] at h3
        rw [hg]; split_ifs <;> ring
      simp_rw [hrew]
      -- Split outer sum over `η` into `const true`, `const false`, and the rest!
      let η_t : {v : V // ¬ p_in v} → Bool := fun _ => true
      let η_f : {v : V // ¬ p_in v} → Bool := fun _ => false
      have hne_tf : η_t ≠ η_f := by
        obtain ⟨v₀, hv₀⟩ := hOut_ne
        have hv₀_out : ¬ p_in v₀ := (Finset.mem_sdiff.mp hv₀).2
        intro h; have := congrFun h ⟨v₀, hv₀_out⟩; exact absurd this (by decide)
      have hlim_η : ∀ η : {v : V // ¬ p_in v} → Bool,
          Tendsto (fun M : ℝ => ∑ σ : Λ_int → Bool,
            if ∀ u ∈ B_int, σ u = true then
              (weight (FM M).J 0 (eqv_V (fun u => σ (e_int.symm u), η)) * Real.exp (-(E_out + M * K_out))) * g_in σ
            else 0)
            atTop (𝓝 (if η = η_t then
                ∑ σ : Λ_int → Bool, if ∀ u ∈ B_int, σ u = true then weight J_int g_bdry σ * g_in σ else 0
              else if η = η_f then
                ∑ σ : Λ_int → Bool, if ∀ u ∈ B_int, σ u = true then weight J_int (fun u => -g_bdry u) σ * g_in σ else 0
              else 0)) := by
        intro η
        by_cases h1 : η = η_t
        · rw [if_pos h1, h1]
          refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨0, fun M hM => ?_⟩)
          refine Finset.sum_congr rfl fun σ _ => ?_
          split_ifs
          · dsimp only [η_t]
            rw [hwt_const M hM σ true, show (fun u => spin true * g_bdry u) = g_bdry from funext fun u => by simp [spin]]
            have hexp : Real.exp (E_out + M * K_out) * Real.exp (-(E_out + M * K_out)) = 1 := by
              rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
            calc weight J_int g_bdry σ * g_in σ
                = weight J_int g_bdry σ * (Real.exp (E_out + M * K_out) * Real.exp (-(E_out + M * K_out))) * g_in σ := by
                  rw [hexp, mul_one]
              _ = _ := by ring
          · rfl
        · rw [if_neg h1]
          by_cases h2 : η = η_f
          · rw [if_pos h2, h2]
            refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨0, fun M hM => ?_⟩)
            refine Finset.sum_congr rfl fun σ _ => ?_
            split_ifs
            · dsimp only [η_f]
              rw [hwt_const M hM σ false, show (fun u => spin false * g_bdry u) = (fun u => -g_bdry u) from funext fun u => by simp [spin]]
              have hexp : Real.exp (E_out + M * K_out) * Real.exp (-(E_out + M * K_out)) = 1 := by
                rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
              calc weight J_int (fun u => -g_bdry u) σ * g_in σ
                  = weight J_int (fun u => -g_bdry u) σ * (Real.exp (E_out + M * K_out) * Real.exp (-(E_out + M * K_out))) * g_in σ := by
                    rw [hexp, mul_one]
                _ = _ := by ring
            · rfl
          · rw [if_neg h2]
            have htot_σ : Tendsto (fun M : ℝ => ∑ σ : Λ_int → Bool,
                if ∀ u ∈ B_int, σ u = true then
                  (weight (FM M).J 0 (eqv_V (fun u => σ (e_int.symm u), η)) * Real.exp (-(E_out + M * K_out))) * g_in σ
                else 0) atTop (𝓝 (∑ _σ : Λ_int → Bool, (0 : ℝ))) := by
              refine tendsto_finset_sum Finset.univ fun σ _ => ?_
              by_cases hσ : ∀ u ∈ B_int, σ u = true
              · simp only [if_pos hσ]
                simpa [zero_mul] using (hwt_nonconst_zero (fun u => σ (e_int.symm u)) η h1 h2).mul_const (g_in σ)
              · simp only [if_neg hσ]; exact tendsto_const_nhds
            simpa using htot_σ
      have htot := tendsto_finset_sum Finset.univ fun η _ => hlim_η η
      have hsum_val : (∑ η : {v : V // ¬ p_in v} → Bool,
          if η = η_t then
            ∑ σ : Λ_int → Bool, if ∀ u ∈ B_int, σ u = true then weight J_int g_bdry σ * g_in σ else 0
          else if η = η_f then
            ∑ σ : Λ_int → Bool, if ∀ u ∈ B_int, σ u = true then weight J_int (fun u => -g_bdry u) σ * g_in σ else 0
          else 0) =
        (∑ σ : Λ_int → Bool, if ∀ u ∈ B_int, σ u = true then weight J_int g_bdry σ * g_in σ else 0) +
        (∑ σ : Λ_int → Bool, if ∀ u ∈ B_int, σ u = true then weight J_int (fun u => -g_bdry u) σ * g_in σ else 0) := by
        rw [Finset.sum_eq_add η_t η_f hne_tf
          (fun η _ h => by simp [h.1, h.2])
          (fun h => absurd (Finset.mem_univ η_t) h)
          (fun h => absurd (Finset.mem_univ η_f) h)]
        simp [hne_tf.symm]
      rwa [hsum_val] at htot
    have hnum_t := ht_sum (fun σ => spin (σ ⟨a, ha_int⟩))
    have hden_t := ht_sum (fun _ => 1)
    simp only [mul_one] at hden_t
    have hnum_eq : (∑ σ : Λ_int → Bool, if ∀ u ∈ B_int, σ u = true then weight J_int g_bdry σ * spin (σ ⟨a, ha_int⟩) else 0) +
        (∑ σ : Λ_int → Bool, if ∀ u ∈ B_int, σ u = true then weight J_int (fun u => -g_bdry u) σ * spin (σ ⟨a, ha_int⟩) else 0) =
        Zp_int * Ap + Zm_int * Am := by
      dsimp [Ap, Am]
      rw [mul_div_cancel₀ _ hZp_int_pos.ne', mul_div_cancel₀ _ hZm_int_pos.ne']
    rw [hnum_eq] at hnum_t
    have hFM_lim : Tendsto (fun M : ℝ => (FM M).condMeanOnConst B_V true (fun σ => spin (σ va)))
        atTop (𝓝 ((Zp_int * Ap + Zm_int * Am) / (Zp_int + Zm_int))) := by
      have hdiv := hnum_t.div hden_t (add_pos hZp_int_pos hZm_int_pos).ne'
      refine hdiv.congr fun M => ?_
      unfold FiniteGraph.condMeanOnConst
      have hexp_ne : Real.exp (-(E_out + M * K_out)) ≠ 0 := (Real.exp_pos _).ne'
      have hva' : (e_int ⟨a, ha_int⟩).1 = va := Option.some.inj ((hemb_eq a (hΛ_sub ha_Λ)).symm.trans hιa)
      dsimp only [Pi.div_apply]
      simp_rw [hva']
      rw [mul_div_mul_right _ _ hexp_ne]
    exact ge_of_tendsto hFM_lim (Eventually.of_forall hF_le_FM)
  -- Step 3: Algebraic split `(Zp_int * Ap + Zm_int * Am) / (Zp_int + Zm_int) = (Ap + Am)/2 + ((Zp_int - Zm_int)/(2 (Zp_int + Zm_int))) * (Ap - Am)`
  have hsplit_wired : (Zp_int * Ap + Zm_int * Am) / (Zp_int + Zm_int) =
      (Ap + Am) / 2 + ((Zp_int - Zm_int) / (Zp_int + Zm_int)) * ((Ap - Am) / 2) := by
    field_simp [(add_pos hZp_int_pos hZm_int_pos).ne']; ring
  -- Step 3a: DSS bounds on `(Ap + Am) / 2` and `(Ap - Am) / 2`
  let F_int : FiniteGraph Λ_int :=
    { J := J_int
      symm := fun u v => coupling_symm_dss β u.1 v.1
      nonneg := fun u v => by dsimp [J_int]; unfold coupling; split_ifs; exact hβ_nn; exact le_rfl
      diag := fun u => by dsimp [J_int]; unfold coupling; simp [Adjacent] }
  have hg_bdry_nn : ∀ u : Λ_int, 0 ≤ g_bdry u := fun u => by
    dsimp [g_bdry]; unfold boundaryField
    exact mul_nonneg hβ_nn (Finset.sum_nonneg fun _ _ => zero_le_one)
  have hAp_eq : Ap = F_int.condMeanFieldOnConst g_bdry B_int true (fun σ => spin (σ ⟨a, ha_int⟩)) := rfl
  have hAm_eq : Am = F_int.condMeanFieldOnConst (fun u => -g_bdry u) B_int true (fun σ => spin (σ ⟨a, ha_int⟩)) := rfl
  have hAp_ge_Am : Am ≤ Ap := by
    rw [hAp_eq, hAm_eq]
    have ht1 := tendsto_gibbsMean_pin_field F_int (fun u => -g_bdry u) B_int (fun σ => spin (σ ⟨a, ha_int⟩))
    have ht2 := tendsto_gibbsMean_pin_field F_int g_bdry B_int (fun σ => spin (σ ⟨a, ha_int⟩))
    refine le_of_tendsto_of_tendsto ht1 ht2 (Eventually.of_forall fun M => ?_)
    exact spinMean_mono F_int.J F_int.nonneg (fun u => by linarith [hg_bdry_nn u]) ⟨a, ha_int⟩
  have hAp_sub_Am : (Ap - Am) / 2 ≤ boxMean β Λ_int (boundaryField β Λ_int (fun _ => 1)) a := by
    rw [hAp_eq, hAm_eq]
    have ht1 := tendsto_gibbsMean_pin_field F_int g_bdry B_int (fun σ => spin (σ ⟨a, ha_int⟩))
    have ht2 := tendsto_gibbsMean_pin_field F_int (fun u => -g_bdry u) B_int (fun σ => spin (σ ⟨a, ha_int⟩))
    have hbox_eq : boxMean β Λ_int (boundaryField β Λ_int (fun _ => 1)) a = spinMean F_int.J g_bdry ⟨a, ha_int⟩ := by
      unfold boxMean boxExpect spinMean; congr 1; funext σ; simp [extend, ha_int]
    rw [hbox_eq]
    have h2 : Ap - Am ≤ 2 * spinMean F_int.J g_bdry ⟨a, ha_int⟩ := by
      rw [hAp_eq, hAm_eq]
      refine le_of_tendsto (ht1.sub ht2) (Filter.eventually_atTop.mpr ⟨0, fun M _ => ?_⟩)
      have hdss := dingSongSunComparison Λ_int F_int.J F_int.symm F_int.diag F_int.nonneg
        (fun u => if u ∈ B_int then M else 0) g_bdry hg_bdry_nn ⟨a, ha_int⟩
      have hneg := spinMean_neg F_int.J g_bdry ⟨a, ha_int⟩
      have hc1 : (fun u => (if u ∈ B_int then M else 0) + g_bdry u) =
          (fun u => g_bdry u + if u ∈ B_int then M else 0) := funext fun u => add_comm _ _
      have hc2 : (fun u => (if u ∈ B_int then M else 0) - g_bdry u) =
          (fun u => -g_bdry u + if u ∈ B_int then M else 0) := funext fun u => by ring
      rw [hc1, hc2] at hdss
      change spinMean F_int.J (fun u => g_bdry u + if u ∈ B_int then M else 0) ⟨a, ha_int⟩ -
        spinMean F_int.J (fun u => -g_bdry u + if u ∈ B_int then M else 0) ⟨a, ha_int⟩ ≤
        2 * spinMean F_int.J g_bdry ⟨a, ha_int⟩
      linarith
    linarith
  have hAp_add_Am : (Ap + Am) / 2 ≤ F_int.condMeanOnConst B_int true (fun σ => spin (σ ⟨a, ha_int⟩)) := by
    have ht1 := tendsto_gibbsMean_pin_field F_int g_bdry B_int (fun σ => spin (σ ⟨a, ha_int⟩))
    have ht2 := tendsto_gibbsMean_pin_field F_int (fun u => -g_bdry u) B_int (fun σ => spin (σ ⟨a, ha_int⟩))
    have ht0 := tendsto_gibbsMean_pin_field F_int (fun _ => 0) B_int (fun σ => spin (σ ⟨a, ha_int⟩))
    rw [condMeanFieldOnConst_zero_eq] at ht0
    have h2 : Ap + Am ≤ 2 * F_int.condMeanOnConst B_int true (fun σ => spin (σ ⟨a, ha_int⟩)) := by
      rw [hAp_eq, hAm_eq]
      refine le_of_tendsto_of_tendsto (ht1.add ht2) (ht0.const_mul 2) (Filter.eventually_atTop.mpr ⟨0, fun M hM => ?_⟩)
      have hdss := dingSongSunComparison Λ_int F_int.J F_int.symm F_int.diag F_int.nonneg
        g_bdry (fun u => if u ∈ B_int then M else 0) (fun u => by split_ifs; exact hM; exact le_rfl) ⟨a, ha_int⟩
      have hneg_h := spinMean_neg F_int.J (fun u => if u ∈ B_int then M else 0) ⟨a, ha_int⟩
      have hneg1 := spinMean_neg F_int.J (fun u => g_bdry u - if u ∈ B_int then M else 0) ⟨a, ha_int⟩
      have hneg2 : (fun u => -(g_bdry u - if u ∈ B_int then M else 0)) =
          (fun u => -g_bdry u + if u ∈ B_int then M else 0) := funext fun u => by ring
      have hzero : (fun u => (0 : ℝ) + if u ∈ B_int then M else 0) =
          (fun u => if u ∈ B_int then M else 0) := funext fun u => zero_add _
      rw [hneg2] at hneg1
      change spinMean F_int.J (fun u => g_bdry u + if u ∈ B_int then M else 0) ⟨a, ha_int⟩ +
        spinMean F_int.J (fun u => -g_bdry u + if u ∈ B_int then M else 0) ⟨a, ha_int⟩ ≤
        2 * spinMean F_int.J (fun u => (0 : ℝ) + if u ∈ B_int then M else 0) ⟨a, ha_int⟩
      rw [hzero]
      linarith
    linarith
  -- Step 3b: Bound `F_int.condMeanOnConst B_int true (σ_a) ≤ C_loc * c_A⁻¹ * criticalA m / √(criticalA s)` using `hloc_ii`!
  have hfree_pin_le : F_int.condMeanOnConst B_int true (fun σ => spin (σ ⟨a, ha_int⟩)) ≤
      C_loc * c_A⁻¹ * criticalA m / √(criticalA s) := by
    have haw_le : supDist a w ≤ 6 * m := by
      have h1 := (mem_closedCube_iff_supDist z a (5 * m)).mp ha
      have h2 := (mem_closedCube_iff_supDist z w m).mp hw
      have htri := supDist_triangle_dss a z w
      rw [supDist_symm_dss z w] at htri; omega
    have hL_N : (supDist a w : ℝ) ≤ c_loc * (firstExcessScale β δ : ℝ) := by
      have : (supDist a w : ℝ) ≤ ((14 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : supDist a w ≤ 14 * m)
      exact this.trans h14m_N
    have hloc2 := (hloc_ii a w s (supDist a w) hs1 rfl (by omega) hL_N).2.2
    -- Pick a single large `M_box` such that `Λ_int ⊆ cube M_box` and `hloc2` holds at `M_box`
    have hM_exists : ∃ M_box : ℕ, Λ_int ⊆ cube M_box ∧
        (∫ σ, spin (σ a) ∂condOn (boxLaw β (cube M_box) 0 : Measure _) B (fun _ => true)) ≤
          C_loc * criticalA (supDist a w) / √(criticalA s) := by
      obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hloc2
      let M₀ : ℕ := max N₁ (supNorm z + 15 * m)
      refine ⟨M₀, ?_, hN₁ M₀ (le_max_left _ _)⟩
      intro q hq
      have h1 := (mem_closedCube_iff_supDist z q (14 * m - 1)).mp hq
      have htri := supDist_triangle_dss q z 0
      have hsn : supNorm q = supDist q 0 := by unfold supDist; simp
      have hsnz : supNorm z = supDist z 0 := by unfold supDist; simp
      unfold cube; rw [Fintype.mem_piFinset]; intro i; rw [Finset.mem_Icc]
      have hi : (q i).natAbs ≤ supNorm q := by
        unfold supNorm; exact Finset.le_sup (f := fun j : Fin 3 => (q j).natAbs) (Finset.mem_univ i)
      have hM0_ge : supNorm z + 15 * m ≤ M₀ := le_max_right _ _
      omega
    obtain ⟨M_box, hΛ_sub_M, hM_bd⟩ := hM_exists
    have hmono_box := freeBox_condMean_le_cube hβ_nn Λ_int B M_box a hB_sub_int ha_int hΛ_sub_M
    -- Convert `criticalA (supDist a w) ≤ c_A⁻¹ * criticalA m` (since `m ≤ 2 * m ≤ supDist a w`)
    have hA_aw : criticalA (supDist a w) ≤ c_A⁻¹ * criticalA m := by
      have hlo := (hA_ratio m (supDist a w) hm1 (by omega)).1
      have hrat1 : (1 : ℝ) ≤ (supDist a w : ℝ) / (m : ℝ) := by
        rw [one_le_div (Nat.cast_pos.mpr hm1)]; exact_mod_cast (by omega : m ≤ supDist a w)
      have hc : c_A ≤ criticalA m / criticalA (supDist a w) :=
        (le_mul_of_one_le_right hc_A.le (Real.one_le_rpow hrat1 (by linarith))).trans hlo
      have h1 := (le_div_iff₀ (h.critical.criticalA_pos _)).mp hc
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc_A.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hc_A.ne', one_mul] at h2
    calc F_int.condMeanOnConst B_int true (fun σ => spin (σ ⟨a, ha_int⟩))
        ≤ C_loc * criticalA (supDist a w) / √(criticalA s) := hmono_box.trans hM_bd
      _ ≤ C_loc * (c_A⁻¹ * criticalA m) / √(criticalA s) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hA_aw hC_loc.le) (Real.sqrt_nonneg _)
      _ = C_loc * c_A⁻¹ * criticalA m / √(criticalA s) := by ring
  -- Step 3c: Bound `boxMean β Λ_int (+bdry) a ≤ C_loc * √(criticalA (7 * m))` using `hloc_i`!
  have hbdry_mean_le : boxMean β Λ_int (boundaryField β Λ_int (fun _ => 1)) a ≤
      C_loc * √(criticalA (7 * m)) := by
    have hQa_sub : closedCube a (7 * m) ⊆ Λ_int := by
      intro q hq
      have h1 := (mem_closedCube_iff_supDist a q (7 * m)).mp hq
      have h2 := (mem_closedCube_iff_supDist z a (5 * m)).mp ha
      have htri := supDist_triangle_dss q a z
      exact (mem_closedCube_iff_supDist z q (14 * m - 1)).mpr (by omega)
    have hQa_nb : ∀ q ∈ closedCube a (7 * m), neighbours q ⊆ Λ_int := by
      intro q hq y hy
      have hadj := (AppA1Local261GProof.mem_neighbours_iff_adjacent q y).mp hy
      have hd1 : supDist y q ≤ 1 := by
        unfold supDist supNorm; refine Finset.sup_le fun i _ => ?_
        have hle1 : |q i - y i| ≤ 1 :=
          (Finset.single_le_sum (f := fun j : Fin 3 => |q j - y j|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans hadj.le
        have habs : ((y - q) i).natAbs = (q i - y i).natAbs := by
          have : (y - q) i = -(q i - y i) := by simp [Pi.sub_apply]
          rw [this, Int.natAbs_neg]
        rw [habs]; exact Int.ofNat_le.mp ((Int.abs_eq_natAbs _).symm.trans_le hle1)
      have h1 := (mem_closedCube_iff_supDist a q (7 * m)).mp hq
      have h2 := (mem_closedCube_iff_supDist z a (5 * m)).mp ha
      have htri1 := supDist_triangle_dss y q a
      have htri2 := supDist_triangle_dss y a z
      exact (mem_closedCube_iff_supDist z y (14 * m - 1)).mpr (by omega)
    have ha_self : a ∈ closedCube a (7 * m) :=
      (mem_closedCube_iff_supDist a a (7 * m)).mpr (by unfold supDist supNorm; simp)
    have hanti := ((plusBox_pair_and_mean_antitone hβ_nn hQa_sub hQa_nb).2 a ha_self).2
    have h7m_N : ((7 * m : ℕ) : ℝ) ≤ c_loc * (firstExcessScale β δ : ℝ) := by
      have : ((7 * m : ℕ) : ℝ) ≤ ((14 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 7 * m ≤ 14 * m)
      exact this.trans h14m_N
    exact hanti.trans (hloc_i a (7 * m) (by omega) h7m_N).2
  -- Step 3d: Bound `(Zp_int - Zm_int) / (Zp_int + Zm_int) ≤ 2 * C_loc * √(criticalA (12 * m) / criticalA s)` via `hloc_iv`!
  have hratio_le : (Zp_int - Zm_int) / (Zp_int + Zm_int) ≤
      2 * C_loc * √(criticalA (12 * m) / criticalA s) := by
    have h12m_N : ((12 * m : ℕ) : ℝ) ≤ c_loc * (firstExcessScale β δ : ℝ) := by
      have : ((12 * m : ℕ) : ℝ) ≤ ((14 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 12 * m ≤ 14 * m)
      exact this.trans h14m_N
    have hCs_12m : C_loc * (s : ℝ) ≤ ((12 * m : ℕ) : ℝ) := by
      have h1 : C_loc * (s : ℝ) ≤ (m : ℝ) :=
        (mul_le_mul_of_nonneg_right (le_max_right 2 C_loc) (Nat.cast_nonneg s)).trans hs_le
      have h2 : (m : ℝ) ≤ ((12 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ 12 * m)
      linarith
    have hD_far : ∀ d ∈ D, 12 * m ≤ supDist d w := by
      intro d hd
      have h1 := (mem_closedCube_iff_supDist z d (14 * m)).mp (Finset.mem_sdiff.mp hd).1
      have h2 : ¬ supDist d z ≤ 14 * m - 1 := fun h => (Finset.mem_sdiff.mp hd).2 ((mem_closedCube_iff_supDist z d (14 * m - 1)).mpr h)
      have h3 := (mem_closedCube_iff_supDist z w m).mp hw
      have htri := supDist_triangle_dss d w z
      omega
    have hcoupl : IsCoupling 0 β (coupling β) :=
      { symm := coupling_symm_dss β
        zero := fun u v h => by unfold coupling; simp [h]
        mem := fun u v h => by unfold coupling; simp [h, hβ_nn] }
    have hlog := fun τ => (hloc_iv (coupling β) hcoupl Λ B D 0 τ hB_sub_Λ hD_sub_Λ hBD_disj).1
      w s (12 * m) hs1 hCs_12m h12m_N Finset.Subset.rfl hD_far
    have hfree_rat := freeBox_ratio_le_exp_logOdds Λ B D hB_sub_Λ hD_sub_Λ hBD_disj
      (mul_nonneg hC_loc.le (Real.sqrt_nonneg _)) hlog
    -- Identify `Zp_Λ = exp E_D * Zp_int` and `Zm_Λ = exp E_D * Zm_int`!
    let E_D : ℝ := (1 / 2 : ℝ) * ∑ u : D, ∑ v : D, coupling β u.1 v.1
    let eqv_Λ : (Λ → Bool) ≃ (Λ_int → Bool) × (D → Bool) :=
      { toFun := fun σ => (fun u => σ ⟨u.1, AppA1Local261GProof.closedCube_mono z (by omega) u.2⟩,
          fun u => σ ⟨u.1, (Finset.mem_sdiff.mp u.2).1⟩)
        invFun := fun p u =>
          if h : u.1 ∈ Λ_int then p.1 ⟨u.1, h⟩ else p.2 ⟨u.1, Finset.mem_sdiff.mpr ⟨u.2, h⟩⟩
        left_inv := fun σ => by funext u; by_cases h : u.1 ∈ Λ_int <;> simp [h]
        right_inv := fun ⟨σ₁, σ₂⟩ => by
          ext u
          · simp [u.2]
          · have hu : u.1 ∉ Λ_int := (Finset.mem_sdiff.mp u.2).2; simp [hu] }
    have hwt_Dtrue : ∀ σ₁ : Λ_int → Bool,
        weight JΛ (fun _ => 0) (eqv_Λ.symm (σ₁, fun _ => true)) =
          Real.exp E_D * weight J_int g_bdry σ₁ := by
      intro σ₁
      unfold weight interaction; rw [← Real.exp_add]; congr 1
      simp only [zero_mul, Finset.sum_const_zero, add_zero]
      have hsplit : ∀ f : Λ → ℝ, ∑ u : Λ, f u =
          (∑ u : Λ_int, f ⟨u.1, AppA1Local261GProof.closedCube_mono z (by omega) u.2⟩) +
          ∑ u : D, f ⟨u.1, (Finset.mem_sdiff.mp u.2).1⟩ := fun f => by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u : Λ => u.1 ∈ Λ_int) f]
        congr 1
        · refine Finset.sum_bij (fun u hu => (⟨u.1, (Finset.mem_filter.mp hu).2⟩ : Λ_int))
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
            (fun u _ => ⟨⟨u.1, AppA1Local261GProof.closedCube_mono z (by omega) u.2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩, rfl⟩)
            (fun _ _ => rfl)
        · refine Finset.sum_bij (fun u hu => (⟨u.1, Finset.mem_sdiff.mpr ⟨u.2, (Finset.mem_filter.mp hu).2⟩⟩ : D))
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
            (fun u _ => ⟨⟨u.1, (Finset.mem_sdiff.mp u.2).1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp u.2).2⟩, rfl⟩)
            (fun _ _ => rfl)
      have hnb_D : ∀ u : Λ_int, ∑ v : D, coupling β u.1 v.1 = g_bdry u := fun u => by
        dsimp [g_bdry]; unfold boundaryField
        have hnb_sub : ∀ y ∈ neighbours u.1 \ Λ_int, y ∈ D := fun y hy => by
          have hadj := (AppA1Local261GProof.mem_neighbours_iff_adjacent u.1 y).mp (Finset.mem_sdiff.mp hy).1
          have hd1 : supDist y u.1 ≤ 1 := by
            unfold supDist supNorm; refine Finset.sup_le fun i _ => ?_
            have hle1 : |u.1 i - y i| ≤ 1 :=
              (Finset.single_le_sum (f := fun j : Fin 3 => |u.1 j - y j|)
                (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans hadj.le
            have habs : ((y - u.1) i).natAbs = (u.1 i - y i).natAbs := by
              have : (y - u.1) i = -(u.1 i - y i) := by simp [Pi.sub_apply]
              rw [this, Int.natAbs_neg]
            rw [habs]; exact Int.ofNat_le.mp ((Int.abs_eq_natAbs _).symm.trans_le hle1)
          have h2 := (mem_closedCube_iff_supDist z u.1 (14 * m - 1)).mp u.2
          have htri := supDist_triangle_dss y u.1 z
          exact Finset.mem_sdiff.mpr ⟨(mem_closedCube_iff_supDist z y (14 * m)).mpr (by omega),
            (Finset.mem_sdiff.mp hy).2⟩
        have hrestrict : ∑ v : D, coupling β u.1 v.1 =
            ∑ v ∈ Finset.univ.filter (fun v : D => Adjacent u.1 v.1), β := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun v _ => by unfold coupling; split_ifs <;> rfl
        change ∑ v : D, coupling β u.1 v.1 = β * ∑ _y ∈ neighbours u.1 \ Λ_int, (1 : ℝ)
        rw [hrestrict, Finset.mul_sum]
        refine Finset.sum_bij (fun v _ => v.1)
          (fun v hv => Finset.mem_sdiff.mpr ⟨(AppA1Local261GProof.mem_neighbours_iff_adjacent u.1 v.1).mpr
            (Finset.mem_filter.mp hv).2, (Finset.mem_sdiff.mp v.2).2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun y hy => ⟨⟨y, hnb_sub y hy⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (AppA1Local261GProof.mem_neighbours_iff_adjacent u.1 y).mp (Finset.mem_sdiff.mp hy).1⟩, rfl⟩)
          (fun _ _ => by ring)
      rw [hsplit]
      have h1 : ∀ u : Λ_int,
          ∑ v : Λ, JΛ ⟨u.1, AppA1Local261GProof.closedCube_mono z (by omega) u.2⟩ v *
            (spin (eqv_Λ.symm (σ₁, fun _ => true) ⟨u.1, AppA1Local261GProof.closedCube_mono z (by omega) u.2⟩) *
             spin (eqv_Λ.symm (σ₁, fun _ => true) v)) =
          (∑ v : Λ_int, J_int u v * (spin (σ₁ u) * spin (σ₁ v))) + g_bdry u * spin (σ₁ u) := fun u => by
        rw [hsplit]; congr 1
        · refine Finset.sum_congr rfl fun v _ => by simp [JΛ, J_int, eqv_Λ, u.2, v.2]
        · calc ∑ v : D, JΛ ⟨u.1, _⟩ ⟨v.1, _⟩ * (spin (eqv_Λ.symm (σ₁, fun _ => true) ⟨u.1, _⟩) *
                  spin (eqv_Λ.symm (σ₁, fun _ => true) ⟨v.1, _⟩))
              = ∑ v : D, coupling β u.1 v.1 * spin (σ₁ u) :=
                Finset.sum_congr rfl fun v _ => by
                  have hv : v.1 ∉ Λ_int := (Finset.mem_sdiff.mp v.2).2
                  simp [JΛ, eqv_Λ, u.2, hv, spin]
            _ = g_bdry u * spin (σ₁ u) := by rw [← Finset.sum_mul, hnb_D u]
      have h2 : ∀ u : D,
          ∑ v : Λ, JΛ ⟨u.1, (Finset.mem_sdiff.mp u.2).1⟩ v *
            (spin (eqv_Λ.symm (σ₁, fun _ => true) ⟨u.1, (Finset.mem_sdiff.mp u.2).1⟩) *
             spin (eqv_Λ.symm (σ₁, fun _ => true) v)) =
          (∑ v : Λ_int, coupling β v.1 u.1 * spin (σ₁ v)) + ∑ v : D, coupling β u.1 v.1 := fun u => by
        rw [hsplit]; congr 1
        · refine Finset.sum_congr rfl fun v _ => by
            have hu : u.1 ∉ Λ_int := (Finset.mem_sdiff.mp u.2).2
            simp [JΛ, eqv_Λ, hu, v.2, spin, coupling_symm_dss]
        · refine Finset.sum_congr rfl fun v _ => by
            have hu : u.1 ∉ Λ_int := (Finset.mem_sdiff.mp u.2).2
            have hv : v.1 ∉ Λ_int := (Finset.mem_sdiff.mp v.2).2
            simp [JΛ, eqv_Λ, hu, hv, spin]
      simp_rw [h1, h2, Finset.sum_add_distrib]
      have hcomm : (∑ u : D, ∑ v : Λ_int, coupling β v.1 u.1 * spin (σ₁ v)) =
          ∑ v : Λ_int, g_bdry v * spin (σ₁ v) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => by rw [← Finset.sum_mul, hnb_D v]
      rw [hcomm]; dsimp [E_D]; ring
    have hZp_eq : (∑ σ : Λ → Bool,
        if (∀ x ∈ B, extend Λ σ x = true) ∧ (∀ x ∈ D, extend Λ σ x = true) then weight JΛ (fun _ => 0) σ else 0) =
        Real.exp E_D * Zp_int := by
      rw [← Equiv.sum_comp eqv_Λ.symm, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ₁ _ => ?_
      rw [Finset.sum_eq_single (fun _ : D => true)
        (fun σ₂ _ hne => by
          have hex : ∃ u : D, σ₂ u ≠ true := by
            by_contra hall; push Not at hall; exact hne (funext hall)
          obtain ⟨u, hu⟩ := hex
          have hfalse : ¬ (∀ x ∈ D, extend Λ (eqv_Λ.symm (σ₁, σ₂)) x = true) := fun h => by
            have h1 := h u.1 u.2
            have hu_nint : u.1 ∉ Λ_int := (Finset.mem_sdiff.mp u.2).2
            simp [extend, (Finset.mem_sdiff.mp u.2).1, eqv_Λ, hu_nint] at h1
            exact hu h1
          simp [hfalse])
        (fun h => absurd (Finset.mem_univ _) h)]
      have hD_tr : ∀ x ∈ D, extend Λ (eqv_Λ.symm (σ₁, fun _ => true)) x = true := fun x hx => by
        have hx_nint : x ∉ Λ_int := (Finset.mem_sdiff.mp hx).2
        simp [extend, (Finset.mem_sdiff.mp hx).1, eqv_Λ, hx_nint]
      have hB_iff : (∀ x ∈ B, extend Λ (eqv_Λ.symm (σ₁, fun _ => true)) x = true) ↔ (∀ u ∈ B_int, σ₁ u = true) := by
        constructor
        · intro h u hu
          have huΛ : u.1 ∈ Λ := AppA1Local261GProof.closedCube_mono z (by omega : 14 * m - 1 ≤ 14 * m) u.2
          have h1 := h u.1 (Finset.mem_filter.mp hu).2
          simpa [extend, huΛ, eqv_Λ, u.2] using h1
        · intro h x hx; have hx_int : x ∈ Λ_int := hB_sub_int hx
          simpa [extend, hB_sub_Λ hx, eqv_Λ, hx_int] using h ⟨x, hx_int⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
      by_cases hB : ∀ u ∈ B_int, σ₁ u = true
      · rw [if_pos ⟨hB_iff.mpr hB, hD_tr⟩, if_pos hB, hwt_Dtrue]
      · rw [if_neg (fun h => hB (hB_iff.mp h.1)), if_neg hB, mul_zero]
    have hZm_eq : (∑ σ : Λ → Bool,
        if (∀ x ∈ B, extend Λ σ x = false) ∧ (∀ x ∈ D, extend Λ σ x = true) then weight JΛ (fun _ => 0) σ else 0) =
        Real.exp E_D * Zm_int := by
      rw [← Equiv.sum_comp eqv_Λ.symm, Fintype.sum_prod_type]
      have hinv : Function.Involutive (fun (σ₁ : Λ_int → Bool) u => !σ₁ u) := fun σ₁ => by funext u; simp
      rw [← Equiv.sum_comp hinv.toPerm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ₁ _ => ?_
      simp only [Function.Involutive.coe_toPerm]
      rw [Finset.sum_eq_single (fun _ : D => true)
        (fun σ₂ _ hne => by
          have hex : ∃ u : D, σ₂ u ≠ true := by
            by_contra hall; push Not at hall; exact hne (funext hall)
          obtain ⟨u, hu⟩ := hex
          have hfalse : ¬ (∀ x ∈ D, extend Λ (eqv_Λ.symm (fun v => !σ₁ v, σ₂)) x = true) := fun h => by
            have h1 := h u.1 u.2
            have hu_nint : u.1 ∉ Λ_int := (Finset.mem_sdiff.mp u.2).2
            simp [extend, (Finset.mem_sdiff.mp u.2).1, eqv_Λ, hu_nint] at h1
            exact hu h1
          simp [hfalse])
        (fun h => absurd (Finset.mem_univ _) h)]
      have hD_tr : ∀ x ∈ D, extend Λ (eqv_Λ.symm (fun v => !σ₁ v, fun _ => true)) x = true := fun x hx => by
        have hx_nint : x ∉ Λ_int := (Finset.mem_sdiff.mp hx).2
        simp [extend, (Finset.mem_sdiff.mp hx).1, eqv_Λ, hx_nint]
      have hB_iff : (∀ x ∈ B, extend Λ (eqv_Λ.symm (fun v => !σ₁ v, fun _ => true)) x = false) ↔
          (∀ u ∈ B_int, σ₁ u = true) := by
        constructor
        · intro h u hu
          have huΛ : u.1 ∈ Λ := AppA1Local261GProof.closedCube_mono z (by omega : 14 * m - 1 ≤ 14 * m) u.2
          have h1 := h u.1 (Finset.mem_filter.mp hu).2
          simpa [extend, huΛ, eqv_Λ, u.2] using h1
        · intro h x hx; have hx_int : x ∈ Λ_int := hB_sub_int hx
          have h1 := h ⟨x, hx_int⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
          simp [extend, hB_sub_Λ hx, eqv_Λ, hx_int, h1]
      have hflip : weight J_int g_bdry (fun v => !σ₁ v) = weight J_int (fun u => -g_bdry u) σ₁ := by
        have h1 := weight_flip J_int (fun u => -g_bdry u) σ₁
        simpa only [neg_neg] using h1
      have hcond_eq : ((∀ x ∈ B, extend Λ (eqv_Λ.symm (fun v => !σ₁ v, fun _ => true)) x = false) ∧
          (∀ x ∈ D, extend Λ (eqv_Λ.symm (fun v => !σ₁ v, fun _ => true)) x = true)) ↔
          (∀ u ∈ B_int, σ₁ u = true) :=
        ⟨fun h => hB_iff.mp h.1, fun h => ⟨hB_iff.mpr h, hD_tr⟩⟩
      simp [hcond_eq, hwt_Dtrue, hflip]
    dsimp only at hfree_rat
    rw [hZp_eq, hZm_eq, ← mul_sub, ← mul_add, mul_div_mul_left _ _ (Real.exp_pos E_D).ne'] at hfree_rat
    linarith
  -- Step 4: Combine `(Ap + Am)/2` and `((Zp - Zm)/(Zp + Zm)) * ((Ap - Am)/2)`!
  have hA7_le : criticalA (7 * m) ≤ c_A⁻¹ * criticalA m := by
    have hlo := (hA_ratio m (7 * m) hm1 (by omega)).1
    have hrat1 : (1 : ℝ) ≤ ((7 * m : ℕ) : ℝ) / (m : ℝ) := by
      rw [one_le_div (Nat.cast_pos.mpr hm1)]; exact_mod_cast (by omega : m ≤ 7 * m)
    have hc : c_A ≤ criticalA m / criticalA (7 * m) :=
      (le_mul_of_one_le_right hc_A.le (Real.one_le_rpow hrat1 (by linarith))).trans hlo
    have h1 := (le_div_iff₀ (h.critical.criticalA_pos _)).mp hc
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc_A.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hc_A.ne', one_mul] at h2
  have hA12_le : criticalA (12 * m) ≤ c_A⁻¹ * criticalA m := by
    have hlo := (hA_ratio m (12 * m) hm1 (by omega)).1
    have hrat1 : (1 : ℝ) ≤ ((12 * m : ℕ) : ℝ) / (m : ℝ) := by
      rw [one_le_div (Nat.cast_pos.mpr hm1)]; exact_mod_cast (by omega : m ≤ 12 * m)
    have hc : c_A ≤ criticalA m / criticalA (12 * m) :=
      (le_mul_of_one_le_right hc_A.le (Real.one_le_rpow hrat1 (by linarith))).trans hlo
    have h1 := (le_div_iff₀ (h.critical.criticalA_pos _)).mp hc
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc_A.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hc_A.ne', one_mul] at h2
  have hterm2 : ((Zp_int - Zm_int) / (Zp_int + Zm_int)) * ((Ap - Am) / 2) ≤
      (2 * C_loc ^ 2 * c_A⁻¹) * criticalA m / √(criticalA s) := by
    have h1 : (Ap - Am) / 2 ≤ C_loc * √(criticalA (7 * m)) := hAp_sub_Am.trans hbdry_mean_le
    have hnn1 : 0 ≤ (Ap - Am) / 2 := by linarith
    have hprod : ((Zp_int - Zm_int) / (Zp_int + Zm_int)) * ((Ap - Am) / 2) ≤
        (2 * C_loc * √(criticalA (12 * m) / criticalA s)) * (C_loc * √(criticalA (7 * m))) := by
      by_cases hneg : (Zp_int - Zm_int) / (Zp_int + Zm_int) ≤ 0
      · exact (mul_nonpos_of_nonpos_of_nonneg hneg hnn1).trans (by positivity)
      · push Not at hneg
        exact mul_le_mul hratio_le h1 hnn1 (by positivity)
    refine hprod.trans ?_
    have hsq_le : √(criticalA (12 * m) / criticalA s) * √(criticalA (7 * m)) ≤
        c_A⁻¹ * criticalA m / √(criticalA s) := by
      rw [Real.sqrt_div (h.critical.criticalA_pos _).le]
      have hmul_sq : √(criticalA (12 * m)) * √(criticalA (7 * m)) ≤ c_A⁻¹ * criticalA m := by
        calc √(criticalA (12 * m)) * √(criticalA (7 * m))
            ≤ √(c_A⁻¹ * criticalA m) * √(c_A⁻¹ * criticalA m) :=
              mul_le_mul (Real.sqrt_le_sqrt hA12_le) (Real.sqrt_le_sqrt hA7_le)
                (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          _ = c_A⁻¹ * criticalA m :=
              Real.mul_self_sqrt (mul_nonneg (inv_nonneg.mpr hc_A.le) (h.critical.criticalA_pos m).le)
      calc √(criticalA (12 * m)) / √(criticalA s) * √(criticalA (7 * m))
          = (√(criticalA (12 * m)) * √(criticalA (7 * m))) / √(criticalA s) := by ring
        _ ≤ (c_A⁻¹ * criticalA m) / √(criticalA s) :=
            div_le_div_of_nonneg_right hmul_sq (Real.sqrt_nonneg _)
    calc (2 * C_loc * √(criticalA (12 * m) / criticalA s)) * (C_loc * √(criticalA (7 * m)))
        = (2 * C_loc ^ 2) * (√(criticalA (12 * m) / criticalA s) * √(criticalA (7 * m))) := by ring
      _ ≤ (2 * C_loc ^ 2) * (c_A⁻¹ * criticalA m / √(criticalA s)) :=
          mul_le_mul_of_nonneg_left hsq_le (by positivity)
      _ = (2 * C_loc ^ 2 * c_A⁻¹) * criticalA m / √(criticalA s) := by ring
  have hCpin_ge : C_loc * c_A⁻¹ + 2 * C_loc ^ 2 * c_A⁻¹ ≤ C_pin := by
    have h1 := le_max_right (1 : ℝ) (C_loc * c_A⁻¹ + 4 * C_loc ^ 2 * c_A⁻¹)
    have hpos : 0 ≤ C_loc ^ 2 * c_A⁻¹ := by positivity
    linarith
  calc J.condMeanOnConst P_sub true (fun σ => spin (σ va))
      ≤ (Zp_int * Ap + Zm_int * Am) / (Zp_int + Zm_int) := hstep1.trans hF_le_wired
    _ = (Ap + Am) / 2 + ((Zp_int - Zm_int) / (Zp_int + Zm_int)) * ((Ap - Am) / 2) := hsplit_wired
    _ ≤ C_loc * c_A⁻¹ * criticalA m / √(criticalA s) +
        (2 * C_loc ^ 2 * c_A⁻¹) * criticalA m / √(criticalA s) :=
        add_le_add (hAp_add_Am.trans hfree_pin_le) hterm2
    _ = (C_loc * c_A⁻¹ + 2 * C_loc ^ 2 * c_A⁻¹) * criticalA m / √(criticalA s) := by ring
    _ ≤ C_pin * criticalA m / √(criticalA s) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCpin_ge (h.critical.criticalA_pos m).le)
          (Real.sqrt_nonneg _)

end IsingOrderedGap.AppAFull
