-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Earlier material and modification notices are listed in NOTICE.
module

public import IsingOrderedGap.Defs.Core
public import IsingOrderedGap.Defs.Inputs
public import IsingOrderedGap.Proofs.SpinNormAsymp
public import IsingOrderedGap.Proofs.Sec3_ThreeLawsCore
public import IsingOrderedGap.Proofs.Sec3_MinusAndNonVac
public import IsingOrderedGap.Proofs.Sec3_Assembly
public import IsingOrderedGap.Proofs.FieldConstruction
public import IsingOrderedGap.Proofs.Ising.Finite
public import IsingOrderedGap.Proofs.Ising.Griffiths
public import IsingOrderedGap.Proofs.Ising.DingSongSun
public import IsingOrderedGap.Proofs.Ising.GHS
public import IsingOrderedGap.Proofs.Ising.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Theorem 3.1 Steps 1, 2, and 3: Exponential Moments `(3.2)`, Three-Law Comparison `(3.3)`, and Good-Temperature Limits

Formalization of **Theorem 3.1 Steps 1, 2, 3** of version 3
(Section 3, lines 280–345):
- **Step 1 (`(3.2)`):** Arbitrary-field sub-Gaussian centered exponential moments from
  Ding–Song–Sun (`dingSongSunComparison`) + `Exponential.tiltMean_le` +
  `Sec3MinusAndNonVac.exp_moment_of_var_and_mean`, yielding uniform exponential and polynomial
  moment bounds under `plusState β` (`P`), `tiltedPlusState β K R` (`Q`),
  `tiltedBallState β K R` (`B`), and `orderedLaw β` (on Schwartz test functions).
- **Step 2 (`(3.3)`):** Three-law comparison `|E_P[∏ X_R(f_i)] - E_B[∏ X_R(f_i)]| ≤ C_f exp(-c K)`
  at good temperatures `IsGoodTemp δ' β` via:
  - `P → Q`: GHS covariance monotonicity (`GHS.third_cumulant_nonpos`), finite-box monotone
    coupling (`exists_monotone_gibbs_coupling`), and `Sec3ThreeLawsCore.sec3_step2_product_interp`.
  - `Q → B`: Markov property on shell `Σ' = {5K/4 < |x|_2 < 7K/4}` matching
    `P_R = fieldState β (fun _ => (criticalScale R)⁻¹)`, `NI_261G_Thm24_Lem32iv` TV decoupling on
    `Γ = outerBoundary W`, and `Sec3ThreeLawsCore.sec3_step2_tv_moment_diff`.
- **Step 3:** Dominated Wick series expansion of `E_B[∏ X_R(f_i)]` via `NI_261G_Prop42` +
  `Sec3ThreeLawsCore.sec3_step3_exp_series_tendsto` (`O(3)`-invariant limit `m_K(f)`), `K → ∞`
  transfer along `G_{δ'}` (`∀ δ' ∈ (0, 1/2]`), `m(β) b_{R(β)} → M > 0` along `G_{δ'}`, and
  unconditional Schwartz moment convergence + `O(3)` invariance and cube variance convergence once
  `IsGoodTemp δ₀ β` holds eventually.
-/

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped SchwartzMap BigOperators ENNReal NNReal

namespace IsingOrderedGap.Sec3ThreeLawsComparison

/-! ### 1. Basic lattice, Euclidean null-set, and `IsBallTest` helpers -/

/-- `0 ≤ criticalCoupling` directly from its `sInf` definition on `{β | 0 ≤ β ∧ ...}`. -/
theorem criticalCoupling_nonneg : 0 ≤ criticalCoupling :=
  Real.sInf_nonneg fun _ hβ => hβ.1

/-- Indicator `1_Σ` of the Euclidean spherical shell `Σ = Ω_{2K} \ Ω_K = {x | K < ‖x‖ ≤ 2 K}`. -/
noncomputable def shellInd (K : ℝ) : Space → ℝ := by
  classical
  exact fun x => if K < ‖x‖ ∧ ‖x‖ ≤ 2 * K then 1 else 0

/-- Indicator `1_{[0, 1]³}` of the unit cube `[0, 1]³ ⊂ ℝ³`. -/
noncomputable def unitCubeInd : Space → ℝ := by
  classical
  exact fun x => if ∀ i : Fin 3, 0 ≤ x i ∧ x i ≤ 1 then 1 else 0

/-- Indicator `1_{[-L, L]³}` of the closed origin-centered cube `[-L, L]³ ⊂ ℝ³`. -/
noncomputable def cubeInd (L : ℕ) : Space → ℝ := by
  classical
  exact fun x => if ∀ i : Fin 3, -(L : ℝ) ≤ x i ∧ x i ≤ (L : ℝ) then 1 else 0

/-- Sharp Euclidean ball cutoff `f · 1_{Ω_L}` of a Schwartz function `f : 𝓢(Space, ℝ)`. -/
noncomputable def ballCutoff (L : ℝ) (f : 𝓢(Space, ℝ)) : Space → ℝ := by
  classical
  exact fun x => if ‖x‖ ≤ L then f x else 0

theorem shellInd_comp_isometry (K : ℝ) (U : Space ≃ₗᵢ[ℝ] Space) (x : Space) :
    shellInd K (U x) = shellInd K x := by
  classical
  simp only [shellInd, LinearIsometryEquiv.norm_map]

theorem abs_shellInd_le_one (K : ℝ) (x : Space) : |shellInd K x| ≤ 1 := by
  classical
  unfold shellInd
  split_ifs <;> norm_num

theorem shellInd_nonneg (K : ℝ) (x : Space) : 0 ≤ shellInd K x := by
  classical
  unfold shellInd
  split_ifs <;> norm_num

theorem shellInd_eq_zero_of_gt {K : ℝ} {x : Space} (hx : 2 * K < ‖x‖) : shellInd K x = 0 := by
  classical
  unfold shellInd
  rw [if_neg]
  intro h
  linarith [h.2]

private theorem volume_sphere_zero (r : ℝ) :
    volume (Metric.sphere (0 : Space) r) = 0 :=
  Measure.addHaar_sphere volume (0 : Space) r

private theorem volume_coord_hyperplane_zero (i : Fin 3) (c : ℝ) :
    volume {x : Space | x i = c} = 0 := by
  let projLM : Space →ₗ[ℝ] ℝ := (EuclideanSpace.proj i : Space →L[ℝ] ℝ).toLinearMap
  let kerSub : Submodule ℝ Space := LinearMap.ker projLM
  have hne_top : kerSub ≠ ⊤ := by
    intro htop
    have hmem : EuclideanSpace.single i (1 : ℝ) ∈ kerSub := by rw [htop]; trivial
    have h0 : projLM (EuclideanSpace.single i (1 : ℝ)) = 0 := LinearMap.mem_ker.mp hmem
    change (EuclideanSpace.single i (1 : ℝ) : Space) i = 0 at h0
    simp at h0
  have hker_null : volume (kerSub : Set Space) = 0 :=
    Measure.addHaar_submodule volume kerSub hne_top
  have hset : {x : Space | x i = c} =
      (fun x : Space => x + (-EuclideanSpace.single i c)) ⁻¹' (kerSub : Set Space) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_preimage, SetLike.mem_coe, kerSub, LinearMap.mem_ker]
    change x i = c ↔ (x + (-EuclideanSpace.single i c)) i = 0
    simp
    constructor <;> intro h <;> linarith
  rw [hset, measure_preimage_add_right]
  exact hker_null

theorem IsBallTest.mono {K₁ K₂ : ℝ} (hK : K₁ ≤ K₂) {f : Space → ℝ} (hf : IsBallTest K₁ f) :
    IsBallTest K₂ f := by
  rcases hf with ⟨hbdd, hsupp, hcont⟩
  exact ⟨hbdd, fun x hx => hsupp x (lt_of_le_of_lt hK hx), hcont⟩

theorem IsBallTest.comp_isometry {K : ℝ} {f : Space → ℝ} (hf : IsBallTest K f)
    (U : Space ≃ₗᵢ[ℝ] Space) :
    IsBallTest K (fun x => f (U x)) := by
  rcases hf with ⟨⟨B, hB⟩, hsupp, ⟨Z, hZ_closed, hZ_null, hZ_cont⟩⟩
  refine ⟨⟨B, fun x => hB (U x)⟩,
    fun x hx => hsupp (U x) (by simpa [LinearIsometryEquiv.norm_map] using hx),
    ⟨U ⁻¹' Z, hZ_closed.preimage U.continuous, ?_, ?_⟩⟩
  · exact (U.measurePreserving.measure_preimage hZ_closed.measurableSet.nullMeasurableSet).trans hZ_null
  · exact hZ_cont.comp U.continuous.continuousOn (fun _ hx => hx)

theorem isBallTest_shellInd {K : ℝ} : IsBallTest (2 * K) (shellInd K) := by
  classical
  refine ⟨⟨1, abs_shellInd_le_one K⟩, fun x hx => shellInd_eq_zero_of_gt hx, ?_⟩
  let Z : Set Space := Metric.sphere (0 : Space) K ∪ Metric.sphere (0 : Space) (2 * K)
  have hZ_closed : IsClosed Z := Metric.isClosed_sphere.union Metric.isClosed_sphere
  refine ⟨Z, hZ_closed,
    measure_union_null (volume_sphere_zero K) (volume_sphere_zero (2 * K)),
    hZ_closed.isOpen_compl.continuousOn_iff.mpr ?_⟩
  intro x hx
  have hx1 : ‖x‖ ≠ K := fun h => hx (Or.inl (by simp [Metric.mem_sphere, h]))
  have hx2 : ‖x‖ ≠ 2 * K := fun h => hx (Or.inr (by simp [Metric.mem_sphere, h]))
  rcases lt_or_gt_of_ne hx1 with hltK | hgtK
  · have hopen : IsOpen {y : Space | ‖y‖ < K} := isOpen_lt continuous_norm continuous_const
    refine (continuousAt_const : ContinuousAt (fun _ : Space => (0 : ℝ)) x).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hltK] with y hy
    change shellInd K y = 0
    unfold shellInd
    rw [if_neg]
    intro h; linarith [h.1, show ‖y‖ < K from hy]
  · rcases lt_or_gt_of_ne hx2 with hlt2K | hgt2K
    · have hopen : IsOpen {y : Space | K < ‖y‖ ∧ ‖y‖ < 2 * K} :=
        (isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const)
      refine (continuousAt_const : ContinuousAt (fun _ : Space => (1 : ℝ)) x).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds ⟨hgtK, hlt2K⟩] with y hy
      change shellInd K y = 1
      unfold shellInd
      rw [if_pos ⟨hy.1, hy.2.le⟩]
    · have hopen : IsOpen {y : Space | 2 * K < ‖y‖} := isOpen_lt continuous_const continuous_norm
      refine (continuousAt_const : ContinuousAt (fun _ : Space => (0 : ℝ)) x).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hgt2K] with y hy
      exact shellInd_eq_zero_of_gt hy

theorem isBallTest_ballCutoff (L : ℝ) (f : 𝓢(Space, ℝ)) :
    IsBallTest L (ballCutoff L f) := by
  classical
  let B_f : ℝ := 2 ^ 4 * (Finset.Iic (4, 0)).sup (schwartzSeminormFamily ℝ Space ℝ) f
  have hB_nn : 0 ≤ B_f := mul_nonneg (by positivity) (apply_nonneg _ f)
  have h0 : ∀ x : Space, |f x| ≤ B_f := fun x => by
    have h1 : |f x| ≤ B_f * decayWeight x := by
      simpa [spin, Real.norm_eq_abs, B_f] using norm_schwartz_mul_spin_le f x true
    have hd1 : decayWeight x ≤ 1 := by
      unfold decayWeight
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg x]) (by norm_num)
    exact h1.trans ((mul_le_mul_of_nonneg_left hd1 hB_nn).trans_eq (mul_one B_f))
  refine ⟨⟨B_f, fun x => ?_⟩,
    fun x hx => ?_, Metric.sphere (0 : Space) L, Metric.isClosed_sphere, volume_sphere_zero L,
    Metric.isClosed_sphere.isOpen_compl.continuousOn_iff.mpr ?_⟩
  · unfold ballCutoff
    split_ifs
    · exact h0 x
    · simpa using hB_nn
  · unfold ballCutoff
    rw [if_neg (not_le.mpr hx)]
  · intro x hx
    have hne : ‖x‖ ≠ L := fun h => hx (by simp [Metric.mem_sphere, h])
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hopen : IsOpen {y : Space | ‖y‖ < L} := isOpen_lt continuous_norm continuous_const
      refine f.continuous.continuousAt.congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hlt] with y hy
      change ballCutoff L f y = f y
      unfold ballCutoff
      exact if_pos (le_of_lt hy)
    · have hopen : IsOpen {y : Space | L < ‖y‖} := isOpen_lt continuous_const continuous_norm
      refine (continuousAt_const : ContinuousAt (fun _ : Space => (0 : ℝ)) x).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hgt] with y hy
      change ballCutoff L f y = 0
      unfold ballCutoff
      exact if_neg (not_le.mpr hy)

private theorem isBallTest_box (a b : ℝ) {K : ℝ}
    (hK : ∀ x : Space, (∀ i : Fin 3, a ≤ x i ∧ x i ≤ b) → ‖x‖ ≤ K) :
    IsBallTest K (by classical exact fun x : Space => if ∀ i : Fin 3, a ≤ x i ∧ x i ≤ b then 1 else 0) := by
  classical
  let f : Space → ℝ := fun x => if ∀ i : Fin 3, a ≤ x i ∧ x i ≤ b then 1 else 0
  change IsBallTest K f
  refine ⟨⟨1, fun x => by dsimp [f]; split_ifs <;> norm_num⟩,
    fun x hx => by
      dsimp [f]; rw [if_neg]; intro h; linarith [hK x h], ?_⟩
  let Z : Set Space := ⋃ i : Fin 3, ({x : Space | x i = a} ∪ {x : Space | x i = b})
  have hZ_closed : IsClosed Z :=
    isClosed_iUnion_of_finite fun i =>
      (isClosed_eq (PiLp.continuous_apply 2 _ i) continuous_const).union
        (isClosed_eq (PiLp.continuous_apply 2 _ i) continuous_const)
  have hZ_null : volume Z = 0 :=
    measure_iUnion_null fun i =>
      measure_union_null (volume_coord_hyperplane_zero i a) (volume_coord_hyperplane_zero i b)
  refine ⟨Z, hZ_closed, hZ_null, hZ_closed.isOpen_compl.continuousOn_iff.mpr ?_⟩
  intro x hx
  have hxa : ∀ i : Fin 3, x i ≠ a := fun i h =>
    hx (mem_iUnion.mpr ⟨i, Or.inl h⟩)
  have hxb : ∀ i : Fin 3, x i ≠ b := fun i h =>
    hx (mem_iUnion.mpr ⟨i, Or.inr h⟩)
  by_cases hin : ∀ i : Fin 3, a < x i ∧ x i < b
  · have hopen : IsOpen {y : Space | ∀ i : Fin 3, a < y i ∧ y i < b} := by
      have heq : {y : Space | ∀ i : Fin 3, a < y i ∧ y i < b} =
          ⋂ i : Fin 3, ({y : Space | a < y i} ∩ {y : Space | y i < b}) := by ext y; simp
      rw [heq]
      exact isOpen_iInter_of_finite fun i =>
        (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ i)).inter
          (isOpen_lt (PiLp.continuous_apply 2 _ i) continuous_const)
    refine (continuousAt_const : ContinuousAt (fun _ : Space => (1 : ℝ)) x).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hin] with y hy
    dsimp [f]
    exact if_pos fun i => ⟨(hy i).1.le, (hy i).2.le⟩
  · push Not at hin
    obtain ⟨i₀, hi₀⟩ := hin
    have hout : x i₀ < a ∨ b < x i₀ := by
      by_cases h1 : a < x i₀
      · exact Or.inr (lt_of_le_of_ne (hi₀ h1) (hxb i₀).symm)
      · exact Or.inl (lt_of_le_of_ne (not_lt.mp h1) (hxa i₀))
    have hopen : IsOpen {y : Space | y i₀ < a ∨ b < y i₀} :=
      (isOpen_lt (PiLp.continuous_apply 2 _ i₀) continuous_const).union
        (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ i₀))
    refine (continuousAt_const : ContinuousAt (fun _ : Space => (0 : ℝ)) x).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hout] with y hy
    dsimp [f]
    rw [if_neg]
    intro hall
    rcases hy with hlt | hgt
    · linarith [(hall i₀).1]
    · linarith [(hall i₀).2]

private theorem norm_space_le_sqrt3_mul_sup (x : Space) {M : ℝ} (hM : 0 ≤ M)
    (hc : ∀ i : Fin 3, |x i| ≤ M) : ‖x‖ ≤ 2 * M := by
  have hsq : ‖x‖ ^ 2 ≤ (2 * M) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    have h0 : ‖x 0‖ ^ 2 ≤ M ^ 2 := by
      rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hc 0) 2
    have h1 : ‖x 1‖ ^ 2 ≤ M ^ 2 := by
      rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hc 1) 2
    have h2 : ‖x 2‖ ^ 2 ≤ M ^ 2 := by
      rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hc 2) 2
    rw [Fin.sum_univ_three]
    nlinarith [sq_nonneg M]
  exact (le_abs_self ‖x‖).trans (abs_le_of_sq_le_sq hsq (by positivity))

theorem isBallTest_unitCubeInd : IsBallTest 2 unitCubeInd := by
  refine isBallTest_box 0 1 fun x hx => ?_
  simpa using norm_space_le_sqrt3_mul_sup x zero_le_one fun i =>
    abs_le.mpr ⟨by linarith [(hx i).1], (hx i).2⟩

theorem isBallTest_cubeInd (L : ℕ) : IsBallTest (2 * (L : ℝ)) (cubeInd L) := by
  refine isBallTest_box (-(L : ℝ)) (L : ℝ) fun x hx => ?_
  exact norm_space_le_sqrt3_mul_sup x (Nat.cast_nonneg L) fun i => abs_le.mpr (hx i)

/-! ### 2. Finite support of `smearBounded`, tilted laws `Q` and `B`, and finite-box limits -/

/-- If `f` vanishes outside Euclidean radius `K ≥ 0` and `R ≥ 1`, then `f (scaled R z) = 0`
for all `z ∉ cube ⌊K * R⌋₊`. -/
theorem apply_scaled_eq_zero_of_notMem_cube {K R : ℝ} (hK : 0 ≤ K) (hR : 1 ≤ R)
    {f : Space → ℝ} (hsupp : ∀ x : Space, K < ‖x‖ → f x = 0)
    {z : Site} (hz : z ∉ cube ⌊K * R⌋₊) : f (scaled R z) = 0 := by
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hex : ∃ i : Fin 3, K * R < |(z i : ℝ)| := by
    by_contra hall
    push Not at hall
    apply hz
    rw [cube, Fintype.mem_piFinset]
    intro i
    simp only [Finset.mem_Icc]
    have hcast_natAbs : (((z i).natAbs : ℕ) : ℝ) = |(z i : ℝ)| := by
      have h1 : ((z i).natAbs : ℤ) = |z i| := Int.natCast_natAbs (z i)
      have h2 : (((z i).natAbs : ℤ) : ℝ) = ((|z i| : ℤ) : ℝ) := by exact_mod_cast h1
      simpa only [Int.cast_natCast, Int.cast_abs] using h2
    have hi : (z i).natAbs ≤ ⌊K * R⌋₊ :=
      Nat.le_floor (hcast_natAbs.trans_le (hall i))
    have h2 : |(z i : ℤ)| ≤ (⌊K * R⌋₊ : ℤ) := by
      have : ((z i).natAbs : ℤ) = |z i| := Int.natCast_natAbs (z i)
      rw [← this]; exact_mod_cast hi
    exact abs_le.mp h2
  obtain ⟨i, hi⟩ := hex
  apply hsupp
  have hcoord : K < ‖(scaled R z) i‖ := by
    change K < ‖(z i : ℝ) / R‖
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hR_pos, lt_div_iff₀ hR_pos]
    exact hi
  exact lt_of_lt_of_le hcoord (PiLp.norm_apply_le (scaled R z) i)

/-- For `f` vanishing outside radius `K ≥ 0` and `R ≥ 1`, `smearBounded R f` reduces to a finite sum
over any `Λ ⊇ cube ⌊K * R⌋₊`. -/
theorem smearBounded_eq_finset_sum {K R : ℝ} (hK : 0 ≤ K) (hR : 1 ≤ R)
    {f : Space → ℝ} (hsupp : ∀ x : Space, K < ‖x‖ → f x = 0)
    {Λ : Finset Site} (hΛ : cube ⌊K * R⌋₊ ⊆ Λ) (σ : Site → Bool) :
    smearBounded R f σ =
      (criticalScale R)⁻¹ * ∑ z ∈ Λ, f (scaled R z) * spin (σ z) := by
  unfold smearBounded
  rw [tsum_eq_sum]
  intro z hz
  rw [apply_scaled_eq_zero_of_notMem_cube hK hR hsupp (fun h => hz (hΛ h)), zero_mul]

/-- Any real observable depending on a finite set `S : Finset Site` is continuous and bounded. -/
theorem continuous_and_bdd_of_dep_finset (S : Finset Site) (F : (Site → Bool) → ℝ)
    (hdep : ∀ σ τ : Site → Bool, (∀ x ∈ S, σ x = τ x) → F σ = F τ) :
    Continuous F ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ σ : Site → Bool, |F σ| ≤ M := by
  have hEq : F = fun σ : Site → Bool => F (extend S (fun x : S => σ x.1)) := by
    funext σ
    exact hdep σ _ fun x hx => by simp [extend, hx]
  have hcont : Continuous F := by
    rw [hEq]
    have h1 : Continuous (fun (σ : Site → Bool) (x : S) => σ x.1) :=
      continuous_pi fun x => continuous_apply x.1
    have h2 : Continuous (fun τ : S → Bool => F (extend S τ)) :=
      continuous_of_discreteTopology
    exact h2.comp h1
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun τ : S → Bool => |F (extend S τ)|)
  have hM_nn : 0 ≤ M :=
    (abs_nonneg _).trans (Finset.le_sup' (fun τ : S → Bool => |F (extend S τ)|)
      (Finset.mem_univ (fun _ => true)))
  refine ⟨hcont, M, hM_nn, fun σ => ?_⟩
  rw [hEq]
  exact Finset.le_sup' (fun τ : S → Bool => |F (extend S τ)|) (Finset.mem_univ (fun x : S => σ x.1))

theorem continuous_and_bdd_smearBounded {K R : ℝ} (hK : 0 ≤ K) (hR : 1 ≤ R)
    {f : Space → ℝ} (hsupp : ∀ x : Space, K < ‖x‖ → f x = 0) :
    Continuous (smearBounded R f) ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ σ : Site → Bool, |smearBounded R f σ| ≤ M := by
  refine continuous_and_bdd_of_dep_finset (cube ⌊K * R⌋₊) (smearBounded R f) fun σ τ h => ?_
  rw [smearBounded_eq_finset_sum hK hR hsupp Finset.Subset.rfl,
      smearBounded_eq_finset_sum hK hR hsupp Finset.Subset.rfl]
  congr 1
  exact Finset.sum_congr rfl fun z hz => by rw [h z hz]

theorem continuous_and_bdd_smearBoundedProd {ℓ : ℕ} {K R : ℝ} (hK : 0 ≤ K) (hR : 1 ≤ R)
    {f : Fin ℓ → Space → ℝ} (hsupp : ∀ i x, K < ‖x‖ → f i x = 0) :
    Continuous (smearBoundedProd R f) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ σ : Site → Bool, |smearBoundedProd R f σ| ≤ M := by
  refine continuous_and_bdd_of_dep_finset (cube ⌊K * R⌋₊) (smearBoundedProd R f) fun σ τ h => ?_
  unfold smearBoundedProd
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [smearBounded_eq_finset_sum hK hR (hsupp i) Finset.Subset.rfl,
      smearBounded_eq_finset_sum hK hR (hsupp i) Finset.Subset.rfl]
  congr 1
  exact Finset.sum_congr rfl fun z hz => by rw [h z hz]

/-- Raw exponentially tilted measure `Z⁻¹ • μ.withDensity (exp ∘ Φ)`. -/
noncomputable def rawTiltMeasure (μ : Measure (Site → Bool)) (Φ : (Site → Bool) → ℝ) :
    Measure (Site → Bool) :=
  ENNReal.ofReal (∫ σ, Real.exp (Φ σ) ∂μ)⁻¹ •
    μ.withDensity (fun σ => (Real.toNNReal (Real.exp (Φ σ)) : ℝ≥0∞))

theorem isProbabilityMeasure_rawTiltMeasure (μ : ProbabilityMeasure (Site → Bool))
    {Φ : (Site → Bool) → ℝ} (hΦ_cont : Continuous Φ) {M : ℝ} (hΦ_bdd : ∀ σ, |Φ σ| ≤ M) :
    IsProbabilityMeasure (rawTiltMeasure (μ : Measure (Site → Bool)) Φ) := by
  refine ⟨?_⟩
  unfold rawTiltMeasure
  have hw_cont : Continuous fun σ : Site → Bool => Real.toNNReal (Real.exp (Φ σ)) :=
    continuous_real_toNNReal.comp (Real.continuous_exp.comp hΦ_cont)
  have hexp_int : Integrable (fun σ : Site → Bool => Real.exp (Φ σ))
      (μ : Measure (Site → Bool)) :=
    Integrable.of_bound (Real.continuous_exp.comp hΦ_cont).aestronglyMeasurable (Real.exp M)
      (Eventually.of_forall fun σ => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hΦ_bdd σ)))
  have hZ_pos : 0 < ∫ σ, Real.exp (Φ σ) ∂(μ : Measure (Site → Bool)) := by
    have hlow : ∀ σ : Site → Bool, Real.exp (-M) ≤ Real.exp (Φ σ) := fun σ =>
      Real.exp_le_exp.mpr (neg_le_of_abs_le (hΦ_bdd σ))
    have h1 : (∫ _σ, Real.exp (-M) ∂(μ : Measure (Site → Bool))) ≤
        ∫ σ, Real.exp (Φ σ) ∂(μ : Measure (Site → Bool)) :=
      integral_mono (integrable_const _) hexp_int hlow
    rw [integral_const, probReal_univ, one_smul] at h1
    exact lt_of_lt_of_le (Real.exp_pos (-M)) h1
  rw [Measure.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    smul_eq_mul]
  have hlint : ∫⁻ σ, (Real.toNNReal (Real.exp (Φ σ)) : ℝ≥0∞) ∂(μ : Measure (Site → Bool)) =
      ENNReal.ofReal (∫ σ, Real.exp (Φ σ) ∂(μ : Measure (Site → Bool))) := by
    rw [lintegral_coe_eq_integral]
    · congr 1
      refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
      exact Real.coe_toNNReal _ (Real.exp_pos _).le
    · refine hexp_int.congr (Eventually.of_forall fun σ => ?_)
      exact (Real.coe_toNNReal _ (Real.exp_pos _).le).symm
  rw [hlint, ← ENNReal.ofReal_mul (inv_nonneg.mpr hZ_pos.le), inv_mul_cancel₀ hZ_pos.ne',
    ENNReal.ofReal_one]

open scoped Classical in
/-- Exponentially tilted probability measure with density proportional to `exp (Φ σ)` w.r.t. `μ`. -/
noncomputable def tiltProb (μ : ProbabilityMeasure (Site → Bool)) (Φ : (Site → Bool) → ℝ) :
    ProbabilityMeasure (Site → Bool) :=
  if h : IsProbabilityMeasure (rawTiltMeasure (μ : Measure (Site → Bool)) Φ)
  then ⟨rawTiltMeasure (μ : Measure (Site → Bool)) Φ, h⟩
  else μ

theorem coe_tiltProb (μ : ProbabilityMeasure (Site → Bool))
    {Φ : (Site → Bool) → ℝ} (hΦ_cont : Continuous Φ) {M : ℝ} (hΦ_bdd : ∀ σ, |Φ σ| ≤ M) :
    (tiltProb μ Φ : Measure (Site → Bool)) = rawTiltMeasure (μ : Measure (Site → Bool)) Φ := by
  classical
  have h := isProbabilityMeasure_rawTiltMeasure μ hΦ_cont hΦ_bdd
  have hval : tiltProb μ Φ = ⟨rawTiltMeasure (μ : Measure _) Φ, h⟩ := dif_pos h
  exact congrArg Subtype.val hval

/-- Expectation under `tiltProb μ Φ` equals `(∫ exp(Φ) * F ∂μ) / (∫ exp(Φ) ∂μ)`. -/
theorem integral_tiltProb (μ : ProbabilityMeasure (Site → Bool))
    {Φ : (Site → Bool) → ℝ} (hΦ_cont : Continuous Φ) {M : ℝ} (hΦ_bdd : ∀ σ, |Φ σ| ≤ M)
    (F : (Site → Bool) → ℝ) :
    (∫ σ, F σ ∂(tiltProb μ Φ : Measure (Site → Bool))) =
      (∫ σ, Real.exp (Φ σ) * F σ ∂(μ : Measure (Site → Bool))) /
        (∫ σ, Real.exp (Φ σ) ∂(μ : Measure (Site → Bool))) := by
  rw [coe_tiltProb μ hΦ_cont hΦ_bdd]
  unfold rawTiltMeasure
  have hw_meas : Measurable fun σ : Site → Bool => Real.toNNReal (Real.exp (Φ σ)) :=
    (continuous_real_toNNReal.comp (Real.continuous_exp.comp hΦ_cont)).measurable
  have hZ_nn : 0 ≤ ∫ σ, Real.exp (Φ σ) ∂(μ : Measure (Site → Bool)) :=
    integral_nonneg fun _ => (Real.exp_pos _).le
  rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hZ_nn),
    integral_withDensity_eq_integral_smul hw_meas, smul_eq_mul, div_eq_inv_mul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  change (Real.toNNReal (Real.exp (Φ σ)) : ℝ) * F σ = Real.exp (Φ σ) * F σ
  rw [Real.coe_toNNReal _ (Real.exp_pos _).le]

/-- Weak convergence `μ_n → μ` implies weak convergence `tiltProb (μ_n) Φ → tiltProb μ Φ`
for any bounded continuous tilt `Φ`. -/
theorem tendsto_tiltProb {ι : Type*} {l : Filter ι}
    {μ : ι → ProbabilityMeasure (Site → Bool)} {ν : ProbabilityMeasure (Site → Bool)}
    (hμ : Tendsto μ l (𝓝 ν))
    {Φ : (Site → Bool) → ℝ} (hΦ_cont : Continuous Φ) {M : ℝ} (hΦ_bdd : ∀ σ, |Φ σ| ≤ M) :
    Tendsto (fun i => tiltProb (μ i) Φ) l (𝓝 (tiltProb ν Φ)) := by
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun G => ?_
  have hexp_cont : Continuous fun σ : Site → Bool => Real.exp (Φ σ) :=
    Real.continuous_exp.comp hΦ_cont
  have hexp_bdd : ∀ σ : Site → Bool, ‖Real.exp (Φ σ)‖ ≤ Real.exp M := fun σ => by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hΦ_bdd σ))
  let bcf_den : BoundedContinuousFunction (Site → Bool) ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup _ hexp_cont (Real.exp M) hexp_bdd
  let bcf_num : BoundedContinuousFunction (Site → Bool) ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun σ => Real.exp (Φ σ) * G σ)
      (hexp_cont.mul G.continuous) (Real.exp M * ‖G‖)
      (fun σ => by
        rw [norm_mul]
        exact mul_le_mul (hexp_bdd σ) (G.norm_coe_le_norm σ) (norm_nonneg _) (Real.exp_pos _).le)
  have hden : Tendsto (fun i => ∫ σ, Real.exp (Φ σ) ∂(μ i : Measure _)) l
      (𝓝 (∫ σ, Real.exp (Φ σ) ∂(ν : Measure _))) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ bcf_den
  have hnum : Tendsto (fun i => ∫ σ, Real.exp (Φ σ) * G σ ∂(μ i : Measure _)) l
      (𝓝 (∫ σ, Real.exp (Φ σ) * G σ ∂(ν : Measure _))) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ bcf_num
  have hZ_pos : 0 < ∫ σ, Real.exp (Φ σ) ∂(ν : Measure (Site → Bool)) := by
    have hexp_int : Integrable (fun σ : Site → Bool => Real.exp (Φ σ)) (ν : Measure _) :=
      Integrable.of_bound hexp_cont.aestronglyMeasurable (Real.exp M) (Eventually.of_forall hexp_bdd)
    have h1 : (∫ _σ, Real.exp (-M) ∂(ν : Measure (Site → Bool))) ≤
        ∫ σ, Real.exp (Φ σ) ∂(ν : Measure (Site → Bool)) :=
      integral_mono (integrable_const (Real.exp (-M))) hexp_int fun σ =>
        Real.exp_le_exp.mpr (neg_le_of_abs_le (hΦ_bdd σ))
    rw [integral_const, probReal_univ, one_smul] at h1
    exact lt_of_lt_of_le (Real.exp_pos (-M)) h1
  rw [integral_tiltProb ν hΦ_cont hΦ_bdd G]
  exact (hnum.div hden hZ_pos.ne').congr fun i =>
    (integral_tiltProb (μ i) hΦ_cont hΦ_bdd G).symm

/-- Integral against `couplingLaw J Λ g` equals `gibbsMean` on `Λ`. -/
theorem integral_couplingLaw (J : Site → Site → ℝ) (Λ : Finset Site) (g : Site → ℝ)
    (F : (Site → Bool) → ℝ) :
    (∫ σ, F σ ∂(couplingLaw J Λ g : Measure (Site → Bool))) =
      gibbsMean (fun u v : Λ => J u v) (fun u : Λ => g u) (fun τ => F (extend Λ τ)) := by
  change ∫ σ, F σ ∂(∑ τ : Λ → Bool,
    ENNReal.ofReal (weight (fun u v : Λ => J u v) (fun u : Λ => g u) τ /
      partitionFn (fun u v : Λ => J u v) (fun u : Λ => g u)) •
    Measure.dirac (extend Λ τ)) = _
  have hZ := partitionFn_pos (fun u v : Λ => J u v) (fun u : Λ => g u)
  rw [integral_finsetSum_measure]
  · simp_rw [integral_smul_measure, integral_dirac,
      ENNReal.toReal_ofReal (div_nonneg (weight_pos _ _ _).le hZ.le),
      smul_eq_mul, div_mul_eq_mul_div, ← Finset.sum_div]
    rfl
  · intro τ _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

/-- Tilting `couplingLaw J Λ g` by `∑_{z ∈ Λ} h z * spin (σ z)` shifts the field `g` to `g + h`. -/
theorem tiltProb_couplingLaw_eq (J : Site → Site → ℝ) (Λ : Finset Site) (g h : Site → ℝ)
    {Φ : (Site → Bool) → ℝ}
    (hΦ : ∀ σ : Site → Bool, Φ σ = ∑ z ∈ Λ, h z * spin (σ z)) :
    tiltProb (couplingLaw J Λ g) Φ = couplingLaw J Λ (fun z => g z + h z) := by
  obtain ⟨hΦ_cont, M, _, hΦ_bdd⟩ :=
    continuous_and_bdd_of_dep_finset Λ Φ fun σ τ hστ => by
      rw [hΦ σ, hΦ τ]
      exact Finset.sum_congr rfl fun z hz => by rw [hστ z hz]
  have hint_eq : ∀ F : (Site → Bool) → ℝ,
      (∫ σ, F σ ∂(tiltProb (couplingLaw J Λ g) Φ : Measure (Site → Bool))) =
        ∫ σ, F σ ∂(couplingLaw J Λ (fun z => g z + h z) : Measure (Site → Bool)) := by
    intro F
    rw [integral_tiltProb _ hΦ_cont hΦ_bdd, integral_couplingLaw, integral_couplingLaw,
      integral_couplingLaw]
    let J_Λ : Λ → Λ → ℝ := fun u v => J u v
    let g_Λ : Λ → ℝ := fun u => g u
    let gh_Λ : Λ → ℝ := fun u => g u + h u
    have hw : ∀ τ : Λ → Bool,
        weight J_Λ g_Λ τ * Real.exp (Φ (extend Λ τ)) = weight J_Λ gh_Λ τ := by
      intro τ
      rw [hΦ (extend Λ τ), weight, weight, ← Real.exp_add]
      congr 1
      have hsum : ∑ z ∈ Λ, h z * spin (extend Λ τ z) = ∑ u : Λ, h u.1 * spin (τ u) := by
        rw [← Finset.sum_attach Λ]
        exact Finset.sum_congr rfl fun u _ => by simp [extend, u.2]
      rw [hsum]
      simp only [interaction, gh_Λ, g_Λ, add_mul, Finset.sum_add_distrib]
      ring
    have hZ0 := (partitionFn_pos J_Λ g_Λ).ne'
    unfold gibbsMean
    rw [div_div_div_cancel_right₀ hZ0]
    congr 1
    · refine Finset.sum_congr rfl fun τ _ => ?_
      rw [← mul_assoc, hw τ]
    · unfold partitionFn
      exact Finset.sum_congr rfl fun τ _ => hw τ
  let μ₁ : ProbabilityMeasure (Site → Bool) := tiltProb (couplingLaw J Λ g) Φ
  let μ₂ : ProbabilityMeasure (Site → Bool) := couplingLaw J Λ (fun z => g z + h z)
  change μ₁ = μ₂
  apply Subtype.ext
  ext A hA
  have h1 : (∫ σ, A.indicator (fun _ => (1 : ℝ)) σ ∂(μ₁ : Measure _)) =
      ∫ σ, A.indicator (fun _ => (1 : ℝ)) σ ∂(μ₂ : Measure _) := hint_eq _
  rw [integral_indicator_const (1 : ℝ) hA, integral_indicator_const (1 : ℝ) hA,
    smul_eq_mul, mul_one, smul_eq_mul, mul_one,
    Measure.real_def, Measure.real_def] at h1
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top (μ₁ : Measure _) A)
    (measure_ne_top (μ₂ : Measure _) A)).mp h1

/-- External field `h_Σ(z) = S_R⁻¹ · 1_Σ(z / R)` on the shell `Σ = Ω_{2K} \ Ω_K`. -/
noncomputable def shellField (K R : ℝ) (z : Site) : ℝ :=
  (criticalScale R)⁻¹ * shellInd K (scaled R z)

/-- Law `Q` of Theorem 3.1 Step 2: `plusState β` tilted by `exp (X_R(1_Σ))`. -/
noncomputable def tiltedPlusState (β K R : ℝ) : ProbabilityMeasure (Site → Bool) :=
  tiltProb (plusState β) (smearBounded R (shellInd K))

/-- Law `B` of Theorem 3.1 Step 2: `orderedBallState β (2 * K) R` tilted by `exp (X_R(1_Σ))`. -/
noncomputable def tiltedBallState (β K R : ℝ) : ProbabilityMeasure (Site → Bool) :=
  tiltProb (orderedBallState β (2 * K) R) (smearBounded R (shellInd K))

theorem tendsto_plusBoxLaw_tiltedPlusState {β K R : ℝ} (hK : 0 ≤ K) (hR : 1 ≤ R)
    (hplus : Tendsto (fun n : ℕ => plusBoxLaw β (cube n) 0) atTop (𝓝 (plusState β))) :
    Tendsto (fun n : ℕ => plusBoxLaw β (cube n) (shellField K R)) atTop
      (𝓝 (tiltedPlusState β K R)) := by
  obtain ⟨hcont, M, _, hbdd⟩ :=
    continuous_and_bdd_smearBounded (mul_nonneg zero_le_two hK) hR
      (fun _ hx => shellInd_eq_zero_of_gt hx)
  have htilt := tendsto_tiltProb hplus hcont hbdd
  refine htilt.congr' ?_
  filter_upwards [eventually_ge_atTop ⌊2 * K * R⌋₊] with n hn
  have hsub : cube ⌊2 * K * R⌋₊ ⊆ cube n := by
    intro z hz
    rw [cube, Fintype.mem_piFinset] at hz ⊢
    intro i; have := hz i; simp only [Finset.mem_Icc] at this ⊢; omega
  unfold plusBoxLaw boxLaw
  refine (tiltProb_couplingLaw_eq (coupling β) (cube n)
    (fun v => 0 + boundaryField β (cube n) (fun _ => 1) v) (shellField K R) (fun σ => ?_)).trans ?_
  · rw [smearBounded_eq_finset_sum (mul_nonneg zero_le_two hK) hR
      (fun _ hx => shellInd_eq_zero_of_gt hx) hsub σ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by unfold shellField; ring
  · congr 1; funext z; ring

theorem tendsto_couplingLaw_tiltedBallState {β K R : ℝ} (hK : 0 ≤ K) (hR : 1 ≤ R)
    (hball : Tendsto (fun n : ℕ => couplingLaw (orderedBallCoupling β (2 * K) R) (cube n) 0)
      atTop (𝓝 (orderedBallState β (2 * K) R))) :
    Tendsto (fun n : ℕ =>
        couplingLaw (orderedBallCoupling β (2 * K) R) (cube n) (shellField K R))
      atTop (𝓝 (tiltedBallState β K R)) := by
  obtain ⟨hcont, M, _, hbdd⟩ :=
    continuous_and_bdd_smearBounded (mul_nonneg zero_le_two hK) hR
      (fun _ hx => shellInd_eq_zero_of_gt hx)
  have htilt := tendsto_tiltProb hball hcont hbdd
  refine htilt.congr' ?_
  filter_upwards [eventually_ge_atTop ⌊2 * K * R⌋₊] with n hn
  have hsub : cube ⌊2 * K * R⌋₊ ⊆ cube n := by
    intro z hz
    rw [cube, Fintype.mem_piFinset] at hz ⊢
    intro i; have := hz i; simp only [Finset.mem_Icc] at this ⊢; omega
  refine (tiltProb_couplingLaw_eq (orderedBallCoupling β (2 * K) R) (cube n) 0
    (shellField K R) (fun σ => ?_)).trans ?_
  · rw [smearBounded_eq_finset_sum (mul_nonneg zero_le_two hK) hR
      (fun _ hx => shellInd_eq_zero_of_gt hx) hsub σ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by unfold shellField; ring
  · congr 1; funext z; simp

/-! ### 3. Arbitrary-Field Ding–Song–Sun Centered Exponential Moments (Theorem 3.1 Step 1 Core) -/

section FiniteFieldExpMoment

variable {V : Type} [Fintype V] [DecidableEq V]

private noncomputable def expMomentBg (J : V → V → ℝ) (g φ : V → ℝ) (u : ℝ) : ℝ :=
  gibbsMean J g fun σ => Real.exp (u * linearSpin φ σ)

private noncomputable def tiltMeanBg (J : V → V → ℝ) (g φ : V → ℝ) (u : ℝ) : ℝ :=
  gibbsMean J (fun v => g v + u * φ v) (linearSpin φ)

private theorem expMomentBg_pos (J : V → V → ℝ) (g φ : V → ℝ) (u : ℝ) :
    0 < expMomentBg J g φ u :=
  div_pos (Finset.sum_pos (fun σ _ => mul_pos (weight_pos _ _ σ) (Real.exp_pos _))
    Finset.univ_nonempty) (partitionFn_pos _ _)

private theorem weight_bg_tilt (J : V → V → ℝ) (g φ : V → ℝ) (u : ℝ) (σ : V → Bool) :
    weight J (fun v => g v + u * φ v) σ =
      weight J g σ * Real.exp (u * linearSpin φ σ) := by
  rw [weight, weight, ← Real.exp_add]
  congr 1
  simp only [interaction, linearSpin, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  ring

private theorem gibbsMean_bg_tilt (J : V → V → ℝ) (g φ : V → ℝ) (u : ℝ)
    (F : (V → Bool) → ℝ) :
    gibbsMean J (fun v => g v + u * φ v) F =
      gibbsMean J g (fun σ => F σ * Real.exp (u * linearSpin φ σ)) / expMomentBg J g φ u := by
  have hZ := (partitionFn_pos J g).ne'
  unfold expMomentBg gibbsMean
  rw [div_div_div_cancel_right₀ hZ, partitionFn]
  simp only [weight_bg_tilt]
  congr 1
  exact Finset.sum_congr rfl fun σ _ => by ring

private theorem hasDerivAt_expMomentBg (J : V → V → ℝ) (g φ : V → ℝ) (u : ℝ) :
    HasDerivAt (expMomentBg J g φ) (expMomentBg J g φ u * tiltMeanBg J g φ u) u := by
  have h1 : HasDerivAt (expMomentBg J g φ)
      (gibbsMean J g fun σ => linearSpin φ σ * Real.exp (u * linearSpin φ σ)) u := by
    unfold expMomentBg gibbsMean
    refine HasDerivAt.div_const (HasDerivAt.fun_sum fun σ _ => ?_) _
    have he : HasDerivAt (fun x : ℝ => Real.exp (x * linearSpin φ σ))
        (Real.exp (u * linearSpin φ σ) * (1 * linearSpin φ σ)) u :=
      ((hasDerivAt_id u).mul_const _).exp
    exact (he.const_mul (weight J g σ)).congr_deriv (by ring)
  have hval : expMomentBg J g φ u * tiltMeanBg J g φ u =
      gibbsMean J g (fun σ => linearSpin φ σ * Real.exp (u * linearSpin φ σ)) := by
    rw [tiltMeanBg, gibbsMean_bg_tilt]
    exact mul_div_cancel₀ _ (expMomentBg_pos J g φ u).ne'
  rwa [← hval] at h1

private theorem tiltMeanBg_sub_zero_le (J : V → V → ℝ) (hJ : ∀ u v, J u v = J v u)
    (hJ' : ∀ u, J u u = 0) (hJ0 : ∀ u v, 0 ≤ J u v)
    (g φ : V → ℝ) (hφ : ∀ v, 0 ≤ φ v) {u : ℝ} (hu : 0 ≤ u) :
    tiltMeanBg J g φ u - tiltMeanBg J g φ 0 ≤ u * secondMoment J φ := by
  have hhalf : 0 ≤ u / 2 := by positivity
  have hdiff : tiltMeanBg J g φ u - tiltMeanBg J g φ 0 ≤ 2 * tiltMean J φ (u / 2) := by
    simp only [tiltMeanBg, tiltMean, gibbsMean_linearSpin, ← Finset.sum_sub_distrib,
      Finset.mul_sum, zero_mul, add_zero]
    refine Finset.sum_le_sum fun v _ => ?_
    have hdss := dingSongSunComparison V J hJ hJ' hJ0
      (fun w => g w + (u / 2) * φ w) (fun w => (u / 2) * φ w)
      (fun w => mul_nonneg hhalf (hφ w)) v
    rw [spinMean_neg] at hdss
    have hplus : (fun w => g w + (u / 2) * φ w + (u / 2) * φ w) = fun w => g w + u * φ w := by
      funext w; ring
    have hminus : (fun w => g w + (u / 2) * φ w - (u / 2) * φ w) = g := by
      funext w; ring
    rw [hplus, hminus] at hdss
    calc φ v * spinMean J (fun w => g w + u * φ w) v - φ v * spinMean J g v
        = φ v * (spinMean J (fun w => g w + u * φ w) v - spinMean J g v) := by ring
      _ ≤ φ v * (2 * spinMean J (fun w => (u / 2) * φ w) v) :=
          mul_le_mul_of_nonneg_left (by linarith) (hφ v)
      _ = 2 * (φ v * spinMean J (fun w => (u / 2) * φ w) v) := by ring
  have h0 := tiltMean_le J hJ hJ' hJ0 φ hφ hhalf
  linarith

private theorem zero_sub_tiltMeanBg_neg_le (J : V → V → ℝ) (hJ : ∀ u v, J u v = J v u)
    (hJ' : ∀ u, J u u = 0) (hJ0 : ∀ u v, 0 ≤ J u v)
    (g φ : V → ℝ) (hφ : ∀ v, 0 ≤ φ v) {w : ℝ} (hw : 0 ≤ w) :
    tiltMeanBg J g φ 0 - tiltMeanBg J g φ (-w) ≤ w * secondMoment J φ := by
  have hhalf : 0 ≤ w / 2 := by positivity
  have hdiff : tiltMeanBg J g φ 0 - tiltMeanBg J g φ (-w) ≤ 2 * tiltMean J φ (w / 2) := by
    simp only [tiltMeanBg, tiltMean, gibbsMean_linearSpin, ← Finset.sum_sub_distrib,
      Finset.mul_sum, zero_mul, add_zero]
    refine Finset.sum_le_sum fun v _ => ?_
    have hdss := dingSongSunComparison V J hJ hJ' hJ0
      (fun u => g u - (w / 2) * φ u) (fun u => (w / 2) * φ u)
      (fun u => mul_nonneg hhalf (hφ u)) v
    rw [spinMean_neg] at hdss
    have hplus : (fun u => g u - (w / 2) * φ u + (w / 2) * φ u) = g := by
      funext u; ring
    have hminus : (fun u => g u - (w / 2) * φ u - (w / 2) * φ u) = fun u => g u + (-w) * φ u := by
      funext u; ring
    rw [hplus, hminus] at hdss
    calc φ v * spinMean J g v - φ v * spinMean J (fun u => g u + (-w) * φ u) v
        = φ v * (spinMean J g v - spinMean J (fun u => g u + (-w) * φ u) v) := by ring
      _ ≤ φ v * (2 * spinMean J (fun u => (w / 2) * φ u) v) :=
          mul_le_mul_of_nonneg_left (by linarith) (hφ v)
      _ = 2 * (φ v * spinMean J (fun u => (w / 2) * φ u) v) := by ring
  have h0 := tiltMean_le J hJ hJ' hJ0 φ hφ hhalf
  linarith

/-- Centered sub-Gaussian exponential moment bound under an ARBITRARY external field `g` and
nonnegative `φ` on any finite ferromagnetic graph `(V, J)`. -/
theorem centered_expMoment_nonneg_le (J : V → V → ℝ) (hJ : ∀ u v, J u v = J v u)
    (hJ' : ∀ u, J u u = 0) (hJ0 : ∀ u v, 0 ≤ J u v)
    (g φ : V → ℝ) (hφ : ∀ v, 0 ≤ φ v) (u : ℝ) :
    gibbsMean J g (fun σ => Real.exp (u * (linearSpin φ σ - gibbsMean J g (linearSpin φ)))) ≤
      Real.exp ((u ^ 2 / 2) * secondMoment J φ) := by
  set μ₀ := gibbsMean J g (linearSpin φ)
  set c := secondMoment J φ
  have hμ₀ : tiltMeanBg J g φ 0 = μ₀ := by
    simp [tiltMeanBg, μ₀]
  have hfactor : gibbsMean J g (fun σ => Real.exp (u * (linearSpin φ σ - μ₀))) =
      expMomentBg J g φ u * Real.exp (-(u * μ₀)) := by
    have hpt : (fun σ : V → Bool => Real.exp (u * (linearSpin φ σ - μ₀))) =
        fun σ => Real.exp (-(u * μ₀)) * Real.exp (u * linearSpin φ σ) := by
      funext σ; rw [← Real.exp_add]; congr 1; ring
    rw [hpt, gibbsMean_const_mul, mul_comm]
    rfl
  rw [hfactor]
  rcases le_total 0 u with hu | hu
  · -- Case `u ≥ 0`: `x ↦ expMomentBg x * exp (-(x * μ₀ + x² c / 2))` is antitone on `[0, ∞)`.
    have hderiv : ∀ x : ℝ,
        HasDerivAt (fun x => expMomentBg J g φ x * Real.exp (-(x * μ₀ + (x ^ 2 / 2) * c)))
          (expMomentBg J g φ x * Real.exp (-(x * μ₀ + (x ^ 2 / 2) * c)) *
            (tiltMeanBg J g φ x - μ₀ - x * c)) x := by
      intro x
      have h1 : HasDerivAt (fun x : ℝ => -(x * μ₀ + (x ^ 2 / 2) * c)) (-(μ₀ + x * c)) x := by
        have hq := (((hasDerivAt_id x).mul_const μ₀).add
          (((hasDerivAt_pow 2 x).div_const 2).mul_const c)).neg
        exact hq.congr_deriv (by push_cast; ring)
      exact ((hasDerivAt_expMomentBg J g φ x).mul h1.exp).congr_deriv (by ring)
    have hanti : AntitoneOn (fun x => expMomentBg J g φ x * Real.exp (-(x * μ₀ + (x ^ 2 / 2) * c)))
        (Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
        (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt) fun x hx => ?_
      rw [interior_Ici] at hx
      rw [(hderiv x).deriv]
      refine mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (expMomentBg_pos J g φ x).le (Real.exp_pos _).le) ?_
      have hstep := tiltMeanBg_sub_zero_le J hJ hJ' hJ0 g φ hφ (le_of_lt hx)
      rw [hμ₀] at hstep
      linarith
    have hle := hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hu) hu
    dsimp only at hle
    have h0val : expMomentBg J g φ 0 * Real.exp (-(0 * μ₀ + (0 ^ 2 / 2) * c)) = 1 := by
      simp [expMomentBg, gibbsMean_const]
    rw [h0val] at hle
    have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos ((u ^ 2 / 2) * c)).le
    have hsimp : expMomentBg J g φ u * Real.exp (-(u * μ₀ + (u ^ 2 / 2) * c)) *
        Real.exp ((u ^ 2 / 2) * c) = expMomentBg J g φ u * Real.exp (-(u * μ₀)) := by
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    rwa [hsimp, one_mul] at hmul
  · -- Case `u ≤ 0`: set `w = -u ≥ 0`.
    set w := -u
    have hw : 0 ≤ w := by dsimp [w]; linarith
    have hderiv : ∀ x : ℝ,
        HasDerivAt (fun x => expMomentBg J g φ (-x) * Real.exp (x * μ₀ - (x ^ 2 / 2) * c))
          (expMomentBg J g φ (-x) * Real.exp (x * μ₀ - (x ^ 2 / 2) * c) *
            (μ₀ - tiltMeanBg J g φ (-x) - x * c)) x := by
      intro x
      have hneg : HasDerivAt (fun y : ℝ => expMomentBg J g φ (-y))
          (-(expMomentBg J g φ (-x) * tiltMeanBg J g φ (-x))) x := by
        have hcomp := HasDerivAt.comp x (hasDerivAt_expMomentBg J g φ (-x)) (hasDerivAt_id x).neg
        exact hcomp.congr_deriv (by ring)
      have h1 : HasDerivAt (fun x : ℝ => x * μ₀ - (x ^ 2 / 2) * c) (μ₀ - x * c) x := by
        have hq := ((hasDerivAt_id x).mul_const μ₀).sub
          (((hasDerivAt_pow 2 x).div_const 2).mul_const c)
        exact hq.congr_deriv (by push_cast; ring)
      exact (hneg.mul h1.exp).congr_deriv (by ring)
    have hanti : AntitoneOn (fun x => expMomentBg J g φ (-x) * Real.exp (x * μ₀ - (x ^ 2 / 2) * c))
        (Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
        (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt) fun x hx => ?_
      rw [interior_Ici] at hx
      rw [(hderiv x).deriv]
      refine mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (expMomentBg_pos J g φ (-x)).le (Real.exp_pos _).le) ?_
      have hstep := zero_sub_tiltMeanBg_neg_le J hJ hJ' hJ0 g φ hφ (le_of_lt hx)
      rw [hμ₀] at hstep
      linarith
    have hle := hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hw) hw
    dsimp only at hle
    have h0val : expMomentBg J g φ (-0) * Real.exp (0 * μ₀ - (0 ^ 2 / 2) * c) = 1 := by
      simp [expMomentBg, gibbsMean_const]
    rw [h0val] at hle
    have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos ((w ^ 2 / 2) * c)).le
    have hw2 : w ^ 2 = u ^ 2 := by dsimp [w]; ring
    have hsimp : expMomentBg J g φ (-w) * Real.exp (w * μ₀ - (w ^ 2 / 2) * c) *
        Real.exp ((w ^ 2 / 2) * c) = expMomentBg J g φ u * Real.exp (-(u * μ₀)) := by
      have hwu : -w = u := neg_neg u
      rw [hwu, hw2, mul_assoc, ← Real.exp_add]; congr 2; dsimp [w]; ring
    rw [hsimp, one_mul, hw2] at hmul
    exact hmul

private theorem secondMoment_eq_pair_sum (J : V → V → ℝ) (φ : V → ℝ) :
    secondMoment J φ =
      ∑ v₁ : V, ∑ v₂ : V, φ v₁ * φ v₂ *
        gibbsMean J (fun _ => 0) (fun σ => spin (σ v₁) * spin (σ v₂)) := by
  unfold secondMoment linearSpin
  have hexp : (fun σ : V → Bool => (∑ v : V, φ v * spin (σ v)) ^ 2) =
      fun σ => ∑ v₁ : V, ∑ v₂ : V, (φ v₁ * φ v₂) * (spin (σ v₁) * spin (σ v₂)) := by
    funext σ
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun v₁ _ => Finset.sum_congr rfl fun v₂ _ => by ring
  rw [hexp, gibbsMean_sum]
  refine Finset.sum_congr rfl fun v₁ _ => ?_
  rw [gibbsMean_sum]
  exact Finset.sum_congr rfl fun v₂ _ => gibbsMean_const_mul _ _ _ _

private theorem secondMoment_mono_couplings_weights {J J' : V → V → ℝ}
    (hJ0 : ∀ u v, 0 ≤ J u v) (hJJ' : ∀ u v, J u v ≤ J' u v)
    {ψ φ : V → ℝ} (hψ0 : ∀ v, 0 ≤ ψ v) (hψφ : ∀ v, ψ v ≤ φ v) :
    secondMoment J ψ ≤ secondMoment J' φ := by
  rw [secondMoment_eq_pair_sum, secondMoment_eq_pair_sum]
  refine Finset.sum_le_sum fun v₁ _ => Finset.sum_le_sum fun v₂ _ => ?_
  have hpair_eq : ∀ K : V → V → ℝ,
      gibbsMean K (fun _ => 0) (fun σ => spin (σ v₁) * spin (σ v₂)) =
        gibbsMean K (fun _ => 0) (spinProd (∑ i : Fin 2, Pi.single (![v₁, v₂] i) 1)) := by
    intro K
    refine congrArg (gibbsMean K (fun _ => 0)) (funext fun σ => ?_)
    have hp := prod_spin_eq_spinProd (![v₁, v₂]) σ
    simpa [Fin.prod_univ_two] using hp
  have hpair_nn : 0 ≤ gibbsMean J (fun _ => 0) (fun σ => spin (σ v₁) * spin (σ v₂)) := by
    rw [hpair_eq]
    exact gibbsMean_spinProd_nonneg J hJ0 _ (fun _ => le_rfl) _
  have hpair_le : gibbsMean J (fun _ => 0) (fun σ => spin (σ v₁) * spin (σ v₂)) ≤
      gibbsMean J' (fun _ => 0) (fun σ => spin (σ v₁) * spin (σ v₂)) := by
    rw [hpair_eq J, hpair_eq J']
    exact gibbsMean_spinProd_mono J J' hJ0 hJJ' _ _ (fun _ => le_rfl) (fun _ => le_rfl) _
  have hφ_nn : 0 ≤ φ v₁ * φ v₂ := mul_nonneg ((hψ0 v₁).trans (hψφ v₁)) ((hψ0 v₂).trans (hψφ v₂))
  exact mul_le_mul (mul_le_mul (hψφ v₁) (hψφ v₂) (hψ0 v₂) ((hψ0 v₁).trans (hψφ v₁)))
    hpair_le hpair_nn hφ_nn

/-- Signed arbitrary-field sub-Gaussian exponential moment bound on `(V, J)`:
splitting `φ = φ⁺ - φ⁻` and combining with `Sec3MinusAndNonVac.exp_moment_of_var_and_mean` gives
`gibbsMean J g (exp (u * linearSpin φ)) ≤ exp (max C₁ (2 * V₂) * (|u| + u^2))`
whenever `|gibbsMean J g (linearSpin φ)| ≤ C₁` and `secondMoment J' |φ| ≤ V₂` (`0 ≤ J ≤ J'`). -/
theorem raw_expMoment_signed_le {J J' : V → V → ℝ}
    (hJ_symm : ∀ u v, J u v = J v u) (hJ_diag : ∀ u, J u u = 0)
    (hJ0 : ∀ u v, 0 ≤ J u v) (hJJ' : ∀ u v, J u v ≤ J' u v)
    (g φ : V → ℝ) {C₁ V₂ : ℝ} (hC₁ : 0 ≤ C₁) (hV₂ : 0 ≤ V₂)
    (hmean : |gibbsMean J g (linearSpin φ)| ≤ C₁)
    (hvar : secondMoment J' (fun v => |φ v|) ≤ V₂) (u : ℝ) :
    gibbsMean J g (fun σ => Real.exp (u * linearSpin φ σ)) ≤
      Real.exp (max C₁ (2 * V₂) * (|u| + u ^ 2)) := by
  let φ_p : V → ℝ := fun v => max (φ v) 0
  let φ_m : V → ℝ := fun v => max (-φ v) 0
  have hφ_p0 : ∀ v, 0 ≤ φ_p v := fun v => le_max_right _ _
  have hφ_m0 : ∀ v, 0 ≤ φ_m v := fun v => le_max_right _ _
  have hφ_p_le : ∀ v, φ_p v ≤ |φ v| := fun v => max_le (le_abs_self _) (abs_nonneg _)
  have hφ_m_le : ∀ v, φ_m v ≤ |φ v| := fun v => max_le (neg_le_abs _) (abs_nonneg _)
  have hφ_eq : ∀ v, φ v = φ_p v - φ_m v := fun v => by
    dsimp [φ_p, φ_m]
    rcases le_total 0 (φ v) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have hlin_eq : ∀ σ : V → Bool, linearSpin φ σ = linearSpin φ_p σ - linearSpin φ_m σ := fun σ => by
    unfold linearSpin
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by rw [hφ_eq v]; ring
  set μ := gibbsMean J g (linearSpin φ)
  set μ_p := gibbsMean J g (linearSpin φ_p)
  set μ_m := gibbsMean J g (linearSpin φ_m)
  have hμ_split : μ = μ_p - μ_m := by
    dsimp [μ, μ_p, μ_m]
    rw [gibbsMean_linearSpin, gibbsMean_linearSpin, gibbsMean_linearSpin, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by rw [hφ_eq v]; ring
  have hMc_le : gibbsMean J g (fun σ => Real.exp (u * (linearSpin φ σ - μ))) ≤
      Real.exp ((u ^ 2 / 2) * (4 * V₂)) := by
    have hpt : ∀ σ : V → Bool,
        Real.exp (u * (linearSpin φ σ - μ)) ≤
          (1 / 2 : ℝ) * Real.exp ((2 * u) * (linearSpin φ_p σ - μ_p)) +
          (1 / 2 : ℝ) * Real.exp ((-2 * u) * (linearSpin φ_m σ - μ_m)) := by
      intro σ
      set A := u * (linearSpin φ_p σ - μ_p)
      set B := (-u) * (linearSpin φ_m σ - μ_m)
      have hAB : u * (linearSpin φ σ - μ) = A + B := by
        rw [hlin_eq σ, hμ_split]; dsimp [A, B]; ring
      rw [hAB, Real.exp_add]
      have h2A : (2 * u) * (linearSpin φ_p σ - μ_p) = 2 * A := by dsimp [A]; ring
      have h2B : (-2 * u) * (linearSpin φ_m σ - μ_m) = 2 * B := by dsimp [B]; ring
      rw [h2A, h2B, show (2 : ℝ) * A = A + A by ring, show (2 : ℝ) * B = B + B by ring,
        Real.exp_add, Real.exp_add]
      nlinarith [sq_nonneg (Real.exp A - Real.exp B)]
    have h1 := gibbsMean_mono J g hpt
    have hlin_gibbs : gibbsMean J g (fun σ =>
        (1 / 2 : ℝ) * Real.exp ((2 * u) * (linearSpin φ_p σ - μ_p)) +
        (1 / 2 : ℝ) * Real.exp ((-2 * u) * (linearSpin φ_m σ - μ_m))) =
        (1 / 2 : ℝ) * gibbsMean J g (fun σ => Real.exp ((2 * u) * (linearSpin φ_p σ - μ_p))) +
        (1 / 2 : ℝ) * gibbsMean J g (fun σ => Real.exp ((-2 * u) * (linearSpin φ_m σ - μ_m))) := by
      have hsum := gibbsMean_sum J g (Finset.univ : Finset (Fin 2))
        ![fun σ => (1 / 2 : ℝ) * Real.exp ((2 * u) * (linearSpin φ_p σ - μ_p)),
          fun σ => (1 / 2 : ℝ) * Real.exp ((-2 * u) * (linearSpin φ_m σ - μ_m))]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        gibbsMean_const_mul] at hsum
      exact hsum
    rw [hlin_gibbs] at h1
    have hp_bd := (centered_expMoment_nonneg_le J hJ_symm hJ_diag hJ0 g φ_p hφ_p0 (2 * u)).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        ((secondMoment_mono_couplings_weights hJ0 hJJ' hφ_p0 hφ_p_le).trans hvar) (by positivity)))
    have hm_bd := (centered_expMoment_nonneg_le J hJ_symm hJ_diag hJ0 g φ_m hφ_m0 (-2 * u)).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        ((secondMoment_mono_couplings_weights hJ0 hJJ' hφ_m0 hφ_m_le).trans hvar) (by positivity)))
    have heq1 : ((2 * u) ^ 2 / 2) * V₂ = (u ^ 2 / 2) * (4 * V₂) := by ring
    have heq2 : ((-2 * u) ^ 2 / 2) * V₂ = (u ^ 2 / 2) * (4 * V₂) := by ring
    rw [heq1] at hp_bd
    rw [heq2] at hm_bd
    linarith
  have hraw : gibbsMean J g (fun σ => Real.exp (u * linearSpin φ σ)) =
      Real.exp (u * μ) * gibbsMean J g (fun σ => Real.exp (u * (linearSpin φ σ - μ))) := by
    have hpt : (fun σ : V → Bool => Real.exp (u * linearSpin φ σ)) =
        fun σ => Real.exp (u * μ) * Real.exp (u * (linearSpin φ σ - μ)) := by
      funext σ; rw [← Real.exp_add]; congr 1; ring
    rw [hpt, gibbsMean_const_mul]
  have hfinal := Sec3MinusAndNonVac.exp_moment_of_var_and_mean hC₁ (by positivity : 0 ≤ 4 * V₂)
    hmean hMc_le hraw
  have hhalf : 4 * V₂ / 2 = 2 * V₂ := by ring
  rwa [hhalf] at hfinal

end FiniteFieldExpMoment

/-! ### 4. Lattice scale comparability, `decayWeight` `O(R³)` sum, and Step 1 `(3.2)` bounds -/

/-- `∑' z : Site, decayWeight (scaled R z) ≤ 79 * R ^ 3` uniformly for all `R ≥ 1`
(splitting into `cube ⌊R⌋₊` vs outer cubic shells `m ≥ ⌊R⌋₊ + 1` with `1 / m² ≤ 1/(m-1) - 1/m`). -/
theorem tsum_decayWeight_le_cube_scale {R : ℝ} (hR : 1 ≤ R) :
    (∑' z : Site, decayWeight (scaled R z)) ≤ 79 * R ^ 3 := by
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  let r₀ : ℕ := ⌊R⌋₊
  have hr₀_ge1 : 1 ≤ r₀ := Nat.le_floor (by exact_mod_cast hR)
  have hr₀_le : (r₀ : ℝ) ≤ R := Nat.floor_le hR_pos.le
  have hcard_cube : ∀ k : ℕ, (cube k).card = (2 * k + 1) ^ 3 := fun k => by
    unfold cube
    rw [Fintype.card_piFinset]
    simp [Int.card_Icc]; omega
  have hshell_card : ∀ m : ℕ, 1 ≤ m →
      (((cube m \ cube (m - 1)).card : ℝ)) ≤ 26 * (m : ℝ) ^ 2 := by
    intro m hm
    have hsub : cube (m - 1) ⊆ cube m := by
      intro x hx
      rw [cube, Fintype.mem_piFinset] at hx ⊢
      intro i; have := hx i; simp only [Finset.mem_Icc] at this ⊢; omega
    rw [Finset.card_sdiff_of_subset hsub, hcard_cube m, hcard_cube (m - 1)]
    have hsub_nat : (2 * (m - 1) + 1) ^ 3 ≤ (2 * m + 1) ^ 3 :=
      Nat.pow_le_pow_left (by omega) 3
    rw [Nat.cast_sub hsub_nat]; push_cast
    have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hm
    have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    rw [hm1]; nlinarith
  have hbound : ∀ m : ℕ, 1 ≤ m → ∀ z ∈ cube m \ cube (m - 1),
      decayWeight (scaled R z) ≤ R ^ 4 / (m : ℝ) ^ 4 := by
    intro m hm z hz
    have hnot : z ∉ cube (m - 1) := (Finset.mem_sdiff.mp hz).2
    have hex : ∃ i : Fin 3, (m : ℝ) ≤ |(z i : ℝ)| := by
      by_contra hall; push Not at hall; apply hnot
      rw [cube, Fintype.mem_piFinset]; intro i; simp only [Finset.mem_Icc]
      have hi' : |z i| < (m : ℤ) := by exact_mod_cast (hall i)
      have := abs_lt.mp hi'; omega
    obtain ⟨i, hi⟩ := hex
    have hnorm : (m : ℝ) / R ≤ ‖scaled R z‖ := by
      have h1 := PiLp.norm_apply_le (scaled R z) i
      have h2 : ‖(scaled R z) i‖ = |(z i : ℝ)| / R := by
        change ‖(z i : ℝ) / R‖ = _
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hR_pos]
      exact (div_le_div_of_nonneg_right hi hR_pos.le).trans (h2.symm.trans_le h1)
    have h1 : (m : ℝ) / R ≤ 1 + ‖scaled R z‖ := by linarith
    unfold decayWeight
    have hpow_eq : (1 + ‖scaled R z‖) ^ (-(4 : ℝ)) = ((1 + ‖scaled R z‖) ^ 4)⁻¹ := by
      rw [Real.rpow_neg (by positivity)]; norm_cast
    rw [hpow_eq]
    calc ((1 + ‖scaled R z‖) ^ 4)⁻¹
        ≤ (((m : ℝ) / R) ^ 4)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) h1 4)
      _ = R ^ 4 / (m : ℝ) ^ 4 := by field_simp
  -- Bound any finite partial sum `∑ z ∈ s, decayWeight (scaled R z) ≤ 53 * R ^ 3`.
  refine Real.tsum_le_of_sum_le (fun z => (decayWeight_pos _).le) fun s => ?_
  let M : ℕ := max r₀ (s.sup supNorm)
  have hr₀M : r₀ ≤ M := le_max_left _ _
  have hs_sub : s ⊆ cube M := by
    intro z hz
    rw [cube, Fintype.mem_piFinset]; intro i; simp only [Finset.mem_Icc]
    have h1 : supNorm z ≤ M := (Finset.le_sup hz).trans (le_max_right _ _)
    have h2 : (z i).natAbs ≤ supNorm z :=
      Finset.le_sup (f := fun j : Fin 3 => (z j).natAbs) (Finset.mem_univ i)
    omega
  have hsum_s : ∑ z ∈ s, decayWeight (scaled R z) ≤ ∑ z ∈ cube M, decayWeight (scaled R z) :=
    Finset.sum_le_sum_of_subset_of_nonneg hs_sub fun _ _ _ => (decayWeight_pos _).le
  -- Bound `∑ z ∈ cube r₀` by `27 * R ^ 3`.
  have hcube_r₀ : ∑ z ∈ cube r₀, decayWeight (scaled R z) ≤ 27 * R ^ 3 := by
    have h1 : ∑ z ∈ cube r₀, decayWeight (scaled R z) ≤ ∑ _z ∈ cube r₀, (1 : ℝ) :=
      Finset.sum_le_sum fun z _ => by
        unfold decayWeight
        exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg (scaled R z)]) (by norm_num)
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard_cube r₀] at h1
    have h2r : ((2 * r₀ + 1 : ℕ) : ℝ) ≤ 3 * R := by
      push_cast; linarith
    calc ∑ z ∈ cube r₀, decayWeight (scaled R z)
        ≤ ((2 * r₀ + 1 : ℕ) : ℝ) ^ 3 := by exact_mod_cast h1
      _ ≤ (3 * R) ^ 3 := pow_le_pow_left₀ (by positivity) h2r 3
      _ = 27 * R ^ 3 := by ring
  -- Induct from `r₀` to `M` using telescoping `1 / m² ≤ 1 / (m - 1) - 1 / m`.
  have htele : ∀ k : ℕ, r₀ ≤ k →
      ∑ z ∈ cube k, decayWeight (scaled R z) ≤
        27 * R ^ 3 + 26 * R ^ 4 * (1 / (r₀ : ℝ) - 1 / (k : ℝ)) := by
    intro k hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction d with
    | zero =>
      simp only [add_zero, sub_self, mul_zero, add_zero]
      exact hcube_r₀
    | succ d ih =>
      have hsub_k : cube (r₀ + d) ⊆ cube (r₀ + d + 1) := by
        intro z hz; rw [cube, Fintype.mem_piFinset] at hz ⊢
        intro i; have := hz i; simp only [Finset.mem_Icc] at this ⊢; omega
      rw [show r₀ + (d + 1) = (r₀ + d) + 1 by omega, ← Finset.sum_sdiff hsub_k]
      set m := r₀ + d + 1
      have hm_ge2 : 2 ≤ m := by omega
      have hshell_m : ∑ z ∈ cube m \ cube (r₀ + d), decayWeight (scaled R z) ≤
          26 * R ^ 4 * (1 / ((r₀ + d : ℕ) : ℝ) - 1 / (m : ℝ)) := by
        have h1 : ∑ z ∈ cube m \ cube (r₀ + d), decayWeight (scaled R z) ≤
            ∑ _z ∈ cube m \ cube (r₀ + d), R ^ 4 / (m : ℝ) ^ 4 :=
          Finset.sum_le_sum fun z hz => hbound m (by omega) z (by simpa [m] using hz)
        rw [Finset.sum_const, nsmul_eq_mul] at h1
        have hc := hshell_card m (by omega)
        simp only [show m - 1 = r₀ + d by omega] at hc
        have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
        have hprev_pos : (0 : ℝ) < ((r₀ + d : ℕ) : ℝ) := by positivity
        have hinv_le : 1 / (m : ℝ) ^ 2 ≤ 1 / ((r₀ + d : ℕ) : ℝ) - 1 / (m : ℝ) := by
          have hcast_m : (m : ℝ) = ((r₀ + d : ℕ) : ℝ) + 1 := by dsimp [m]; push_cast; ring
          rw [div_sub_div _ _ hprev_pos.ne' hm_pos.ne', div_le_div_iff₀ (sq_pos_of_pos hm_pos)
            (mul_pos hprev_pos hm_pos)]
          rw [hcast_m]; nlinarith
        calc ∑ z ∈ cube m \ cube (r₀ + d), decayWeight (scaled R z)
            ≤ ((cube m \ cube (r₀ + d)).card : ℝ) * (R ^ 4 / (m : ℝ) ^ 4) := h1
          _ ≤ (26 * (m : ℝ) ^ 2) * (R ^ 4 / (m : ℝ) ^ 4) :=
              mul_le_mul_of_nonneg_right hc (by positivity)
          _ = 26 * R ^ 4 * (1 / (m : ℝ) ^ 2) := by field_simp
          _ ≤ 26 * R ^ 4 * (1 / ((r₀ + d : ℕ) : ℝ) - 1 / (m : ℝ)) :=
              mul_le_mul_of_nonneg_left hinv_le (by positivity)
      linarith [ih (Nat.le_add_right r₀ d)]
  have hM_bd := htele M hr₀M
  have h1_div_r₀ : 1 / (r₀ : ℝ) ≤ 2 / R := by
    have hlt : R - 1 < (r₀ : ℝ) := Nat.sub_one_lt_floor R
    have hr₀1 : (1 : ℝ) ≤ (r₀ : ℝ) := by exact_mod_cast hr₀_ge1
    have hr₀_pos : (0 : ℝ) < (r₀ : ℝ) := lt_of_lt_of_le zero_lt_one hr₀1
    rw [div_le_div_iff₀ hr₀_pos hR_pos]
    linarith [hr₀1, hlt]
  have hM_inv_nn : 0 ≤ 1 / (M : ℝ) := by positivity
  have hsub_le : 1 / (r₀ : ℝ) - 1 / (M : ℝ) ≤ 2 / R := by linarith
  have hm1 := mul_le_mul_of_nonneg_left hsub_le (by positivity : (0 : ℝ) ≤ 26 * R ^ 4)
  have hm2 : 26 * R ^ 4 * (2 / R) = 52 * R ^ 3 := by field_simp; ring
  linarith [hsum_s, hM_bd, hm1, hm2]

/-- `lengthScale β → ∞` as `β ↓ β_c`, from `firstExcessScale β δ → ∞` and `Prop 2.2(i)`. -/
theorem lengthScale_tendsto_atTop {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ) :
    Tendsto (fun β : ℝ => (lengthScale β : ℝ)) (𝓝[>] criticalCoupling) atTop := by
  obtain ⟨c_NR, _, hc_NR, _, hNR⟩ := h.p261G_prop41.part_i
  rw [Filter.tendsto_atTop]
  intro M
  have hN := h.upstream.firstExcess_atTop.eventually (eventually_ge_atTop (max M 1 / c_NR))
  filter_upwards [hNR, hN] with β hβ hNβ
  have h1 : max M 1 ≤ c_NR * (firstExcessScale β δ : ℝ) := by
    have := (div_le_iff₀ hc_NR).mp hNβ
    linarith
  exact (le_max_left M 1).trans (h1.trans hβ.2.2.1)

/-- Scale-ratio comparison for `criticalA`: if `1 ≤ r₁`, `1 ≤ r₂`, and `(r₁ : ℝ) ≤ M_r * (r₂ : ℝ)`
(`1 ≤ M_r`), then `criticalA r₂ ≤ K * criticalA r₁` with `K` depending only on `M_r` and `h.critical`. -/
theorem exists_criticalA_ratio_bound {Δ E : ℝ} (hcrit : CriticalTheoryInputs Δ E) :
    ∃ (pPlus c_A C_A : ℝ), 1 < pPlus ∧ pPlus < 3 / 2 ∧ 0 < c_A ∧ 0 < C_A ∧
      (∀ r r' : ℕ, 1 ≤ r → r ≤ r' →
        c_A ≤ criticalA r / criticalA r' ∧
        criticalA r / criticalA r' ≤ C_A * ((r' : ℝ) / (r : ℝ)) ^ pPlus) ∧
      (∀ (M_r : ℝ), 1 ≤ M_r → ∀ r₁ r₂ : ℕ, 1 ≤ r₁ → 1 ≤ r₂ →
        (r₁ : ℝ) ≤ M_r * (r₂ : ℝ) →
        criticalA r₂ ≤ max (c_A⁻¹) (C_A * M_r ^ pPlus) * criticalA r₁) := by
  let pMinus : ℝ := (1 + 2 * Δ) / 2
  let pPlus : ℝ := (2 * Δ + 3 / 2) / 2
  have hpM1 : 1 < pMinus := by dsimp [pMinus]; linarith [hcrit.delta_gt]
  have hpM2 : pMinus < 2 * Δ := by dsimp [pMinus]; linarith [hcrit.delta_gt]
  have hpP1 : 2 * Δ < pPlus := by dsimp [pPlus]; linarith [hcrit.delta_lt]
  have hpP2 : pPlus < 3 / 2 := by dsimp [pPlus]; linarith [hcrit.delta_lt]
  obtain ⟨c_A, C_A, hc_A, hC_A, _, hA_ratio⟩ :=
    hcrit.critical_pair_bounds pMinus pPlus hpM1 hpM2 hpP1 hpP2
  refine ⟨pPlus, c_A, C_A, by linarith, hpP2, hc_A, hC_A, fun r r' hr hrr' => ?_,
    fun M_r hMr r₁ r₂ hr₁ hr₂ hle => ?_⟩
  · refine ⟨?_, (hA_ratio r r' hr hrr').2⟩
    have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
    have hge1 : (1 : ℝ) ≤ (r' : ℝ) / (r : ℝ) := (one_le_div hr_pos).mpr (Nat.cast_le.mpr hrr')
    exact (le_mul_of_one_le_right hc_A.le (Real.one_le_rpow hge1 (by linarith))).trans
      (hA_ratio r r' hr hrr').1
  · by_cases h12 : r₁ ≤ r₂
    · have hr₁_pos : (0 : ℝ) < (r₁ : ℝ) := by positivity
      have hge1 : (1 : ℝ) ≤ (r₂ : ℝ) / (r₁ : ℝ) := (one_le_div hr₁_pos).mpr (Nat.cast_le.mpr h12)
      have hc_le : c_A ≤ criticalA r₁ / criticalA r₂ :=
        (le_mul_of_one_le_right hc_A.le (Real.one_le_rpow hge1 (by linarith))).trans
          (hA_ratio r₁ r₂ hr₁ h12).1
      have hA₂_pos : 0 < criticalA r₂ := hcrit.criticalA_pos r₂
      have h1 : c_A * criticalA r₂ ≤ criticalA r₁ := (le_div_iff₀ hA₂_pos).mp hc_le
      have h2 : criticalA r₂ ≤ c_A⁻¹ * criticalA r₁ := by
        have := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc_A.le)
        rwa [← mul_assoc, inv_mul_cancel₀ hc_A.ne', one_mul] at this
      exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hcrit.criticalA_pos r₁).le)
    · push Not at h12
      have hr₂_pos : (0 : ℝ) < (r₂ : ℝ) := by positivity
      have hrat : (r₁ : ℝ) / (r₂ : ℝ) ≤ M_r := (div_le_iff₀ hr₂_pos).mpr (by linarith)
      have hup := (hA_ratio r₂ r₁ hr₂ h12.le).2.trans
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (div_nonneg (by positivity) hr₂_pos.le) hrat (by linarith)) hC_A.le)
      have hA₁_pos : 0 < criticalA r₁ := hcrit.criticalA_pos r₁
      exact ((div_le_iff₀ hA₁_pos).mp hup).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hA₁_pos.le)

/-- `(criticalScale (r : ℝ))⁻¹ = spinNorm (r : ℝ) / (r : ℝ) ^ 3` and two-sided asymptotic bounds
in terms of `(r : ℝ) ^ 3 * √(criticalA r)` for `1 ≤ r`. -/
theorem exists_criticalScale_inv_bounds {Δ E : ℝ} (hcrit : CriticalTheoryInputs Δ E) :
    ∃ c_b C_b : ℝ, 0 < c_b ∧ 0 < C_b ∧
      ∀ r : ℕ, 1 ≤ r →
        0 < criticalScale (r : ℝ) ∧
        (criticalScale (r : ℝ))⁻¹ = spinNorm (r : ℝ) / (r : ℝ) ^ 3 ∧
        c_b / ((r : ℝ) ^ 3 * √(criticalA r)) ≤ (criticalScale (r : ℝ))⁻¹ ∧
        (criticalScale (r : ℝ))⁻¹ ≤ C_b / ((r : ℝ) ^ 3 * √(criticalA r)) := by
  obtain ⟨c_b, C_b, hc_b, hC_b, hasymp⟩ := hcrit.spinNorm_asymp
  refine ⟨c_b, C_b, hc_b, hC_b, fun r hr => ?_⟩
  have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := lt_of_lt_of_le zero_lt_one hr_ge1
  have hr3_pos : (0 : ℝ) < (r : ℝ) ^ 3 := pow_pos hr_pos 3
  have hspin_pos : 0 < spinNorm (r : ℝ) := hcrit.spinNorm_pos (r : ℝ) hr_ge1
  have hS_pos : 0 < criticalScale (r : ℝ) := by
    unfold spinNorm at hspin_pos
    by_contra hle
    push Not at hle
    have : (r : ℝ) ^ 3 / criticalScale (r : ℝ) ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos hr3_pos.le hle
    linarith
  have hinv_eq : (criticalScale (r : ℝ))⁻¹ = spinNorm (r : ℝ) / (r : ℝ) ^ 3 := by
    unfold spinNorm
    field_simp [hr3_pos.ne', hS_pos.ne']
  have hA_pos : 0 < criticalA r := hcrit.criticalA_pos r
  have hrpow_eq : (criticalA r) ^ (-(1 / 2 : ℝ)) = (√(criticalA r))⁻¹ := by
    rw [Real.rpow_neg hA_pos.le, Real.sqrt_eq_rpow]
  obtain ⟨hlo, hhi⟩ := hasymp r hr
  rw [hrpow_eq] at hlo hhi
  refine ⟨hS_pos, hinv_eq, ?_, ?_⟩
  · rw [hinv_eq]
    calc c_b / ((r : ℝ) ^ 3 * √(criticalA r))
        = (c_b * (√(criticalA r))⁻¹) / (r : ℝ) ^ 3 := by field_simp
      _ ≤ spinNorm (r : ℝ) / (r : ℝ) ^ 3 := div_le_div_of_nonneg_right hlo hr3_pos.le
  · rw [hinv_eq]
    calc spinNorm (r : ℝ) / (r : ℝ) ^ 3
        ≤ (C_b * (√(criticalA r))⁻¹) / (r : ℝ) ^ 3 := div_le_div_of_nonneg_right hhi hr3_pos.le
      _ = C_b / ((r : ℝ) ^ 3 * √(criticalA r)) := by field_simp

/-- Uniform quadratic `plusPair` bound for any `decayWeight`-dominated test function:
there exists `C_pair > 0` such that eventually as `β ↓ β_c`, for every `B ≥ 0`, every `f : Space → ℝ`
with `∀ x, |f x| ≤ B * decayWeight x`, and every finite set `S : Finset Site`,
`S_R^{-2} ∑_{x, y ∈ S} |f(x/R)| |f(y/R)| G_β(x, y) ≤ C_pair * B ^ 2`. -/
theorem exists_plusPair_decayWeight_bound {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ) :
    ∃ C_pair : ℝ, 0 < C_pair ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        let R : ℝ := (lengthScale β : ℝ)
        ∀ (B : ℝ) (f : Space → ℝ) (S : Finset Site),
          0 ≤ B → (∀ x : Space, |f x| ≤ B * decayWeight x) →
          (criticalScale R)⁻¹ ^ 2 *
            (∑ x ∈ S, ∑ y ∈ S, |f (scaled R x)| * |f (scaled R y)| * plusPair β x y) ≤
            C_pair * B ^ 2 := by
  obtain ⟨c_NR, C_NR, hc_NR, hC_NR, hNR⟩ := h.p261G_prop41.part_i
  obtain ⟨c_p, C_p, hc_p, hC_p, hpair_crit⟩ := h.upstream.pair_near_critical
  obtain ⟨pPlus, c_A, C_A, hpP1, hpP2, hc_A, hC_A, hA_step, hA_comp⟩ :=
    exists_criticalA_ratio_bound h.critical
  obtain ⟨_, C_b, _, hC_b, hS_inv⟩ := exists_criticalScale_inv_bounds h.critical
  let M_NR : ℝ := max 1 C_NR
  have hM_NR_ge1 : 1 ≤ M_NR := le_max_left _ _
  let K_far : ℝ := max (c_A⁻¹) (C_A * M_NR ^ pPlus)
  have hK_far_pos : 0 < K_far := lt_of_lt_of_le (inv_pos.mpr hc_A) (le_max_left _ _)
  let K_0 : ℝ := C_A / criticalA 1
  have hK_0_pos : 0 < K_0 := div_pos hC_A (h.critical.criticalA_pos 1)
  let K_shell : ℝ := 26 * C_p * C_A * M_NR ^ pPlus
  have hK_shell_pos : 0 < K_shell := by dsimp [K_shell]; positivity
  let K_near : ℝ := K_0 + K_shell
  let C_pair : ℝ := C_b ^ 2 * 79 * (K_near + 79 * C_p * K_far)
  have hC_pair_pos : 0 < C_pair := by dsimp [C_pair, K_near]; positivity
  refine ⟨C_pair, hC_pair_pos, ?_⟩
  have hR_ge1 : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, (1 : ℝ) ≤ (lengthScale β : ℝ) :=
    (lengthScale_tendsto_atTop h).eventually (eventually_ge_atTop 1)
  have hN_ge1 : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, (1 : ℝ) ≤ (firstExcessScale β δ : ℝ) :=
    h.upstream.firstExcess_atTop.eventually (eventually_ge_atTop 1)
  filter_upwards [hNR, hpair_crit, h.upstream.plus_trans_inv, hR_ge1, hN_ge1] with
    β hNRβ hpairβ htransβ hR1 hN1
  intro R B f S hB hf
  set r : ℕ := lengthScale β
  set N : ℕ := firstExcessScale β δ
  have hr_ge1 : 1 ≤ r := Nat.one_le_cast.mp hR1
  have hN_ge1' : 1 ≤ N := Nat.one_le_cast.mp hN1
  have hR_eq : R = (r : ℝ) := rfl
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hA_r_pos : 0 < criticalA r := h.critical.criticalA_pos r
  -- `plusPair β 0 0 = 1` and `0 ≤ plusPair β x y` for all `x, y`.
  have hpair00 : plusPair β 0 0 = 1 := by
    unfold plusPair plusExpect
    have h1 : (fun σ : Site → Bool => spin (σ 0) * spin (σ 0)) = fun _ => (1 : ℝ) := by
      funext σ; exact spin_mul_self (σ 0)
    rw [h1, integral_const, probReal_univ, one_smul]
  have hpair_trans : ∀ x y : Site, plusPair β x y = plusPair β 0 (y - x) := fun x y => by
    have ht := (htransβ 0 (y - x) x).1
    simpa [zero_add, sub_add_cancel] using ht
  have hpair_nn : ∀ x y : Site, 0 ≤ plusPair β x y := fun x y => by
    rw [hpair_trans]
    by_cases hz : y - x = 0
    · rw [hz, hpair00]; norm_num
    · exact (mul_pos hc_p (h.critical.criticalA_pos _)).le.trans (hpairβ (y - x) hz).1
  have hsup0 : supNorm (0 : Site) = 0 := by simp [supNorm]
  -- Far bound: for `r ≤ supNorm z`, `plusPair β 0 z ≤ C_p * K_far * criticalA r`.
  have hfar : ∀ z : Site, r ≤ supNorm z → plusPair β 0 z ≤ C_p * K_far * criticalA r := by
    intro z hz
    have hz_ne : z ≠ 0 := by
      intro h0
      rw [h0, hsup0] at hz
      omega
    have h1 := (hpairβ z hz_ne).2
    have hmin_ge1 : 1 ≤ min (supNorm z) N := le_min (hr_ge1.trans hz) hN_ge1'
    have hscale : (r : ℝ) ≤ M_NR * ((min (supNorm z) N : ℕ) : ℝ) := by
      by_cases hle : supNorm z ≤ N
      · rw [Nat.min_eq_left hle]
        calc (r : ℝ) ≤ (supNorm z : ℝ) := Nat.cast_le.mpr hz
          _ = 1 * (supNorm z : ℝ) := (one_mul _).symm
          _ ≤ M_NR * (supNorm z : ℝ) := mul_le_mul_of_nonneg_right hM_NR_ge1 (Nat.cast_nonneg _)
      · rw [Nat.min_eq_right (le_of_not_ge hle)]
        exact hNRβ.2.2.2.trans (mul_le_mul_of_nonneg_right (le_max_right 1 C_NR) (Nat.cast_nonneg _))
    have hA_le : criticalA (min (supNorm z) N) ≤ K_far * criticalA r :=
      hA_comp M_NR hM_NR_ge1 r (min (supNorm z) N) hr_ge1 hmin_ge1 hscale
    calc plusPair β 0 z
        ≤ C_p * criticalA (min (supNorm z) N) := h1
      _ ≤ C_p * (K_far * criticalA r) := mul_le_mul_of_nonneg_left hA_le hC_p.le
      _ = C_p * K_far * criticalA r := by ring
  -- Near sum: `∑ z ∈ cube r, plusPair β 0 z ≤ K_near * R ^ 3 * criticalA r`.
  have hcard_cube : ∀ k : ℕ, (cube k).card = (2 * k + 1) ^ 3 := fun k => by
    unfold cube; rw [Fintype.card_piFinset]; simp [Int.card_Icc]; omega
  have hshell_card : ∀ m : ℕ, 1 ≤ m →
      (((cube m \ cube (m - 1)).card : ℝ)) ≤ 26 * (m : ℝ) ^ 2 := by
    intro m hm
    have hsub : cube (m - 1) ⊆ cube m := by
      intro x hx; rw [cube, Fintype.mem_piFinset] at hx ⊢
      intro i; have := hx i; simp only [Finset.mem_Icc] at this ⊢; omega
    rw [Finset.card_sdiff_of_subset hsub, hcard_cube m, hcard_cube (m - 1)]
    have hsub_nat : (2 * (m - 1) + 1) ^ 3 ≤ (2 * m + 1) ^ 3 :=
      Nat.pow_le_pow_left (by omega) 3
    rw [Nat.cast_sub hsub_nat]; push_cast
    have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hm
    have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    rw [hm1]; nlinarith
  have hnear_ind : ∀ k : ℕ, k ≤ r →
      ∑ z ∈ cube k, plusPair β 0 z ≤
        (K_0 * R ^ 2 + K_shell * (k : ℝ) * R ^ 2) * criticalA r := by
    intro k hk
    induction k with
    | zero =>
      have h0 : cube 0 = {0} := by
        ext z; simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc, Nat.cast_zero, neg_zero,
          Finset.mem_singleton]
        constructor
        · intro hz; funext i; have := hz i; simp only [Pi.zero_apply]; omega
        · rintro rfl i; simp
      rw [h0, Finset.sum_singleton, hpair00]
      simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
      have hA1 := (hA_step 1 r le_rfl hr_ge1).2
      simp only [Nat.cast_one, div_one, ← hR_eq] at hA1
      have hrpow_le : R ^ pPlus ≤ R ^ 2 := by
        have hR1' : (1 : ℝ) ≤ R := hR1
        have hexp_le : pPlus ≤ ((2 : ℕ) : ℝ) := by push_cast; linarith [hpP2]
        rw [← Real.rpow_natCast R 2]
        exact Real.rpow_le_rpow_of_exponent_le hR1' hexp_le
      have h1 : criticalA 1 ≤ C_A * R ^ 2 * criticalA r := by
        have := (div_le_iff₀ hA_r_pos).mp hA1
        exact this.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hrpow_le hC_A.le) hA_r_pos.le)
      have hA1_pos : 0 < criticalA 1 := h.critical.criticalA_pos 1
      have h2 : (1 : ℝ) ≤ (C_A * R ^ 2 * criticalA r) / criticalA 1 :=
        (one_le_div hA1_pos).mpr h1
      calc (1 : ℝ) ≤ (C_A * R ^ 2 * criticalA r) / criticalA 1 := h2
        _ = K_0 * R ^ 2 * criticalA r := by dsimp [K_0]; ring
    | succ k ih =>
      have hk_le : k ≤ r := Nat.le_of_succ_le hk
      have hsub_k : cube k ⊆ cube (k + 1) := by
        intro z hz; rw [cube, Fintype.mem_piFinset] at hz ⊢
        intro i; have := hz i; simp only [Finset.mem_Icc] at this ⊢; omega
      rw [← Finset.sum_sdiff hsub_k]
      set m := k + 1
      have hm_ge1 : 1 ≤ m := Nat.succ_pos k
      have hm_le_r : m ≤ r := hk
      have hshell_bd : ∀ z ∈ cube m \ cube k,
          plusPair β 0 z ≤ (C_p * C_A * M_NR ^ pPlus) * (R ^ 2 / (m : ℝ) ^ 2) * criticalA r := by
        intro z hz
        have hz_in : z ∈ cube m := (Finset.mem_sdiff.mp hz).1
        have hz_out : z ∉ cube k := (Finset.mem_sdiff.mp hz).2
        have hsup_eq : supNorm z = m := by
          apply le_antisymm
          · rw [cube, Fintype.mem_piFinset] at hz_in
            refine Finset.sup_le fun i _ => ?_
            have hi := hz_in i; simp only [Finset.mem_Icc] at hi
            have h1 : |z i| ≤ (m : ℤ) := abs_le.mpr hi
            have h2 : ((z i).natAbs : ℤ) = |z i| := Int.natCast_natAbs (z i)
            rw [← h2] at h1; exact_mod_cast h1
          · by_contra hlt; push Not at hlt
            apply hz_out; rw [cube, Fintype.mem_piFinset]; intro i; simp only [Finset.mem_Icc]
            have hi : (z i).natAbs ≤ supNorm z :=
              Finset.le_sup (f := fun j : Fin 3 => (z j).natAbs) (Finset.mem_univ i)
            have hk_le' : (z i).natAbs ≤ k := by omega
            have h2 : |z i| ≤ (k : ℤ) := by
              have : ((z i).natAbs : ℤ) = |z i| := Int.natCast_natAbs (z i)
              rw [← this]; exact_mod_cast hk_le'
            exact abs_le.mp h2
        have hz_ne : z ≠ 0 := by
          intro h0; rw [h0, hsup0] at hsup_eq; omega
        have hp1 := (hpairβ z hz_ne).2
        rw [hsup_eq] at hp1
        have hmin_ge1 : 1 ≤ min m N := le_min hm_ge1 hN_ge1'
        have hmin_le_r : min m N ≤ r := (min_le_left m N).trans hm_le_r
        have hA_min : criticalA (min m N) ≤
            C_A * (R / ((min m N : ℕ) : ℝ)) ^ pPlus * criticalA r := by
          have := (div_le_iff₀ hA_r_pos).mp (hA_step (min m N) r hmin_ge1 hmin_le_r).2
          rwa [← hR_eq] at this
        have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
        have hmin_pos : (0 : ℝ) < ((min m N : ℕ) : ℝ) := by positivity
        have h1_le_Rm : 1 ≤ R / (m : ℝ) := (one_le_div hm_pos).mpr (Nat.cast_le.mpr hm_le_r)
        have hrat_le : R / ((min m N : ℕ) : ℝ) ≤ M_NR * (R / (m : ℝ)) := by
          by_cases hle : m ≤ N
          · rw [Nat.min_eq_left hle]
            exact le_mul_of_one_le_left (div_nonneg hR_pos.le hm_pos.le) hM_NR_ge1
          · rw [Nat.min_eq_right (le_of_not_ge hle)]
            have hRN : R / (N : ℝ) ≤ M_NR := by
              have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
              rw [div_le_iff₀ hN_pos]
              exact hNRβ.2.2.2.trans (mul_le_mul_of_nonneg_right (le_max_right 1 C_NR) hN_pos.le)
            calc R / (N : ℝ) ≤ M_NR := hRN
              _ = M_NR * 1 := (mul_one _).symm
              _ ≤ M_NR * (R / (m : ℝ)) := mul_le_mul_of_nonneg_left h1_le_Rm (by positivity)
        have hrpow_le : (R / ((min m N : ℕ) : ℝ)) ^ pPlus ≤ M_NR ^ pPlus * (R ^ 2 / (m : ℝ) ^ 2) := by
          calc (R / ((min m N : ℕ) : ℝ)) ^ pPlus
              ≤ (M_NR * (R / (m : ℝ))) ^ pPlus :=
                Real.rpow_le_rpow (div_nonneg hR_pos.le hmin_pos.le) hrat_le (by linarith)
            _ = M_NR ^ pPlus * (R / (m : ℝ)) ^ pPlus :=
                Real.mul_rpow (by positivity) (div_nonneg hR_pos.le hm_pos.le)
            _ ≤ M_NR ^ pPlus * (R / (m : ℝ)) ^ (2 : ℝ) :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_exponent_le h1_le_Rm (by linarith)) (by positivity)
            _ = M_NR ^ pPlus * (R ^ 2 / (m : ℝ) ^ 2) := by
                rw [Real.rpow_two, div_pow]
        calc plusPair β 0 z
            ≤ C_p * criticalA (min m N) := hp1
          _ ≤ C_p * (C_A * (R / ((min m N : ℕ) : ℝ)) ^ pPlus * criticalA r) :=
              mul_le_mul_of_nonneg_left hA_min hC_p.le
          _ ≤ C_p * (C_A * (M_NR ^ pPlus * (R ^ 2 / (m : ℝ) ^ 2)) * criticalA r) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hrpow_le hC_A.le) hA_r_pos.le) hC_p.le
          _ = (C_p * C_A * M_NR ^ pPlus) * (R ^ 2 / (m : ℝ) ^ 2) * criticalA r := by ring
      have hshell_sum : ∑ z ∈ cube m \ cube k, plusPair β 0 z ≤ K_shell * R ^ 2 * criticalA r := by
        have h1 : ∑ z ∈ cube m \ cube k, plusPair β 0 z ≤
            ∑ _z ∈ cube m \ cube k,
              ((C_p * C_A * M_NR ^ pPlus) * (R ^ 2 / (m : ℝ) ^ 2) * criticalA r) :=
          Finset.sum_le_sum fun z hz => hshell_bd z hz
        rw [Finset.sum_const, nsmul_eq_mul] at h1
        have hc := hshell_card m hm_ge1
        simp only [show m - 1 = k by omega] at hc
        have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
        calc ∑ z ∈ cube m \ cube k, plusPair β 0 z
            ≤ ((cube m \ cube k).card : ℝ) *
                ((C_p * C_A * M_NR ^ pPlus) * (R ^ 2 / (m : ℝ) ^ 2) * criticalA r) := h1
          _ ≤ (26 * (m : ℝ) ^ 2) *
                ((C_p * C_A * M_NR ^ pPlus) * (R ^ 2 / (m : ℝ) ^ 2) * criticalA r) :=
              mul_le_mul_of_nonneg_right hc (by positivity)
          _ = (26 * (C_p * C_A * M_NR ^ pPlus)) * R ^ 2 * criticalA r := by
              field_simp [hm_pos.ne']
          _ = K_shell * R ^ 2 * criticalA r := by dsimp [K_shell]; ring
      have ih_k := ih hk_le
      have hcast_m : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      rw [hcast_m]
      have hlin : (K_0 * R ^ 2 + K_shell * (k : ℝ) * R ^ 2) * criticalA r +
          K_shell * R ^ 2 * criticalA r =
          (K_0 * R ^ 2 + K_shell * ((k : ℝ) + 1) * R ^ 2) * criticalA r := by ring
      linarith [ih_k, hshell_sum, hlin]
  have hnear_sum : ∑ z ∈ cube r, plusPair β 0 z ≤ K_near * R ^ 3 * criticalA r := by
    have h1 := hnear_ind r le_rfl
    rw [← hR_eq] at h1
    have hR2_le : K_0 * R ^ 2 * criticalA r ≤ K_0 * R ^ 3 * criticalA r := by
      have : R ^ 2 ≤ R ^ 3 := by nlinarith [sq_nonneg R]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hK_0_pos.le) hA_r_pos.le
    have hexp_eq : (K_0 * R ^ 2 + K_shell * R * R ^ 2) * criticalA r =
        K_0 * R ^ 2 * criticalA r + K_shell * R ^ 3 * criticalA r := by ring
    have htarget : K_near * R ^ 3 * criticalA r =
        K_0 * R ^ 3 * criticalA r + K_shell * R ^ 3 * criticalA r := by dsimp [K_near]; ring
    linarith [h1, hR2_le, hexp_eq, htarget]
  -- Bound `∑ x ∈ S, |f(x/R)| ≤ 79 * B * R ^ 3`.
  have hf_sum : ∑ x ∈ S, |f (scaled R x)| ≤ 79 * B * R ^ 3 := by
    calc ∑ x ∈ S, |f (scaled R x)|
        ≤ ∑ x ∈ S, B * decayWeight (scaled R x) := Finset.sum_le_sum fun x _ => hf (scaled R x)
      _ = B * ∑ x ∈ S, decayWeight (scaled R x) := (Finset.mul_sum _ _ _).symm
      _ ≤ B * ∑' x : Site, decayWeight (scaled R x) :=
          mul_le_mul_of_nonneg_left
            ((summable_decayWeight hR1).sum_le_tsum S fun _ _ => (decayWeight_pos _).le) hB
      _ ≤ B * (79 * R ^ 3) := mul_le_mul_of_nonneg_left (tsum_decayWeight_le_cube_scale hR1) hB
      _ = 79 * B * R ^ 3 := by ring
  -- For each `x ∈ S`, split `y ∈ S` into `y - x ∈ cube r` vs `y - x ∉ cube r`.
  have hinner : ∀ x ∈ S,
      ∑ y ∈ S, |f (scaled R y)| * plusPair β x y ≤
        B * (K_near + 79 * C_p * K_far) * R ^ 3 * criticalA r := by
    intro x _
    rw [← Finset.sum_filter_add_sum_filter_not S (fun y : Site => y - x ∈ cube r)]
    have h_in : ∑ y ∈ S with y - x ∈ cube r, |f (scaled R y)| * plusPair β x y ≤
        B * K_near * R ^ 3 * criticalA r := by
      have hf_le_B : ∀ y : Site, |f (scaled R y)| ≤ B := fun y => by
        have hd_le1 : decayWeight (scaled R y) ≤ 1 := by
          unfold decayWeight
          exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg (scaled R y)]) (by norm_num)
        exact (hf (scaled R y)).trans ((mul_le_mul_of_nonneg_left hd_le1 hB).trans_eq (mul_one B))
      calc ∑ y ∈ S with y - x ∈ cube r, |f (scaled R y)| * plusPair β x y
          ≤ ∑ y ∈ S with y - x ∈ cube r, B * plusPair β 0 (y - x) :=
            Finset.sum_le_sum fun y _ => by
              rw [hpair_trans x y]
              exact mul_le_mul_of_nonneg_right (hf_le_B y) (hpair_nn 0 (y - x))
        _ = B * ∑ y ∈ S with y - x ∈ cube r, plusPair β 0 (y - x) := (Finset.mul_sum _ _ _).symm
        _ ≤ B * ∑ z ∈ cube r, plusPair β 0 z := by
            refine mul_le_mul_of_nonneg_left ?_ hB
            have hinj : ∀ y₁ ∈ S.filter (fun y => y - x ∈ cube r),
                ∀ y₂ ∈ S.filter (fun y => y - x ∈ cube r), y₁ - x = y₂ - x → y₁ = y₂ :=
              fun _ _ _ _ hsub => sub_left_inj.mp hsub
            rw [← Finset.sum_image hinj]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun z _ _ => hpair_nn 0 z
            intro z hz
            rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
            exact (Finset.mem_filter.mp hy).2
        _ ≤ B * (K_near * R ^ 3 * criticalA r) := mul_le_mul_of_nonneg_left hnear_sum hB
        _ = B * K_near * R ^ 3 * criticalA r := by ring
    have h_out : ∑ y ∈ S with y - x ∉ cube r, |f (scaled R y)| * plusPair β x y ≤
        B * (79 * C_p * K_far) * R ^ 3 * criticalA r := by
      have hfar_y : ∀ y ∈ S.filter (fun y => y - x ∉ cube r),
          plusPair β x y ≤ C_p * K_far * criticalA r := by
        intro y hy
        rw [hpair_trans x y]
        apply hfar (y - x)
        by_contra hlt; push Not at hlt
        apply (Finset.mem_filter.mp hy).2
        rw [cube, Fintype.mem_piFinset]; intro i; simp only [Finset.mem_Icc]
        have hi : ((y - x) i).natAbs ≤ supNorm (y - x) :=
          Finset.le_sup (f := fun j : Fin 3 => ((y - x) j).natAbs) (Finset.mem_univ i)
        have hr_le : ((y - x) i).natAbs ≤ r := by omega
        have h2 : |(y - x) i| ≤ (r : ℤ) := by
          have : (((y - x) i).natAbs : ℤ) = |(y - x) i| := Int.natCast_natAbs ((y - x) i)
          rw [← this]; exact_mod_cast hr_le
        exact abs_le.mp h2
      calc ∑ y ∈ S with y - x ∉ cube r, |f (scaled R y)| * plusPair β x y
          ≤ ∑ y ∈ S with y - x ∉ cube r, |f (scaled R y)| * (C_p * K_far * criticalA r) :=
            Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (hfar_y y hy) (abs_nonneg _)
        _ ≤ ∑ y ∈ S, |f (scaled R y)| * (C_p * K_far * criticalA r) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
        _ = (∑ y ∈ S, |f (scaled R y)|) * (C_p * K_far * criticalA r) := (Finset.sum_mul _ _ _).symm
        _ ≤ (79 * B * R ^ 3) * (C_p * K_far * criticalA r) :=
            mul_le_mul_of_nonneg_right hf_sum (by positivity)
        _ = B * (79 * C_p * K_far) * R ^ 3 * criticalA r := by ring
    linarith
  have hdouble : ∑ x ∈ S, ∑ y ∈ S, |f (scaled R x)| * |f (scaled R y)| * plusPair β x y ≤
      79 * (K_near + 79 * C_p * K_far) * B ^ 2 * R ^ 6 * criticalA r := by
    calc ∑ x ∈ S, ∑ y ∈ S, |f (scaled R x)| * |f (scaled R y)| * plusPair β x y
        = ∑ x ∈ S, |f (scaled R x)| * ∑ y ∈ S, |f (scaled R y)| * plusPair β x y :=
          Finset.sum_congr rfl fun x _ => by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
      _ ≤ ∑ x ∈ S, |f (scaled R x)| * (B * (K_near + 79 * C_p * K_far) * R ^ 3 * criticalA r) :=
          Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hinner x hx) (abs_nonneg _)
      _ = (∑ x ∈ S, |f (scaled R x)|) * (B * (K_near + 79 * C_p * K_far) * R ^ 3 * criticalA r) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (79 * B * R ^ 3) * (B * (K_near + 79 * C_p * K_far) * R ^ 3 * criticalA r) :=
          mul_le_mul_of_nonneg_right hf_sum (by positivity)
      _ = 79 * (K_near + 79 * C_p * K_far) * B ^ 2 * R ^ 6 * criticalA r := by ring
  obtain ⟨hS_pos, _, _, hS_hi⟩ := hS_inv r hr_ge1
  rw [← hR_eq] at hS_pos hS_hi
  have hS_sq : (criticalScale R)⁻¹ ^ 2 ≤ C_b ^ 2 / (R ^ 6 * criticalA r) := by
    calc (criticalScale R)⁻¹ ^ 2
        ≤ (C_b / (R ^ 3 * √(criticalA r))) ^ 2 :=
          pow_le_pow_left₀ (inv_nonneg.mpr hS_pos.le) hS_hi 2
      _ = C_b ^ 2 / (R ^ 6 * criticalA r) := by
          rw [div_pow, mul_pow, Real.sq_sqrt hA_r_pos.le]; ring
  calc (criticalScale R)⁻¹ ^ 2 *
        (∑ x ∈ S, ∑ y ∈ S, |f (scaled R x)| * |f (scaled R y)| * plusPair β x y)
      ≤ (C_b ^ 2 / (R ^ 6 * criticalA r)) *
          (79 * (K_near + 79 * C_p * K_far) * B ^ 2 * R ^ 6 * criticalA r) :=
        mul_le_mul hS_sq hdouble
          (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
            mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hpair_nn x y))
          (by positivity)
    _ = C_pair * B ^ 2 := by
        dsimp [C_pair]
        field_simp [hR_pos.ne', hA_r_pos.ne']

private theorem sum_cube_subtype_ite {n : ℕ} {S : Finset Site} (hS : S ⊆ cube n)
    (F : cube n → ℝ) (G : Site → ℝ)
    (hFG : ∀ v : cube n, v.1 ∈ S → F v = G v.1) :
    (∑ v : cube n, if v.1 ∈ S then F v else 0) = ∑ z ∈ S, G z := by
  rw [Finset.univ_eq_attach, ← Finset.sum_filter]
  refine Finset.sum_bij (fun (v : cube n) _ => v.1) ?_ ?_ ?_ ?_
  · intro v hv; exact (Finset.mem_filter.mp hv).2
  · intro v₁ _ v₂ _ h; exact Subtype.ext h
  · intro z hz; exact ⟨⟨z, hS hz⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hz⟩, rfl⟩
  · intro v hv; exact hFG v (Finset.mem_filter.mp hv).2

private theorem tendsto_cube_atTop : Tendsto cube atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro s
  filter_upwards [eventually_ge_atTop (s.sup supNorm)] with m hm z hz
  rw [cube, Fintype.mem_piFinset]; intro i; simp only [Finset.mem_Icc]
  have h1 : supNorm z ≤ m := (Finset.le_sup hz).trans hm
  have h2 : (z i).natAbs ≤ supNorm z :=
    Finset.le_sup (f := fun j : Fin 3 => (z j).natAbs) (Finset.mem_univ i)
  omega

/-- Under `plusState β`, translation invariance implies `∫ spin (σ z) ∂(plusState β) = spontMag β`. -/
theorem integral_spin_plusState_eq_spontMag {β : ℝ}
    (htrans : ∀ z : Site,
      (plusState β : Measure (Site → Bool)).map (fun σ x => σ (x + z)) =
        (plusState β : Measure (Site → Bool)))
    (z : Site) :
    (∫ σ, spin (σ z) ∂(plusState β : Measure (Site → Bool))) = spontMag β := by
  unfold spontMag plusExpect
  conv_rhs => rw [← htrans z]
  have hmeas : Measurable (fun (σ : Site → Bool) (x : Site) => σ (x + z)) :=
    measurable_pi_iff.mpr fun x => measurable_pi_apply (x + z)
  have hcont : Continuous (fun σ : Site → Bool => spin (σ 0)) :=
    (continuous_of_discreteTopology (f := spin)).comp (continuous_apply 0)
  rw [integral_map hmeas.aemeasurable hcont.aestronglyMeasurable]
  simp only [zero_add]

/-- **Theorem 3.1 Step 1 (Exponential moments `(3.2)` for any `decayWeight`-dominated test under `plusState β`):**
There exists `C₀ > 0` such that eventually as `β ↓ β_c`, for every `B ≥ 0`, every `f : Space → ℝ`
with `∀ x, |f x| ≤ B * decayWeight x`, and every `a ∈ ℝ`, `exp (a * smearBounded R f σ)` is
integrable under `plusState β` and
  `∫ σ, Real.exp (a * smearBounded R f σ) ∂(plusState β) ≤ Real.exp (C₀ * (B * |a| + B ^ 2 * a ^ 2))`. -/
theorem thm_3_1_step1_decayWeight_exp_moments {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        let R : ℝ := (lengthScale β : ℝ)
        ∀ (B : ℝ) (f : Space → ℝ),
          0 ≤ B → (∀ x : Space, |f x| ≤ B * decayWeight x) →
          ∀ a : ℝ,
            Integrable (fun σ : Site → Bool => Real.exp (a * smearBounded R f σ))
              (plusState β : Measure (Site → Bool)) ∧
            (∫ σ : Site → Bool, Real.exp (a * smearBounded R f σ)
              ∂(plusState β : Measure (Site → Bool))) ≤
              Real.exp (C₀ * (B * |a| + B ^ 2 * a ^ 2)) := by
  obtain ⟨C_pair, hC_pair_pos, hpair_bd⟩ := exists_plusPair_decayWeight_bound h
  obtain ⟨_, C_NR, _, _, hNR⟩ := h.p261G_prop41.part_i
  obtain ⟨C_m, hC_m_pos, hm_up⟩ := h.upstream.mag_upper
  obtain ⟨pPlus, c_A, C_A, _, _, hc_A, _, _, hA_comp⟩ := exists_criticalA_ratio_bound h.critical
  obtain ⟨_, C_b, _, _, hS_inv⟩ := exists_criticalScale_inv_bounds h.critical
  let M_NR : ℝ := max 1 C_NR
  let K_NR : ℝ := max (c_A⁻¹) (C_A * M_NR ^ pPlus)
  have hK_NR_pos : 0 < K_NR := lt_of_lt_of_le (inv_pos.mpr hc_A) (le_max_left _ _)
  let C_mean : ℝ := 79 * C_b * √(C_m * K_NR)
  let C₀ : ℝ := max 1 (max C_mean (2 * C_pair))
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C₀, hC₀_pos, ?_⟩
  have hR_ge1 : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, (1 : ℝ) ≤ (lengthScale β : ℝ) :=
    (lengthScale_tendsto_atTop h).eventually (eventually_ge_atTop 1)
  have hN_ge1 : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, (1 : ℝ) ≤ (firstExcessScale β δ : ℝ) :=
    h.upstream.firstExcess_atTop.eventually (eventually_ge_atTop 1)
  filter_upwards [self_mem_nhdsWithin, hpair_bd, hNR, hm_up, hR_ge1, hN_ge1,
    h.upstream.plus_state_exists, h.upstream.free_state_exists,
    h.upstream.pair_eq_free, h.upstream.plus_state_trans_inv] with
    β hβ_gt hpairβ hNRβ hm_upβ hR1 hN1 hplus_lim hfree_lim hpair_free htrans_st
  intro R B f hB hf a
  have hβ_nn : 0 ≤ β := criticalCoupling_nonneg.trans (show criticalCoupling < β from hβ_gt).le
  have hunit : ∀ (g : Space → ℝ), (∀ x : Space, |g x| ≤ decayWeight x) → ∀ u : ℝ,
      Integrable (fun σ : Site → Bool => Real.exp (u * smearBounded R g σ))
        (plusState β : Measure (Site → Bool)) ∧
      (∫ σ : Site → Bool, Real.exp (u * smearBounded R g σ)
        ∂(plusState β : Measure (Site → Bool))) ≤
        Real.exp (C₀ * (|u| + u ^ 2)) := by
    intro g hg u
    set r : ℕ := lengthScale β
    set N : ℕ := firstExcessScale β δ
    have hr_ge1 : 1 ≤ r := Nat.one_le_cast.mp hR1
    have hN_ge1' : 1 ≤ N := Nat.one_le_cast.mp hN1
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
    obtain ⟨hS_pos, _, _, hS_hi⟩ := hS_inv r hr_ge1
    let X_m : ℕ → (Site → Bool) → ℝ := fun m σ =>
      (criticalScale R)⁻¹ * ∑ z ∈ cube m, g (scaled R z) * spin (σ z)
    have hXm_cb : ∀ m : ℕ, Continuous (X_m m) ∧ ∃ M, 0 ≤ M ∧ ∀ σ, |X_m m σ| ≤ M := fun m =>
      continuous_and_bdd_of_dep_finset (cube m) (X_m m) fun σ τ hστ => by
        dsimp [X_m]; congr 1; exact Finset.sum_congr rfl fun z hz => by rw [hστ z hz]
    have hXm_mean_bd : ∀ m : ℕ,
        |∫ σ, X_m m σ ∂(plusState β : Measure (Site → Bool))| ≤ C_mean := by
      intro m
      have hspin_int : ∀ z : Site, Integrable (fun σ : Site → Bool => g (scaled R z) * spin (σ z))
          (plusState β : Measure _) := fun z =>
        Integrable.of_bound
          (continuous_const.mul ((continuous_of_discreteTopology (f := spin)).comp
            (continuous_apply z))).aestronglyMeasurable
          |g (scaled R z)| (Eventually.of_forall fun σ => by
            rw [Real.norm_eq_abs, abs_mul]; cases σ z <;> simp [spin])
      dsimp [X_m]
      rw [integral_const_mul,
        MeasureTheory.integral_finsetSum (cube m)
          (f := fun z (σ : Site → Bool) => g (scaled R z) * spin (σ z))
          (fun z _ => hspin_int z)]
      have hterm : ∀ z : Site,
          ∫ σ : Site → Bool, g (scaled R z) * spin (σ z) ∂(plusState β : Measure (Site → Bool)) =
            g (scaled R z) * spontMag β := fun z => by
        rw [integral_const_mul, integral_spin_plusState_eq_spontMag htrans_st z]
      simp_rw [hterm, ← Finset.sum_mul]
      rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hS_pos)]
      have hmag_le : |spontMag β| ≤ √(C_m * K_NR) * √(criticalA r) := by
        have hA_N_le : criticalA N ≤ K_NR * criticalA r :=
          hA_comp M_NR (le_max_left 1 C_NR) r N hr_ge1 hN_ge1'
            (hNRβ.2.2.2.trans (mul_le_mul_of_nonneg_right (le_max_right 1 C_NR) (Nat.cast_nonneg _)))
        have hsq : spontMag β ^ 2 ≤ (√(C_m * K_NR) * √(criticalA r)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (h.critical.criticalA_pos r).le]
          exact hm_upβ.trans ((mul_le_mul_of_nonneg_left hA_N_le hC_m_pos.le).trans_eq (by ring))
        exact abs_le_of_sq_le_sq hsq (by positivity)
      have hsum_g : |∑ z ∈ cube m, g (scaled R z)| ≤ 79 * R ^ 3 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ z ∈ cube m, |g (scaled R z)|
            ≤ ∑ z ∈ cube m, decayWeight (scaled R z) := Finset.sum_le_sum fun z _ => hg _
          _ ≤ ∑' z : Site, decayWeight (scaled R z) :=
              (summable_decayWeight hR1).sum_le_tsum _ fun _ _ => (decayWeight_pos _).le
          _ ≤ 79 * R ^ 3 := tsum_decayWeight_le_cube_scale hR1
      have hA_r_pos : 0 < criticalA r := h.critical.criticalA_pos r
      calc (criticalScale R)⁻¹ * (|∑ z ∈ cube m, g (scaled R z)| * |spontMag β|)
          ≤ (C_b / (R ^ 3 * √(criticalA r))) * ((79 * R ^ 3) * (√(C_m * K_NR) * √(criticalA r))) :=
            mul_le_mul hS_hi (mul_le_mul hsum_g hmag_le (abs_nonneg _) (by positivity))
              (by positivity) (by positivity)
        _ = C_mean := by
            dsimp [C_mean]; field_simp [hR_pos.ne', (Real.sqrt_pos.mpr hA_r_pos).ne']
    have hXm_exp_bd : ∀ m : ℕ,
        (∫ σ, Real.exp (u * X_m m σ) ∂(plusState β : Measure (Site → Bool))) ≤
          Real.exp (C₀ * (|u| + u ^ 2)) := by
      intro m
      obtain ⟨hXm_cont, M_m, _, hXm_bdd⟩ := hXm_cb m
      have hexp_cont : Continuous fun σ : Site → Bool => Real.exp (u * X_m m σ) :=
        Real.continuous_exp.comp (continuous_const.mul hXm_cont)
      have hexp_bdd : ∀ σ : Site → Bool, ‖Real.exp (u * X_m m σ)‖ ≤ Real.exp (|u| * M_m) := fun σ => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr ((le_abs_self _).trans
          ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hXm_bdd σ) (abs_nonneg _))))
      have hXm_bdd_norm : ∀ σ : Site → Bool, ‖X_m m σ‖ ≤ M_m := fun σ => by
        rw [Real.norm_eq_abs]; exact hXm_bdd σ
      have hlim_exp : Tendsto
          (fun n : ℕ => ∫ σ, Real.exp (u * X_m m σ) ∂(plusBoxLaw β (cube n) 0 : Measure _))
          atTop (𝓝 (∫ σ, Real.exp (u * X_m m σ) ∂(plusState β : Measure _))) :=
        ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hplus_lim
          (BoundedContinuousFunction.ofNormedAddCommGroup _ hexp_cont (Real.exp (|u| * M_m)) hexp_bdd)
      have hlim_mean : Tendsto
          (fun n : ℕ => ∫ σ, X_m m σ ∂(plusBoxLaw β (cube n) 0 : Measure _))
          atTop (𝓝 (∫ σ, X_m m σ ∂(plusState β : Measure _))) :=
        ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hplus_lim
          (BoundedContinuousFunction.ofNormedAddCommGroup _ hXm_cont M_m hXm_bdd_norm)
      let V_seq : ℕ → ℝ := fun n =>
        (criticalScale R)⁻¹ ^ 2 *
          ∑ x ∈ cube m, ∑ y ∈ cube m,
            |g (scaled R x)| * |g (scaled R y)| *
              ∫ σ, spin (σ x) * spin (σ y) ∂(boxLaw β (cube n) 0 : Measure (Site → Bool))
      have hV_lim : Tendsto V_seq atTop
          (𝓝 ((criticalScale R)⁻¹ ^ 2 *
            ∑ x ∈ cube m, ∑ y ∈ cube m,
              |g (scaled R x)| * |g (scaled R y)| * plusPair β x y)) := by
        refine (tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun y _ => ?_).const_mul _
        have hc_xy : Continuous fun σ : Site → Bool => spin (σ x) * spin (σ y) :=
          ((continuous_of_discreteTopology (f := spin)).comp (continuous_apply x)).mul
            ((continuous_of_discreteTopology (f := spin)).comp (continuous_apply y))
        have hb_xy : ∀ σ : Site → Bool, ‖spin (σ x) * spin (σ y)‖ ≤ 1 := fun σ => by
          rw [Real.norm_eq_abs]; cases σ x <;> cases σ y <;> norm_num [spin]
        have h1 : Tendsto
            (fun n : ℕ => ∫ σ : Site → Bool, spin (σ x) * spin (σ y)
              ∂(boxLaw β (cube n) 0 : Measure (Site → Bool)))
            atTop (𝓝 (∫ σ : Site → Bool, spin (σ x) * spin (σ y)
              ∂(fieldState β 0 : Measure (Site → Bool)))) :=
          ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hfree_lim
            (BoundedContinuousFunction.ofNormedAddCommGroup _ hc_xy 1 hb_xy)
        have h1_box : (fun n : ℕ => ∫ σ : Site → Bool, spin (σ x) * spin (σ y)
            ∂(boxLaw β (cube n) 0 : Measure (Site → Bool))) =
            fun n : ℕ => boxExpect β (cube n) 0 (fun σ => ∏ i : Fin 2, spin (σ (![x, y] i))) := by
          funext n
          rw [boxLaw, integral_couplingLaw]
          unfold boxExpect
          simp [Fin.prod_univ_two]
        have hlim_under : ∫ σ : Site → Bool, spin (σ x) * spin (σ y)
            ∂(fieldState β 0 : Measure (Site → Bool)) =
            plusPair β x y := by
          rw [hpair_free x y]
          unfold stateCorr
          rw [← h1_box]
          exact (h1.limUnder_eq).symm
        rw [hlim_under] at h1
        exact h1.const_mul _
      have hrhs_lim : Tendsto (fun n : ℕ =>
          Real.exp (max |∫ σ, X_m m σ ∂(plusBoxLaw β (cube n) 0 : Measure _)|
            (2 * max (V_seq n) 0) * (|u| + u ^ 2)))
          atTop
          (𝓝 (Real.exp (max |∫ σ, X_m m σ ∂(plusState β : Measure _)|
            (2 * max ((criticalScale R)⁻¹ ^ 2 *
              ∑ x ∈ cube m, ∑ y ∈ cube m,
                |g (scaled R x)| * |g (scaled R y)| * plusPair β x y) 0) * (|u| + u ^ 2)))) :=
        Real.continuous_exp.continuousAt.tendsto.comp
          (((hlim_mean.abs.max ((hV_lim.max tendsto_const_nhds).const_mul 2))).mul_const _)
      have hn_le : ∀ᶠ n : ℕ in atTop,
          (∫ σ, Real.exp (u * X_m m σ) ∂(plusBoxLaw β (cube n) 0 : Measure _)) ≤
            Real.exp (max |∫ σ, X_m m σ ∂(plusBoxLaw β (cube n) 0 : Measure _)|
              (2 * max (V_seq n) 0) * (|u| + u ^ 2)) := by
        filter_upwards [eventually_ge_atTop m] with n hn
        have hsub : cube m ⊆ cube n := by
          intro z hz; rw [cube, Fintype.mem_piFinset] at hz ⊢
          intro i; have := hz i; simp only [Finset.mem_Icc] at this ⊢; omega
        let J_n : cube n → cube n → ℝ := fun v₁ v₂ => coupling β v₁.1 v₂.1
        let g_n : cube n → ℝ := fun v => 0 + boundaryField β (cube n) (fun _ => 1) v.1
        let φ_n : cube n → ℝ := fun v =>
          if v.1 ∈ cube m then (criticalScale R)⁻¹ * g (scaled R v.1) else 0
        have hJ_symm : ∀ v₁ v₂ : cube n, J_n v₁ v₂ = J_n v₂ v₁ := fun v₁ v₂ => by
          dsimp [J_n, coupling]
          have : Adjacent v₁.1 v₂.1 ↔ Adjacent v₂.1 v₁.1 := by
            unfold Adjacent
            exact Eq.congr (Finset.sum_congr rfl fun i _ => abs_sub_comm _ _) rfl
          simp [this]
        have hJ_diag : ∀ v : cube n, J_n v v = 0 := fun v => by
          dsimp [J_n, coupling]
          rw [if_neg]; unfold Adjacent; simp
        have hJ_nn : ∀ v₁ v₂ : cube n, 0 ≤ J_n v₁ v₂ := fun v₁ v₂ => by
          dsimp [J_n, coupling]; split_ifs; exact hβ_nn; exact le_rfl
        have hXm_lin : ∀ τ : cube n → Bool, X_m m (extend (cube n) τ) = linearSpin φ_n τ := by
          intro τ
          dsimp [X_m, linearSpin, φ_n]
          rw [Finset.mul_sum]
          symm
          refine (Finset.sum_congr rfl fun v _ => ?_).trans
            (sum_cube_subtype_ite hsub
              (fun v => (criticalScale R)⁻¹ * g (scaled R v.1) * spin (τ v))
              (fun z => (criticalScale R)⁻¹ * (g (scaled R z) * spin (extend (cube n) τ z)))
              fun v _ => by simp [extend, v.2]; ring)
          split_ifs <;> simp
        have hexp_eq : ∫ σ, Real.exp (u * X_m m σ) ∂(plusBoxLaw β (cube n) 0 : Measure _) =
            gibbsMean J_n g_n (fun τ => Real.exp (u * linearSpin φ_n τ)) := by
          rw [plusBoxLaw, boxLaw, integral_couplingLaw]
          exact congrArg (gibbsMean J_n g_n) (funext fun τ => by rw [hXm_lin τ])
        have hmean_eq : ∫ σ, X_m m σ ∂(plusBoxLaw β (cube n) 0 : Measure _) =
            gibbsMean J_n g_n (linearSpin φ_n) := by
          rw [plusBoxLaw, boxLaw, integral_couplingLaw]
          exact congrArg (gibbsMean J_n g_n) (funext hXm_lin)
        have hV_eq : secondMoment J_n (fun v => |φ_n v|) = V_seq n := by
          rw [secondMoment_eq_pair_sum]
          dsimp only [V_seq]
          simp_rw [boxLaw, integral_couplingLaw]
          dsimp only [Pi.zero_apply]
          change (∑ v₁ : cube n, ∑ v₂ : cube n,
              |φ_n v₁| * |φ_n v₂| *
                gibbsMean J_n (fun _ => 0) (fun σ => spin (σ v₁) * spin (σ v₂))) =
            (criticalScale R)⁻¹ ^ 2 *
              ∑ x ∈ cube m, ∑ y ∈ cube m,
                |g (scaled R x)| * |g (scaled R y)| *
                  gibbsMean J_n (fun _ => 0)
                    (fun τ => spin (extend (cube n) τ x) * spin (extend (cube n) τ y))
          rw [Finset.mul_sum]
          have hsum1 : ∀ v₁ : cube n,
              ∑ v₂ : cube n, |φ_n v₁| * |φ_n v₂| *
                gibbsMean J_n (fun _ => 0) (fun σ => spin (σ v₁) * spin (σ v₂)) =
              if v₁.1 ∈ cube m then
                ∑ y ∈ cube m, (criticalScale R)⁻¹ ^ 2 *
                  (|g (scaled R v₁.1)| * |g (scaled R y)| *
                    gibbsMean J_n (fun _ => 0)
                      (fun τ => spin (extend (cube n) τ v₁.1) * spin (extend (cube n) τ y)))
              else 0 := by
            intro v₁
            by_cases hv₁ : v₁.1 ∈ cube m
            · rw [if_pos hv₁]
              refine (Finset.sum_congr rfl fun v₂ _ => ?_).trans
                (sum_cube_subtype_ite hsub
                  (fun v₂ => |φ_n v₁| * ((criticalScale R)⁻¹ * |g (scaled R v₂.1)|) *
                    gibbsMean J_n (fun _ => 0) (fun σ => spin (σ v₁) * spin (σ v₂)))
                  (fun y => (criticalScale R)⁻¹ ^ 2 *
                    (|g (scaled R v₁.1)| * |g (scaled R y)| *
                      gibbsMean J_n (fun _ => 0)
                        (fun τ => spin (extend (cube n) τ v₁.1) * spin (extend (cube n) τ y))))
                  fun v₂ _ => ?_)
              · by_cases hv₂ : v₂.1 ∈ cube m
                · have hv₂_abs : |φ_n v₂| = (criticalScale R)⁻¹ * |g (scaled R v₂.1)| := by
                    change |if v₂.1 ∈ cube m then (criticalScale R)⁻¹ * g (scaled R v₂.1) else 0| = _
                    rw [if_pos hv₂, abs_mul, abs_inv, abs_of_pos hS_pos]
                  rw [hv₂_abs, if_pos hv₂]
                · have hv₂0 : |φ_n v₂| = 0 := by
                    change |if v₂.1 ∈ cube m then (criticalScale R)⁻¹ * g (scaled R v₂.1) else 0| = 0
                    rw [if_neg hv₂, abs_zero]
                  rw [hv₂0, if_neg hv₂, mul_zero, zero_mul]
              · have hv₁_abs : |φ_n v₁| = (criticalScale R)⁻¹ * |g (scaled R v₁.1)| := by
                  change |if v₁.1 ∈ cube m then (criticalScale R)⁻¹ * g (scaled R v₁.1) else 0| = _
                  rw [if_pos hv₁, abs_mul, abs_inv, abs_of_pos hS_pos]
                rw [hv₁_abs]
                have hgibbs : gibbsMean J_n (fun _ => 0) (fun σ => spin (σ v₁) * spin (σ v₂)) =
                    gibbsMean J_n (fun _ => 0)
                      (fun τ => spin (extend (cube n) τ v₁.1) * spin (extend (cube n) τ v₂.1)) :=
                  congrArg (gibbsMean J_n (fun _ => 0)) (funext fun τ => by simp [extend, v₁.2, v₂.2])
                rw [hgibbs]; ring
            · rw [if_neg hv₁]
              have hv₁0 : |φ_n v₁| = 0 := by
                change |if v₁.1 ∈ cube m then (criticalScale R)⁻¹ * g (scaled R v₁.1) else 0| = 0
                rw [if_neg hv₁, abs_zero]
              exact Finset.sum_eq_zero fun v₂ _ => by rw [hv₁0, zero_mul, zero_mul]
          refine (Finset.sum_congr rfl fun v₁ _ => hsum1 v₁).trans ?_
          refine (sum_cube_subtype_ite hsub
            (fun v₁ => ∑ y ∈ cube m, (criticalScale R)⁻¹ ^ 2 *
              (|g (scaled R v₁.1)| * |g (scaled R y)| *
                gibbsMean J_n (fun _ => 0)
                  (fun τ => spin (extend (cube n) τ v₁.1) * spin (extend (cube n) τ y))))
            (fun x => ∑ y ∈ cube m, (criticalScale R)⁻¹ ^ 2 *
              (|g (scaled R x)| * |g (scaled R y)| *
                gibbsMean J_n (fun _ => 0)
                  (fun τ => spin (extend (cube n) τ x) * spin (extend (cube n) τ y))))
            fun _ _ => rfl).trans ?_
          exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
        rw [hexp_eq]
        exact raw_expMoment_signed_le (J := J_n) (J' := J_n)
          (C₁ := |∫ σ : Site → Bool, X_m m σ ∂(plusBoxLaw β (cube n) 0 : Measure (Site → Bool))|)
          (V₂ := max (V_seq n) 0)
          hJ_symm hJ_diag hJ_nn (fun _ _ => le_rfl) g_n φ_n
          (abs_nonneg _) (le_max_right _ _)
          (by rw [← hmean_eq])
          (by rw [hV_eq]; exact le_max_left _ _) u
      have hlim_le := le_of_tendsto_of_tendsto hlim_exp hrhs_lim hn_le
      refine hlim_le.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ (by positivity)))
      have hm1 : |∫ σ, X_m m σ ∂(plusState β : Measure _)| ≤ C₀ :=
        (hXm_mean_bd m).trans ((le_max_left _ _).trans (le_max_right _ _))
      have hpair_m := hpairβ 1 g (cube m) zero_le_one (by simpa using hg)
      simp only [one_pow, mul_one] at hpair_m
      have hm2 : 2 * max ((criticalScale R)⁻¹ ^ 2 *
          ∑ x ∈ cube m, ∑ y ∈ cube m,
            |g (scaled R x)| * |g (scaled R y)| * plusPair β x y) 0 ≤ C₀ := by
        have : max ((criticalScale R)⁻¹ ^ 2 *
            ∑ x ∈ cube m, ∑ y ∈ cube m,
              |g (scaled R x)| * |g (scaled R y)| * plusPair β x y) 0 ≤ C_pair :=
          max_le hpair_m hC_pair_pos.le
        exact (mul_le_mul_of_nonneg_left this zero_le_two).trans
          ((le_max_right _ _).trans (le_max_right _ _))
      exact max_le hm1 hm2
    have hXm_pt : ∀ σ : Site → Bool,
        Tendsto (fun m : ℕ => Real.exp (u * X_m m σ)) atTop
          (𝓝 (Real.exp (u * smearBounded R g σ))) := by
      intro σ
      have hsum : Summable fun z : Site => g (scaled R z) * spin (σ z) :=
        .of_norm_bounded (summable_decayWeight hR1) fun z => by
          rw [Real.norm_eq_abs, abs_mul]
          have : |spin (σ z)| = 1 := by cases σ z <;> simp [spin]
          rw [this, mul_one]; exact hg _
      have h1 : Tendsto (fun m : ℕ => ∑ z ∈ cube m, g (scaled R z) * spin (σ z))
          atTop (𝓝 (∑' z : Site, g (scaled R z) * spin (σ z))) :=
        hsum.hasSum.comp tendsto_cube_atTop
      exact Real.continuous_exp.continuousAt.tendsto.comp ((h1.const_mul (criticalScale R)⁻¹).const_mul u)
    let B_dom : ℝ := Real.exp (|u| * ((criticalScale R)⁻¹ * (79 * R ^ 3)))
    have hXm_dom : ∀ (m : ℕ) (σ : Site → Bool), ‖Real.exp (u * X_m m σ)‖ ≤ B_dom := by
      intro m σ
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.mpr
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg u)
      dsimp [X_m]
      rw [abs_mul, abs_of_pos (inv_pos.mpr hS_pos)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hS_pos).le
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hpt : ∀ z : Site, |g (scaled R z) * spin (σ z)| ≤ decayWeight (scaled R z) := fun z => by
        rw [abs_mul]; have : |spin (σ z)| = 1 := by cases σ z <;> simp [spin]
        rw [this, mul_one]; exact hg _
      exact (Finset.sum_le_sum fun z _ => hpt z).trans
        (((summable_decayWeight hR1).sum_le_tsum _ fun _ _ => (decayWeight_pos _).le).trans
          (tsum_decayWeight_le_cube_scale hR1))
    have hXm_meas : ∀ m : ℕ,
        AEStronglyMeasurable (fun σ : Site → Bool => Real.exp (u * X_m m σ))
          (plusState β : Measure _) := fun m =>
      (Real.continuous_exp.comp (continuous_const.mul (hXm_cb m).1)).aestronglyMeasurable
    have hlim_meas : AEStronglyMeasurable
        (fun σ : Site → Bool => Real.exp (u * smearBounded R g σ))
        (plusState β : Measure _) :=
      aestronglyMeasurable_of_tendsto_ae atTop hXm_meas (Eventually.of_forall hXm_pt)
    have hlim_bdd : ∀ σ : Site → Bool, ‖Real.exp (u * smearBounded R g σ)‖ ≤ B_dom := fun σ =>
      le_of_tendsto (continuous_norm.continuousAt.tendsto.comp (hXm_pt σ))
        (Eventually.of_forall fun m => hXm_dom m σ)
    have hint_lim : Integrable (fun σ : Site → Bool => Real.exp (u * smearBounded R g σ))
        (plusState β : Measure _) :=
      Integrable.of_bound hlim_meas B_dom (Eventually.of_forall hlim_bdd)
    have htend_m := tendsto_integral_of_dominated_convergence (fun _ => B_dom)
      hXm_meas (integrable_const B_dom)
      (fun m => Eventually.of_forall fun σ => hXm_dom m σ)
      (Eventually.of_forall hXm_pt)
    exact ⟨hint_lim, le_of_tendsto htend_m (Eventually.of_forall hXm_exp_bd)⟩
  rcases eq_or_lt_of_le hB with rfl | hB_pos
  · have hf0 : ∀ x : Space, f x = 0 := fun x => abs_nonpos_iff.mp (by simpa using hf x)
    have hsm0 : ∀ σ : Site → Bool, Real.exp (a * smearBounded R f σ) = 1 := fun σ => by
      simp [smearBounded, hf0]
    simp_rw [hsm0]
    refine ⟨integrable_const 1, ?_⟩
    simp
  · let g : Space → ℝ := fun x => B⁻¹ * f x
    have hg : ∀ x : Space, |g x| ≤ decayWeight x := fun x => by
      dsimp [g]
      rw [abs_mul, abs_of_pos (inv_pos.mpr hB_pos)]
      calc B⁻¹ * |f x| ≤ B⁻¹ * (B * decayWeight x) :=
            mul_le_mul_of_nonneg_left (hf x) (inv_nonneg.mpr hB_pos.le)
        _ = decayWeight x := inv_mul_cancel_left₀ hB_pos.ne' _
    have hscale_sm : ∀ σ : Site → Bool,
        a * smearBounded R f σ = (B * a) * smearBounded R g σ := fun σ => by
      unfold smearBounded
      dsimp [g]
      simp_rw [mul_assoc (B⁻¹), tsum_mul_left]
      field_simp [hB_pos.ne']
    obtain ⟨hint_g, hbd_g⟩ := hunit g hg (B * a)
    simp_rw [← hscale_sm] at hint_g hbd_g
    have halg : |(B * a)| + (B * a) ^ 2 = B * |a| + B ^ 2 * a ^ 2 := by
      rw [abs_mul, abs_of_pos hB_pos, mul_pow]
    rw [halg] at hbd_g
    exact ⟨hint_g, hbd_g⟩

/-- **Theorem 3.1 Step 1 (Schwartz exponential moments under `orderedLaw β`):**
Exact `hexp` hypothesis required by `Sec3_TightnessAndGap.isOrderedScalingLimit_of_tight_moments_and_decay`. -/
theorem thm_3_1_step1_schwartz_exp_moments {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ) :
    ∀ f : 𝓢(Space, ℝ), ∃ C_f : ℝ, 0 ≤ C_f ∧
      ∀ a : ℝ, ∀ᶠ β in 𝓝[>] criticalCoupling,
        Integrable (fun T : TemperedField => Real.exp (a * T f))
          (orderedLaw β : Measure TemperedField) ∧
        ∫ T : TemperedField, Real.exp (a * T f) ∂(orderedLaw β : Measure TemperedField) ≤
          Real.exp (C_f * (|a| + a ^ 2)) := by
  obtain ⟨C₀, hC₀_pos, hexp₀⟩ := thm_3_1_step1_decayWeight_exp_moments h
  have hR_ge1 : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, (1 : ℝ) ≤ (lengthScale β : ℝ) :=
    (lengthScale_tendsto_atTop h).eventually (eventually_ge_atTop 1)
  intro f
  let B : ℝ := 2 ^ 4 * (Finset.Iic (4, 0)).sup (schwartzSeminormFamily ℝ Space ℝ) f
  have hB_nn : 0 ≤ B := mul_nonneg (by positivity) (apply_nonneg _ f)
  have hf_bd : ∀ x : Space, |f x| ≤ B * decayWeight x := fun x => by
    simpa [spin, Real.norm_eq_abs, B] using norm_schwartz_mul_spin_le f x true
  let C_f : ℝ := C₀ * max B (B ^ 2)
  refine ⟨C_f, mul_nonneg hC₀_pos.le (le_max_of_le_left hB_nn), fun a => ?_⟩
  filter_upwards [hexp₀, hR_ge1] with β hβ hR1
  set R : ℝ := (lengthScale β : ℝ)
  obtain ⟨hint_P, hbd_P⟩ := hβ B f hB_nn hf_bd a
  have hmeas_bf : Measurable (blockField (criticalScale R) R) := measurable_blockField _ hR1
  have hcont_T : Continuous fun T : TemperedField => Real.exp (a * T f) :=
    Real.continuous_exp.comp (continuous_const.mul
      ((continuous_apply f).comp
        (PointwiseConvergenceCLM.isEmbedding_coeFn (RingHom.id ℝ) 𝓢(Space, ℝ) ℝ).continuous))
  have hcomp_eq : ((fun T : TemperedField => Real.exp (a * T f)) ∘
      blockField (criticalScale R) R) =
      fun σ : Site → Bool => Real.exp (a * smearBounded R f σ) := by
    funext σ
    change Real.exp (a * blockField (criticalScale R) R σ f) = _
    rw [blockField_apply (criticalScale R) hR1 σ f]
    rfl
  have hmap_eq : (orderedLaw β : Measure TemperedField) =
      (plusState β : Measure (Site → Bool)).map (blockField (criticalScale R) R) := rfl
  rw [hmap_eq]
  have hint_ord : Integrable (fun T : TemperedField => Real.exp (a * T f))
      ((plusState β : Measure (Site → Bool)).map (blockField (criticalScale R) R)) := by
    rw [integrable_map_measure hcont_T.aestronglyMeasurable hmeas_bf.aemeasurable, hcomp_eq]
    exact hint_P
  refine ⟨hint_ord, ?_⟩
  rw [integral_map hmeas_bf.aemeasurable hcont_T.aestronglyMeasurable]
  change ∫ σ, ((fun T : TemperedField => Real.exp (a * T f)) ∘ blockField (criticalScale R) R) σ
    ∂(plusState β : Measure _) ≤ _
  rw [hcomp_eq]
  refine hbd_P.trans (Real.exp_le_exp.mpr ?_)
  dsimp [C_f]
  have h1 : B * |a| + B ^ 2 * a ^ 2 ≤ max B (B ^ 2) * (|a| + a ^ 2) := by
    have ha1 : B * |a| ≤ max B (B ^ 2) * |a| := mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
    have ha2 : B ^ 2 * a ^ 2 ≤ max B (B ^ 2) * a ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
    linarith
  calc C₀ * (B * |a| + B ^ 2 * a ^ 2)
      ≤ C₀ * (max B (B ^ 2) * (|a| + a ^ 2)) := mul_le_mul_of_nonneg_left h1 hC₀_pos.le
    _ = C₀ * max B (B ^ 2) * (|a| + a ^ 2) := by ring

/-- Even-moment and `L¹` bound under `plusState β` for any `decayWeight`-dominated test function,
scaling homogeneously as `B ^ (2 * k)` and `B`. -/
theorem decayWeight_moments_le {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        let R : ℝ := (lengthScale β : ℝ)
        ∀ (B : ℝ) (f : Space → ℝ),
          0 ≤ B → (∀ x : Space, |f x| ≤ B * decayWeight x) →
          (∀ k : ℕ,
            Integrable (fun σ : Site → Bool => |smearBounded R f σ| ^ (2 * k))
              (plusState β : Measure (Site → Bool)) ∧
            (∫ σ : Site → Bool, |smearBounded R f σ| ^ (2 * k)
              ∂(plusState β : Measure (Site → Bool))) ≤
              ((2 * k).factorial : ℝ) * (2 * Real.exp (2 * C₀)) * B ^ (2 * k)) ∧
          (Integrable (fun σ : Site → Bool => |smearBounded R f σ|)
              (plusState β : Measure (Site → Bool)) ∧
           (∫ σ : Site → Bool, |smearBounded R f σ|
              ∂(plusState β : Measure (Site → Bool))) ≤
              √(4 * Real.exp (2 * C₀)) * B) := by
  obtain ⟨C₀, hC₀_pos, hexp₀⟩ := thm_3_1_step1_decayWeight_exp_moments h
  have hR_ge1 : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, (1 : ℝ) ≤ (lengthScale β : ℝ) :=
    (lengthScale_tendsto_atTop h).eventually (eventually_ge_atTop 1)
  refine ⟨C₀, hC₀_pos, ?_⟩
  filter_upwards [hexp₀, hR_ge1] with β hβ hR1
  intro R B f hB hf
  have hsm_meas : AEStronglyMeasurable (smearBounded R f) (plusState β : Measure _) := by
    have hpt : ∀ σ : Site → Bool,
        Tendsto (fun m : ℕ => (criticalScale R)⁻¹ * ∑ z ∈ cube m, f (scaled R z) * spin (σ z))
          atTop (𝓝 (smearBounded R f σ)) := by
      intro σ
      have hsum : Summable fun z : Site => f (scaled R z) * spin (σ z) :=
        .of_norm_bounded ((summable_decayWeight hR1).mul_left B) fun z => by
          rw [Real.norm_eq_abs, abs_mul]
          have : |spin (σ z)| = 1 := by cases σ z <;> simp [spin]
          rw [this, mul_one]; exact hf _
      exact (hsum.hasSum.comp tendsto_cube_atTop).const_mul _
    exact aestronglyMeasurable_of_tendsto_ae atTop
      (fun m => (continuous_const.mul (continuous_finsetSum _ fun z _ =>
        continuous_const.mul ((continuous_of_discreteTopology (f := spin)).comp
          (continuous_apply z)))).aestronglyMeasurable)
      (Eventually.of_forall hpt)
  have heven : ∀ k : ℕ,
      Integrable (fun σ : Site → Bool => |smearBounded R f σ| ^ (2 * k))
        (plusState β : Measure _) ∧
      (∫ σ : Site → Bool, |smearBounded R f σ| ^ (2 * k)
        ∂(plusState β : Measure _)) ≤
        ((2 * k).factorial : ℝ) * (2 * Real.exp (2 * C₀)) * B ^ (2 * k) := by
    intro k
    rcases eq_or_lt_of_le hB with rfl | hB_pos
    · have hf0 : ∀ x, f x = 0 := fun x => abs_nonpos_iff.mp (by simpa using hf x)
      have hsm0 : ∀ σ, smearBounded R f σ = 0 := fun σ => by simp [smearBounded, hf0]
      simp_rw [hsm0, abs_zero]
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · refine ⟨integrable_const _, ?_⟩
        simp only [Nat.mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, mul_one,
          integral_const, probReal_univ, one_smul]
        linarith [Real.one_le_exp (by positivity : (0 : ℝ) ≤ 2 * C₀)]
      · have h2k : 2 * k ≠ 0 := by omega
        simp [zero_pow h2k]
    · obtain ⟨hp_int, hp_bd⟩ := hβ B f hB hf (B⁻¹)
      obtain ⟨hm_int, hm_bd⟩ := hβ B f hB hf (-(B⁻¹))
      have hdom : ∀ σ : Site → Bool,
          |smearBounded R f σ| ^ (2 * k) ≤
            ((2 * k).factorial : ℝ) * B ^ (2 * k) *
              (Real.exp (B⁻¹ * smearBounded R f σ) + Real.exp (-(B⁻¹) * smearBounded R f σ)) := by
        intro σ
        set y := B⁻¹ * smearBounded R f σ
        have hy : |smearBounded R f σ| = B * |y| := by
          dsimp [y]; rw [abs_mul, abs_of_pos (inv_pos.mpr hB_pos), mul_inv_cancel_left₀ hB_pos.ne']
        rw [hy, mul_pow]
        have hfac := Real.pow_div_factorial_le_exp (x := |y|) (abs_nonneg y) (2 * k)
        have hfac_pos : (0 : ℝ) < ((2 * k).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
        have h1 : |y| ^ (2 * k) ≤ ((2 * k).factorial : ℝ) * (Real.exp y + Real.exp (-y)) := by
          have := (div_le_iff₀ hfac_pos).mp hfac
          have hexp_abs := Real.exp_abs_le y
          nlinarith
        calc B ^ (2 * k) * |y| ^ (2 * k)
            ≤ B ^ (2 * k) * (((2 * k).factorial : ℝ) * (Real.exp y + Real.exp (-y))) :=
              mul_le_mul_of_nonneg_left h1 (pow_nonneg hB_pos.le _)
          _ = ((2 * k).factorial : ℝ) * B ^ (2 * k) *
                (Real.exp (B⁻¹ * smearBounded R f σ) + Real.exp (-(B⁻¹) * smearBounded R f σ)) := by
              have hneg_y : -y = -(B⁻¹) * smearBounded R f σ := by dsimp [y]; ring
              rw [← hneg_y]; dsimp [y]; ring
      have hdom_int : Integrable (fun σ : Site → Bool =>
          ((2 * k).factorial : ℝ) * B ^ (2 * k) *
            (Real.exp (B⁻¹ * smearBounded R f σ) + Real.exp (-(B⁻¹) * smearBounded R f σ)))
          (plusState β : Measure _) := (hp_int.add hm_int).const_mul _
      have hk_int : Integrable (fun σ : Site → Bool => |smearBounded R f σ| ^ (2 * k))
          (plusState β : Measure _) :=
        hdom_int.mono' (hsm_meas.norm.pow (2 * k))
          (Eventually.of_forall fun σ => by
            rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
            exact hdom σ)
      refine ⟨hk_int, (integral_mono hk_int hdom_int hdom).trans ?_⟩
      rw [integral_const_mul, integral_add hp_int hm_int]
      have halg1 : C₀ * (B * |B⁻¹| + B ^ 2 * (B⁻¹) ^ 2) = 2 * C₀ := by
        rw [abs_of_pos (inv_pos.mpr hB_pos)]; field_simp [hB_pos.ne']; ring
      have halg2 : C₀ * (B * |-(B⁻¹)| + B ^ 2 * (-(B⁻¹)) ^ 2) = 2 * C₀ := by
        rw [abs_neg, abs_of_pos (inv_pos.mpr hB_pos)]; field_simp [hB_pos.ne']; ring
      rw [halg1] at hp_bd
      rw [halg2] at hm_bd
      have hsum_le : (∫ σ, Real.exp (B⁻¹ * smearBounded R f σ) ∂(plusState β : Measure _)) +
          (∫ σ, Real.exp (-(B⁻¹) * smearBounded R f σ) ∂(plusState β : Measure _)) ≤
          2 * Real.exp (2 * C₀) := by linarith
      calc (((2 * k).factorial : ℝ) * B ^ (2 * k)) *
            ((∫ σ, Real.exp (B⁻¹ * smearBounded R f σ) ∂(plusState β : Measure _)) +
             (∫ σ, Real.exp (-(B⁻¹) * smearBounded R f σ) ∂(plusState β : Measure _)))
          ≤ (((2 * k).factorial : ℝ) * B ^ (2 * k)) * (2 * Real.exp (2 * C₀)) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = ((2 * k).factorial : ℝ) * (2 * Real.exp (2 * C₀)) * B ^ (2 * k) := by ring
  refine ⟨heven, ?_⟩
  obtain ⟨h2_int, h2_bd⟩ := heven 1
  simp only [Nat.mul_one, Nat.factorial_two, Nat.cast_ofNat] at h2_int h2_bd
  have h1_int : Integrable (fun σ : Site → Bool => |smearBounded R f σ|)
      (plusState β : Measure _) := by
    refine ((integrable_const (1 : ℝ)).add h2_int).mono' hsm_meas.norm
      (Eventually.of_forall fun σ => ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_abs]
    nlinarith [sq_nonneg (|smearBounded R f σ| - 1)]
  refine ⟨h1_int, ?_⟩
  rcases eq_or_lt_of_le hB with rfl | hB_pos
  · have hf0 : ∀ x, f x = 0 := fun x => abs_nonpos_iff.mp (by simpa using hf x)
    have hsm0 : ∀ σ, smearBounded R f σ = 0 := fun σ => by simp [smearBounded, hf0]
    simp [hsm0]
  · set M := √(4 * Real.exp (2 * C₀)) * B
    have hM_pos : 0 < M := by dsimp [M]; positivity
    have hM_sq : M ^ 2 = 2 * (2 * Real.exp (2 * C₀)) * B ^ 2 := by
      dsimp [M]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hpt : ∀ σ : Site → Bool,
        |smearBounded R f σ| ≤ (1 / (2 * M)) * |smearBounded R f σ| ^ 2 + M / 2 := fun σ => by
      have : 0 ≤ (|smearBounded R f σ| - M) ^ 2 := sq_nonneg _
      have hdiv := div_nonneg this (mul_pos zero_lt_two hM_pos).le
      have halg : (1 / (2 * M)) * |smearBounded R f σ| ^ 2 + M / 2 - |smearBounded R f σ| =
          (|smearBounded R f σ| - M) ^ 2 / (2 * M) := by field_simp [hM_pos.ne']; ring
      linarith
    have hint_rhs : Integrable
        (fun σ : Site → Bool => (1 / (2 * M)) * |smearBounded R f σ| ^ 2 + M / 2)
        (plusState β : Measure _) := (h2_int.const_mul _).add (integrable_const _)
    refine (integral_mono h1_int hint_rhs hpt).trans ?_
    rw [integral_add (h2_int.const_mul _) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul]
    have hle1 : (1 / (2 * M)) * ∫ σ, |smearBounded R f σ| ^ 2 ∂(plusState β : Measure _) ≤ M / 2 := by
      calc (1 / (2 * M)) * ∫ σ, |smearBounded R f σ| ^ 2 ∂(plusState β : Measure _)
          ≤ (1 / (2 * M)) * (2 * (2 * Real.exp (2 * C₀)) * B ^ 2) :=
            mul_le_mul_of_nonneg_left h2_bd (by positivity)
        _ = (1 / (2 * M)) * M ^ 2 := by rw [hM_sq]
        _ = M / 2 := by field_simp [hM_pos.ne']
    linarith

/-- Conditional interior spin-mean bound on `cube n`: if `closedCube x s ⊆ cube n`, all neighbors
of `u ∈ closedCube x s` lie in `cube n`, `g` vanishes on `closedCube x s`, and `J` is symmetric and
agrees with `coupling β` (`0 ≤ β`) on all bonds incident to `closedCube x s`, then
`|spinMean J_n g_n x| ≤ boxMean β (closedCube x s) (boundaryField β (closedCube x s) 1) x`. -/
private theorem abs_spinMean_le_plus_closedCube {β : ℝ} (hβ : 0 ≤ β)
    {n s : ℕ} {x : Site}
    (hΛ_sub : closedCube x s ⊆ cube n)
    (hsub_n : ∀ u ∈ closedCube x s, ∀ w : Site, Adjacent u w → w ∈ cube n)
    (hx_in : x ∈ cube n)
    {J : Site → Site → ℝ} (hJ_symm : ∀ u v, J u v = J v u)
    (hJ_loc : ∀ u ∈ closedCube x s, ∀ w : Site, J u w = coupling β u w)
    {g : Site → ℝ} (hg_loc : ∀ u ∈ closedCube x s, g u = 0) :
    |spinMean (fun u v : cube n => J u.1 v.1) (fun u : cube n => g u.1) ⟨x, hx_in⟩| ≤
      boxMean β (closedCube x s) (boundaryField β (closedCube x s) fun _ => 1) x := by
  let Λ := closedCube x s
  have hx_Λ : x ∈ Λ := by
    dsimp only [Λ]; rw [closedCube, Fintype.mem_piFinset]; intro i; simp only [Finset.mem_Icc]; omega
  let p : cube n → Prop := fun v => v.1 ∈ Λ
  let e : {v : cube n // p v} ≃ Λ :=
    { toFun := fun v => ⟨v.1.1, v.2⟩
      invFun := fun u => ⟨⟨u.1, hΛ_sub u.2⟩, u.2⟩
      left_inv := fun v => by ext; rfl
      right_inv := fun u => by ext; rfl }
  let J_n : cube n → cube n → ℝ := fun u v => J u.1 v.1
  let g_n : cube n → ℝ := fun u => g u.1
  let J_Λ : Λ → Λ → ℝ := fun u v => coupling β u.1 v.1
  let b_plus : Λ → ℝ := fun u => boundaryField β Λ (fun _ => 1) u.1
  have hJ_Λ0 : ∀ u v : Λ, 0 ≤ J_Λ u v := fun u v => by
    dsimp [J_Λ, coupling]; split_ifs; exact hβ; exact le_rfl
  have hbox_eq : boxMean β Λ (boundaryField β Λ fun _ => 1) x = spinMean J_Λ b_plus ⟨x, hx_Λ⟩ := by
    unfold boxMean boxExpect spinMean
    exact congrArg (gibbsMean J_Λ b_plus) (funext fun σ => by simp [extend, hx_Λ])
  rw [hbox_eq]
  have hcond_bd : ∀ η : {v : cube n // ¬ p v} → Bool,
      -spinMean J_Λ b_plus ⟨x, hx_Λ⟩ ≤
        spinMean (fun u v : {v : cube n // p v} => J_n u v)
          (inducedField p J_n g_n η) ⟨⟨x, hx_in⟩, hx_Λ⟩ ∧
      spinMean (fun u v : {v : cube n // p v} => J_n u v)
          (inducedField p J_n g_n η) ⟨⟨x, hx_in⟩, hx_Λ⟩ ≤
        spinMean J_Λ b_plus ⟨x, hx_Λ⟩ := by
    intro η
    let h_η : Λ → ℝ := fun u => inducedField p J_n g_n η (e.symm u)
    have hrel := spinMean_relabel e
      (fun u v : {v : cube n // p v} => J_n u v) J_Λ
      (inducedField p J_n g_n η) h_η
      (fun u v => hJ_loc u.1.1 u.2 v.1.1)
      (fun u => by simp [h_η])
      ⟨⟨x, hx_in⟩, hx_Λ⟩
    have hex : e ⟨⟨x, hx_in⟩, hx_Λ⟩ = ⟨x, hx_Λ⟩ := rfl
    rw [hex] at hrel
    rw [hrel]
    have hh_abs : ∀ u : Λ, -b_plus u ≤ h_η u ∧ h_η u ≤ b_plus u := by
      intro u
      have hu_ind : h_η u = ∑ v : {v : cube n // ¬ p v}, coupling β u.1 v.1.1 * spin (η v) := by
        dsimp [h_η, inducedField, J_n, g_n, e]
        rw [hg_loc u.1 u.2, zero_add]
        exact Finset.sum_congr rfl fun v _ => by rw [hJ_loc u.1 u.2 v.1.1]
      have habs_le : |h_η u| ≤ b_plus u := by
        rw [hu_ind]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hterm : ∀ v : {v : cube n // ¬ p v},
            |coupling β u.1 v.1.1 * spin (η v)| = coupling β u.1 v.1.1 := fun v => by
          rw [abs_mul, abs_of_nonneg (by dsimp [coupling]; split_ifs; exact hβ; exact le_rfl)]
          cases η v <;> simp [spin]
        simp_rw [hterm]
        have hb_eq : b_plus u = ∑ w ∈ neighbours u.1 \ Λ, coupling β u.1 w := by
          dsimp [b_plus, boundaryField]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w hw => ?_
          have hadj_uw : Adjacent u.1 w := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).2
          simp [coupling, hadj_uw]
        rw [hb_eq]
        let S_adj : Finset {v : cube n // ¬ p v} :=
          Finset.univ.filter (fun v : {v : cube n // ¬ p v} => Adjacent u.1 v.1.1)
        have hsplit := Finset.sum_filter_add_sum_filter_not
          (Finset.univ : Finset {v : cube n // ¬ p v})
          (fun v : {v : cube n // ¬ p v} => Adjacent u.1 v.1.1)
          (fun v : {v : cube n // ¬ p v} => coupling β u.1 v.1.1)
        rw [← hsplit]
        have hzero : ∑ v ∈ Finset.univ.filter (fun v : {v : cube n // ¬ p v} => ¬ Adjacent u.1 v.1.1),
            coupling β u.1 v.1.1 = 0 :=
          Finset.sum_eq_zero fun v hv => by
            simp [coupling, (Finset.mem_filter.mp hv).2]
        rw [hzero, add_zero]
        have hinj : ∀ v₁ ∈ S_adj, ∀ v₂ ∈ S_adj, v₁.1.1 = v₂.1.1 → v₁ = v₂ :=
          fun _ _ _ _ heq => Subtype.ext (Subtype.ext heq)
        change ∑ v ∈ S_adj, coupling β u.1 v.1.1 ≤ ∑ w ∈ neighbours u.1 \ Λ, coupling β u.1 w
        rw [← Finset.sum_image hinj]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun w _ _ => by
          dsimp [coupling]; split_ifs; exact hβ; exact le_rfl
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
        have hadj_v : Adjacent u.1 v.1.1 := (Finset.mem_filter.mp hv).2
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨?_, hadj_v⟩, v.2⟩
        rw [Fintype.mem_piFinset]; intro i; simp only [Finset.mem_Icc]
        have h1 : |u.1 i - v.1.1 i| ≤ ∑ j : Fin 3, |u.1 j - v.1.1 j| :=
          Finset.single_le_sum (f := fun j : Fin 3 => |u.1 j - v.1.1 j|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
        unfold Adjacent at hadj_v
        rw [hadj_v] at h1
        have := abs_le.mp h1; omega
      exact abs_le.mp habs_le
    refine ⟨?_, spinMean_mono J_Λ hJ_Λ0 (fun u => (hh_abs u).2) _⟩
    rw [← spinMean_neg J_Λ b_plus ⟨x, hx_Λ⟩]
    exact spinMean_mono J_Λ hJ_Λ0 (fun u => (hh_abs u).1) _
  exact abs_le.mpr
    ⟨le_spinMean_of_conditional p J_n (fun u v => hJ_symm u.1 v.1) g_n ⟨⟨x, hx_in⟩, hx_Λ⟩ _
      (fun η => (hcond_bd η).1),
     spinMean_le_of_conditional p J_n (fun u v => hJ_symm u.1 v.1) g_n ⟨⟨x, hx_in⟩, hx_Λ⟩ _
      (fun η => (hcond_bd η).2)⟩

/-- Finite-box-to-limit transfer helper for Step 1: if `(J, g_bulk)` agrees with `(coupling β, 0)`
near `Ω_L` (`‖x‖ < K` for `g_bulk`, `‖x‖ < 2 K` for `J`) with `0 ≤ J ≤ coupling β`, then the
finite-box sub-Gaussian bound transfers to any weak limit `μ_lim`. -/
private theorem exp_moment_of_local_cube_seq
    {β R L K B₀ ρ C_spin C₁ C_f a : ℝ} {r s : ℕ} {f : Space → ℝ}
    (hβ_nn : 0 ≤ β) (hR100 : 100 ≤ R) (hR_eq : R = (r : ℝ))
    (hL1 : 1 ≤ L) (hLK : 4 * L ≤ K) (hB₀ : 0 ≤ B₀)
    (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1 / 16)
    (hs_le_ρR : (s : ℝ) ≤ ρ * R)
    (hS_pos : 0 < criticalScale R)
    {C_b : ℝ} (hC_b : 0 < C_b)
    (hS_hi : (criticalScale R)⁻¹ ≤ C_b / (R ^ 3 * √(criticalA r)))
    (hA_r_pos : 0 < criticalA r)
    (hC_spin_nn : 0 ≤ C_spin)
    (hC₁_ge : 27 * C_b * C_spin ≤ C₁)
    (hf_bdd : ∀ x : Space, |f x| ≤ B₀)
    (hf_supp : ∀ x : Space, L < ‖x‖ → f x = 0)
    (hfree_lim : Tendsto (fun n : ℕ => boxLaw β (cube n) 0) atTop (𝓝 (fieldState β 0)))
    (hpair_free : ∀ x y : Site, plusPair β x y = stateCorr β 2 ![x, y])
    (hloc_x_bd : ∀ x : Site,
      boxMean β (closedCube x s) (boundaryField β (closedCube x s) fun _ => 1) x ≤
        C_spin * √(criticalA r))
    (hCf_ge1 : C₁ * L ^ 3 * B₀ ≤ C_f)
    (hCf_ge2 : 2 * max ((criticalScale R)⁻¹ ^ 2 *
      ∑ x ∈ cube ⌊L * R⌋₊, ∑ y ∈ cube ⌊L * R⌋₊,
        |f (scaled R x)| * |f (scaled R y)| * plusPair β x y) 0 ≤ C_f)
    (J : Site → Site → ℝ) (g_bulk : Site → ℝ) (use_plus_bdry : Bool)
    (μ_lim : ProbabilityMeasure (Site → Bool))
    (hJ_symm : ∀ u v : Site, J u v = J v u)
    (hJ_diag : ∀ u : Site, J u u = 0)
    (hJ_le : ∀ u v : Site, 0 ≤ J u v ∧ J u v ≤ coupling β u v)
    (hg_zero : ∀ u : Site, ‖scaled R u‖ < K → g_bulk u = 0)
    (hJ_in : ∀ u v : Site, ‖scaled R u‖ < 2 * K → ‖scaled R v‖ < 2 * K → J u v = coupling β u v)
    (hlim_seq : Tendsto (fun n : ℕ =>
        couplingLaw J (cube n)
          (fun v => g_bulk v + if use_plus_bdry then boundaryField β (cube n) (fun _ => 1) v else 0))
      atTop (𝓝 μ_lim)) :
    (∫ σ, Real.exp (a * smearBounded R f σ) ∂(μ_lim : Measure _)) ≤
      Real.exp (C_f * (|a| + a ^ 2)) := by
  have hR_ge1 : 1 ≤ R := by linarith
  have hR_pos : 0 < R := by linarith
  have hK4 : 4 ≤ K := by linarith
  let m_L : ℕ := ⌊L * R⌋₊
  obtain ⟨hsm_cont, M_sm, _, hsm_bdd⟩ :=
    continuous_and_bdd_smearBounded (by linarith : 0 ≤ L) hR_ge1 hf_supp
  have hexp_cont : Continuous fun σ : Site → Bool => Real.exp (a * smearBounded R f σ) :=
    Real.continuous_exp.comp (continuous_const.mul hsm_cont)
  have hexp_bdd : ∀ σ : Site → Bool,
      ‖Real.exp (a * smearBounded R f σ)‖ ≤ Real.exp (|a| * M_sm) := fun σ => by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans
      ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hsm_bdd σ) (abs_nonneg _))))
  have hlim_exp : Tendsto
      (fun n : ℕ => ∫ σ, Real.exp (a * smearBounded R f σ)
        ∂(couplingLaw J (cube n)
          (fun v => g_bulk v + if use_plus_bdry then boundaryField β (cube n) (fun _ => 1) v else 0) :
          Measure _))
      atTop (𝓝 (∫ σ, Real.exp (a * smearBounded R f σ) ∂(μ_lim : Measure _))) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim_seq
      (BoundedContinuousFunction.ofNormedAddCommGroup _ hexp_cont (Real.exp (|a| * M_sm)) hexp_bdd)
  let V_seq : ℕ → ℝ := fun n =>
    (criticalScale R)⁻¹ ^ 2 *
      ∑ x ∈ cube m_L, ∑ y ∈ cube m_L,
        |f (scaled R x)| * |f (scaled R y)| *
          ∫ σ, spin (σ x) * spin (σ y) ∂(boxLaw β (cube n) 0 : Measure (Site → Bool))
  have hV_lim : Tendsto V_seq atTop
      (𝓝 ((criticalScale R)⁻¹ ^ 2 *
        ∑ x ∈ cube m_L, ∑ y ∈ cube m_L,
          |f (scaled R x)| * |f (scaled R y)| * plusPair β x y)) := by
    dsimp only [V_seq]
    refine (tendsto_finsetSum (cube m_L) fun x _ =>
      tendsto_finsetSum (cube m_L) fun y _ => ?_).const_mul _
    have hc_xy : Continuous fun σ : Site → Bool => spin (σ x) * spin (σ y) :=
      ((continuous_of_discreteTopology (f := spin)).comp (continuous_apply x)).mul
        ((continuous_of_discreteTopology (f := spin)).comp (continuous_apply y))
    have hb_xy : ∀ σ : Site → Bool, ‖spin (σ x) * spin (σ y)‖ ≤ 1 := fun σ => by
      rw [Real.norm_eq_abs]; cases σ x <;> cases σ y <;> norm_num [spin]
    have h1 : Tendsto
        (fun n : ℕ => ∫ σ : Site → Bool, spin (σ x) * spin (σ y)
          ∂(boxLaw β (cube n) 0 : Measure (Site → Bool)))
        atTop (𝓝 (∫ σ : Site → Bool, spin (σ x) * spin (σ y)
          ∂(fieldState β 0 : Measure (Site → Bool)))) :=
      ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hfree_lim
        (BoundedContinuousFunction.ofNormedAddCommGroup _ hc_xy 1 hb_xy)
    have h1_box : (fun n : ℕ => ∫ σ : Site → Bool, spin (σ x) * spin (σ y)
        ∂(boxLaw β (cube n) 0 : Measure (Site → Bool))) =
        fun n : ℕ => boxExpect β (cube n) 0 (fun σ => ∏ i : Fin 2, spin (σ (![x, y] i))) := by
      funext n; rw [boxLaw, integral_couplingLaw]; unfold boxExpect; simp [Fin.prod_univ_two]
    have hlim_under : ∫ σ : Site → Bool, spin (σ x) * spin (σ y)
        ∂(fieldState β 0 : Measure (Site → Bool)) =
        plusPair β x y := by
      rw [hpair_free x y]; unfold stateCorr; rw [← h1_box]; exact (h1.limUnder_eq).symm
    rw [hlim_under] at h1
    exact h1.const_mul _
  have hrhs_lim : Tendsto (fun n : ℕ =>
      Real.exp (max (C₁ * L ^ 3 * B₀) (2 * max (V_seq n) 0) * (|a| + a ^ 2)))
      atTop
      (𝓝 (Real.exp (max (C₁ * L ^ 3 * B₀)
        (2 * max ((criticalScale R)⁻¹ ^ 2 *
          ∑ x ∈ cube m_L, ∑ y ∈ cube m_L,
            |f (scaled R x)| * |f (scaled R y)| * plusPair β x y) 0) * (|a| + a ^ 2)))) :=
    Real.continuous_exp.continuousAt.tendsto.comp
      (((tendsto_const_nhds.max ((hV_lim.max tendsto_const_nhds).const_mul 2))).mul_const _)
  have hn_le : ∀ᶠ n : ℕ in atTop,
      (∫ σ, Real.exp (a * smearBounded R f σ)
        ∂(couplingLaw J (cube n)
          (fun v => g_bulk v + if use_plus_bdry then boundaryField β (cube n) (fun _ => 1) v else 0) :
          Measure _)) ≤
        Real.exp (max (C₁ * L ^ 3 * B₀) (2 * max (V_seq n) 0) * (|a| + a ^ 2)) := by
    filter_upwards [eventually_ge_atTop (m_L + s + 3)] with n hn
    have hsub_mL : cube m_L ⊆ cube n := by
      intro z hz; rw [cube, Fintype.mem_piFinset] at hz ⊢
      intro i; have := hz i; simp only [Finset.mem_Icc] at this ⊢; omega
    let g_tot : Site → ℝ := fun v =>
      g_bulk v + if use_plus_bdry then boundaryField β (cube n) (fun _ => 1) v else 0
    let J_n : cube n → cube n → ℝ := fun v₁ v₂ => J v₁.1 v₂.1
    let J'_n : cube n → cube n → ℝ := fun v₁ v₂ => coupling β v₁.1 v₂.1
    let φ_n : cube n → ℝ := fun v =>
      if v.1 ∈ cube m_L then (criticalScale R)⁻¹ * f (scaled R v.1) else 0
    have hsm_lin : ∀ τ : cube n → Bool,
        smearBounded R f (extend (cube n) τ) = linearSpin φ_n τ := by
      intro τ
      rw [smearBounded_eq_finset_sum (by linarith : 0 ≤ L) hR_ge1 hf_supp Finset.Subset.rfl,
        Finset.mul_sum]
      dsimp [linearSpin, φ_n]
      symm
      refine (Finset.sum_congr rfl fun v _ => ?_).trans
        (sum_cube_subtype_ite hsub_mL
          (fun v => (criticalScale R)⁻¹ * f (scaled R v.1) * spin (τ v))
          (fun z => (criticalScale R)⁻¹ * (f (scaled R z) * spin (extend (cube n) τ z)))
          fun v _ => by simp [extend, v.2]; ring)
      split_ifs <;> simp
    have hspin_x : ∀ (x : Site) (hx_mL : x ∈ cube m_L),
        |spinMean J_n (fun v : cube n => g_tot v.1) ⟨x, hsub_mL hx_mL⟩| ≤
          C_spin * √(criticalA r) := by
      intro x hx_mL
      have hsub_nb : ∀ u ∈ closedCube x s, ∀ w : Site, Adjacent u w → w ∈ cube n := by
        intro u hu w hadj
        rw [closedCube, Fintype.mem_piFinset] at hu
        rw [cube, Fintype.mem_piFinset] at hx_mL ⊢
        intro i
        have hxi := hx_mL i; have hui := hu i
        simp only [Finset.mem_Icc] at hxi hui ⊢
        have hadj_i : |u i - w i| ≤ 1 := by
          have hle := Finset.single_le_sum (f := fun j : Fin 3 => |u j - w j|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
          unfold Adjacent at hadj; rw [hadj] at hle; exact hle
        have := abs_le.mp hadj_i; omega
      have hnorm_u : ∀ u ∈ closedCube x s, ‖scaled R u‖ < K := by
        intro u hu
        rw [closedCube, Fintype.mem_piFinset] at hu
        rw [cube, Fintype.mem_piFinset] at hx_mL
        have hcoord : ∀ i : Fin 3, |(scaled R u) i| ≤ L + ρ := fun i => by
          change |(u i : ℝ) / R| ≤ L + ρ
          rw [abs_div, abs_of_pos hR_pos, div_le_iff₀ hR_pos]
          have hxi := hx_mL i; have hui := hu i
          simp only [Finset.mem_Icc] at hxi hui
          have h1 : |u i| ≤ (m_L + s : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
          have h2 : |(u i : ℝ)| ≤ (m_L : ℝ) + (s : ℝ) := by exact_mod_cast h1
          have hmL_le : (m_L : ℝ) ≤ L * R := Nat.floor_le (by positivity)
          linarith
        have hle2 : ‖scaled R u‖ ≤ 2 * (L + ρ) :=
          norm_space_le_sqrt3_mul_sup (scaled R u) (by positivity) hcoord
        linarith [hρ_le, hLK, hK4]
      have hJ_loc : ∀ u ∈ closedCube x s, ∀ w : Site, J u w = coupling β u w := by
        intro u hu w
        by_cases hadj : Adjacent u w
        · apply hJ_in u w ((hnorm_u u hu).trans (by linarith))
          have hdiff : ‖scaled R w - scaled R u‖ ≤ 2 * (1 / R) := by
            refine norm_space_le_sqrt3_mul_sup _ (by positivity) fun i => ?_
            change |(w i : ℝ) / R - (u i : ℝ) / R| ≤ 1 / R
            rw [← sub_div, abs_div, abs_of_pos hR_pos]
            refine div_le_div_of_nonneg_right ?_ hR_pos.le
            have hadj_i : |u i - w i| ≤ 1 := by
              have hle := Finset.single_le_sum (f := fun j : Fin 3 => |u j - w j|)
                (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
              unfold Adjacent at hadj; rw [hadj] at hle; exact hle
            rw [abs_sub_comm]; exact_mod_cast hadj_i
          have htri : ‖scaled R w‖ ≤ ‖scaled R u‖ + ‖scaled R w - scaled R u‖ := by
            simpa using norm_add_le (scaled R u) (scaled R w - scaled R u)
          have hinv100 : 1 / R ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hR100
          linarith [hnorm_u u hu, hK4]
        · have h1 : J u w = 0 := by
            have h0 := (hJ_le u w).1
            have h2 := (hJ_le u w).2
            simp [coupling, hadj] at h2; linarith
          simp [h1, coupling, hadj]
      have hg_loc : ∀ u ∈ closedCube x s, g_tot u = 0 := by
        intro u hu
        dsimp [g_tot]
        rw [hg_zero u (hnorm_u u hu), zero_add]
        split_ifs with hbd
        · unfold boundaryField
          have hemp : neighbours u \ cube n = ∅ := by
            rw [Finset.sdiff_eq_empty_iff_subset]
            intro w hw
            exact hsub_nb u hu w (Finset.mem_filter.mp hw).2
          simp [hemp]
        · rfl
      have hΛ_sub_n : closedCube x s ⊆ cube n := by
        intro u hu
        rw [closedCube, Fintype.mem_piFinset] at hu
        rw [cube, Fintype.mem_piFinset] at hx_mL ⊢
        intro i
        have hxi := hx_mL i; have hui := hu i
        simp only [Finset.mem_Icc] at hxi hui ⊢
        omega
      exact (abs_spinMean_le_plus_closedCube hβ_nn hΛ_sub_n hsub_nb (hsub_mL hx_mL)
        hJ_symm hJ_loc hg_loc).trans (hloc_x_bd x)
    have hmean_bd : |gibbsMean J_n (fun v => g_tot v.1) (linearSpin φ_n)| ≤ C₁ * L ^ 3 * B₀ := by
      rw [gibbsMean_linearSpin]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hsum_mL : ∑ v : cube n, |φ_n v * spinMean J_n (fun u => g_tot u.1) v| ≤
          ((cube m_L).card : ℝ) * ((criticalScale R)⁻¹ * B₀ * (C_spin * √(criticalA r))) := by
        refine (Finset.sum_le_sum
          (g := fun v : cube n =>
            if v.1 ∈ cube m_L then (criticalScale R)⁻¹ * B₀ * (C_spin * √(criticalA r)) else 0)
          fun (v : cube n) _ => ?_).trans ?_
        · by_cases hv : v.1 ∈ cube m_L
          · rw [if_pos hv]
            have hv_φ : |φ_n v| ≤ (criticalScale R)⁻¹ * B₀ := by
              simp only [φ_n, hv, ite_true, abs_mul, abs_inv, abs_of_pos hS_pos]
              exact mul_le_mul_of_nonneg_left (hf_bdd _) (inv_pos.mpr hS_pos).le
            have hv_sp : |spinMean J_n (fun u => g_tot u.1) v| ≤ C_spin * √(criticalA r) := by
              simpa using hspin_x v.1 hv
            rw [abs_mul]
            exact mul_le_mul hv_φ hv_sp (abs_nonneg _) (by positivity)
          · simp [φ_n, hv]
        · rw [sum_cube_subtype_ite hsub_mL
            (fun _ => (criticalScale R)⁻¹ * B₀ * (C_spin * √(criticalA r)))
            (fun _ => (criticalScale R)⁻¹ * B₀ * (C_spin * √(criticalA r)))
            (fun _ _ => rfl), Finset.sum_const, nsmul_eq_mul]
      have hcard_mL : ((cube m_L).card : ℝ) ≤ 27 * L ^ 3 * R ^ 3 := by
        have hc : (cube m_L).card = (2 * m_L + 1) ^ 3 := by
          unfold cube; rw [Fintype.card_piFinset]; simp [Int.card_Icc]; omega
        rw [hc]; push_cast
        have hmL_le : (m_L : ℝ) ≤ L * R := Nat.floor_le (by positivity)
        have h1 : 2 * (m_L : ℝ) + 1 ≤ 3 * L * R := by nlinarith
        calc (2 * (m_L : ℝ) + 1) ^ 3 ≤ (3 * L * R) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
          _ = 27 * L ^ 3 * R ^ 3 := by ring
      have hmid_eq : (27 * L ^ 3 * R ^ 3) *
          ((C_b / (R ^ 3 * √(criticalA r))) * B₀ * (C_spin * √(criticalA r))) =
          (27 * C_b * C_spin) * L ^ 3 * B₀ := by
        field_simp [hR_pos.ne', (Real.sqrt_pos.mpr hA_r_pos).ne']
      have hmid_le : (27 * C_b * C_spin) * L ^ 3 * B₀ ≤ C₁ * L ^ 3 * B₀ := by
        have hL3 : 0 ≤ L ^ 3 * B₀ := mul_nonneg (pow_nonneg (by linarith) 3) hB₀
        calc (27 * C_b * C_spin) * L ^ 3 * B₀
            = (27 * C_b * C_spin) * (L ^ 3 * B₀) := by ring
          _ ≤ C₁ * (L ^ 3 * B₀) := mul_le_mul_of_nonneg_right hC₁_ge hL3
          _ = C₁ * L ^ 3 * B₀ := by ring
      calc ∑ v : cube n, |φ_n v * spinMean J_n (fun u => g_tot u.1) v|
          ≤ (27 * L ^ 3 * R ^ 3) *
              ((C_b / (R ^ 3 * √(criticalA r))) * B₀ * (C_spin * √(criticalA r))) :=
            hsum_mL.trans (mul_le_mul hcard_mL
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hS_hi hB₀) (by positivity))
              (by positivity) (by positivity))
        _ = (27 * C_b * C_spin) * L ^ 3 * B₀ := hmid_eq
        _ ≤ C₁ * L ^ 3 * B₀ := hmid_le
    have hV_eq : secondMoment J'_n (fun v => |φ_n v|) = V_seq n := by
      rw [secondMoment_eq_pair_sum]
      dsimp only [V_seq]
      simp_rw [boxLaw, integral_couplingLaw]
      dsimp only [Pi.zero_apply]
      change (∑ v₁ : cube n, ∑ v₂ : cube n,
          |φ_n v₁| * |φ_n v₂| *
            gibbsMean J'_n (fun _ => 0) (fun σ => spin (σ v₁) * spin (σ v₂))) =
        (criticalScale R)⁻¹ ^ 2 *
          ∑ x ∈ cube m_L, ∑ y ∈ cube m_L,
            |f (scaled R x)| * |f (scaled R y)| *
              gibbsMean J'_n (fun _ => 0)
                (fun τ => spin (extend (cube n) τ x) * spin (extend (cube n) τ y))
      rw [Finset.mul_sum]
      have hsum1 : ∀ v₁ : cube n,
          ∑ v₂ : cube n, |φ_n v₁| * |φ_n v₂| *
            gibbsMean J'_n (fun _ => 0) (fun σ => spin (σ v₁) * spin (σ v₂)) =
          if v₁.1 ∈ cube m_L then
            ∑ y ∈ cube m_L, (criticalScale R)⁻¹ ^ 2 *
              (|f (scaled R v₁.1)| * |f (scaled R y)| *
                gibbsMean J'_n (fun _ => 0)
                  (fun τ => spin (extend (cube n) τ v₁.1) * spin (extend (cube n) τ y)))
          else 0 := by
        intro v₁
        by_cases hv₁ : v₁.1 ∈ cube m_L
        · rw [if_pos hv₁]
          refine (Finset.sum_congr rfl fun v₂ _ => ?_).trans
            (sum_cube_subtype_ite hsub_mL
              (fun v₂ => |φ_n v₁| * ((criticalScale R)⁻¹ * |f (scaled R v₂.1)|) *
                gibbsMean J'_n (fun _ => 0) (fun σ => spin (σ v₁) * spin (σ v₂)))
              (fun y => (criticalScale R)⁻¹ ^ 2 *
                (|f (scaled R v₁.1)| * |f (scaled R y)| *
                  gibbsMean J'_n (fun _ => 0)
                    (fun τ => spin (extend (cube n) τ v₁.1) * spin (extend (cube n) τ y))))
              fun v₂ _ => ?_)
          · by_cases hv₂ : v₂.1 ∈ cube m_L
            · have hv₂_abs : |φ_n v₂| = (criticalScale R)⁻¹ * |f (scaled R v₂.1)| := by
                change |if v₂.1 ∈ cube m_L then (criticalScale R)⁻¹ * f (scaled R v₂.1) else 0| = _
                rw [if_pos hv₂, abs_mul, abs_inv, abs_of_pos hS_pos]
              rw [hv₂_abs, if_pos hv₂]
            · have hv₂0 : |φ_n v₂| = 0 := by
                change |if v₂.1 ∈ cube m_L then (criticalScale R)⁻¹ * f (scaled R v₂.1) else 0| = 0
                rw [if_neg hv₂, abs_zero]
              rw [hv₂0, if_neg hv₂, mul_zero, zero_mul]
          · have hv₁_abs : |φ_n v₁| = (criticalScale R)⁻¹ * |f (scaled R v₁.1)| := by
              change |if v₁.1 ∈ cube m_L then (criticalScale R)⁻¹ * f (scaled R v₁.1) else 0| = _
              rw [if_pos hv₁, abs_mul, abs_inv, abs_of_pos hS_pos]
            rw [hv₁_abs]
            have hgibbs : gibbsMean J'_n (fun _ => 0) (fun σ => spin (σ v₁) * spin (σ v₂)) =
                gibbsMean J'_n (fun _ => 0)
                  (fun τ => spin (extend (cube n) τ v₁.1) * spin (extend (cube n) τ v₂.1)) :=
              congrArg (gibbsMean J'_n (fun _ => 0)) (funext fun τ => by simp [extend, v₁.2, v₂.2])
            rw [hgibbs]; ring
        · rw [if_neg hv₁]
          have hv₁0 : |φ_n v₁| = 0 := by
            change |if v₁.1 ∈ cube m_L then (criticalScale R)⁻¹ * f (scaled R v₁.1) else 0| = 0
            rw [if_neg hv₁, abs_zero]
          exact Finset.sum_eq_zero fun v₂ _ => by rw [hv₁0, zero_mul, zero_mul]
      refine (Finset.sum_congr rfl fun v₁ _ => hsum1 v₁).trans ?_
      refine (sum_cube_subtype_ite hsub_mL
        (fun v₁ => ∑ y ∈ cube m_L, (criticalScale R)⁻¹ ^ 2 *
          (|f (scaled R v₁.1)| * |f (scaled R y)| *
            gibbsMean J'_n (fun _ => 0)
              (fun τ => spin (extend (cube n) τ v₁.1) * spin (extend (cube n) τ y))))
        (fun x => ∑ y ∈ cube m_L, (criticalScale R)⁻¹ ^ 2 *
          (|f (scaled R x)| * |f (scaled R y)| *
            gibbsMean J'_n (fun _ => 0)
              (fun τ => spin (extend (cube n) τ x) * spin (extend (cube n) τ y))))
        fun _ _ => rfl).trans ?_
      exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
    rw [integral_couplingLaw]
    have hcongr : gibbsMean J_n (fun u : cube n => g_tot u.1)
        (fun τ => Real.exp (a * smearBounded R f (extend (cube n) τ))) =
        gibbsMean J_n (fun u : cube n => g_tot u.1)
          (fun τ => Real.exp (a * linearSpin φ_n τ)) :=
      congrArg (gibbsMean J_n _) (funext fun τ => by rw [hsm_lin τ])
    rw [hcongr]
    exact raw_expMoment_signed_le (J := J_n) (J' := J'_n)
      (C₁ := C₁ * L ^ 3 * B₀) (V₂ := max (V_seq n) 0)
      (fun u v => hJ_symm u.1 v.1) (fun u => hJ_diag u.1)
      (fun u v => (hJ_le u.1 v.1).1) (fun u v => (hJ_le u.1 v.1).2)
      (fun u => g_tot u.1) φ_n
      ((abs_nonneg _).trans hmean_bd) (le_max_right _ _)
      hmean_bd (by rw [hV_eq]; exact le_max_left _ _) a
  have hlim_le := le_of_tendsto_of_tendsto hlim_exp hrhs_lim hn_le
  exact hlim_le.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (max_le hCf_ge1 hCf_ge2) (by positivity)))

/-- **Theorem 3.1 Step 1 (Uniform exponential and even moments under all three laws `P`, `Q`, `B`):**
There exist constants `C_exp_1, C_exp_2 > 0` (independent of `K`, `L`, `B₀`, and `β`) such that
eventually as `β ↓ β_c` (with threshold independent of `K`, `L`, `B₀`!), for every `1 ≤ L`,
every `K ≥ 4 * L`, every `B₀ ≥ 0`, every `f : Space → ℝ` with `∀ x, |f x| ≤ B₀` and
`∀ x, L < ‖x‖ → f x = 0`, and every `a ∈ ℝ`, under ALL THREE laws
`μ ∈ {plusState β, tiltedPlusState β K R, tiltedBallState β K R}` (`R = (lengthScale β : ℝ)`):
`∫ σ, Real.exp (a * smearBounded R f σ) ∂μ ≤ Real.exp (C_{L, B₀} * (|a| + a ^ 2))`
where `C_{L, B₀} = max (C_exp_1 * L ^ 3 * B₀) (C_exp_2 * (1 + L) ^ 8 * B₀ ^ 2)` is completely
independent of `K` and `β`! -/
theorem thm_3_1_step1_three_laws_exp_moments {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        let R : ℝ := (lengthScale β : ℝ)
        ∀ (L K B₀ : ℝ) (f : Space → ℝ),
          1 ≤ L → 4 * L ≤ K → 0 ≤ B₀ →
          (∀ x : Space, |f x| ≤ B₀) → (∀ x : Space, L < ‖x‖ → f x = 0) →
          let C_f := max (C₁ * L ^ 3 * B₀) (C₂ * (1 + L) ^ 8 * B₀ ^ 2)
          ∀ a : ℝ,
            (∫ σ, Real.exp (a * smearBounded R f σ) ∂(plusState β : Measure _)) ≤
              Real.exp (C_f * (|a| + a ^ 2)) ∧
            (∫ σ, Real.exp (a * smearBounded R f σ) ∂(tiltedPlusState β K R : Measure _)) ≤
              Real.exp (C_f * (|a| + a ^ 2)) ∧
            ((Tendsto (fun n : ℕ =>
                couplingLaw (orderedBallCoupling β (2 * K) R) (cube n) 0)
                atTop (𝓝 (orderedBallState β (2 * K) R))) →
              (∫ σ, Real.exp (a * smearBounded R f σ) ∂(tiltedBallState β K R : Measure _)) ≤
                Real.exp (C_f * (|a| + a ^ 2))) := by
  obtain ⟨C_pair, hC_pair_pos, hpair_bd⟩ := exists_plusPair_decayWeight_bound h
  obtain ⟨cstar, _, C_loc, hcstar, _, hC_loc, hloc_est⟩ := h.upstream.local_est.exists_cstar
  obtain ⟨_, C_NR, _, _, hNR⟩ := h.p261G_prop41.part_i
  obtain ⟨pPlus, c_A, C_A, _, _, hc_A, _, _, hA_comp⟩ := exists_criticalA_ratio_bound h.critical
  obtain ⟨_, C_b, _, hC_b, hS_inv⟩ := exists_criticalScale_inv_bounds h.critical
  let M_NR : ℝ := max 1 C_NR
  let ρ : ℝ := min (1 / 16 : ℝ) (cstar / (2 * M_NR))
  have hρ_pos : 0 < ρ := lt_min (by norm_num) (div_pos hcstar (by positivity))
  have hρ_le : ρ ≤ 1 / 16 := min_le_left _ _
  have h2_div_ρ_ge1 : 1 ≤ 2 / ρ := by
    rw [one_le_div hρ_pos]; linarith
  let K_ρ : ℝ := max (c_A⁻¹) (C_A * (2 / ρ) ^ pPlus)
  have hK_ρ_pos : 0 < K_ρ := lt_of_lt_of_le (inv_pos.mpr hc_A) (le_max_left _ _)
  let C_spin : ℝ := C_loc * √K_ρ
  let C₁ : ℝ := 27 * C_b * C_spin + 1
  let C₂ : ℝ := 2 * C_pair + 1
  refine ⟨C₁, C₂, by dsimp [C₁, C_spin]; positivity, by dsimp [C₂]; positivity, ?_⟩
  have hR_big : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
      max 100 (2 / ρ) ≤ (lengthScale β : ℝ) :=
    (lengthScale_tendsto_atTop h).eventually (eventually_ge_atTop _)
  have hN_ge1 : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, (1 : ℝ) ≤ (firstExcessScale β δ : ℝ) :=
    h.upstream.firstExcess_atTop.eventually (eventually_ge_atTop 1)
  filter_upwards [self_mem_nhdsWithin, hpair_bd, hloc_est, hNR, hR_big, hN_ge1,
    h.upstream.plus_state_exists, h.upstream.free_state_exists, h.upstream.pair_eq_free] with
    β hβ_gt hpairβ hlocβ hNRβ hR_bigβ hN1 hplus_lim hfree_lim hpair_free
  intro R L K B₀ f hL1 hLK hB₀ hf_bdd hf_supp C_f a
  have hβ_nn : 0 ≤ β := criticalCoupling_nonneg.trans (show criticalCoupling < β from hβ_gt).le
  have hR100 : 100 ≤ R := (le_max_left 100 (2 / ρ)).trans hR_bigβ
  have hR_ge1 : 1 ≤ R := by linarith
  have hR_pos : 0 < R := by linarith
  have hR_ρ : 2 / ρ ≤ R := (le_max_right 100 (2 / ρ)).trans hR_bigβ
  set r : ℕ := lengthScale β
  set N : ℕ := firstExcessScale β δ
  have hr_ge1 : 1 ≤ r := Nat.one_le_cast.mp hR_ge1
  obtain ⟨hS_pos, _, _, hS_hi⟩ := hS_inv r hr_ge1
  let s : ℕ := ⌊ρ * R⌋₊
  have h2_le_ρR : 2 ≤ ρ * R := by
    have := (div_le_iff₀ hρ_pos).mp hR_ρ; linarith
  have hs_ge1 : 1 ≤ s := Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ ρ * R by norm_num; linarith)
  have hs_le_ρR : (s : ℝ) ≤ ρ * R := Nat.floor_le (by positivity)
  have hs_le_cstar : (s : ℝ) ≤ cstar * (N : ℝ) := by
    calc (s : ℝ) ≤ ρ * R := hs_le_ρR
      _ ≤ (cstar / (2 * M_NR)) * (M_NR * (N : ℝ)) :=
          mul_le_mul (min_le_right _ _)
            (hNRβ.2.2.2.trans (mul_le_mul_of_nonneg_right (le_max_right 1 C_NR) (Nat.cast_nonneg _)))
            hR_pos.le (by positivity)
      _ = (cstar / 2) * (N : ℝ) := by field_simp [(show (0 : ℝ) < M_NR by positivity).ne']
      _ ≤ cstar * (N : ℝ) := by nlinarith [hcstar, show (0 : ℝ) ≤ (N : ℝ) from Nat.cast_nonneg N]
  have hr_le_s : (r : ℝ) ≤ (2 / ρ) * (s : ℝ) := by
    have hgt : ρ * R - 1 < (s : ℝ) := Nat.sub_one_lt_floor (ρ * R)
    have hhalf : R * ρ ≤ 2 * (s : ℝ) := by linarith
    have hdiv : R ≤ (2 * (s : ℝ)) / ρ := (le_div_iff₀ hρ_pos).mpr hhalf
    linarith [show R = (r : ℝ) from rfl, show (2 * (s : ℝ)) / ρ = (2 / ρ) * (s : ℝ) by ring]
  have hA_s_le : criticalA s ≤ K_ρ * criticalA r :=
    hA_comp (2 / ρ) h2_div_ρ_ge1 r s hr_ge1 hs_ge1 hr_le_s
  have hloc_x_bd : ∀ x : Site,
      boxMean β (closedCube x s) (boundaryField β (closedCube x s) fun _ => 1) x ≤
        C_spin * √(criticalA r) := fun x => by
    have hloc_x := (hlocβ.1 x s hs_ge1 hs_le_cstar).2
    have hsqrt_le : √(criticalA s) ≤ √K_ρ * √(criticalA r) :=
      (Real.sqrt_le_sqrt hA_s_le).trans_eq (Real.sqrt_mul hK_ρ_pos.le _)
    exact hloc_x.trans ((mul_le_mul_of_nonneg_left hsqrt_le hC_loc.le).trans_eq
      (by dsimp [C_spin]; ring))
  have hf_dec : ∀ x : Space, |f x| ≤ (B₀ * (1 + L) ^ 4) * decayWeight x := fun x => by
    by_cases hx : ‖x‖ ≤ L
    · have h1 : 1 ≤ (1 + L) ^ 4 * decayWeight x := by
        unfold decayWeight
        have hpow_eq : (1 + ‖x‖) ^ (-(4 : ℝ)) = ((1 + ‖x‖) ^ 4)⁻¹ := by
          rw [Real.rpow_neg (by positivity)]; norm_cast
        rw [hpow_eq, ← div_eq_mul_inv, one_le_div (by positivity)]
        exact pow_le_pow_left₀ (by positivity) (by linarith) 4
      calc |f x| ≤ B₀ * 1 := by linarith [hf_bdd x]
        _ ≤ B₀ * ((1 + L) ^ 4 * decayWeight x) := mul_le_mul_of_nonneg_left h1 hB₀
        _ = (B₀ * (1 + L) ^ 4) * decayWeight x := by ring
    · rw [hf_supp x (not_le.mp hx), abs_zero]
      exact mul_nonneg (by positivity) (decayWeight_pos x).le
  have hCf_ge2 : 2 * max ((criticalScale R)⁻¹ ^ 2 *
      ∑ x ∈ cube ⌊L * R⌋₊, ∑ y ∈ cube ⌊L * R⌋₊,
        |f (scaled R x)| * |f (scaled R y)| * plusPair β x y) 0 ≤ C_f := by
    have hpair_mL := hpairβ (B₀ * (1 + L) ^ 4) f (cube ⌊L * R⌋₊) (by positivity) hf_dec
    have h1 : max ((criticalScale R)⁻¹ ^ 2 *
        ∑ x ∈ cube ⌊L * R⌋₊, ∑ y ∈ cube ⌊L * R⌋₊,
          |f (scaled R x)| * |f (scaled R y)| * plusPair β x y) 0 ≤
        C_pair * (B₀ * (1 + L) ^ 4) ^ 2 :=
      max_le hpair_mL (by positivity)
    have h2 : 2 * (C_pair * (B₀ * (1 + L) ^ 4) ^ 2) ≤ C₂ * (1 + L) ^ 8 * B₀ ^ 2 := by
      have hC2 : 2 * C_pair ≤ C₂ := by dsimp [C₂]; linarith
      calc 2 * (C_pair * (B₀ * (1 + L) ^ 4) ^ 2)
          = (2 * C_pair) * ((1 + L) ^ 8 * B₀ ^ 2) := by ring
        _ ≤ C₂ * ((1 + L) ^ 8 * B₀ ^ 2) := mul_le_mul_of_nonneg_right hC2 (by positivity)
        _ = C₂ * (1 + L) ^ 8 * B₀ ^ 2 := by ring
    exact ((mul_le_mul_of_nonneg_left h1 zero_le_two).trans h2).trans (le_max_right _ _)
  have hC_spin_nn : 0 ≤ C_spin := by dsimp [C_spin]; positivity
  have hC₁_ge : 27 * C_b * C_spin ≤ C₁ := by dsimp [C₁]; linarith
  have hA_r_pos : 0 < criticalA r := h.critical.criticalA_pos r
  have hJ_coup_symm : ∀ u v : Site, coupling β u v = coupling β v u := fun u v => by
    unfold coupling
    have : Adjacent u v ↔ Adjacent v u := by
      unfold Adjacent; exact Eq.congr (Finset.sum_congr rfl fun i _ => abs_sub_comm _ _) rfl
    simp [this]
  have hJ_coup_diag : ∀ u : Site, coupling β u u = 0 := fun u => by
    unfold coupling; rw [if_neg]; unfold Adjacent; simp
  have hJ_coup_le : ∀ u v : Site, 0 ≤ coupling β u v ∧ coupling β u v ≤ coupling β u v :=
    fun u v => ⟨by unfold coupling; split_ifs; exact hβ_nn; exact le_rfl, le_rfl⟩
  have hshell_zero : ∀ u : Site, ‖scaled R u‖ < K → shellField K R u = 0 := fun u hu => by
    unfold shellField shellInd
    rw [if_neg, mul_zero]
    intro h; linarith [h.1]
  refine ⟨?_, ?_, ?_⟩
  · exact exp_moment_of_local_cube_seq hβ_nn hR100 rfl hL1 hLK hB₀ hρ_pos hρ_le hs_le_ρR
      hS_pos hC_b hS_hi hA_r_pos hC_spin_nn hC₁_ge hf_bdd hf_supp hfree_lim hpair_free hloc_x_bd
      (le_max_left _ _) hCf_ge2 (coupling β) 0 true (plusState β)
      hJ_coup_symm hJ_coup_diag hJ_coup_le (fun _ _ => rfl) (fun _ _ _ _ => rfl)
      (by simpa [plusBoxLaw, boxLaw] using hplus_lim)
  · exact exp_moment_of_local_cube_seq hβ_nn hR100 rfl hL1 hLK hB₀ hρ_pos hρ_le hs_le_ρR
      hS_pos hC_b hS_hi hA_r_pos hC_spin_nn hC₁_ge hf_bdd hf_supp hfree_lim hpair_free hloc_x_bd
      (le_max_left _ _) hCf_ge2 (coupling β) (shellField K R) true (tiltedPlusState β K R)
      hJ_coup_symm hJ_coup_diag hJ_coup_le hshell_zero (fun _ _ _ _ => rfl)
      (by simpa [plusBoxLaw, boxLaw] using
        tendsto_plusBoxLaw_tiltedPlusState (by linarith) hR_ge1 hplus_lim)
  · intro hball_lim
    let J_ball := orderedBallCoupling β (2 * K) R
    have hJb_symm : ∀ u v : Site, J_ball u v = J_ball v u := fun u v => by
      dsimp [J_ball, orderedBallCoupling]
      have hadj : Adjacent u v ↔ Adjacent v u := by
        unfold Adjacent; exact Eq.congr (Finset.sum_congr rfl fun i _ => abs_sub_comm _ _) rfl
      by_cases h1 : Adjacent u v
      · rw [if_pos h1, if_pos (hadj.mp h1)]
        simp [and_comm]
      · rw [if_neg h1, if_neg (mt hadj.mpr h1)]
    have hJb_diag : ∀ u : Site, J_ball u u = 0 := fun u => by
      dsimp [J_ball, orderedBallCoupling]; rw [if_neg]; unfold Adjacent; simp
    have hJb_le : ∀ u v : Site, 0 ≤ J_ball u v ∧ J_ball u v ≤ coupling β u v := fun u v => by
      dsimp [J_ball, orderedBallCoupling, coupling]
      split_ifs with h1 h2
      · exact ⟨hβ_nn, le_rfl⟩
      · exact ⟨criticalCoupling_nonneg, (show criticalCoupling < β from hβ_gt).le⟩
      · exact ⟨le_rfl, le_rfl⟩
    have hJb_in : ∀ u v : Site, ‖scaled R u‖ < 2 * K → ‖scaled R v‖ < 2 * K →
        J_ball u v = coupling β u v := fun u v hu hv => by
      dsimp [J_ball, orderedBallCoupling, coupling]
      split_ifs with h1 h2
      · rfl
      · exfalso; exact h2 ⟨hu.le, hv.le⟩
      · rfl
    exact exp_moment_of_local_cube_seq hβ_nn hR100 rfl hL1 hLK hB₀ hρ_pos hρ_le hs_le_ρR
      hS_pos hC_b hS_hi hA_r_pos hC_spin_nn hC₁_ge hf_bdd hf_supp hfree_lim hpair_free hloc_x_bd
      (le_max_left _ _) hCf_ge2 J_ball (shellField K R) false (tiltedBallState β K R)
      hJb_symm hJb_diag hJb_le hshell_zero hJb_in
      (by simpa using tendsto_couplingLaw_tiltedBallState (by linarith) hR_ge1 hball_lim)

/-- Even-moment bound from `±1` exponential moments for any bounded continuous observable `X`. -/
theorem even_moment_le_of_exp_bound {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX_cont : Continuous X) {M_bdd : ℝ} (hX_bdd : ∀ ω, |X ω| ≤ M_bdd)
    {E_bd : ℝ} (hexp_pos : (∫ ω, Real.exp (1 * X ω) ∂μ) ≤ E_bd)
    (hexp_neg : (∫ ω, Real.exp ((-1) * X ω) ∂μ) ≤ E_bd) (k : ℕ) :
    (∫ ω, |X ω| ^ (2 * k) ∂μ) ≤ ((2 * k).factorial : ℝ) * (2 * E_bd) := by
  have hint_pos : Integrable (fun ω => Real.exp (1 * X ω)) μ :=
    Integrable.of_bound (Real.continuous_exp.comp (continuous_const.mul hX_cont)).aestronglyMeasurable
      (Real.exp (max M_bdd 0)) (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), one_mul]
        exact Real.exp_le_exp.mpr ((le_abs_self _).trans ((hX_bdd ω).trans (le_max_left _ _))))
  have hint_neg : Integrable (fun ω => Real.exp ((-1) * X ω)) μ :=
    Integrable.of_bound (Real.continuous_exp.comp (continuous_const.mul hX_cont)).aestronglyMeasurable
      (Real.exp (max M_bdd 0)) (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), neg_one_mul]
        exact Real.exp_le_exp.mpr ((neg_le_abs _).trans ((hX_bdd ω).trans (le_max_left _ _))))
  have hint_pow : Integrable (fun ω => |X ω| ^ (2 * k)) μ :=
    Integrable.of_bound ((continuous_abs.comp hX_cont).pow (2 * k)).aestronglyMeasurable
      ((max M_bdd 0) ^ (2 * k)) (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
        exact pow_le_pow_left₀ (abs_nonneg _) ((hX_bdd ω).trans (le_max_left _ _)) _)
  have hpt : ∀ ω, |X ω| ^ (2 * k) ≤
      ((2 * k).factorial : ℝ) * (Real.exp (1 * X ω) + Real.exp ((-1) * X ω)) := fun ω => by
    have hfac := Real.pow_div_factorial_le_exp (x := |X ω|) (abs_nonneg _) (2 * k)
    have hfac_pos : (0 : ℝ) < ((2 * k).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have h1 := (div_le_iff₀ hfac_pos).mp hfac
    have h2 := Real.exp_abs_le (X ω)
    rw [one_mul, neg_one_mul]
    nlinarith
  have hsum_int : Integrable (fun ω => Real.exp (1 * X ω) + Real.exp ((-1) * X ω)) μ :=
    hint_pos.add hint_neg
  have hmono := integral_mono hint_pow (hsum_int.const_mul _) hpt
  rw [integral_const_mul, integral_add hint_pos hint_neg] at hmono
  exact hmono.trans (by
    have hsum : (∫ ω, Real.exp (1 * X ω) ∂μ) + (∫ ω, Real.exp ((-1) * X ω) ∂μ) ≤ 2 * E_bd := by
      linarith
    calc ((2 * k).factorial : ℝ) * ((∫ ω, Real.exp (1 * X ω) ∂μ) + (∫ ω, Real.exp ((-1) * X ω) ∂μ))
        ≤ ((2 * k).factorial : ℝ) * (2 * E_bd) :=
          mul_le_mul_of_nonneg_left hsum (by positivity))

/-- Second moment of a product `∏_{i < ℓ} X_i` bounded by `M ^ (2 * ℓ)` via AM-GM whenever each
factor satisfies `∫ |X_i| ^ (2 * ℓ) ≤ M ^ (2 * ℓ)` (`1 ≤ M`). -/
theorem prod_sq_moment_le_of_even_moments {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {ℓ : ℕ}
    (X : Fin ℓ → Ω → ℝ) {M : ℝ} (_hM : 1 ≤ M)
    (hX_meas : ∀ i, Measurable (X i))
    (hX_bdd : ∀ i, ∃ B : ℝ, ∀ ω, |X i ω| ≤ B)
    (hX_mom : ∀ i, (∫ ω, |X i ω| ^ (2 * ℓ) ∂μ) ≤ M ^ (2 * ℓ)) :
    (∫ ω, (∏ i : Fin ℓ, X i ω) ^ 2 ∂μ) ≤ M ^ (2 * ℓ) := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | _hℓ_pos
  · simp [integral_const, probReal_univ]
  · have hℓ_pos' : (0 : ℝ) < (ℓ : ℝ) := by positivity
    let w : Fin ℓ → ℝ := fun _ => 1 / (ℓ : ℝ)
    have hw_nn : ∀ i ∈ (Finset.univ : Finset (Fin ℓ)), 0 ≤ w i := fun _ _ => by dsimp [w]; positivity
    have hw_sum : ∑ i : Fin ℓ, w i = 1 := by
      dsimp [w]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_one_div_cancel hℓ_pos'.ne'
    have hpt : ∀ ω, (∏ i : Fin ℓ, X i ω) ^ 2 ≤
        ∑ i : Fin ℓ, (1 / (ℓ : ℝ)) * |X i ω| ^ (2 * ℓ) := fun ω => by
      let g : Fin ℓ → ℝ := fun i => |X i ω| ^ (2 * ℓ)
      have hg_nn : ∀ i ∈ (Finset.univ : Finset (Fin ℓ)), 0 ≤ g i := fun i _ =>
        pow_nonneg (abs_nonneg _) _
      have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ w g hw_nn hw_sum hg_nn
      have hlhs : ∏ i : Fin ℓ, g i ^ w i = (∏ i : Fin ℓ, X i ω) ^ 2 := by
        rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun i _ => ?_
        dsimp [g, w]
        rw [← Real.rpow_natCast |X i ω| (2 * ℓ), ← Real.rpow_mul (abs_nonneg _)]
        have hexp : ((2 * ℓ : ℕ) : ℝ) * (1 / (ℓ : ℝ)) = (2 : ℕ) := by
          push_cast; field_simp
        rw [hexp, Real.rpow_natCast, sq_abs]
      rwa [hlhs] at hamgm
    have hint_of_bdd : ∀ {g : Ω → ℝ}, Measurable g → (∃ B, ∀ ω, |g ω| ≤ B) → Integrable g μ :=
      fun hm ⟨B, hB⟩ => Integrable.of_bound hm.aestronglyMeasurable B (Eventually.of_forall hB)
    have hprod_bdd : ∃ B : ℝ, ∀ ω, |(∏ i : Fin ℓ, X i ω) ^ 2| ≤ B := by
      choose B hB using hX_bdd
      refine ⟨(∏ i : Fin ℓ, max (B i) 0) ^ 2, fun ω => ?_⟩
      rw [abs_of_nonneg (sq_nonneg _)]
      have h1 : |∏ i : Fin ℓ, X i ω| ≤ ∏ i : Fin ℓ, max (B i) 0 := by
        rw [Finset.abs_prod]
        have hS : ∀ S : Finset (Fin ℓ), ∏ i ∈ S, |X i ω| ≤ ∏ i ∈ S, max (B i) 0 := fun S => by
          induction S using Finset.induction with
          | empty => simp
          | @insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha]
            exact mul_le_mul ((hB a ω).trans (le_max_left _ _)) ih
              (Finset.prod_nonneg fun _ _ => abs_nonneg _) (le_max_right _ _)
        exact hS Finset.univ
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hlhs_int : Integrable (fun ω => (∏ i : Fin ℓ, X i ω) ^ 2) μ :=
      hint_of_bdd ((Finset.measurable_prod _ fun i _ => hX_meas i).pow_const 2) hprod_bdd
    have hterm_int : ∀ i : Fin ℓ, Integrable (fun ω => |X i ω| ^ (2 * ℓ)) μ := fun i => by
      obtain ⟨B, hB⟩ := hX_bdd i
      exact hint_of_bdd ((continuous_abs.measurable.comp (hX_meas i)).pow_const _)
        ⟨(max B 0) ^ (2 * ℓ), fun ω => by
          rw [abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
          exact pow_le_pow_left₀ (abs_nonneg _) ((hB ω).trans (le_max_left _ _)) _⟩
    have hrhs_int : Integrable (fun ω => ∑ i : Fin ℓ, (1 / (ℓ : ℝ)) * |X i ω| ^ (2 * ℓ)) μ :=
      integrable_finsetSum _ fun i _ => (hterm_int i).const_mul _
    refine (integral_mono hlhs_int hrhs_int hpt).trans ?_
    rw [MeasureTheory.integral_finsetSum _ fun i _ => (hterm_int i).const_mul _]
    simp_rw [integral_const_mul]
    calc ∑ i : Fin ℓ, (1 / (ℓ : ℝ)) * ∫ ω, |X i ω| ^ (2 * ℓ) ∂μ
        ≤ ∑ _i : Fin ℓ, (1 / (ℓ : ℝ)) * M ^ (2 * ℓ) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hX_mom i) (by positivity)
      _ = M ^ (2 * ℓ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
            mul_one_div_cancel hℓ_pos'.ne', one_mul]

/-! ### 5. Piecewise `truncPair` Decay `(3.1)` at Good Temperatures & Step 2a (`P → Q`) -/

theorem supDist_eq_supNorm_sub_rev (x y : Site) : supDist x y = supNorm (y - x) := by
  unfold supDist supNorm
  refine Finset.sup_congr rfl fun i _ => ?_
  have : (x - y) i = -((y - x) i) := by simp [Pi.sub_apply]
  rw [this, Int.natAbs_neg]

/-- **Equation `(3.1)` at good temperatures `G_{δ'}`:**
Combining Theorem B.8 (`hGap`), Proposition 2.2(i) (`N(β, δ) ≍ R(β)`), and upstream short-range
`plusPair` comparability yields the uniform piecewise `truncPair` bound at `IsGoodTemp δ' β`. -/
theorem truncPair_piecewise_at_good_temps {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ)
    (hGap : ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 ∧
      ∀ (δ' : ℝ), 0 < δ' → δ' ≤ 1 / 2 →
        ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
          ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
            IsGoodTemp δ' β →
            ∀ x : Site, ⌊c₁ * (firstExcessScale β δ : ℝ)⌋₊ ≤ supNorm x →
              0 ≤ truncPair β 0 x ∧
              truncPair β 0 x ≤
                C * criticalA (firstExcessScale β δ) *
                  Real.exp (-(c * (supNorm x : ℝ) / (firstExcessScale β δ : ℝ))))
    {δ' : ℝ} (hδ'0 : 0 < δ') (hδ'1 : δ' ≤ 1 / 2) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        IsGoodTemp δ' β →
        ∀ x y : Site,
          0 ≤ truncPair β x y ∧
          (supDist x y ≤ lengthScale β →
            truncPair β x y ≤ C * criticalA (max (supDist x y) 1)) ∧
          (lengthScale β ≤ supDist x y →
            truncPair β x y ≤
              C * criticalA (lengthScale β) *
                Real.exp (-(c * (supDist x y : ℝ) / (lengthScale β : ℝ)))) := by
  obtain ⟨c₁, hc₁0, hc₁1, hGap_all⟩ := hGap
  obtain ⟨c_gap, C_gap, hc_gap, hC_gap, hGap_ev⟩ := hGap_all δ' hδ'0 hδ'1
  obtain ⟨c_NR, C_NR, hc_NR, hC_NR, hNR⟩ := h.p261G_prop41.part_i
  obtain ⟨_, C_p, _, hC_p, hpair_crit⟩ := h.upstream.pair_near_critical
  obtain ⟨pPlus, c_A, C_A, _, _, hc_A, _, _, hA_comp⟩ := exists_criticalA_ratio_bound h.critical
  let M_NR : ℝ := max 1 (max C_NR (1 / c_NR))
  have hM_NR_ge1 : 1 ≤ M_NR := le_max_left _ _
  let K_NR : ℝ := max (c_A⁻¹) (C_A * M_NR ^ pPlus)
  have hK_NR_pos : 0 < K_NR := lt_of_lt_of_le (inv_pos.mpr hc_A) (le_max_left _ _)
  let c_dec : ℝ := c_gap * c_NR
  have hc_dec : 0 < c_dec := mul_pos hc_gap hc_NR
  have hA1_pos : 0 < criticalA 1 := h.critical.criticalA_pos 1
  let C_dec : ℝ :=
    max (1 / criticalA 1)
      (max (C_p * K_NR)
        (max (C_gap * K_NR) (C_p * K_NR * Real.exp (c_dec / c_NR))))
  have hC_dec : 0 < C_dec := lt_of_lt_of_le (div_pos zero_lt_one hA1_pos) (le_max_left _ _)
  refine ⟨c_dec, C_dec, hc_dec, hC_dec, ?_⟩
  have hR_ge1 : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, (1 : ℝ) ≤ (lengthScale β : ℝ) :=
    (lengthScale_tendsto_atTop h).eventually (eventually_ge_atTop 1)
  have hN_ge1 : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, (1 : ℝ) ≤ (firstExcessScale β δ : ℝ) :=
    h.upstream.firstExcess_atTop.eventually (eventually_ge_atTop 1)
  filter_upwards [hGap_ev, hNR, hpair_crit, h.upstream.truncPair_nonneg,
    h.upstream.plus_trans_inv, hR_ge1, hN_ge1] with
    β hGapβ hNRβ hpairβ htrunc_nn htransβ hR1 hN1 hgood x y
  set r : ℕ := lengthScale β
  set N : ℕ := firstExcessScale β δ
  set R : ℝ := (r : ℝ)
  have hr_ge1 : 1 ≤ r := Nat.one_le_cast.mp hR1
  have hN_ge1' : 1 ≤ N := Nat.one_le_cast.mp hN1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one hN1
  have hAr_pos : 0 < criticalA r := h.critical.criticalA_pos r
  have hsup0 : supNorm (0 : Site) = 0 :=
    Nat.eq_zero_of_le_zero (Finset.sup_le fun _ _ => by simp)
  have hr_le_MN : R ≤ M_NR * (N : ℝ) :=
    hNRβ.2.2.2.trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right 1 _)) hN_pos.le)
  have hN_le_MR : (N : ℝ) ≤ M_NR * R := by
    have h1 : (N : ℝ) ≤ (1 / c_NR) * R := by
      rw [one_div_mul_eq_div, le_div_iff₀ hc_NR]; linarith [hNRβ.2.2.1]
    exact h1.trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right 1 _)) hR_pos.le)
  have htrans_xy : truncPair β x y = truncPair β 0 (y - x) := by
    simpa [zero_add, sub_add_cancel] using (htransβ 0 (y - x) x).2
  set z : Site := y - x
  have hd_eq : supDist x y = supNorm z := supDist_eq_supNorm_sub_rev x y
  have htrunc_le_pair : ∀ w : Site, truncPair β 0 w ≤ plusPair β 0 w := fun w => by
    unfold truncPair; linarith [sq_nonneg (spontMag β)]
  have hpair00 : plusPair β 0 0 = 1 := by
    unfold plusPair plusExpect
    have h1 : (fun σ : Site → Bool => spin (σ 0) * spin (σ 0)) = fun _ => (1 : ℝ) :=
      funext fun σ => spin_mul_self (σ 0)
    rw [h1, integral_const, probReal_univ, one_smul]
  have hsup_pos_iff : ∀ w : Site, w ≠ 0 → 1 ≤ supNorm w := fun w hw => by
    by_contra hlt
    have h0 : supNorm w = 0 := by omega
    apply hw
    funext i
    have hi : (w i).natAbs ≤ supNorm w :=
      Finset.le_sup (f := fun j : Fin 3 => (w j).natAbs) (Finset.mem_univ i)
    rw [h0, nonpos_iff_eq_zero, Int.natAbs_eq_zero] at hi
    exact hi
  refine ⟨htrunc_nn x y, ?_, ?_⟩
  · -- Short-range: `supDist x y ≤ r`
    intro hd_le
    rw [htrans_xy, hd_eq]
    rw [hd_eq] at hd_le
    by_cases hz : z = 0
    · rw [hz, hsup0, Nat.max_eq_right (by omega : 0 ≤ 1)]
      calc truncPair β 0 0 ≤ plusPair β 0 0 := htrunc_le_pair 0
        _ = 1 := hpair00
        _ = (1 / criticalA 1) * criticalA 1 := (one_div_mul_cancel hA1_pos.ne').symm
        _ ≤ C_dec * criticalA 1 := mul_le_mul_of_nonneg_right (le_max_left _ _) hA1_pos.le
    · have hd1 : 1 ≤ supNorm z := hsup_pos_iff z hz
      rw [Nat.max_eq_left hd1]
      have hmin1 : 1 ≤ min (supNorm z) N := le_min hd1 hN_ge1'
      have hd_le_M : (supNorm z : ℝ) ≤ M_NR * ((min (supNorm z) N : ℕ) : ℝ) := by
        by_cases hleN : supNorm z ≤ N
        · rw [Nat.min_eq_left hleN]
          calc (supNorm z : ℝ) = 1 * (supNorm z : ℝ) := (one_mul _).symm
            _ ≤ M_NR * (supNorm z : ℝ) := mul_le_mul_of_nonneg_right hM_NR_ge1 (Nat.cast_nonneg _)
        · rw [Nat.min_eq_right (le_of_not_ge hleN)]
          exact (Nat.cast_le.mpr hd_le).trans hr_le_MN
      have hA_le := hA_comp M_NR hM_NR_ge1 (supNorm z) (min (supNorm z) N) hd1 hmin1 hd_le_M
      calc truncPair β 0 z ≤ plusPair β 0 z := htrunc_le_pair z
        _ ≤ C_p * criticalA (min (supNorm z) N) := (hpairβ z hz).2
        _ ≤ C_p * (K_NR * criticalA (supNorm z)) := mul_le_mul_of_nonneg_left hA_le hC_p.le
        _ = (C_p * K_NR) * criticalA (supNorm z) := by ring
        _ ≤ C_dec * criticalA (supNorm z) :=
            mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
              (h.critical.criticalA_pos _).le
  · -- Long-range: `r ≤ supDist x y`
    intro hr_le_d
    rw [htrans_xy, hd_eq]
    rw [hd_eq] at hr_le_d
    by_cases hfar_N : ⌊c₁ * (N : ℝ)⌋₊ ≤ supNorm z
    · have hgap_z := ((hGapβ hgood) z hfar_N).2
      have hA_N_le : criticalA N ≤ K_NR * criticalA r :=
        hA_comp M_NR hM_NR_ge1 r N hr_ge1 hN_ge1' hr_le_MN
      have hexp_le : Real.exp (-(c_gap * (supNorm z : ℝ) / (N : ℝ))) ≤
          Real.exp (-(c_dec * (supNorm z : ℝ) / R)) := by
        apply Real.exp_le_exp.mpr
        apply neg_le_neg
        dsimp [c_dec]
        rw [div_le_div_iff₀ hR_pos hN_pos]
        have h1 : c_NR * (N : ℝ) ≤ R := hNRβ.2.2.1
        have h2 : 0 ≤ c_gap * (supNorm z : ℝ) := by positivity
        calc (c_gap * c_NR * (supNorm z : ℝ)) * (N : ℝ)
            = (c_gap * (supNorm z : ℝ)) * (c_NR * (N : ℝ)) := by ring
          _ ≤ (c_gap * (supNorm z : ℝ)) * R := mul_le_mul_of_nonneg_left h1 h2
      have hC_ge : C_gap * K_NR ≤ C_dec :=
        (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      calc truncPair β 0 z
          ≤ C_gap * criticalA N * Real.exp (-(c_gap * (supNorm z : ℝ) / (N : ℝ))) := hgap_z
        _ ≤ C_gap * (K_NR * criticalA r) * Real.exp (-(c_dec * (supNorm z : ℝ) / R)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hA_N_le hC_gap.le) hexp_le
              (Real.exp_pos _).le (by positivity)
        _ = (C_gap * K_NR) * criticalA r * Real.exp (-(c_dec * (supNorm z : ℝ) / R)) := by ring
        _ ≤ C_dec * criticalA r * Real.exp (-(c_dec * (supNorm z : ℝ) / R)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hC_ge (h.critical.criticalA_pos r).le)
              (Real.exp_pos _).le
    · push Not at hfar_N
      have hz : z ≠ 0 := by
        intro h0; rw [h0, hsup0] at hr_le_d; omega
      have hd_le_c1N : (supNorm z : ℝ) ≤ (N : ℝ) := by
        have h1 : supNorm z ≤ ⌊c₁ * (N : ℝ)⌋₊ := le_of_lt hfar_N
        have h2 : (⌊c₁ * (N : ℝ)⌋₊ : ℝ) ≤ c₁ * (N : ℝ) := Nat.floor_le (by positivity)
        calc (supNorm z : ℝ) ≤ (⌊c₁ * (N : ℝ)⌋₊ : ℝ) := Nat.cast_le.mpr h1
          _ ≤ c₁ * (N : ℝ) := h2
          _ ≤ 1 * (N : ℝ) := mul_le_mul_of_nonneg_right hc₁1 hN_pos.le
          _ = (N : ℝ) := one_mul _
      have hd_div_R : (supNorm z : ℝ) / R ≤ 1 / c_NR := by
        rw [div_le_div_iff₀ hR_pos hc_NR, one_mul]
        calc (supNorm z : ℝ) * c_NR = c_NR * (supNorm z : ℝ) := mul_comm _ _
          _ ≤ c_NR * (N : ℝ) := mul_le_mul_of_nonneg_left hd_le_c1N hc_NR.le
          _ ≤ R := hNRβ.2.2.1
      have h1_le_exp : (1 : ℝ) ≤
          Real.exp (c_dec / c_NR) * Real.exp (-(c_dec * (supNorm z : ℝ) / R)) := by
        rw [← Real.exp_add, Real.one_le_exp_iff]
        have : c_dec * ((supNorm z : ℝ) / R) ≤ c_dec * (1 / c_NR) :=
          mul_le_mul_of_nonneg_left hd_div_R hc_dec.le
        have hrew1 : c_dec * ((supNorm z : ℝ) / R) = c_dec * (supNorm z : ℝ) / R :=
          (mul_div_assoc _ _ _).symm
        have hrew2 : c_dec * (1 / c_NR) = c_dec / c_NR := mul_one_div _ _
        linarith
      have hmin1 : 1 ≤ min (supNorm z) N := le_min (hr_ge1.trans hr_le_d) hN_ge1'
      have hr_le_Mmin : R ≤ M_NR * ((min (supNorm z) N : ℕ) : ℝ) := by
        by_cases hleN : supNorm z ≤ N
        · rw [Nat.min_eq_left hleN]
          calc R ≤ (supNorm z : ℝ) := Nat.cast_le.mpr hr_le_d
            _ = 1 * (supNorm z : ℝ) := (one_mul _).symm
            _ ≤ M_NR * (supNorm z : ℝ) := mul_le_mul_of_nonneg_right hM_NR_ge1 (Nat.cast_nonneg _)
        · rw [Nat.min_eq_right (le_of_not_ge hleN)]
          exact hr_le_MN
      have hA_le := hA_comp M_NR hM_NR_ge1 r (min (supNorm z) N) hr_ge1 hmin1 hr_le_Mmin
      have hC_ge : C_p * K_NR * Real.exp (c_dec / c_NR) ≤ C_dec :=
        (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      calc truncPair β 0 z ≤ plusPair β 0 z := htrunc_le_pair z
        _ ≤ C_p * criticalA (min (supNorm z) N) := (hpairβ z hz).2
        _ ≤ C_p * (K_NR * criticalA r) := mul_le_mul_of_nonneg_left hA_le hC_p.le
        _ = (C_p * K_NR * criticalA r) * 1 := by ring
        _ ≤ (C_p * K_NR * criticalA r) *
              (Real.exp (c_dec / c_NR) * Real.exp (-(c_dec * (supNorm z : ℝ) / R))) :=
            mul_le_mul_of_nonneg_left h1_le_exp (by positivity)
        _ = (C_p * K_NR * Real.exp (c_dec / c_NR)) * criticalA r *
              Real.exp (-(c_dec * (supNorm z : ℝ) / R)) := by ring
        _ ≤ C_dec * criticalA r * Real.exp (-(c_dec * (supNorm z : ℝ) / R)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hC_ge (h.critical.criticalA_pos r).le)
              (Real.exp_pos _).le

section FiniteGHSAndCoupling

/-- Derivative of `gibbsMean J (g₀ + t • h) F` with respect to `t` equals
`∑ z : V, h z * gibbsCov J (g₀ + t • h) F (fun σ => spin (σ z))`. -/
private theorem hasDerivAt_gibbsMean_line {V : Type*} [Fintype V] [DecidableEq V]
    (J : V → V → ℝ) (g₀ h : V → ℝ) (F : (V → Bool) → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => gibbsMean J (fun v => g₀ v + s * h v) F)
      (∑ z : V, h z * gibbsCov J (fun v => g₀ v + t * h v) F (fun σ => spin (σ z))) t := by
  let g_s : ℝ → V → ℝ := fun s v => g₀ v + s * h v
  let L : (V → Bool) → ℝ := fun σ => ∑ z : V, h z * spin (σ z)
  have hw_eq : ∀ (s : ℝ) (σ : V → Bool),
      weight J (g_s s) σ = weight J g₀ σ * Real.exp (s * L σ) := fun s σ => by
    rw [weight, weight, ← Real.exp_add]
    congr 1
    simp only [interaction, g_s, L, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    ring
  have hw_deriv : ∀ σ : V → Bool,
      HasDerivAt (fun s : ℝ => weight J (g_s s) σ) (weight J (g_s t) σ * L σ) t := fun σ => by
    have he : HasDerivAt (fun s : ℝ => weight J g₀ σ * Real.exp (s * L σ))
        (weight J g₀ σ * (Real.exp (t * L σ) * (1 * L σ))) t :=
      (((hasDerivAt_id t).mul_const (L σ)).exp).const_mul (weight J g₀ σ)
    have hcongr : (fun s : ℝ => weight J (g_s s) σ) =
        fun s : ℝ => weight J g₀ σ * Real.exp (s * L σ) := funext fun s => hw_eq s σ
    rw [hcongr]
    exact he.congr_deriv (by rw [hw_eq t σ]; ring)
  have hnum : HasDerivAt (fun s : ℝ => ∑ σ : V → Bool, weight J (g_s s) σ * F σ)
      (∑ σ : V → Bool, weight J (g_s t) σ * (F σ * L σ)) t := by
    refine (HasDerivAt.fun_sum fun σ _ => (hw_deriv σ).mul_const (F σ)).congr_deriv ?_
    exact Finset.sum_congr rfl fun σ _ => by ring
  have hden : HasDerivAt (fun s : ℝ => partitionFn J (g_s s))
      (∑ σ : V → Bool, weight J (g_s t) σ * L σ) t :=
    HasDerivAt.fun_sum fun σ _ => hw_deriv σ
  have hZ_ne : partitionFn J (g_s t) ≠ 0 := (partitionFn_pos J (g_s t)).ne'
  refine (hnum.div hden hZ_ne).congr_deriv ?_
  have hcov_L :
      ((∑ σ : V → Bool, weight J (g_s t) σ * (F σ * L σ)) * partitionFn J (g_s t) -
        (∑ σ : V → Bool, weight J (g_s t) σ * F σ) *
          (∑ σ : V → Bool, weight J (g_s t) σ * L σ)) / partitionFn J (g_s t) ^ 2 =
      gibbsCov J (g_s t) F L := by
    unfold gibbsCov gibbsMean
    field_simp [hZ_ne]
  rw [hcov_L]
  unfold gibbsCov gibbsMean
  dsimp only [L]
  have h1 : (∑ σ : V → Bool, weight J (g_s t) σ * (F σ * ∑ z : V, h z * spin (σ z))) /
      partitionFn J (g_s t) =
      ∑ z : V, h z * ((∑ σ : V → Bool, weight J (g_s t) σ * (F σ * spin (σ z))) /
        partitionFn J (g_s t)) := by
    simp_rw [Finset.mul_sum, Finset.sum_div]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Finset.sum_div, ← Finset.sum_div, ← mul_div_assoc, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun σ _ => by ring
  have h2 : ((∑ σ : V → Bool, weight J (g_s t) σ * F σ) / partitionFn J (g_s t)) *
      ((∑ σ : V → Bool, weight J (g_s t) σ * ∑ z : V, h z * spin (σ z)) /
        partitionFn J (g_s t)) =
      ∑ z : V, h z * (((∑ σ : V → Bool, weight J (g_s t) σ * F σ) / partitionFn J (g_s t)) *
        ((∑ σ : V → Bool, weight J (g_s t) σ * spin (σ z)) / partitionFn J (g_s t))) := by
    have hL : (∑ σ : V → Bool, weight J (g_s t) σ * ∑ z : V, h z * spin (σ z)) /
        partitionFn J (g_s t) =
        ∑ z : V, h z * ((∑ σ : V → Bool, weight J (g_s t) σ * spin (σ z)) /
          partitionFn J (g_s t)) := by
      simp_rw [Finset.mul_sum, Finset.sum_div]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← Finset.sum_div, ← Finset.sum_div, ← mul_div_assoc, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun σ _ => by ring
    rw [hL, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by ring
  rw [h1, h2, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun z _ => by ring

/-- **GHS spin-mean increment bound:**
For nonnegative couplings `J ≥ 0` and nonnegative fields `g₀ ≥ 0`, `h ≥ 0`,
`spinMean J (g₀ + h) x - spinMean J g₀ x ≤ ∑ y : V, h y * gibbsCov J g₀ (σ_x) (σ_y)`. -/
theorem ghs_spinMean_add_sub_le {V : Type*} [Fintype V] [DecidableEq V]
    (J : V → V → ℝ) (hJ0 : ∀ u v : V, 0 ≤ J u v)
    (g₀ h : V → ℝ) (hg₀ : ∀ v : V, 0 ≤ g₀ v) (hh : ∀ v : V, 0 ≤ h v) (x : V) :
    spinMean J (fun v => g₀ v + h v) x - spinMean J g₀ x ≤
      ∑ y : V, h y * gibbsCov J g₀ (fun σ => spin (σ x)) (fun σ => spin (σ y)) := by
  let g_s : ℝ → V → ℝ := fun s v => g₀ v + s * h v
  -- Step 1: For every `y : V`, `s ↦ gibbsCov J (g_s s) (σ_x) (σ_y)` is antitone on `[0, ∞)` by GHS.
  have hcov_anti : ∀ y : V, ∀ s : ℝ, 0 ≤ s →
      gibbsCov J (g_s s) (fun σ => spin (σ x)) (fun σ => spin (σ y)) ≤
        gibbsCov J g₀ (fun σ => spin (σ x)) (fun σ => spin (σ y)) := by
    intro y s hs
    let C_xy : ℝ → ℝ := fun t =>
      gibbsCov J (g_s t) (fun σ => spin (σ x)) (fun σ => spin (σ y))
    have hderiv_C : ∀ t : ℝ,
        HasDerivAt C_xy
          (∑ z : V, h z *
            (gibbsMean J (g_s t) (fun σ => spin (σ x) * spin (σ y) * spin (σ z))
              - gibbsMean J (g_s t) (fun σ => spin (σ x) * spin (σ y)) * spinMean J (g_s t) z
              - gibbsMean J (g_s t) (fun σ => spin (σ x) * spin (σ z)) * spinMean J (g_s t) y
              - gibbsMean J (g_s t) (fun σ => spin (σ y) * spin (σ z)) * spinMean J (g_s t) x
              + 2 * spinMean J (g_s t) x * spinMean J (g_s t) y * spinMean J (g_s t) z)) t := by
      intro t
      have hd_xy := hasDerivAt_gibbsMean_line J g₀ h (fun σ => spin (σ x) * spin (σ y)) t
      have hd_x := hasDerivAt_gibbsMean_line J g₀ h (fun σ => spin (σ x)) t
      have hd_y := hasDerivAt_gibbsMean_line J g₀ h (fun σ => spin (σ y)) t
      refine (hd_xy.sub (hd_x.mul hd_y)).congr_deriv ?_
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      unfold gibbsCov spinMean
      ring
    have hanti : AntitoneOn C_xy (Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (fun t _ => (hderiv_C t).continuousAt.continuousWithinAt)
        (fun t _ => (hderiv_C t).differentiableAt.differentiableWithinAt) fun t ht => ?_
      rw [interior_Ici] at ht
      rw [(hderiv_C t).deriv]
      refine Finset.sum_nonpos fun z _ =>
        mul_nonpos_of_nonneg_of_nonpos (hh z)
          (GHS.third_cumulant_nonpos J hJ0 (g_s t)
            (fun v => add_nonneg (hg₀ v) (mul_nonneg (le_of_lt ht) (hh v))) x y z)
    have hle := hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs) hs
    have h0 : g_s 0 = g₀ := by funext v; dsimp [g_s]; ring
    simpa [C_xy, h0] using hle
  -- Step 2: `s ↦ spinMean J (g_s s) x - s * ∑ y, h y * gibbsCov J g₀ (σ_x) (σ_y)` is antitone on `[0, ∞)`.
  set S₀ : ℝ := ∑ y : V, h y * gibbsCov J g₀ (fun σ => spin (σ x)) (fun σ => spin (σ y))
  let M_x : ℝ → ℝ := fun s => spinMean J (g_s s) x - s * S₀
  have hderiv_M : ∀ s : ℝ,
      HasDerivAt M_x
        ((∑ y : V, h y * gibbsCov J (g_s s) (fun σ => spin (σ x)) (fun σ => spin (σ y))) - S₀) s := by
    intro s
    have hd1 := hasDerivAt_gibbsMean_line J g₀ h (fun σ => spin (σ x)) s
    have hd2 : HasDerivAt (fun s : ℝ => s * S₀) S₀ s :=
      ((hasDerivAt_id s).mul_const S₀).congr_deriv (one_mul S₀)
    exact hd1.sub hd2
  have hanti_M : AntitoneOn M_x (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun s _ => (hderiv_M s).continuousAt.continuousWithinAt)
      (fun s _ => (hderiv_M s).differentiableAt.differentiableWithinAt) fun s hs => ?_
    rw [interior_Ici] at hs
    rw [(hderiv_M s).deriv]
    dsimp [S₀]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_nonpos fun y _ => ?_
    rw [← mul_sub]
    exact mul_nonpos_of_nonneg_of_nonpos (hh y) (sub_nonpos.mpr (hcov_anti y s (le_of_lt hs)))
  have h10 := hanti_M (mem_Ici.mpr le_rfl) (mem_Ici.mpr zero_le_one) zero_le_one
  have h0 : g_s 0 = g₀ := by funext v; dsimp [g_s]; ring
  have h1 : g_s 1 = fun v => g₀ v + h v := by funext v; dsimp [g_s]; ring
  dsimp [M_x] at h10
  rw [h0, h1, zero_mul, sub_zero, one_mul] at h10
  linarith

/-- **Finite-volume monotone Gibbs coupling (Strassen-free sequential FKG coupling):**
For any finite ferromagnetic Ising model `(V, J)` (`J` symmetric, `0 ≤ J`) and fields `g₁ ≤ g₂`,
there exists a probability distribution `π` on `(V → Bool) × (V → Bool)` supported on pairs
`σ₁ ≤ σ₂` (pointwise `false ≤ true`) with marginals `weight J g₁ / partitionFn J g₁` and
`weight J g₂ / partitionFn J g₂`. -/
private theorem exists_monotone_gibbs_coupling_aux :
    ∀ (n : ℕ) (V : Type) [Fintype V] [DecidableEq V],
      Fintype.card V = n →
      ∀ (J : V → V → ℝ), (∀ u v, J u v = J v u) → (∀ u v, 0 ≤ J u v) →
      ∀ (g₁ g₂ : V → ℝ), (∀ v, g₁ v ≤ g₂ v) →
      ∃ π : (V → Bool) × (V → Bool) → ℝ,
        (∀ p, 0 ≤ π p) ∧
        (∀ σ₁ σ₂, π (σ₁, σ₂) ≠ 0 → ∀ v : V, σ₁ v ≤ σ₂ v) ∧
        (∀ σ₁, ∑ σ₂ : V → Bool, π (σ₁, σ₂) = weight J g₁ σ₁ / partitionFn J g₁) ∧
        (∀ σ₂, ∑ σ₁ : V → Bool, π (σ₁, σ₂) = weight J g₂ σ₂ / partitionFn J g₂) := by
  intro n
  induction n with
  | zero =>
    intro V _ _ hn J _ _ g₁ g₂ _
    have hEmpty : IsEmpty V := ⟨fun v => by
      have hpos : 1 ≤ (Finset.univ : Finset V).card := Finset.card_pos.mpr ⟨v, Finset.mem_univ v⟩
      change 1 ≤ Fintype.card V at hpos; omega⟩
    have hSub : ∀ σ τ : V → Bool, σ = τ := fun σ τ => funext fun v => hEmpty.false v |>.elim
    refine ⟨fun _ => 1, fun _ => zero_le_one,
      fun _ _ _ v => (hEmpty.false v).elim,
      fun σ₁ => ?_, fun σ₂ => ?_⟩
    · rw [Finset.sum_eq_single σ₁ (fun τ _ hne => (hne (hSub τ σ₁)).elim)
        (fun h => (h (Finset.mem_univ σ₁)).elim)]
      have hZ : partitionFn J g₁ = weight J g₁ σ₁ :=
        Finset.sum_eq_single σ₁ (fun τ _ hne => (hne (hSub τ σ₁)).elim)
          (fun h => (h (Finset.mem_univ σ₁)).elim)
      rw [hZ, div_self (weight_pos J g₁ σ₁).ne']
    · rw [Finset.sum_eq_single σ₂ (fun τ _ hne => (hne (hSub τ σ₂)).elim)
        (fun h => (h (Finset.mem_univ σ₂)).elim)]
      have hZ : partitionFn J g₂ = weight J g₂ σ₂ :=
        Finset.sum_eq_single σ₂ (fun τ _ hne => (hne (hSub τ σ₂)).elim)
          (fun h => (h (Finset.mem_univ σ₂)).elim)
      rw [hZ, div_self (weight_pos J g₂ σ₂).ne']
  | succ m ih =>
    intro V _ _ hn J hJ_symm hJ0 g₁ g₂ hg
    have hNonempty : (Finset.univ : Finset V).Nonempty :=
      Finset.card_pos.mp (by change 0 < Fintype.card V; omega)
    let v₀ : V := hNonempty.choose
    let p : V → Prop := fun v => v ≠ v₀
    let V' := {v : V // p v}
    have hcard_V' : Fintype.card V' = m := by
      have heq : V' ≃ {v : V // v ∈ Finset.univ.erase v₀} :=
        { toFun := fun u => ⟨u.1, Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ u.1⟩⟩
          invFun := fun u => ⟨u.1, (Finset.mem_erase.mp u.2).1⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr heq, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ v₀)]
      change Fintype.card V - 1 = m
      omega
    let J' : V' → V' → ℝ := fun u w => J u.1 w.1
    let ηOfBool : Bool → ({v : V // ¬ p v} → Bool) := fun b _ => b
    let g_cond : (V → ℝ) → Bool → V' → ℝ := fun g b => inducedField p J g (ηOfBool b)
    let res : (V → Bool) → (V' → Bool) := fun σ u => σ u.1
    let glue : Bool → (V' → Bool) → (V → Bool) :=
      fun b ξ v => if hv : v ≠ v₀ then ξ ⟨v, hv⟩ else b
    have hglue_v₀ : ∀ b ξ, glue b ξ v₀ = b := fun b ξ => by simp [glue]
    have hglue_res : ∀ b ξ, res (glue b ξ) = ξ := fun b ξ => by
      funext u; dsimp [res, glue]; exact dif_pos u.2
    have hglue_id : ∀ σ : V → Bool, glue (σ v₀) (res σ) = σ := fun σ => by
      funext v; dsimp [glue, res]
      by_cases hv : v = v₀
      · subst hv; simp
      · exact dif_pos hv
    -- Factorization of `weight J g σ` into `outerWeight * weight J' (g_cond g (σ v₀)) (res σ)`.
    have hw_split : ∀ (g : V → ℝ) (σ : V → Bool),
        weight J g σ =
          outerWeight p J g (ηOfBool (σ v₀)) *
            weight J' (g_cond g (σ v₀)) (res σ) := fun g σ => by
      have hq := quadratic_split p J hJ_symm g (fun v => spin (σ v))
      have hη : (fun u : {v : V // ¬ p v} => σ u.1) = ηOfBool (σ v₀) := by
        funext u; dsimp [ηOfBool]; rw [not_not.mp u.2]
      have hq' : interaction J g σ =
          interaction J' (g_cond g (σ v₀)) (res σ) +
            ((1 / 2) * ∑ u : {v : V // ¬ p v}, ∑ v : {v : V // ¬ p v},
                J u.1 v.1 * (spin (ηOfBool (σ v₀) u) * spin (ηOfBool (σ v₀) v)) +
              ∑ u : {v : V // ¬ p v}, g u.1 * spin (ηOfBool (σ v₀) u)) := by
        unfold interaction
        dsimp [J', g_cond, inducedField, res]
        have hη_spin : ∀ u : {v : V // ¬ p v}, spin (σ u.1) = spin (ηOfBool (σ v₀) u) :=
          fun u => by rw [← hη]
        simp_rw [← hη_spin]
        exact hq
      rw [weight, hq', Real.exp_add, mul_comm]
      rfl
    -- Sum of `F σ` over `σ : V → Bool` splits into `b = true` and `b = false` via `glue b`.
    have hsum_by_v₀ : ∀ (F : (V → Bool) → ℝ),
        ∑ σ : V → Bool, F σ =
          (∑ ξ : V' → Bool, F (glue true ξ)) + (∑ ξ : V' → Bool, F (glue false ξ)) := fun F => by
      have hsplit_tf := Finset.sum_filter_add_sum_filter_not
        (Finset.univ : Finset (V → Bool)) (fun σ : V → Bool => σ v₀ = true) F
      rw [← hsplit_tf]
      congr 1
      · symm
        refine Finset.sum_bij (fun (ξ : V' → Bool) _ => glue true ξ) ?_ ?_ ?_ ?_
        · intro ξ _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hglue_v₀ true ξ⟩
        · intro ξ₁ _ ξ₂ _ h
          have := congrArg res h; rwa [hglue_res, hglue_res] at this
        · intro σ hσ
          have hb : σ v₀ = true := (Finset.mem_filter.mp hσ).2
          exact ⟨res σ, Finset.mem_univ _, by rw [← hb, hglue_id]⟩
        · intros; rfl
      · symm
        refine Finset.sum_bij (fun (ξ : V' → Bool) _ => glue false ξ) ?_ ?_ ?_ ?_
        · intro ξ _; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [hglue_v₀]; decide
        · intro ξ₁ _ ξ₂ _ h
          have := congrArg res h; rwa [hglue_res, hglue_res] at this
        · intro σ hσ
          have hb : ¬ (σ v₀ = true) := (Finset.mem_filter.mp hσ).2
          have hbf : σ v₀ = false := by cases h : σ v₀ <;> simp_all
          exact ⟨res σ, Finset.mem_univ _, by rw [← hbf, hglue_id]⟩
        · intros; rfl
    -- Marginal probability `probTrue g := P_{J, g}(σ v₀ = true)` and conditional normalization.
    let probAt : (V → ℝ) → Bool → ℝ := fun g b =>
      outerWeight p J g (ηOfBool b) * partitionFn J' (g_cond g b) / partitionFn J g
    have hprobAt_nn : ∀ g b, 0 ≤ probAt g b := fun g b =>
      div_nonneg (mul_nonneg (Real.exp_pos _).le (partitionFn_pos _ _).le) (partitionFn_pos _ _).le
    have hprobAt_sum : ∀ g, probAt g true + probAt g false = 1 := fun g => by
      dsimp [probAt]
      rw [← add_div, div_eq_one_iff_eq (partitionFn_pos J g).ne']
      symm
      unfold partitionFn
      rw [hsum_by_v₀ (weight J g)]
      congr 1
      · simp_rw [hw_split g (glue true _), hglue_v₀, hglue_res, ← Finset.mul_sum]
      · simp_rw [hw_split g (glue false _), hglue_v₀, hglue_res, ← Finset.mul_sum]
    have hprobAt_diff : ∀ g, probAt g true - probAt g false = spinMean J g v₀ := fun g => by
      dsimp [probAt]
      unfold spinMean gibbsMean
      rw [← sub_div]
      congr 1
      rw [hsum_by_v₀ (fun σ => weight J g σ * spin (σ v₀))]
      have ht : ∑ ξ : V' → Bool, weight J g (glue true ξ) * spin (glue true ξ v₀) =
          outerWeight p J g (ηOfBool true) * partitionFn J' (g_cond g true) := by
        simp_rw [hw_split g (glue true _), hglue_v₀, hglue_res, spin, ite_true, mul_one,
          ← Finset.mul_sum, partitionFn]
      have hf : ∑ ξ : V' → Bool, weight J g (glue false ξ) * spin (glue false ξ v₀) =
          -(outerWeight p J g (ηOfBool false) * partitionFn J' (g_cond g false)) := by
        simp_rw [hw_split g (glue false _), hglue_v₀, hglue_res, spin]
        have h1 : ∀ ξ : V' → Bool,
            outerWeight p J g (ηOfBool false) * weight J' (g_cond g false) ξ *
              (if false = true then (1 : ℝ) else -1) =
            -(outerWeight p J g (ηOfBool false) * weight J' (g_cond g false) ξ) := fun _ => by
          norm_num
        simp_rw [h1, Finset.sum_neg_distrib, ← Finset.mul_sum, partitionFn]
      rw [ht, hf]; ring
    have hw_prob : ∀ (g : V → ℝ) (σ : V → Bool),
        weight J g σ / partitionFn J g =
          probAt g (σ v₀) *
            (weight J' (g_cond g (σ v₀)) (res σ) / partitionFn J' (g_cond g (σ v₀))) :=
      fun g σ => by
        dsimp [probAt]
        have hZ' := (partitionFn_pos J' (g_cond g (σ v₀))).ne'
        rw [hw_split g σ]
        field_simp [hZ']
    set p₁ := probAt g₁ true
    set p₂ := probAt g₂ true
    have hp₁_nn : 0 ≤ p₁ := hprobAt_nn g₁ true
    have hp₂_le1 : p₂ ≤ 1 := by linarith [hprobAt_sum g₂, hprobAt_nn g₂ false]
    have hp₁_le_p₂ : p₁ ≤ p₂ := by
      have hmono := spinMean_mono J hJ0 hg v₀
      have h1 : 2 * p₁ - 1 = spinMean J g₁ v₀ := by
        linarith [hprobAt_sum g₁, hprobAt_diff g₁]
      have h2 : 2 * p₂ - 1 = spinMean J g₂ v₀ := by
        linarith [hprobAt_sum g₂, hprobAt_diff g₂]
      linarith
    have hg_cond_mono : ∀ {b₁ b₂ : Bool}, b₁ ≤ b₂ →
        ∀ u : V', g_cond g₁ b₁ u ≤ g_cond g₂ b₂ u := fun hb u => by
      dsimp [g_cond, inducedField, ηOfBool]
      exact add_le_add (hg u.1)
        (Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (spin_mono hb) (hJ0 _ _))
    have hJ'_symm : ∀ u w : V', J' u w = J' w u := fun u w => hJ_symm u.1 w.1
    have hJ'0 : ∀ u w : V', 0 ≤ J' u w := fun u w => hJ0 u.1 w.1
    obtain ⟨π_tt, hπ_tt0, hπ_tt_le, hπ_tt1, hπ_tt2⟩ :=
      ih V' hcard_V' J' hJ'_symm hJ'0 (g_cond g₁ true) (g_cond g₂ true)
        (hg_cond_mono le_rfl)
    obtain ⟨π_ft, hπ_ft0, hπ_ft_le, hπ_ft1, hπ_ft2⟩ :=
      ih V' hcard_V' J' hJ'_symm hJ'0 (g_cond g₁ false) (g_cond g₂ true)
        (hg_cond_mono (by decide : false ≤ true))
    obtain ⟨π_ff, hπ_ff0, hπ_ff_le, hπ_ff1, hπ_ff2⟩ :=
      ih V' hcard_V' J' hJ'_symm hJ'0 (g_cond g₁ false) (g_cond g₂ false)
        (hg_cond_mono le_rfl)
    let π : (V → Bool) × (V → Bool) → ℝ := fun ⟨σ₁, σ₂⟩ =>
      match σ₁ v₀, σ₂ v₀ with
      | true, true => p₁ * π_tt (res σ₁, res σ₂)
      | false, true => (p₂ - p₁) * π_ft (res σ₁, res σ₂)
      | false, false => (1 - p₂) * π_ff (res σ₁, res σ₂)
      | true, false => 0
    refine ⟨π, ?_, ?_, ?_, ?_⟩
    · intro ⟨σ₁, σ₂⟩
      dsimp [π]
      cases σ₁ v₀ <;> cases σ₂ v₀
      · exact mul_nonneg (by linarith) (hπ_ff0 _)
      · exact mul_nonneg (by linarith) (hπ_ft0 _)
      · exact le_rfl
      · exact mul_nonneg hp₁_nn (hπ_tt0 _)
    · intro σ₁ σ₂ hne v
      dsimp [π] at hne
      by_cases hv : v ≠ v₀
      · cases hb₁ : σ₁ v₀ <;> cases hb₂ : σ₂ v₀ <;> rw [hb₁, hb₂] at hne
        · exact hπ_ff_le _ _ (right_ne_zero_of_mul hne) ⟨v, hv⟩
        · exact hπ_ft_le _ _ (right_ne_zero_of_mul hne) ⟨v, hv⟩
        · exact (hne rfl).elim
        · exact hπ_tt_le _ _ (right_ne_zero_of_mul hne) ⟨v, hv⟩
      · rw [not_not.mp hv]
        cases hb₁ : σ₁ v₀ <;> cases hb₂ : σ₂ v₀ <;> simp_all
    · intro σ₁
      rw [hsum_by_v₀ (fun σ₂ => π (σ₁, σ₂)), hw_prob g₁ σ₁]
      cases hb₁ : σ₁ v₀
      · dsimp [π]
        simp_rw [hb₁, hglue_v₀, hglue_res]
        rw [← Finset.mul_sum, ← Finset.mul_sum, hπ_ft1 (res σ₁), hπ_ff1 (res σ₁)]
        have hp1f : probAt g₁ false = 1 - p₁ := by linarith [hprobAt_sum g₁]
        rw [hp1f]; ring
      · dsimp [π]
        simp_rw [hb₁, hglue_v₀, hglue_res, Finset.sum_const_zero, add_zero,
          ← Finset.mul_sum, hπ_tt1 (res σ₁)]
        rfl
    · intro σ₂
      rw [hsum_by_v₀ (fun σ₁ => π (σ₁, σ₂)), hw_prob g₂ σ₂]
      cases hb₂ : σ₂ v₀
      · dsimp [π]
        simp_rw [hb₂, hglue_v₀, hglue_res, Finset.sum_const_zero, zero_add,
          ← Finset.mul_sum, hπ_ff2 (res σ₂)]
        have hp2f : probAt g₂ false = 1 - p₂ := by linarith [hprobAt_sum g₂]
        rw [hp2f]
      · dsimp [π]
        simp_rw [hb₂, hglue_v₀, hglue_res, ← Finset.mul_sum, hπ_tt2 (res σ₂), hπ_ft2 (res σ₂)]
        ring

theorem exists_monotone_gibbs_coupling {V : Type} [Fintype V] [DecidableEq V]
    (J : V → V → ℝ) (hJ_symm : ∀ u v, J u v = J v u) (hJ0 : ∀ u v, 0 ≤ J u v)
    (g₁ g₂ : V → ℝ) (hg : ∀ v, g₁ v ≤ g₂ v) :
    ∃ π : (V → Bool) × (V → Bool) → ℝ,
      (∀ p, 0 ≤ π p) ∧
      (∀ σ₁ σ₂, π (σ₁, σ₂) ≠ 0 → ∀ v : V, σ₁ v ≤ σ₂ v) ∧
      (∀ σ₁, ∑ σ₂ : V → Bool, π (σ₁, σ₂) = weight J g₁ σ₁ / partitionFn J g₁) ∧
      (∀ σ₂, ∑ σ₁ : V → Bool, π (σ₁, σ₂) = weight J g₂ σ₂ / partitionFn J g₂) :=
  exists_monotone_gibbs_coupling_aux (Fintype.card V) V rfl J hJ_symm hJ0 g₁ g₂ hg

/-- Finite-box coupled measure on `(Site → Bool) × (Site → Bool)` induced by a coupling weight `π`
on `(Λ → Bool) × (Λ → Bool)`. -/
private noncomputable def coupledBoxMeasure (Λ : Finset Site)
    (π : (Λ → Bool) × (Λ → Bool) → ℝ) : Measure ((Site → Bool) × (Site → Bool)) :=
  ∑ p : (Λ → Bool) × (Λ → Bool),
    ENNReal.ofReal (π p) • Measure.dirac (extend Λ p.1, extend Λ p.2)

private theorem isProbabilityMeasure_coupledBoxMeasure (Λ : Finset Site)
    (π : (Λ → Bool) × (Λ → Bool) → ℝ) (hπ0 : ∀ p, 0 ≤ π p)
    (hsum1 : ∑ p : (Λ → Bool) × (Λ → Bool), π p = 1) :
    IsProbabilityMeasure (coupledBoxMeasure Λ π) := by
  refine ⟨?_⟩
  unfold coupledBoxMeasure
  rw [Measure.coe_finsetSum, Finset.sum_apply]
  have hterm : ∀ p : (Λ → Bool) × (Λ → Bool),
      (ENNReal.ofReal (π p) • Measure.dirac (extend Λ p.1, extend Λ p.2)) Set.univ =
        ENNReal.ofReal (π p) := fun p => by
    rw [Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
      Pi.one_apply, smul_eq_mul, mul_one]
  rw [Finset.sum_congr rfl fun p _ => hterm p, ← ENNReal.ofReal_sum_of_nonneg fun p _ => hπ0 p,
    hsum1, ENNReal.ofReal_one]

private theorem integral_coupledBoxMeasure (Λ : Finset Site)
    (π : (Λ → Bool) × (Λ → Bool) → ℝ) (hπ0 : ∀ p, 0 ≤ π p)
    (G : ((Site → Bool) × (Site → Bool)) → ℝ) :
    (∫ ω, G ω ∂coupledBoxMeasure Λ π) =
      ∑ p : (Λ → Bool) × (Λ → Bool), π p * G (extend Λ p.1, extend Λ p.2) := by
  unfold coupledBoxMeasure
  rw [integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hπ0 p), smul_eq_mul]
  · intro p _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

end FiniteGHSAndCoupling

theorem card_cube (k : ℕ) : (cube k).card = (2 * k + 1) ^ 3 := by
  unfold cube
  rw [Fintype.card_piFinset]
  simp [Int.card_Icc]
  omega

/-- Extracted algebraic & geometric shell-covariance bound for Step 2a (`P → Q`). -/
private theorem step2_P_to_Q_delta_bound
    {β L K R B₀ c_dec C_dec C_b : ℝ} {r : ℕ}
    (hR_eq : R = (r : ℝ))
    (hL1 : 1 ≤ L) (hLK : 4 * L ≤ K) (hR1 : 1 ≤ R)
    (hB₀_pos : 0 < B₀) (hc_dec : 0 < c_dec) (hC_dec : 0 < C_dec) (_hC_b : 0 < C_b)
    (hA_r_pos : 0 < criticalA r)
    (hS_pos : 0 < criticalScale R)
    (hS_hi : (criticalScale R)⁻¹ ≤ C_b / (R ^ 3 * √(criticalA r)))
    (hdec : ∀ x y : Site,
      0 ≤ truncPair β x y ∧
      (supDist x y ≤ r → truncPair β x y ≤ C_dec * criticalA (max (supDist x y) 1)) ∧
      (r ≤ supDist x y →
        truncPair β x y ≤ C_dec * criticalA r * Real.exp (-(c_dec * (supDist x y : ℝ) / R)))) :
    max ((criticalScale R)⁻¹ * B₀ *
      ∑ x ∈ cube ⌊L * R⌋₊, ∑ y ∈ cube ⌊2 * K * R⌋₊,
        shellField K R y * truncPair β x y) 0 ≤
      (3375 * C_b ^ 2 * C_dec * B₀ * L ^ 3 * (6 * (8 / c_dec) ^ 3)) *
        Real.exp (-((c_dec / 8) * K)) := by
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hK4 : 4 ≤ K := by linarith
  refine max_le ?_ (by positivity)
  unfold shellField
  have hterm_bd : ∀ x ∈ cube ⌊L * R⌋₊, ∀ y ∈ cube ⌊2 * K * R⌋₊,
      ((criticalScale R)⁻¹ * shellInd K (scaled R y)) * truncPair β x y ≤
        (criticalScale R)⁻¹ * (C_dec * criticalA r * Real.exp (-(c_dec * (K / 4)))) := by
    intro x hx y _
    by_cases hsh : K < ‖scaled R y‖ ∧ ‖scaled R y‖ ≤ 2 * K
    · have hsh1 : shellInd K (scaled R y) = 1 := by
        unfold shellInd; exact if_pos hsh
      rw [hsh1, mul_one]
      refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hS_pos).le
      have hx_norm : ‖scaled R x‖ ≤ 2 * L := by
        refine norm_space_le_sqrt3_mul_sup (scaled R x) (by linarith) fun j => ?_
        change |(x j : ℝ) / R| ≤ L
        rw [abs_div, abs_of_pos hR_pos, div_le_iff₀ hR_pos]
        rw [cube, Fintype.mem_piFinset] at hx
        have hxj := hx j; simp only [Finset.mem_Icc] at hxj
        have h1 : |x j| ≤ (⌊L * R⌋₊ : ℤ) := abs_le.mpr hxj
        have h2 : |(x j : ℝ)| ≤ (⌊L * R⌋₊ : ℝ) := by exact_mod_cast h1
        exact h2.trans (Nat.floor_le (by positivity))
      have hdiff_norm : K / 2 ≤ ‖scaled R y - scaled R x‖ := by
        have htri : ‖scaled R y‖ ≤ ‖scaled R x‖ + ‖scaled R y - scaled R x‖ := by
          simpa using norm_add_le (scaled R x) (scaled R y - scaled R x)
        linarith [hsh.1, hx_norm, hLK]
      have hdiff_sup : ‖scaled R y - scaled R x‖ ≤ 2 * ((supDist x y : ℝ) / R) := by
        refine norm_space_le_sqrt3_mul_sup _ (by positivity) fun j => ?_
        change |(y j : ℝ) / R - (x j : ℝ) / R| ≤ (supDist x y : ℝ) / R
        rw [← sub_div, abs_div, abs_of_pos hR_pos]
        refine div_le_div_of_nonneg_right ?_ hR_pos.le
        rw [abs_sub_comm]
        have h1 : ((x - y) j).natAbs ≤ supDist x y :=
          Finset.le_sup (f := fun k : Fin 3 => ((x - y) k).natAbs) (Finset.mem_univ j)
        have h2 : (((x - y) j).natAbs : ℝ) ≤ (supDist x y : ℝ) := Nat.cast_le.mpr h1
        have h3 : (((x - y) j).natAbs : ℝ) = |(x j : ℝ) - (y j : ℝ)| := by
          have hz : (((x - y) j).natAbs : ℤ) = |(x - y) j| := Int.natCast_natAbs _
          have hr : ((((x - y) j).natAbs : ℤ) : ℝ) = ((|(x - y) j| : ℤ) : ℝ) := by
            exact_mod_cast hz
          simpa only [Int.cast_natCast, Int.cast_abs, Pi.sub_apply, Int.cast_sub] using hr
        rwa [← h3]
      have hdist_ge : K / 4 ≤ (supDist x y : ℝ) / R := by linarith
      have hr_le_sup : r ≤ supDist x y := by
        have h1 : 1 ≤ (supDist x y : ℝ) / R := (by linarith : (1 : ℝ) ≤ K / 4).trans hdist_ge
        have h2 : R ≤ (supDist x y : ℝ) := (one_le_div hR_pos).mp h1
        rw [hR_eq] at h2
        exact Nat.cast_le.mp h2
      refine ((hdec x y).2.2 hr_le_sup).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
          (mul_nonneg hC_dec.le hA_r_pos.le))
      have : c_dec * (K / 4) ≤ c_dec * ((supDist x y : ℝ) / R) :=
        mul_le_mul_of_nonneg_left hdist_ge hc_dec.le
      linarith [show c_dec * ((supDist x y : ℝ) / R) = c_dec * (supDist x y : ℝ) / R from
        (mul_div_assoc _ _ _).symm]
    · have hsh0 : shellInd K (scaled R y) = 0 := by
        unfold shellInd; exact if_neg hsh
      rw [hsh0, mul_zero, zero_mul]
      positivity
  have hsum_bd : ∑ x ∈ cube ⌊L * R⌋₊, ∑ y ∈ cube ⌊2 * K * R⌋₊,
      ((criticalScale R)⁻¹ * shellInd K (scaled R y)) * truncPair β x y ≤
      ((cube ⌊L * R⌋₊).card : ℝ) * ((cube ⌊2 * K * R⌋₊).card : ℝ) *
        ((criticalScale R)⁻¹ * (C_dec * criticalA r * Real.exp (-(c_dec * (K / 4))))) := by
    calc ∑ x ∈ cube ⌊L * R⌋₊, ∑ y ∈ cube ⌊2 * K * R⌋₊,
          ((criticalScale R)⁻¹ * shellInd K (scaled R y)) * truncPair β x y
        ≤ ∑ _x ∈ cube ⌊L * R⌋₊, ∑ _y ∈ cube ⌊2 * K * R⌋₊,
            ((criticalScale R)⁻¹ * (C_dec * criticalA r * Real.exp (-(c_dec * (K / 4))))) :=
          Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => hterm_bd x hx y hy
      _ = ((cube ⌊L * R⌋₊).card : ℝ) * ((cube ⌊2 * K * R⌋₊).card : ℝ) *
            ((criticalScale R)⁻¹ * (C_dec * criticalA r * Real.exp (-(c_dec * (K / 4))))) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hcard_mL : ((cube ⌊L * R⌋₊).card : ℝ) ≤ 27 * L ^ 3 * R ^ 3 := by
    rw [card_cube]; push_cast
    have hmL_le : (⌊L * R⌋₊ : ℝ) ≤ L * R := Nat.floor_le (by positivity)
    have h1 : 2 * (⌊L * R⌋₊ : ℝ) + 1 ≤ 3 * L * R := by nlinarith
    calc (2 * (⌊L * R⌋₊ : ℝ) + 1) ^ 3 ≤ (3 * L * R) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
      _ = 27 * L ^ 3 * R ^ 3 := by ring
  have hcard_m2K : ((cube ⌊2 * K * R⌋₊).card : ℝ) ≤ 125 * K ^ 3 * R ^ 3 := by
    rw [card_cube]; push_cast
    have hm2K_le : (⌊2 * K * R⌋₊ : ℝ) ≤ 2 * K * R := Nat.floor_le (by positivity)
    have h1 : 2 * (⌊2 * K * R⌋₊ : ℝ) + 1 ≤ 5 * K * R := by nlinarith
    calc (2 * (⌊2 * K * R⌋₊ : ℝ) + 1) ^ 3 ≤ (5 * K * R) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
      _ = 125 * K ^ 3 * R ^ 3 := by ring
  have hK3_exp : K ^ 3 * Real.exp (-(c_dec * (K / 4))) ≤
      (6 * (8 / c_dec) ^ 3) * Real.exp (-((c_dec / 8) * K)) := by
    have hfac := Real.pow_div_factorial_le_exp (x := (c_dec / 8) * K) (by positivity) 3
    have hfac3 : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num
    rw [hfac3, div_le_iff₀ (by norm_num : (0 : ℝ) < 6)] at hfac
    have hK3 : K ^ 3 ≤ (6 * (8 / c_dec) ^ 3) * Real.exp ((c_dec / 8) * K) := by
      have hid : K ^ 3 = (8 / c_dec) ^ 3 * ((c_dec / 8) * K) ^ 3 := by
        field_simp [hc_dec.ne']
      rw [hid]
      calc (8 / c_dec) ^ 3 * ((c_dec / 8) * K) ^ 3
          ≤ (8 / c_dec) ^ 3 * (Real.exp ((c_dec / 8) * K) * 6) :=
            mul_le_mul_of_nonneg_left hfac (by positivity)
        _ = (6 * (8 / c_dec) ^ 3) * Real.exp ((c_dec / 8) * K) := by ring
    calc K ^ 3 * Real.exp (-(c_dec * (K / 4)))
        ≤ ((6 * (8 / c_dec) ^ 3) * Real.exp ((c_dec / 8) * K)) *
            Real.exp (-(c_dec * (K / 4))) :=
          mul_le_mul_of_nonneg_right hK3 (Real.exp_pos _).le
      _ = (6 * (8 / c_dec) ^ 3) *
            (Real.exp ((c_dec / 8) * K) * Real.exp (-(c_dec * (K / 4)))) := by ring
      _ = (6 * (8 / c_dec) ^ 3) * Real.exp (-((c_dec / 8) * K)) := by
          rw [← Real.exp_add]; congr 2; ring
  have hprod_cards : ((cube ⌊L * R⌋₊).card : ℝ) * ((cube ⌊2 * K * R⌋₊).card : ℝ) ≤
      (27 * L ^ 3 * R ^ 3) * (125 * K ^ 3 * R ^ 3) :=
    mul_le_mul hcard_mL hcard_m2K (Nat.cast_nonneg _) (by positivity)
  calc (criticalScale R)⁻¹ * B₀ *
        ∑ x ∈ cube ⌊L * R⌋₊, ∑ y ∈ cube ⌊2 * K * R⌋₊,
          ((criticalScale R)⁻¹ * shellInd K (scaled R y)) * truncPair β x y
      ≤ (criticalScale R)⁻¹ * B₀ *
          (((cube ⌊L * R⌋₊).card : ℝ) * ((cube ⌊2 * K * R⌋₊).card : ℝ) *
            ((criticalScale R)⁻¹ * (C_dec * criticalA r * Real.exp (-(c_dec * (K / 4)))))) :=
        mul_le_mul_of_nonneg_left hsum_bd (by positivity)
    _ = B₀ * ((criticalScale R)⁻¹ ^ 2 *
          (((cube ⌊L * R⌋₊).card : ℝ) * ((cube ⌊2 * K * R⌋₊).card : ℝ)) *
            (C_dec * criticalA r * Real.exp (-(c_dec * (K / 4))))) := by ring
    _ ≤ B₀ * ((C_b / (R ^ 3 * √(criticalA r))) ^ 2 *
          ((27 * L ^ 3 * R ^ 3) * (125 * K ^ 3 * R ^ 3)) *
            (C_dec * criticalA r * Real.exp (-(c_dec * (K / 4))))) := by
        refine mul_le_mul_of_nonneg_left ?_ hB₀_pos.le
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul (pow_le_pow_left₀ (inv_pos.mpr hS_pos).le hS_hi 2) hprod_cards
          (by positivity) (by positivity)
    _ = (3375 * C_b ^ 2 * C_dec * B₀ * L ^ 3) *
          (K ^ 3 * Real.exp (-(c_dec * (K / 4)))) := by
        have hsq_A : (√(criticalA r)) ^ 2 = criticalA r := Real.sq_sqrt hA_r_pos.le
        field_simp [hR_pos.ne', (Real.sqrt_pos.mpr hA_r_pos).ne']
        rw [hsq_A]; ring
    _ ≤ (3375 * C_b ^ 2 * C_dec * B₀ * L ^ 3) *
          ((6 * (8 / c_dec) ^ 3) * Real.exp (-((c_dec / 8) * K))) :=
        mul_le_mul_of_nonneg_left hK3_exp (by positivity)
    _ = (3375 * C_b ^ 2 * C_dec * B₀ * L ^ 3 * (6 * (8 / c_dec) ^ 3)) *
          Real.exp (-((c_dec / 8) * K)) := by ring

/-- **Theorem 3.1 Step 2a (`P → Q` comparison bound):**
At good temperatures `IsGoodTemp δ' β` (`δ' ∈ (0, 1/2]`), there exists `c_PQ > 0` (depending only on
`h`, `hGap`, and `δ'`) such that for every `1 ≤ L`, every `ℓ : ℕ`, and every `f : Fin ℓ → Space → ℝ`
with `∀ i, IsBallTest L (f i)`, there exists `C_{f, PQ} > 0` (independent of `K` and `β`) such that
eventually as `β ↓ β_c`, for ALL `K ≥ 4 * L` and `IsGoodTemp δ' β`:
`|(∫ smearBoundedProd R f ∂plusState β) - (∫ smearBoundedProd R f ∂tiltedPlusState β K R)| ≤ C_{f, PQ} * exp(-c_PQ * K)`. -/
theorem step2_P_to_Q_bound {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ)
    (hGap : ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 ∧
      ∀ (δ' : ℝ), 0 < δ' → δ' ≤ 1 / 2 →
        ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
          ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
            IsGoodTemp δ' β →
            ∀ x : Site, ⌊c₁ * (firstExcessScale β δ : ℝ)⌋₊ ≤ supNorm x →
              0 ≤ truncPair β 0 x ∧
              truncPair β 0 x ≤
                C * criticalA (firstExcessScale β δ) *
                  Real.exp (-(c * (supNorm x : ℝ) / (firstExcessScale β δ : ℝ))))
    {δ' : ℝ} (hδ'0 : 0 < δ') (hδ'1 : δ' ≤ 1 / 2) :
    ∃ c_PQ : ℝ, 0 < c_PQ ∧
      ∀ {L : ℝ} (_hL1 : 1 ≤ L) {ℓ : ℕ} (f : Fin ℓ → Space → ℝ)
        (_hf : ∀ i : Fin ℓ, IsBallTest L (f i)),
        ∃ C_f : ℝ, 0 < C_f ∧
          ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
            IsGoodTemp δ' β →
            let R : ℝ := (lengthScale β : ℝ)
            ∀ K : ℝ, 4 * L ≤ K →
              |(∫ σ, smearBoundedProd R f σ ∂(plusState β : Measure (Site → Bool))) -
               (∫ σ, smearBoundedProd R f σ ∂(tiltedPlusState β K R : Measure (Site → Bool)))| ≤
                C_f * Real.exp (-(c_PQ * K)) := by
  obtain ⟨c_dec, C_dec, hc_dec, hC_dec, hdec_ev⟩ :=
    truncPair_piecewise_at_good_temps h hGap hδ'0 hδ'1
  obtain ⟨C_e1, C_e2, hCe1, hCe2, hexp_ev⟩ := thm_3_1_step1_three_laws_exp_moments h
  obtain ⟨_, C_b, _, hC_b, hS_inv⟩ := exists_criticalScale_inv_bounds h.critical
  let c_PQ : ℝ := c_dec / 16
  have hc_PQ : 0 < c_PQ := by dsimp [c_PQ]; positivity
  refine ⟨c_PQ, hc_PQ, ?_⟩
  intro L hL1 ℓ f hf
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ_pos
  · -- Case `ℓ = 0`: `smearBoundedProd R f = 1` identically under both probability measures!
    refine ⟨1, zero_lt_one, ?_⟩
    filter_upwards with β _ _ K _
    have hprod1 : (smearBoundedProd (lengthScale β : ℝ) f) = fun _ => (1 : ℝ) := by
      funext σ; simp [smearBoundedProd]
    rw [hprod1, integral_const, probReal_univ, integral_const, probReal_univ, sub_self, abs_zero]
    positivity
  · -- Case `1 ≤ ℓ`: extract common uniform bound `B₀ ≥ 1` on `|f i x|`.
    choose Bf hBf using fun i : Fin ℓ => (hf i).1
    let B₀ : ℝ := max 1 (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hℓ_pos⟩⟩) Bf)
    have hB₀_ge1 : 1 ≤ B₀ := le_max_left _ _
    have hB₀_pos : 0 < B₀ := lt_of_lt_of_le zero_lt_one hB₀_ge1
    have hf_bdd : ∀ (i : Fin ℓ) (x : Space), |f i x| ≤ B₀ := fun i x =>
      (hBf i x).trans ((Finset.le_sup' Bf (Finset.mem_univ i)).trans (le_max_right _ _))
    have hf_supp : ∀ (i : Fin ℓ) (x : Space), L < ‖x‖ → f i x = 0 := fun i => (hf i).2.1
    let C_exp : ℝ := max (C_e1 * L ^ 3 * B₀) (C_e2 * (1 + L) ^ 8 * B₀ ^ 2)
    have hC_exp_nn : 0 ≤ C_exp := le_max_of_le_left (by positivity)
    let E_mom : ℝ := ((2 * ℓ).factorial : ℝ) * (2 * Real.exp (2 * C_exp))
    let M₀ : ℝ := max 1 (E_mom + 1)
    have hM₀_ge1 : 1 ≤ M₀ := le_max_left _ _
    have hM₀_pow : E_mom ≤ M₀ ^ (2 * ℓ) := by
      have h1 : E_mom ≤ M₀ := (lt_add_one E_mom).le.trans (le_max_right _ _)
      have h2l : 1 ≤ 2 * ℓ := by omega
      calc E_mom ≤ M₀ ^ 1 := by simpa using h1
        _ ≤ M₀ ^ (2 * ℓ) := pow_le_pow_right₀ hM₀_ge1 h2l
    let A_const : ℝ :=
      3375 * C_b ^ 2 * C_dec * B₀ * L ^ 3 * (6 * (8 / c_dec) ^ 3)
    have hA_pos : 0 < A_const := by dsimp [A_const]; positivity
    let C_f : ℝ := 2 * (ℓ : ℝ) * (M₀ + 1) ^ ℓ * √A_const + 1
    have hCf_pos : 0 < C_f := by dsimp [C_f]; positivity
    refine ⟨C_f, hCf_pos, ?_⟩
    have hR_ge1 : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, (1 : ℝ) ≤ (lengthScale β : ℝ) :=
      (lengthScale_tendsto_atTop h).eventually (eventually_ge_atTop 1)
    filter_upwards [self_mem_nhdsWithin, hdec_ev, hexp_ev, hR_ge1,
      h.upstream.plus_state_exists, h.upstream.plus_state_trans_inv] with
      β hβ_gt hdecβ hexpβ hR1 hplus_lim htrans_st hgood
    intro R K hLK
    have hβ_nn : 0 ≤ β := criticalCoupling_nonneg.trans (show criticalCoupling < β from hβ_gt).le
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
    have hK4 : 4 ≤ K := by linarith
    have hK_nn : 0 ≤ K := by linarith
    set r : ℕ := lengthScale β
    have hr_ge1 : 1 ≤ r := Nat.one_le_cast.mp hR1
    obtain ⟨hS_pos, _, _, hS_hi⟩ := hS_inv r hr_ge1
    have hdec := hdecβ hgood
    let m_L : ℕ := ⌊L * R⌋₊
    let m_2K : ℕ := ⌊2 * K * R⌋₊
    have hQ_lim : Tendsto (fun n : ℕ => plusBoxLaw β (cube n) (shellField K R))
        atTop (𝓝 (tiltedPlusState β K R)) :=
      tendsto_plusBoxLaw_tiltedPlusState hK_nn hR1 hplus_lim
    -- Product observables converge along `P_n → P` and `Q_n → Q`.
    obtain ⟨hprod_cont, M_pr, _, hprod_bdd⟩ :=
      continuous_and_bdd_smearBoundedProd (by linarith : 0 ≤ L) hR1 hf_supp
    have hprod_bdd_norm : ∀ σ : Site → Bool, ‖smearBoundedProd R f σ‖ ≤ M_pr := fun σ => by
      rw [Real.norm_eq_abs]; exact hprod_bdd σ
    have hP_prod_lim : Tendsto
        (fun n : ℕ => ∫ σ, smearBoundedProd R f σ ∂(plusBoxLaw β (cube n) 0 : Measure _))
        atTop (𝓝 (∫ σ, smearBoundedProd R f σ ∂(plusState β : Measure _))) :=
      ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hplus_lim
        (BoundedContinuousFunction.ofNormedAddCommGroup _ hprod_cont M_pr hprod_bdd_norm)
    have hQ_prod_lim : Tendsto
        (fun n : ℕ => ∫ σ, smearBoundedProd R f σ ∂(plusBoxLaw β (cube n) (shellField K R) : Measure _))
        atTop (𝓝 (∫ σ, smearBoundedProd R f σ ∂(tiltedPlusState β K R : Measure _))) :=
      ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hQ_lim
        (BoundedContinuousFunction.ofNormedAddCommGroup _ hprod_cont M_pr hprod_bdd_norm)
    -- Eventual `(2 * ℓ)`-moment bounds `≤ (M₀ + 1) ^ (2 * ℓ)` on `P_n` and `Q_n` for all `i : Fin ℓ`.
    have hPQ_mom_ev : ∀ᶠ n : ℕ in atTop, ∀ i : Fin ℓ,
        (∫ σ, |smearBounded R (f i) σ| ^ (2 * ℓ)
          ∂(plusBoxLaw β (cube n) 0 : Measure _)) ≤ (M₀ + 1) ^ (2 * ℓ) ∧
        (∫ σ, |smearBounded R (f i) σ| ^ (2 * ℓ)
          ∂(plusBoxLaw β (cube n) (shellField K R) : Measure _)) ≤ (M₀ + 1) ^ (2 * ℓ) := by
      rw [eventually_all]
      intro i
      obtain ⟨hc_i, M_i, _, hb_i⟩ :=
        continuous_and_bdd_smearBounded (by linarith : 0 ≤ L) hR1 (hf_supp i)
      have hexp_pos_i := hexpβ L K B₀ (f i) hL1 hLK hB₀_pos.le (hf_bdd i) (hf_supp i) 1
      have hexp_neg_i := hexpβ L K B₀ (f i) hL1 hLK hB₀_pos.le (hf_bdd i) (hf_supp i) (-1)
      have h2C : C_exp * (|(1 : ℝ)| + (1 : ℝ) ^ 2) = 2 * C_exp := by norm_num; ring
      have h2Cn : C_exp * (|(-1 : ℝ)| + (-1 : ℝ) ^ 2) = 2 * C_exp := by norm_num; ring
      rw [h2C] at hexp_pos_i
      rw [h2Cn] at hexp_neg_i
      have hP_i : (∫ σ, |smearBounded R (f i) σ| ^ (2 * ℓ) ∂(plusState β : Measure _)) ≤
          M₀ ^ (2 * ℓ) :=
        (even_moment_le_of_exp_bound (plusState β : Measure _) hc_i hb_i
          hexp_pos_i.1 hexp_neg_i.1 ℓ).trans hM₀_pow
      have hQ_i : (∫ σ, |smearBounded R (f i) σ| ^ (2 * ℓ) ∂(tiltedPlusState β K R : Measure _)) ≤
          M₀ ^ (2 * ℓ) :=
        (even_moment_le_of_exp_bound (tiltedPlusState β K R : Measure _) hc_i hb_i
          hexp_pos_i.2.1 hexp_neg_i.2.1 ℓ).trans hM₀_pow
      have hpow_strict : M₀ ^ (2 * ℓ) < (M₀ + 1) ^ (2 * ℓ) :=
        pow_lt_pow_left₀ (lt_add_one M₀) (by positivity) (by omega)
      have hpow_cont : Continuous fun σ : Site → Bool => |smearBounded R (f i) σ| ^ (2 * ℓ) :=
        (continuous_abs.comp hc_i).pow (2 * ℓ)
      have hpow_bdd : ∀ σ : Site → Bool, ‖|smearBounded R (f i) σ| ^ (2 * ℓ)‖ ≤ M_i ^ (2 * ℓ) :=
        fun σ => by
          rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hb_i σ) _
      let bcf_pow := BoundedContinuousFunction.ofNormedAddCommGroup _ hpow_cont (M_i ^ (2 * ℓ)) hpow_bdd
      have hlimP := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hplus_lim bcf_pow
      have hlimQ := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hQ_lim bcf_pow
      filter_upwards [hlimP.eventually (eventually_lt_nhds (lt_of_le_of_lt hP_i hpow_strict)),
        hlimQ.eventually (eventually_lt_nhds (lt_of_le_of_lt hQ_i hpow_strict))] with n hnP hnQ
      exact ⟨le_of_lt hnP, le_of_lt hnQ⟩
    -- Sequence of finite-box covariance sums `δ_seq n → δ_lim`.
    let cov_n : ℕ → Site → Site → ℝ := fun n x y =>
      (∫ σ : Site → Bool, spin (σ x) * spin (σ y) ∂(plusBoxLaw β (cube n) 0 : Measure (Site → Bool))) -
      (∫ σ : Site → Bool, spin (σ x) ∂(plusBoxLaw β (cube n) 0 : Measure (Site → Bool))) *
      (∫ σ : Site → Bool, spin (σ y) ∂(plusBoxLaw β (cube n) 0 : Measure (Site → Bool)))
    let δ_seq : ℕ → ℝ := fun n =>
      (criticalScale R)⁻¹ * B₀ *
        ∑ x ∈ cube m_L, ∑ y ∈ cube m_2K, shellField K R y * cov_n n x y
    let δ_lim : ℝ :=
      (criticalScale R)⁻¹ * B₀ *
        ∑ x ∈ cube m_L, ∑ y ∈ cube m_2K, shellField K R y * truncPair β x y
    have hδ_lim : Tendsto δ_seq atTop (𝓝 δ_lim) := by
      dsimp only [δ_seq, δ_lim]
      refine (tendsto_finsetSum (cube m_L) fun x _ =>
        tendsto_finsetSum (cube m_2K) fun y _ => ?_).const_mul _
      have hc_s : ∀ z : Site, Continuous fun σ : Site → Bool => spin (σ z) := fun z =>
        (continuous_of_discreteTopology (f := spin)).comp (continuous_apply z)
      have hb_s : ∀ (z : Site) (σ : Site → Bool), ‖spin (σ z)‖ ≤ 1 := fun z σ => by
        rw [Real.norm_eq_abs]; cases σ z <;> norm_num [spin]
      have hb_xy : ∀ σ : Site → Bool, ‖spin (σ x) * spin (σ y)‖ ≤ 1 := fun σ => by
        rw [Real.norm_eq_abs]; cases σ x <;> cases σ y <;> norm_num [spin]
      have hxy := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hplus_lim
        (BoundedContinuousFunction.ofNormedAddCommGroup _ ((hc_s x).mul (hc_s y)) 1 hb_xy)
      have hx := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hplus_lim
        (BoundedContinuousFunction.ofNormedAddCommGroup _ (hc_s x) 1 (hb_s x))
      have hy := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hplus_lim
        (BoundedContinuousFunction.ofNormedAddCommGroup _ (hc_s y) 1 (hb_s y))
      have hcov_tend : Tendsto (fun n : ℕ => cov_n n x y) atTop (𝓝 (truncPair β x y)) := by
        have htarget : truncPair β x y =
            (∫ σ : Site → Bool, spin (σ x) * spin (σ y) ∂(plusState β : Measure _)) -
            (∫ σ : Site → Bool, spin (σ x) ∂(plusState β : Measure _)) *
            (∫ σ : Site → Bool, spin (σ y) ∂(plusState β : Measure _)) := by
          rw [integral_spin_plusState_eq_spontMag htrans_st x,
              integral_spin_plusState_eq_spontMag htrans_st y, ← sq]
          rfl
        rw [htarget]
        exact hxy.sub (hx.mul hy)
      exact hcov_tend.const_mul _
    -- Finite-box monotone coupling + GHS + `sec3_step2_product_interp` for every large `n`.
    have hn_interp : ∀ᶠ n : ℕ in atTop,
        |(∫ σ, smearBoundedProd R f σ ∂(plusBoxLaw β (cube n) 0 : Measure _)) -
         (∫ σ, smearBoundedProd R f σ ∂(plusBoxLaw β (cube n) (shellField K R) : Measure _))| ≤
          2 * (ℓ : ℝ) * (M₀ + 1) ^ ℓ * √(max (δ_seq n) 0) := by
      filter_upwards [eventually_ge_atTop (max m_L m_2K + 3), hPQ_mom_ev] with n hn hmom_n
      have hsub_mL : cube m_L ⊆ cube n := by
        intro z hz; rw [cube, Fintype.mem_piFinset] at hz ⊢
        intro i; have := hz i; simp only [Finset.mem_Icc] at this ⊢; omega
      have hsub_m2K : cube m_2K ⊆ cube n := by
        intro z hz; rw [cube, Fintype.mem_piFinset] at hz ⊢
        intro i; have := hz i; simp only [Finset.mem_Icc] at this ⊢; omega
      let J_n : cube n → cube n → ℝ := fun u v => coupling β u.1 v.1
      let g₁ : cube n → ℝ := fun u => 0 + boundaryField β (cube n) (fun _ => 1) u.1
      let h_sh : cube n → ℝ := fun u => shellField K R u.1
      let g₂ : cube n → ℝ := fun u => g₁ u + h_sh u
      have hJ_symm : ∀ u v : cube n, J_n u v = J_n v u := fun u v => by
        dsimp [J_n, coupling]
        have : Adjacent u.1 v.1 ↔ Adjacent v.1 u.1 := by
          unfold Adjacent; exact Eq.congr (Finset.sum_congr rfl fun i _ => abs_sub_comm _ _) rfl
        simp [this]
      have hJ0 : ∀ u v : cube n, 0 ≤ J_n u v := fun u v => by
        dsimp [J_n, coupling]; split_ifs; exact hβ_nn; exact le_rfl
      have hg₁0 : ∀ u : cube n, 0 ≤ g₁ u := fun u => by
        dsimp [g₁, boundaryField]; rw [zero_add]
        exact mul_nonneg hβ_nn (Finset.sum_nonneg fun _ _ => zero_le_one)
      have hh0 : ∀ u : cube n, 0 ≤ h_sh u := fun u =>
        mul_nonneg (inv_pos.mpr hS_pos).le (shellInd_nonneg K _)
      obtain ⟨π, hπ0, hπ_le, hπ1, hπ2⟩ :=
        exists_monotone_gibbs_coupling J_n hJ_symm hJ0 g₁ g₂ fun u => by
          dsimp [g₂]; linarith [hh0 u]
      have hπ_sum1 : ∑ p : (cube n → Bool) × (cube n → Bool), π p = 1 := by
        rw [Fintype.sum_prod_type]
        simp_rw [hπ1, ← Finset.sum_div]
        exact div_self (partitionFn_pos J_n g₁).ne'
      let μ_c := coupledBoxMeasure (cube n) π
      have : IsProbabilityMeasure μ_c :=
        isProbabilityMeasure_coupledBoxMeasure (cube n) π hπ0 hπ_sum1
      -- Marginals of `μ_c` match `P_n` and `Q_n`!
      have hmarg1 : ∀ G : (Site → Bool) → ℝ,
          (∫ ω, G ω.1 ∂μ_c) = ∫ σ, G σ ∂(plusBoxLaw β (cube n) 0 : Measure _) := fun G => by
        dsimp only [μ_c]
        rw [integral_coupledBoxMeasure (cube n) π hπ0, Fintype.sum_prod_type]
        simp_rw [← Finset.sum_mul, hπ1, div_mul_eq_mul_div, plusBoxLaw, boxLaw, integral_couplingLaw]
        unfold gibbsMean
        rw [← Finset.sum_div]
        rfl
      have hmarg2 : ∀ G : (Site → Bool) → ℝ,
          (∫ ω, G ω.2 ∂μ_c) =
            ∫ σ, G σ ∂(plusBoxLaw β (cube n) (shellField K R) : Measure _) := fun G => by
        dsimp only [μ_c]
        rw [integral_coupledBoxMeasure (cube n) π hπ0, Fintype.sum_prod_type_right]
        simp_rw [← Finset.sum_mul, hπ2, div_mul_eq_mul_div, plusBoxLaw, boxLaw, integral_couplingLaw]
        have hg₂_eq : (fun u : cube n => shellField K R u.1 + boundaryField β (cube n) (fun _ => 1) u.1) =
            g₂ := by funext u; dsimp [g₂, g₁, h_sh]; ring
        rw [hg₂_eq]
        unfold gibbsMean
        rw [← Finset.sum_div]
      let X : Fin ℓ → ((Site → Bool) × (Site → Bool)) → ℝ :=
        fun i ω => smearBounded R (f i) ω.1
      let Y : Fin ℓ → ((Site → Bool) × (Site → Bool)) → ℝ :=
        fun i ω => smearBounded R (f i) ω.2
      have hX_meas : ∀ i, Measurable (X i) := fun i =>
        ((continuous_and_bdd_smearBounded (by linarith : 0 ≤ L) hR1 (hf_supp i)).1.comp
          continuous_fst).measurable
      have hY_meas : ∀ i, Measurable (Y i) := fun i =>
        ((continuous_and_bdd_smearBounded (by linarith : 0 ≤ L) hR1 (hf_supp i)).1.comp
          continuous_snd).measurable
      have hX_bdd : ∀ i, ∃ B, ∀ ω, |X i ω| ≤ B := fun i => by
        obtain ⟨_, B, _, hB⟩ := continuous_and_bdd_smearBounded (by linarith : 0 ≤ L) hR1 (hf_supp i)
        exact ⟨B, fun ω => hB ω.1⟩
      have hY_bdd : ∀ i, ∃ B, ∀ ω, |Y i ω| ≤ B := fun i => by
        obtain ⟨_, B, _, hB⟩ := continuous_and_bdd_smearBounded (by linarith : 0 ≤ L) hR1 (hf_supp i)
        exact ⟨B, fun ω => hB ω.2⟩
      -- L¹ bound `∫ |X i - Y i| ∂μ_c ≤ max (δ_seq n) 0` via monotone coupling + GHS!
      have hL1 : ∀ i : Fin ℓ, ∫ ω, |X i ω - Y i ω| ∂μ_c ≤ max (δ_seq n) 0 := by
        intro i
        refine (le_trans ?_ (le_max_left (δ_seq n) 0))
        rw [integral_coupledBoxMeasure (cube n) π hπ0]
        have hpt : ∀ p : (cube n → Bool) × (cube n → Bool),
            π p * |X i (extend (cube n) p.1, extend (cube n) p.2) -
                   Y i (extend (cube n) p.1, extend (cube n) p.2)| ≤
              π p * ((criticalScale R)⁻¹ * B₀ *
                ∑ x ∈ cube m_L, (spin (extend (cube n) p.2 x) - spin (extend (cube n) p.1 x))) := by
          intro p
          by_cases hp : π p = 0
          · simp [hp]
          · refine mul_le_mul_of_nonneg_left ?_ (hπ0 p)
            have hord := hπ_le p.1 p.2 hp
            dsimp only [X, Y]
            rw [smearBounded_eq_finset_sum (by linarith : 0 ≤ L) hR1 (hf_supp i) Finset.Subset.rfl,
                smearBounded_eq_finset_sum (by linarith : 0 ≤ L) hR1 (hf_supp i) Finset.Subset.rfl,
                ← mul_sub, abs_mul, abs_inv, abs_of_pos hS_pos, ← Finset.sum_sub_distrib,
                mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hS_pos).le
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun x hx => ?_
            have hdiff_eq : f i (scaled R x) * spin (extend (cube n) p.1 x) -
                f i (scaled R x) * spin (extend (cube n) p.2 x) =
                -(f i (scaled R x) * (spin (extend (cube n) p.2 x) - spin (extend (cube n) p.1 x))) := by
              ring
            have hsp_nn : 0 ≤ spin (extend (cube n) p.2 x) - spin (extend (cube n) p.1 x) := by
              simp only [extend, hsub_mL hx, dite_true]
              exact sub_nonneg.mpr (spin_mono (hord ⟨x, hsub_mL hx⟩))
            rw [hdiff_eq, abs_neg, abs_mul, abs_of_nonneg hsp_nn]
            exact mul_le_mul_of_nonneg_right (hf_bdd i _) hsp_nn
        refine (Finset.sum_le_sum fun p _ => hpt p).trans ?_
        have hlin : ∑ p : (cube n → Bool) × (cube n → Bool),
            π p * ((criticalScale R)⁻¹ * B₀ *
              ∑ x ∈ cube m_L, (spin (extend (cube n) p.2 x) - spin (extend (cube n) p.1 x))) =
            (criticalScale R)⁻¹ * B₀ *
              ∑ x ∈ cube m_L,
                ((∫ ω, spin (ω.2 x) ∂μ_c) - (∫ ω, spin (ω.1 x) ∂μ_c)) := by
          dsimp only [μ_c]
          simp_rw [integral_coupledBoxMeasure (cube n) π hπ0]
          rw [Finset.mul_sum]
          have h1 : ∀ p : (cube n → Bool) × (cube n → Bool),
              π p * ((criticalScale R)⁻¹ * B₀ *
                ∑ x ∈ cube m_L, (spin (extend (cube n) p.2 x) - spin (extend (cube n) p.1 x))) =
              ∑ x ∈ cube m_L,
                π p * (criticalScale R)⁻¹ * B₀ *
                  (spin (extend (cube n) p.2 x) - spin (extend (cube n) p.1 x)) := fun p => by
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun x _ => by ring
          simp_rw [h1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun p _ => by ring
        rw [hlin]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x hx => ?_) (by positivity)
        rw [hmarg2 (fun σ => spin (σ x)), hmarg1 (fun σ => spin (σ x))]
        rw [plusBoxLaw, boxLaw, integral_couplingLaw, plusBoxLaw, boxLaw, integral_couplingLaw]
        have hg₁_eq : (fun u : cube n => (0 : Site → ℝ) u.1 + boundaryField β (cube n) (fun _ => 1) u.1) =
            g₁ := rfl
        have hg₂_eq : (fun u : cube n => shellField K R u.1 + boundaryField β (cube n) (fun _ => 1) u.1) =
            g₂ := by funext u; dsimp [g₂, g₁, h_sh]; ring
        change gibbsMean J_n (fun u : cube n => shellField K R u.1 + boundaryField β (cube n) (fun _ => 1) u.1)
            (fun τ => spin (extend (cube n) τ x)) -
          gibbsMean J_n g₁ (fun τ => spin (extend (cube n) τ x)) ≤ _
        rw [hg₂_eq]
        have hex_x : ∀ K_mean : ((cube n → Bool) → ℝ) → ℝ,
            K_mean (fun τ => spin (extend (cube n) τ x)) =
              K_mean (fun τ => spin (τ ⟨x, hsub_mL hx⟩)) :=
          fun K_mean => congrArg K_mean (funext fun τ => by simp [extend, hsub_mL hx])
        rw [hex_x (gibbsMean J_n g₂), hex_x (gibbsMean J_n g₁)]
        change spinMean J_n g₂ ⟨x, hsub_mL hx⟩ - spinMean J_n g₁ ⟨x, hsub_mL hx⟩ ≤
          ∑ y ∈ cube m_2K, shellField K R y * cov_n n x y
        refine (ghs_spinMean_add_sub_le J_n hJ0 g₁ h_sh hg₁0 hh0 ⟨x, hsub_mL hx⟩).trans ?_
        apply le_of_eq
        -- `h_sh y` vanishes outside `cube m_2K`!
        have hh_supp : ∀ u : cube n, u.1 ∉ cube m_2K → h_sh u = 0 := fun u hu => by
          dsimp [h_sh, shellField]
          rw [apply_scaled_eq_zero_of_notMem_cube (by linarith : 0 ≤ 2 * K) hR1
            (fun _ hx' => shellInd_eq_zero_of_gt hx') hu, mul_zero]
        have hsum_eq : ∑ u : cube n,
            h_sh u * gibbsCov J_n g₁ (fun σ => spin (σ ⟨x, hsub_mL hx⟩)) (fun σ => spin (σ u)) =
            ∑ u : cube n,
              if u.1 ∈ cube m_2K then
                h_sh u * gibbsCov J_n g₁ (fun σ => spin (σ ⟨x, hsub_mL hx⟩)) (fun σ => spin (σ u))
              else 0 :=
          Finset.sum_congr rfl fun u _ => by
            by_cases hu : u.1 ∈ cube m_2K
            · rw [if_pos hu]
            · rw [if_neg hu, hh_supp u hu, zero_mul]
        rw [hsum_eq]
        refine sum_cube_subtype_ite hsub_m2K _ _ fun u hu => ?_
        dsimp [h_sh, cov_n]
        congr 1
        simp_rw [plusBoxLaw, boxLaw, integral_couplingLaw]
        unfold gibbsCov
        have h1 : gibbsMean J_n g₁ (fun τ => spin (extend (cube n) τ x) * spin (extend (cube n) τ u.1)) =
            gibbsMean J_n g₁ (fun σ => spin (σ ⟨x, hsub_mL hx⟩) * spin (σ u)) :=
          congrArg (gibbsMean J_n g₁) (funext fun τ => by simp [extend, hsub_mL hx, u.2])
        have h2 : gibbsMean J_n g₁ (fun τ => spin (extend (cube n) τ x)) =
            gibbsMean J_n g₁ (fun σ => spin (σ ⟨x, hsub_mL hx⟩)) :=
          congrArg (gibbsMean J_n g₁) (funext fun τ => by simp [extend, hsub_mL hx])
        have h3 : gibbsMean J_n g₁ (fun τ => spin (extend (cube n) τ u.1)) =
            gibbsMean J_n g₁ (fun σ => spin (σ u)) :=
          congrArg (gibbsMean J_n g₁) (funext fun τ => by simp [extend, u.2])
        change (gibbsMean J_n g₁ (fun σ => spin (σ ⟨x, hsub_mL hx⟩) * spin (σ u)) -
            gibbsMean J_n g₁ (fun σ => spin (σ ⟨x, hsub_mL hx⟩)) *
              gibbsMean J_n g₁ (fun σ => spin (σ u))) =
          (gibbsMean J_n g₁ (fun τ => spin (extend (cube n) τ x) * spin (extend (cube n) τ u.1)) -
            gibbsMean J_n g₁ (fun τ => spin (extend (cube n) τ x)) *
              gibbsMean J_n g₁ (fun τ => spin (extend (cube n) τ u.1)))
        rw [h1, h2, h3]
      have hX_mom : ∀ i, ∫ ω, |X i ω| ^ (2 * ℓ) ∂μ_c ≤ (M₀ + 1) ^ (2 * ℓ) := fun i => by
        dsimp [X]; rw [hmarg1 (fun σ => |smearBounded R (f i) σ| ^ (2 * ℓ))]
        exact (hmom_n i).1
      have hY_mom : ∀ i, ∫ ω, |Y i ω| ^ (2 * ℓ) ∂μ_c ≤ (M₀ + 1) ^ (2 * ℓ) := fun i => by
        dsimp [Y]; rw [hmarg2 (fun σ => |smearBounded R (f i) σ| ^ (2 * ℓ))]
        exact (hmom_n i).2
      have hinterp := Sec3ThreeLawsCore.sec3_step2_product_interp hℓ_pos X Y
        (by linarith : 1 ≤ M₀ + 1) (le_max_right (δ_seq n) 0)
        hX_meas hY_meas hX_bdd hY_bdd hL1 hX_mom hY_mom
      have hX_prod : (∫ ω, ∏ i : Fin ℓ, X i ω ∂μ_c) =
          ∫ σ, smearBoundedProd R f σ ∂(plusBoxLaw β (cube n) 0 : Measure _) :=
        hmarg1 (smearBoundedProd R f)
      have hY_prod : (∫ ω, ∏ i : Fin ℓ, Y i ω ∂μ_c) =
          ∫ σ, smearBoundedProd R f σ ∂(plusBoxLaw β (cube n) (shellField K R) : Measure _) :=
        hmarg2 (smearBoundedProd R f)
      rwa [hX_prod, hY_prod] at hinterp
    -- Pass `n → ∞`!
    have hlhs_lim : Tendsto
        (fun n : ℕ =>
          |(∫ σ, smearBoundedProd R f σ ∂(plusBoxLaw β (cube n) 0 : Measure _)) -
           (∫ σ, smearBoundedProd R f σ ∂(plusBoxLaw β (cube n) (shellField K R) : Measure _))|)
        atTop
        (𝓝 |(∫ σ, smearBoundedProd R f σ ∂(plusState β : Measure _)) -
            (∫ σ, smearBoundedProd R f σ ∂(tiltedPlusState β K R : Measure _))|) :=
      (hP_prod_lim.sub hQ_prod_lim).abs
    have hrhs_lim : Tendsto
        (fun n : ℕ => 2 * (ℓ : ℝ) * (M₀ + 1) ^ ℓ * √(max (δ_seq n) 0))
        atTop
        (𝓝 (2 * (ℓ : ℝ) * (M₀ + 1) ^ ℓ * √(max δ_lim 0))) :=
      (Real.continuous_sqrt.continuousAt.tendsto.comp (hδ_lim.max tendsto_const_nhds)).const_mul _
    have hlim_bd := le_of_tendsto_of_tendsto hlhs_lim hrhs_lim hn_interp
    have hδ_lim_bd : max δ_lim 0 ≤ A_const * Real.exp (-((c_dec / 8) * K)) :=
      step2_P_to_Q_delta_bound rfl hL1 hLK hR1 hB₀_pos hc_dec hC_dec hC_b
        (h.critical.criticalA_pos r) hS_pos hS_hi hdec
    have hsqrt_δ : √(max δ_lim 0) ≤ √A_const * Real.exp (-(c_PQ * K)) := by
      refine (Real.sqrt_le_sqrt hδ_lim_bd).trans_eq ?_
      rw [Real.sqrt_mul hA_pos.le]
      congr 1
      have hexp_sq : Real.exp (-((c_dec / 8) * K)) = (Real.exp (-(c_PQ * K))) ^ 2 := by
        rw [sq, ← Real.exp_add]; congr 1; dsimp [c_PQ]; ring
      rw [hexp_sq, Real.sqrt_sq (Real.exp_pos _).le]
    calc |(∫ σ, smearBoundedProd R f σ ∂(plusState β : Measure _)) -
          (∫ σ, smearBoundedProd R f σ ∂(tiltedPlusState β K R : Measure _))|
        ≤ 2 * (ℓ : ℝ) * (M₀ + 1) ^ ℓ * √(max δ_lim 0) := hlim_bd
      _ ≤ 2 * (ℓ : ℝ) * (M₀ + 1) ^ ℓ * (√A_const * Real.exp (-(c_PQ * K))) :=
          mul_le_mul_of_nonneg_left hsqrt_δ (by positivity)
      _ = (2 * (ℓ : ℝ) * (M₀ + 1) ^ ℓ * √A_const) * Real.exp (-(c_PQ * K)) := by ring
      _ ≤ C_f * Real.exp (-(c_PQ * K)) :=
          mul_le_mul_of_nonneg_right (by dsimp [C_f]; linarith) (Real.exp_pos _).le

/-! ### 6. Markov Boundary Conditioning, Step 2b (`Q → B`), and Full Three-Law Comparison `(3.3)` -/

/-- Uniform-in-`K` existence of `orderedBallState β K' R'` as the free-cube limit of
`couplingLaw (orderedBallCoupling β K' R') (cube n) 0`, directly from `NI_261G_Prop41.part_ii`. -/
theorem tendsto_orderedBallState_uniform {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ) :
    ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
      ∀ (K' R' : ℝ),
        Tendsto (fun n : ℕ => couplingLaw (orderedBallCoupling β K' R') (cube n) 0)
          atTop (𝓝 (orderedBallState β K' R')) := by
  obtain ⟨_, _, _, _, hheated_ev⟩ := h.p261G_prop41.part_ii 1 zero_lt_one
  filter_upwards [self_mem_nhdsWithin, hheated_ev] with β hβ_gt hheated K' R'
  have hβ_le : criticalCoupling ≤ β := (show criticalCoupling < β from hβ_gt).le
  have hIsHeated : IsHeated β (orderedBallCoupling β K' R') :=
    { symm := fun u v => by
        unfold orderedBallCoupling
        have hadj : Adjacent u v ↔ Adjacent v u := by
          unfold Adjacent; exact Eq.congr (Finset.sum_congr rfl fun i _ => abs_sub_comm _ _) rfl
        by_cases h1 : Adjacent u v
        · rw [if_pos h1, if_pos (hadj.mp h1)]; simp [and_comm]
        · rw [if_neg h1, if_neg (mt hadj.mpr h1)]
      zero := fun u v hnot => by unfold orderedBallCoupling; rw [if_neg hnot]
      mem := fun u v hadj => by
        unfold orderedBallCoupling; rw [if_pos hadj]
        split_ifs
        · exact ⟨hβ_le, le_rfl⟩
        · exact ⟨le_rfl, hβ_le⟩ }
  exact (hheated (orderedBallCoupling β K' R') hIsHeated).1

theorem mem_neighbours_iff (v w : Site) : w ∈ neighbours v ↔ Adjacent v w := by
  unfold neighbours
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun hadj => ⟨?_, hadj⟩⟩
  rw [Fintype.mem_piFinset]
  intro i
  simp only [Finset.mem_Icc]
  have h1 : |v i - w i| ≤ 1 := by
    have hle := Finset.single_le_sum (f := fun j : Fin 3 => |v j - w j|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    unfold Adjacent at hadj; rw [hadj] at hle; exact hle
  have := abs_le.mp h1; omega

private theorem cond_real_eq_div {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {s : Set Ω} (hms : MeasurableSet s) (t : Set Ω) :
    (ProbabilityTheory.cond μ s).real t = μ.real (s ∩ t) / μ.real s := by
  simp only [Measure.real_def, ProbabilityTheory.cond_apply hms]
  rcases eq_or_ne (μ s) 0 with h0 | hne
  · have hsub : μ (s ∩ t) = 0 := measure_mono_null Set.inter_subset_left h0
    simp [h0, hsub]
  · rw [ENNReal.toReal_mul, ENNReal.toReal_inv, inv_mul_eq_div]

private theorem measurableSet_cyl_finset (V : Finset Site) (η : Site → Bool) :
    MeasurableSet {σ : Site → Bool | ∀ x ∈ V, σ x = η x} := by
  have hEq : {σ : Site → Bool | ∀ x ∈ V, σ x = η x} =
      ⋂ x ∈ V, {σ : Site → Bool | σ x = η x} := by ext σ; simp
  rw [hEq]
  exact Finset.measurableSet_biInter V fun x _ =>
    measurableSet_eq_fun (measurable_pi_apply x) measurable_const

private theorem measurableSet_cyl_subtype (Γ : Finset Site) (τ : Γ → Bool) :
    MeasurableSet {σ : Site → Bool | ∀ x : Γ, σ x.1 = τ x} := by
  have hEq : {σ : Site → Bool | ∀ x : Γ, σ x.1 = τ x} =
      ⋂ x : Γ, {σ : Site → Bool | σ x.1 = τ x} := by ext σ; simp
  rw [hEq]
  exact MeasurableSet.iInter fun x =>
    measurableSet_eq_fun (measurable_pi_apply x.1) measurable_const

/-- Finite-box lower bound on cylinder mass `(couplingLaw J Λ g).real {σ | ∀ x ∈ V, σ x = η x}`
on an arbitrary finite vertex set `Λ ⊇ V` (opaque `Λ : Finset Site` avoids unfolding `cube n`). -/
private theorem couplingLaw_cyl_mass_ge
    (V Λ : Finset Site)
    (hV_sub : V ⊆ Λ)
    (J : Site → Site → ℝ) {M_J' : ℝ} (hMJ'_nn : 0 ≤ M_J')
    (hJ_symm : ∀ u v : Site, J u v = J v u)
    (hJ_nn : ∀ u v : Site, ¬ Adjacent u v → J u v = 0)
    (hJ_bdd' : ∀ u v : Site, |J u v| ≤ M_J')
    (g g_loc : Site → ℝ)
    (hg_eq : ∀ v ∈ V, g v = g_loc v)
    (η : Site → Bool) :
    let B_g : ℝ := ∑ v ∈ V, |g_loc v|
    let N_max : ℝ := ∑ v ∈ V, ((neighbours v).card : ℝ)
    let H_V : ℝ := (1 / 2 : ℝ) * (V.card : ℝ) ^ 2 * M_J' + (V.card : ℝ) * (B_g + N_max * M_J')
    Real.exp (-H_V) / (((2 ^ V.card : ℕ) : ℝ) * Real.exp H_V) ≤
      (couplingLaw J Λ g : Measure (Site → Bool)).real
        {σ : Site → Bool | ∀ x ∈ V, σ x = η x} := by
  let s_V : Set (Site → Bool) := {σ : Site → Bool | ∀ x ∈ V, σ x = η x}
  have hs_meas : MeasurableSet s_V := measurableSet_cyl_finset V η
  let B_g : ℝ := ∑ v ∈ V, |g_loc v|
  let N_max : ℝ := ∑ v ∈ V, ((neighbours v).card : ℝ)
  let H_V : ℝ := (1 / 2 : ℝ) * (V.card : ℝ) ^ 2 * M_J' + (V.card : ℝ) * (B_g + N_max * M_J')
  let c_V : ℝ := Real.exp (-H_V) / (((2 ^ V.card : ℕ) : ℝ) * Real.exp H_V)
  change c_V ≤ (couplingLaw J Λ g : Measure (Site → Bool)).real s_V
  have hreal_eq : (couplingLaw J Λ g : Measure (Site → Bool)).real s_V =
      gibbsMean (fun u v : Λ => J u.1 v.1) (fun u : Λ => g u.1)
        (fun τ => s_V.indicator (fun _ => (1 : ℝ)) (extend Λ τ)) := by
    rw [← integral_couplingLaw, integral_indicator_const (1 : ℝ) hs_meas, smul_eq_mul, mul_one]
  rw [hreal_eq]
  let p : Λ → Prop := fun z => z.1 ∈ V
  let F_p : ({z : Λ // p z} → Bool) → ℝ := fun ξ =>
    if ∀ u : {z : Λ // p z}, ξ u = η u.1.1 then 1 else 0
  have hind_eq : (fun τ : Λ → Bool => s_V.indicator (fun _ => (1 : ℝ)) (extend Λ τ)) =
      fun τ : Λ → Bool => F_p (fun u => τ u.1) := by
    funext τ
    change s_V.indicator (fun _ => (1 : ℝ)) (extend Λ τ) =
      if ∀ u : {z : Λ // p z}, τ u.1 = η u.1.1 then 1 else 0
    by_cases h1 : extend Λ τ ∈ s_V
    · rw [Set.indicator_of_mem h1, if_pos]
      intro u
      have hu := h1 u.1.1 u.2
      unfold extend at hu
      rwa [dif_pos u.1.2] at hu
    · rw [Set.indicator_of_notMem h1, if_neg]
      intro hall
      apply h1
      intro x hx
      have hx' := hall ⟨⟨x, hV_sub hx⟩, hx⟩
      unfold extend
      rwa [dif_pos (hV_sub hx)]
  rw [hind_eq]
  refine le_gibbsMean_of_conditional p
    (fun u v : Λ => J u.1 v.1) (fun u v => hJ_symm u.1 v.1)
    (fun u : Λ => g u.1) F_p c_V fun ζ => ?_
  let V' := {z : Λ // p z}
  let J_V' : V' → V' → ℝ := fun u v => J u.1.1 v.1.1
  let h_ζ : V' → ℝ := inducedField p (fun u v : Λ => J u.1 v.1) (fun u : Λ => g u.1) ζ
  have he_V : V' ≃ V :=
    { toFun := fun u => ⟨u.1.1, u.2⟩
      invFun := fun v => ⟨⟨v.1, hV_sub v.2⟩, v.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcard_V' : Fintype.card V' = V.card := by
    rw [Fintype.card_congr he_V, Fintype.card_coe]
  have hh_bdd : ∀ u : V', |h_ζ u| ≤ B_g + N_max * M_J' := fun u => by
    dsimp [h_ζ, inducedField]
    rw [hg_eq u.1.1 u.2]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · exact Finset.single_le_sum (f := fun v => |g_loc v|) (fun _ _ => abs_nonneg _) u.2
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hsp : ∀ w : {z : Λ // ¬ p z}, |J u.1.1 w.1.1 * spin (ζ w)| = |J u.1.1 w.1.1| :=
        fun w => by rw [abs_mul]; cases ζ w <;> simp [spin]
      simp_rw [hsp]
      let S_adj := Finset.univ.filter (fun w : {z : Λ // ¬ p z} => Adjacent u.1.1 w.1.1)
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun w : {z : Λ // ¬ p z} => Adjacent u.1.1 w.1.1)]
      have h0 : ∑ w ∈ Finset.univ.filter (fun w : {z : Λ // ¬ p z} => ¬ Adjacent u.1.1 w.1.1),
          |J u.1.1 w.1.1| = 0 :=
        Finset.sum_eq_zero fun w hw => by rw [hJ_nn _ _ (Finset.mem_filter.mp hw).2, abs_zero]
      rw [h0, add_zero]
      have hcard_le : S_adj.card ≤ (neighbours u.1.1).card := by
        have hinj : ∀ w₁ ∈ S_adj, ∀ w₂ ∈ S_adj, w₁.1.1 = w₂.1.1 → w₁ = w₂ :=
          fun _ _ _ _ heq => Subtype.ext (Subtype.ext heq)
        rw [← Finset.card_image_of_injOn hinj]
        refine Finset.card_le_card fun x hx => ?_
        rcases Finset.mem_image.mp hx with ⟨w, hw, rfl⟩
        exact (mem_neighbours_iff _ _).mpr (Finset.mem_filter.mp hw).2
      calc ∑ w ∈ S_adj, |J u.1.1 w.1.1|
          ≤ ∑ _w ∈ S_adj, M_J' := Finset.sum_le_sum fun w _ => hJ_bdd' _ _
        _ = (S_adj.card : ℝ) * M_J' := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((neighbours u.1.1).card : ℝ) * M_J' :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_le) hMJ'_nn
        _ ≤ N_max * M_J' :=
            mul_le_mul_of_nonneg_right
              (Finset.single_le_sum (f := fun v => ((neighbours v).card : ℝ))
                (fun _ _ => Nat.cast_nonneg _) u.2) hMJ'_nn
  have hint_bdd : ∀ ξ : V' → Bool, |interaction J_V' h_ζ ξ| ≤ H_V := fun ξ => by
    unfold interaction
    refine (abs_add_le _ _).trans ?_
    have h1 : |(1 / 2 : ℝ) * ∑ u : V', ∑ v : V', J_V' u v * (spin (ξ u) * spin (ξ v))| ≤
        (1 / 2 : ℝ) * (V.card : ℝ) ^ 2 * M_J' := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hs1 : |∑ u : V', ∑ v : V', J_V' u v * (spin (ξ u) * spin (ξ v))| ≤
          ∑ _u : V', ∑ _v : V', M_J' := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
        rw [abs_mul, abs_mul]; cases ξ u <;> cases ξ v <;> simpa [spin] using hJ_bdd' u.1.1 v.1.1
      simp only [Finset.sum_const, Finset.card_univ, hcard_V', nsmul_eq_mul] at hs1
      linarith
    have h2 : |∑ u : V', h_ζ u * spin (ξ u)| ≤ (V.card : ℝ) * (B_g + N_max * M_J') := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hs2 : ∑ u : V', |h_ζ u * spin (ξ u)| ≤ ∑ _u : V', (B_g + N_max * M_J') :=
        Finset.sum_le_sum fun u _ => by rw [abs_mul]; cases ξ u <;> simpa [spin] using hh_bdd u
      rw [Finset.sum_const, Finset.card_univ, hcard_V', nsmul_eq_mul] at hs2
      exact hs2
    dsimp [H_V]; linarith
  have hZ_le : partitionFn J_V' h_ζ ≤ ((2 ^ V.card : ℕ) : ℝ) * Real.exp H_V := by
    unfold partitionFn
    calc ∑ ξ : V' → Bool, weight J_V' h_ζ ξ
        ≤ ∑ _ξ : V' → Bool, Real.exp H_V :=
          Finset.sum_le_sum fun ξ _ => Real.exp_le_exp.mpr ((le_abs_self _).trans (hint_bdd ξ))
      _ = ((2 ^ V.card : ℕ) : ℝ) * Real.exp H_V := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            hcard_V', nsmul_eq_mul]
  let ξ₀ : V' → Bool := fun u => η u.1.1
  have hnum_ge : Real.exp (-H_V) ≤ ∑ ξ : V' → Bool, weight J_V' h_ζ ξ * F_p ξ := by
    have h0 : ∀ ξ : V' → Bool, 0 ≤ weight J_V' h_ζ ξ * F_p ξ := fun ξ =>
      mul_nonneg (weight_pos _ _ _).le (by dsimp [F_p]; split_ifs <;> norm_num)
    have hsingle := Finset.single_le_sum (fun ξ _ => h0 ξ) (Finset.mem_univ ξ₀)
    have hF0 : F_p ξ₀ = 1 := if_pos fun _ => rfl
    rw [hF0, mul_one] at hsingle
    exact (Real.exp_le_exp.mpr (neg_le_of_abs_le (hint_bdd ξ₀))).trans hsingle
  unfold gibbsMean
  dsimp [c_V]
  have hZ_pos : 0 < partitionFn J_V' h_ζ := partitionFn_pos _ _
  exact (div_le_div_of_nonneg_left (Real.exp_pos (-H_V)).le hZ_pos hZ_le).trans
    (div_le_div_of_nonneg_right hnum_ge hZ_pos.le)

/-- Uniform positivity of any finite cylinder probability `μ.real {σ | ∀ x ∈ V, σ x = η x} > 0`
in the weak limit of `couplingLaw J (cube n) (g_seq n)` when `J` is nearest-neighbor and bounded
and `g_seq n` stabilizes on `V`. -/
private theorem cyl_mass_pos_of_limit
    (V : Finset Site)
    (J : Site → Site → ℝ) (M_J : ℝ)
    (hJ_symm : ∀ u v : Site, J u v = J v u)
    (hJ_nn : ∀ u v : Site, ¬ Adjacent u v → J u v = 0)
    (hJ_bdd : ∀ u v : Site, |J u v| ≤ M_J)
    (g_seq : ℕ → Site → ℝ) (g_loc : Site → ℝ)
    (hg_ev : ∀ᶠ n : ℕ in atTop, ∀ v ∈ V, g_seq n v = g_loc v)
    (μ : ProbabilityMeasure (Site → Bool))
    (hlim : Tendsto (fun n : ℕ => couplingLaw J (cube n) (g_seq n)) atTop (𝓝 μ))
    (η : Site → Bool) :
    0 < (μ : Measure (Site → Bool)).real {σ : Site → Bool | ∀ x ∈ V, σ x = η x} := by
  let s_V : Set (Site → Bool) := {σ : Site → Bool | ∀ x ∈ V, σ x = η x}
  have hs_meas : MeasurableSet s_V := measurableSet_cyl_finset V η
  let M_J' : ℝ := max M_J 0
  have hMJ'_nn : 0 ≤ M_J' := le_max_right _ _
  have hJ_bdd' : ∀ u v : Site, |J u v| ≤ M_J' := fun u v => (hJ_bdd u v).trans (le_max_left _ _)
  let B_g : ℝ := ∑ v ∈ V, |g_loc v|
  let N_max : ℝ := ∑ v ∈ V, ((neighbours v).card : ℝ)
  let H_V : ℝ := (1 / 2 : ℝ) * (V.card : ℝ) ^ 2 * M_J' + (V.card : ℝ) * (B_g + N_max * M_J')
  let c_V : ℝ := Real.exp (-H_V) / (((2 ^ V.card : ℕ) : ℝ) * Real.exp H_V)
  have hc_V_pos : 0 < c_V := by
    have hpow_pos : (0 : ℝ) < ((2 ^ V.card : ℕ) : ℝ) := by exact_mod_cast Nat.two_pow_pos V.card
    dsimp [c_V]; positivity
  let ind_V : (Site → Bool) → ℝ := s_V.indicator (fun _ => (1 : ℝ))
  obtain ⟨hcont_ind, M_ind, _, hbdd_ind⟩ :=
    continuous_and_bdd_of_dep_finset V ind_V fun σ τ h => by
      dsimp [ind_V]
      by_cases hσ : σ ∈ s_V
      · have hτ : τ ∈ s_V := fun x hx => (h x hx).symm.trans (hσ x hx)
        rw [Set.indicator_of_mem hσ, Set.indicator_of_mem hτ]
      · have hτ : τ ∉ s_V := fun hτ => hσ fun x hx => (h x hx).trans (hτ x hx)
        rw [Set.indicator_of_notMem hσ, Set.indicator_of_notMem hτ]
  have hbdd_norm : ∀ σ : Site → Bool, ‖ind_V σ‖ ≤ M_ind := fun σ => by
    rw [Real.norm_eq_abs]; exact hbdd_ind σ
  have htend_mass : Tendsto
      (fun n : ℕ => (couplingLaw J (cube n) (g_seq n) : Measure (Site → Bool)).real s_V)
      atTop (𝓝 ((μ : Measure (Site → Bool)).real s_V)) := by
    have h1 : Tendsto
        (fun n : ℕ => ∫ σ, ind_V σ ∂(couplingLaw J (cube n) (g_seq n) : Measure (Site → Bool)))
        atTop (𝓝 (∫ σ, ind_V σ ∂(μ : Measure (Site → Bool)))) :=
      ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim
        (BoundedContinuousFunction.ofNormedAddCommGroup _ hcont_ind M_ind hbdd_norm)
    have hint_eq : ∀ ν : ProbabilityMeasure (Site → Bool),
        (∫ σ, ind_V σ ∂(ν : Measure (Site → Bool))) = (ν : Measure (Site → Bool)).real s_V :=
      fun ν => by
        dsimp [ind_V]
        rw [integral_indicator_const (1 : ℝ) hs_meas, smul_eq_mul, mul_one]
    rw [hint_eq μ] at h1
    exact h1.congr fun n => hint_eq (couplingLaw J (cube n) (g_seq n))
  have hn_ge : ∀ᶠ n : ℕ in atTop,
      c_V ≤ (couplingLaw J (cube n) (g_seq n) : Measure (Site → Bool)).real s_V := by
    filter_upwards [eventually_ge_atTop (V.sup supNorm + 1), hg_ev] with n hn hg_n
    have hV_sub : V ⊆ cube n := by
      intro z hz; rw [cube, Fintype.mem_piFinset]; intro i; simp only [Finset.mem_Icc]
      have h1 : supNorm z ≤ n := (Finset.le_sup hz).trans (by omega)
      have h2 : (z i).natAbs ≤ supNorm z :=
        Finset.le_sup (f := fun j : Fin 3 => (z j).natAbs) (Finset.mem_univ i)
      omega
    exact couplingLaw_cyl_mass_ge V (cube n) hV_sub J hMJ'_nn hJ_symm hJ_nn hJ_bdd'
      (g_seq n) g_loc hg_n η
  exact lt_of_lt_of_le hc_V_pos (ge_of_tendsto htend_mass hn_ge)

/-- Finite-box Markov factorization on an arbitrary finite vertex set `Λ ⊇ S ∪ outerBoundary S`:
if `J` is symmetric and nearest-neighbor and `g` agrees with `g_loc` on `S ∪ outerBoundary S`,
then for every spin assignment `η` on `outerBoundary S` and every event `A` depending only on `S`,
`(couplingLaw J Λ g).real (s_V ∩ A) = (couplingLaw J Λ g).real s_V * gibbsMean ...`. -/
private theorem couplingLaw_inter_cyl_eq_mul
    (S Λ : Finset Site)
    (hSV_sub : S ∪ outerBoundary S ⊆ Λ)
    (J : Site → Site → ℝ)
    (hJ_symm : ∀ u v : Site, J u v = J v u)
    (hJ_nn : ∀ u v : Site, ¬ Adjacent u v → J u v = 0)
    (g g_loc : Site → ℝ)
    (hg_eq : ∀ u ∈ S ∪ outerBoundary S, g u = g_loc u)
    (η : Site → Bool)
    (A : Set (Site → Bool))
    (hA_meas : MeasurableSet A)
    (hA_dep : ∀ σ τ : Site → Bool, (∀ x ∈ S, σ x = τ x) → (σ ∈ A ↔ τ ∈ A)) :
    (couplingLaw J Λ g : Measure (Site → Bool)).real
        ({σ : Site → Bool | ∀ x ∈ outerBoundary S, σ x = η x} ∩ A) =
      (couplingLaw J Λ g : Measure (Site → Bool)).real
        {σ : Site → Bool | ∀ x ∈ outerBoundary S, σ x = η x} *
      gibbsMean (fun u v : S => J u.1 v.1)
        (fun u : S => g_loc u.1 + ∑ w ∈ outerBoundary S, J u.1 w * spin (η w))
        (fun ξ : S → Bool => A.indicator (fun _ => (1 : ℝ)) (extend S ξ)) := by
  let V := outerBoundary S
  have hdisj : Disjoint S V := Finset.disjoint_sdiff
  let s_V : Set (Site → Bool) := {σ : Site → Bool | ∀ x ∈ V, σ x = η x}
  have hs_meas : MeasurableSet s_V := measurableSet_cyl_finset V η
  let J_S : S → S → ℝ := fun u v => J u.1 v.1
  let h_ind : S → ℝ := fun u => g_loc u.1 + ∑ w ∈ V, J u.1 w * spin (η w)
  let F_S : (S → Bool) → ℝ := fun ξ => A.indicator (fun _ => (1 : ℝ)) (extend S ξ)
  set m_val := gibbsMean J_S h_ind F_S
  have hS_sub : S ⊆ Λ := Finset.Subset.trans Finset.subset_union_left hSV_sub
  have hV_sub : V ⊆ Λ := Finset.Subset.trans Finset.subset_union_right hSV_sub
  have hV_not_S : ∀ w ∈ V, w ∉ S := fun w hw hwS => Finset.disjoint_left.mp hdisj hwS hw
  let p : Λ → Prop := fun z => z.1 ∈ S
  let J_Λ : Λ → Λ → ℝ := fun u v => J u.1 v.1
  let g_Λ : Λ → ℝ := fun u => g u.1
  let e_S : {z : Λ // p z} ≃ S :=
    { toFun := fun u => ⟨u.1.1, u.2⟩
      invFun := fun u => ⟨⟨u.1, hS_sub u.2⟩, u.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let G_out : ({z : Λ // ¬ p z} → Bool) → ℝ := fun η_out =>
    if ∀ w : V, η_out ⟨⟨w.1, hV_sub w.2⟩, hV_not_S w.1 w.2⟩ = η w.1 then 1 else 0
  let F_in : ({z : Λ // p z} → Bool) → ℝ := fun ξ_in =>
    F_S (fun u : S => ξ_in (e_S.symm u))
  have hreal_gibbs : ∀ E : Set (Site → Bool), MeasurableSet E →
      (couplingLaw J Λ g : Measure _).real E =
        gibbsMean J_Λ g_Λ (fun τ => E.indicator (fun _ => (1 : ℝ)) (extend Λ τ)) :=
    fun E hEm => by
      rw [← integral_couplingLaw, integral_indicator_const (1 : ℝ) hEm, smul_eq_mul, mul_one]
  change (couplingLaw J Λ g : Measure _).real (s_V ∩ A) =
    (couplingLaw J Λ g : Measure _).real s_V * m_val
  rw [hreal_gibbs (s_V ∩ A) (hs_meas.inter hA_meas), hreal_gibbs s_V hs_meas]
  have hind_inter : (fun τ : Λ → Bool =>
      (s_V ∩ A).indicator (fun _ => (1 : ℝ)) (extend Λ τ)) =
      fun τ : Λ → Bool => F_in (fun z => τ z.1) * G_out (fun z => τ z.1) := by
    funext τ
    have hG_iff : G_out (fun z => τ z.1) = 1 ↔ extend Λ τ ∈ s_V := by
      dsimp [G_out, s_V]
      by_cases h1 : ∀ w : V, τ ⟨w.1, hV_sub w.2⟩ = η w.1
      · rw [if_pos h1]
        refine ⟨fun _ x hx => ?_, fun _ => rfl⟩
        unfold extend; rw [dif_pos (hV_sub hx)]; exact h1 ⟨x, hx⟩
      · rw [if_neg h1]
        refine ⟨fun h01 => (zero_ne_one h01).elim, fun hall => (h1 fun w => ?_).elim⟩
        have hw := hall w.1 w.2; unfold extend at hw; rwa [dif_pos (hV_sub w.2)] at hw
    have hF_iff : F_in (fun z => τ z.1) = 1 ↔ extend Λ τ ∈ A := by
      dsimp [F_in, F_S, e_S]
      have hmem_iff : extend S (fun u : S => τ ⟨u.1, hS_sub u.2⟩) ∈ A ↔ extend Λ τ ∈ A :=
        hA_dep _ _ fun x hx => by
          unfold extend; rw [dif_pos hx, dif_pos (hS_sub hx)]
      by_cases h2 : extend S (fun u : S => τ ⟨u.1, hS_sub u.2⟩) ∈ A
      · rw [Set.indicator_of_mem h2]
        exact ⟨fun _ => hmem_iff.mp h2, fun _ => rfl⟩
      · rw [Set.indicator_of_notMem h2]
        exact ⟨fun h01 => (zero_ne_one h01).elim, fun h => (h2 (hmem_iff.mpr h)).elim⟩
    by_cases hs : extend Λ τ ∈ s_V
    · by_cases ha : extend Λ τ ∈ A
      · have hsa : extend Λ τ ∈ s_V ∩ A := ⟨hs, ha⟩
        rw [Set.indicator_of_mem hsa, hF_iff.mpr ha, hG_iff.mpr hs, mul_one]
      · rw [Set.indicator_of_notMem (fun h => ha h.2)]
        have hF0 : F_in (fun z => τ z.1) = 0 := by
          dsimp [F_in, F_S, e_S]
          refine Set.indicator_of_notMem ?_ _
          intro h2
          exact ha ((hA_dep _ _ fun x hx => by
            unfold extend; rw [dif_pos hx, dif_pos (hS_sub hx)]).mp h2)
        rw [hF0, zero_mul]
    · rw [Set.indicator_of_notMem (fun h => hs h.1)]
      have hG0 : G_out (fun z => τ z.1) = 0 := by
        dsimp [G_out]; rw [if_neg]
        intro h1; apply hs; intro x hx
        unfold extend; rw [dif_pos (hV_sub hx)]; exact h1 ⟨x, hx⟩
      rw [hG0, mul_zero]
  have hind_s : (fun τ : Λ → Bool =>
      s_V.indicator (fun _ => (1 : ℝ)) (extend Λ τ)) =
      fun τ : Λ → Bool => ((fun _ : {z : Λ // p z} → Bool => (1 : ℝ)) (fun z => τ z.1)) *
        G_out (fun z => τ z.1) := by
    funext τ
    rw [one_mul]
    dsimp [G_out, s_V]
    by_cases hs : extend Λ τ ∈ s_V
    · rw [Set.indicator_of_mem hs, if_pos]
      intro w
      have hw := hs w.1 w.2; unfold extend at hw; rwa [dif_pos (hV_sub w.2)] at hw
    · rw [Set.indicator_of_notMem hs, if_neg]
      intro h1; apply hs; intro x hx
      unfold extend; rw [dif_pos (hV_sub hx)]; exact h1 ⟨x, hx⟩
  have hinner_eq : ∀ η_out : {z : Λ // ¬ p z} → Bool,
      G_out η_out *
        (∑ ξ, weight (fun u v : {z : Λ // p z} => J_Λ u v)
          (inducedField p J_Λ g_Λ η_out) ξ * F_in ξ) =
      G_out η_out *
        ((∑ ξ, weight (fun u v : {z : Λ // p z} => J_Λ u v)
          (inducedField p J_Λ g_Λ η_out) ξ * 1) * m_val) := by
    intro η_out
    dsimp [G_out]
    split_ifs with hmatch
    · simp only [one_mul, mul_one]
      have hind_field : ∀ u : {z : Λ // p z},
          inducedField p J_Λ g_Λ η_out u = h_ind (e_S u) := fun u => by
        dsimp [inducedField, J_Λ, g_Λ, h_ind, e_S]
        rw [hg_eq u.1.1 (Finset.mem_union_left V u.2)]
        congr 1
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun w : {z : Λ // ¬ p z} => w.1.1 ∈ V)]
        have h0 : ∑ w ∈ Finset.univ.filter (fun w : {z : Λ // ¬ p z} => w.1.1 ∉ V),
            J u.1.1 w.1.1 * spin (η_out w) = 0 :=
          Finset.sum_eq_zero fun w hw => by
            have hnotV : w.1.1 ∉ V := (Finset.mem_filter.mp hw).2
            have hnotAdj : ¬ Adjacent u.1.1 w.1.1 := fun hadj =>
              hnotV (Finset.mem_sdiff.mpr
                ⟨Finset.mem_biUnion.mpr ⟨u.1.1, u.2, (mem_neighbours_iff _ _).mpr hadj⟩, w.2⟩)
            rw [hJ_nn _ _ hnotAdj, zero_mul]
        rw [h0, add_zero]
        refine Finset.sum_bij (fun w _ => w.1.1) ?_ ?_ ?_ ?_
        · intro w hw; exact (Finset.mem_filter.mp hw).2
        · intro w₁ _ w₂ _ heq; exact Subtype.ext (Subtype.ext heq)
        · intro z hz
          exact ⟨⟨⟨z, hV_sub hz⟩, hV_not_S z hz⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩, rfl⟩
        · intro w hw
          have hwV : w.1.1 ∈ V := (Finset.mem_filter.mp hw).2
          have hw_eq : w = ⟨⟨w.1.1, hV_sub hwV⟩, hV_not_S w.1.1 hwV⟩ :=
            Subtype.ext (Subtype.ext rfl)
          rw [hw_eq, hmatch ⟨w.1.1, hwV⟩]
      have hrel := gibbsMean_relabel e_S
        (fun u v : {z : Λ // p z} => J_Λ u v) J_S
        (inducedField p J_Λ g_Λ η_out) h_ind
        (fun _ _ => rfl) hind_field F_S
      dsimp [F_in, m_val] at hrel ⊢
      rw [← hrel]
      unfold gibbsMean partitionFn
      exact (mul_div_cancel₀ _ (partitionFn_pos _ _).ne').symm
    · simp
  have hsplit1 : (∑ σ : Λ → Bool, weight J_Λ g_Λ σ *
      (F_in (fun z => σ z.1) * G_out (fun z => σ z.1))) =
    ∑ η_out, outerWeight p J_Λ g_Λ η_out * (G_out η_out *
      ∑ ξ, weight (fun u v : {z : Λ // p z} => J_Λ u v)
        (inducedField p J_Λ g_Λ η_out) ξ * F_in ξ) :=
    sum_weight_split p J_Λ (fun u v => hJ_symm u.1 v.1) g_Λ F_in G_out
  have hsplit2 : (∑ σ : Λ → Bool, weight J_Λ g_Λ σ *
      (((fun _ : {z : Λ // p z} → Bool => (1 : ℝ)) (fun z => σ z.1)) *
        G_out (fun z => σ z.1))) =
    ∑ η_out, outerWeight p J_Λ g_Λ η_out * (G_out η_out *
      ∑ ξ, weight (fun u v : {z : Λ // p z} => J_Λ u v)
        (inducedField p J_Λ g_Λ η_out) ξ * 1) :=
    sum_weight_split p J_Λ (fun u v => hJ_symm u.1 v.1) g_Λ (fun _ => 1) G_out
  rw [hind_inter, hind_s]
  change (∑ σ : Λ → Bool, weight J_Λ g_Λ σ *
      (F_in (fun z => σ z.1) * G_out (fun z => σ z.1))) / partitionFn J_Λ g_Λ =
    ((∑ σ : Λ → Bool, weight J_Λ g_Λ σ *
      (((fun _ : {z : Λ // p z} → Bool => (1 : ℝ)) (fun z => σ z.1)) *
        G_out (fun z => σ z.1))) / partitionFn J_Λ g_Λ) * m_val
  rw [hsplit1, hsplit2, div_mul_eq_mul_div, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun η_out _ => ?_
  rw [hinner_eq η_out]
  ring

/-- **Infinite-volume Markov conditional expectation on a finite region `S`:**
If `μ = lim_{n → ∞} couplingLaw J (cube n) (g_seq n)` where `J` is symmetric, nearest-neighbor, and
bounded, and `g_seq n` stabilizes on `S ∪ outerBoundary S` to `g_loc`, then for every `η : Site → Bool`,
`0 < μ.real {σ | ∀ x ∈ outerBoundary S, σ x = η x}` and `(condOn μ (outerBoundary S) η).real A`
equals the finite-volume `gibbsMean` on `S` with boundary field induced by `η` on `outerBoundary S`
(depending ONLY on `g_loc|_{S}` and `J` on bonds incident to `S`!). -/
theorem condOn_limit_eq_gibbsMean
    (S : Finset Site)
    (J : Site → Site → ℝ) (M_J : ℝ)
    (hJ_symm : ∀ u v : Site, J u v = J v u)
    (hJ_nn : ∀ u v : Site, ¬ Adjacent u v → J u v = 0)
    (hJ_bdd : ∀ u v : Site, |J u v| ≤ M_J)
    (g_seq : ℕ → Site → ℝ) (g_loc : Site → ℝ)
    (hg_ev : ∀ᶠ n : ℕ in atTop, ∀ u ∈ S ∪ outerBoundary S, g_seq n u = g_loc u)
    (μ : ProbabilityMeasure (Site → Bool))
    (hlim : Tendsto (fun n : ℕ => couplingLaw J (cube n) (g_seq n)) atTop (𝓝 μ))
    (η : Site → Bool) :
    0 < (μ : Measure (Site → Bool)).real {σ : Site → Bool | ∀ x ∈ outerBoundary S, σ x = η x} ∧
    ∀ (A : Set (Site → Bool)),
      MeasurableSet A →
      (∀ σ τ : Site → Bool, (∀ x ∈ S, σ x = τ x) → (σ ∈ A ↔ τ ∈ A)) →
      (condOn (μ : Measure (Site → Bool)) (outerBoundary S) η).real A =
        gibbsMean (fun u v : S => J u.1 v.1)
          (fun u : S => g_loc u.1 + ∑ w ∈ outerBoundary S, J u.1 w * spin (η w))
          (fun ξ : S → Bool => A.indicator (fun _ => (1 : ℝ)) (extend S ξ)) := by
  let V := outerBoundary S
  have hmass_pos : 0 < (μ : Measure (Site → Bool)).real {σ : Site → Bool | ∀ x ∈ V, σ x = η x} :=
    cyl_mass_pos_of_limit V J M_J hJ_symm hJ_nn hJ_bdd g_seq g_loc
      (hg_ev.mono fun n hn v hv => hn v (Finset.mem_union_right S hv)) μ hlim η
  refine ⟨hmass_pos, fun A hA_meas hA_dep => ?_⟩
  let s_V : Set (Site → Bool) := {σ : Site → Bool | ∀ x ∈ V, σ x = η x}
  have hs_meas : MeasurableSet s_V := measurableSet_cyl_finset V η
  let J_S : S → S → ℝ := fun u v => J u.1 v.1
  let h_ind : S → ℝ := fun u => g_loc u.1 + ∑ w ∈ V, J u.1 w * spin (η w)
  let F_S : (S → Bool) → ℝ := fun ξ => A.indicator (fun _ => (1 : ℝ)) (extend S ξ)
  set m_val := gibbsMean J_S h_ind F_S
  have hind_tend : ∀ (E : Set (Site → Bool)), MeasurableSet E →
      (∀ σ τ : Site → Bool, (∀ x ∈ S ∪ V, σ x = τ x) → (σ ∈ E ↔ τ ∈ E)) →
      Tendsto (fun n : ℕ => (couplingLaw J (cube n) (g_seq n) : Measure (Site → Bool)).real E)
        atTop (𝓝 ((μ : Measure (Site → Bool)).real E)) := by
    intro E hE_meas hE_dep
    let ind_E : (Site → Bool) → ℝ := E.indicator (fun _ => (1 : ℝ))
    obtain ⟨hc, M_E, _, hb⟩ := continuous_and_bdd_of_dep_finset (S ∪ V) ind_E fun σ τ h => by
      dsimp [ind_E]
      by_cases hσ : σ ∈ E
      · rw [Set.indicator_of_mem hσ, Set.indicator_of_mem ((hE_dep σ τ h).mp hσ)]
      · rw [Set.indicator_of_notMem hσ,
            Set.indicator_of_notMem (fun hτ => hσ ((hE_dep σ τ h).mpr hτ))]
    have hb_norm : ∀ σ, ‖ind_E σ‖ ≤ M_E := fun σ => by rw [Real.norm_eq_abs]; exact hb σ
    have h1 : Tendsto
        (fun n : ℕ => ∫ σ, ind_E σ ∂(couplingLaw J (cube n) (g_seq n) : Measure (Site → Bool)))
        atTop (𝓝 (∫ σ, ind_E σ ∂(μ : Measure (Site → Bool)))) :=
      ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim
        (BoundedContinuousFunction.ofNormedAddCommGroup _ hc M_E hb_norm)
    have heq : ∀ ν : ProbabilityMeasure (Site → Bool),
        (∫ σ, ind_E σ ∂(ν : Measure _)) = (ν : Measure _).real E := fun ν => by
      dsimp [ind_E]; rw [integral_indicator_const (1 : ℝ) hE_meas, smul_eq_mul, mul_one]
    rw [heq μ] at h1
    exact h1.congr fun n => heq (couplingLaw J (cube n) (g_seq n))
  have htend_s : Tendsto
      (fun n : ℕ => (couplingLaw J (cube n) (g_seq n) : Measure _).real s_V)
      atTop (𝓝 ((μ : Measure _).real s_V)) :=
    hind_tend s_V hs_meas fun σ τ h =>
      ⟨fun hσ x hx => (h x (Finset.mem_union_right S hx)).symm.trans (hσ x hx),
       fun hτ x hx => (h x (Finset.mem_union_right S hx)).trans (hτ x hx)⟩
  have htend_inter : Tendsto
      (fun n : ℕ => (couplingLaw J (cube n) (g_seq n) : Measure _).real (s_V ∩ A))
      atTop (𝓝 ((μ : Measure _).real (s_V ∩ A))) :=
    hind_tend (s_V ∩ A) (hs_meas.inter hA_meas) fun σ τ h =>
      ⟨fun ⟨h1, h2⟩ =>
        ⟨fun x hx => (h x (Finset.mem_union_right S hx)).symm.trans (h1 x hx),
         (hA_dep σ τ fun x hx => h x (Finset.mem_union_left V hx)).mp h2⟩,
       fun ⟨h1, h2⟩ =>
        ⟨fun x hx => (h x (Finset.mem_union_right S hx)).trans (h1 x hx),
         (hA_dep σ τ fun x hx => h x (Finset.mem_union_left V hx)).mpr h2⟩⟩
  have hn_prod : ∀ᶠ n : ℕ in atTop,
      (couplingLaw J (cube n) (g_seq n) : Measure _).real (s_V ∩ A) =
        (couplingLaw J (cube n) (g_seq n) : Measure _).real s_V * m_val := by
    filter_upwards [eventually_ge_atTop ((S ∪ V).sup supNorm + 1), hg_ev] with n hn hg_n
    have hSV_sub : S ∪ V ⊆ cube n := by
      intro z hz; rw [cube, Fintype.mem_piFinset]; intro i; simp only [Finset.mem_Icc]
      have h1 : supNorm z ≤ n := (Finset.le_sup hz).trans (by omega)
      have h2 : (z i).natAbs ≤ supNorm z :=
        Finset.le_sup (f := fun j : Fin 3 => (z j).natAbs) (Finset.mem_univ i)
      omega
    exact couplingLaw_inter_cyl_eq_mul S (cube n) hSV_sub J hJ_symm hJ_nn
      (g_seq n) g_loc hg_n η A hA_meas hA_dep
  have hlim_prod : (μ : Measure _).real (s_V ∩ A) = (μ : Measure _).real s_V * m_val :=
    tendsto_nhds_unique htend_inter ((htend_s.mul_const m_val).congr' (hn_prod.mono fun _ h => h.symm))
  unfold condOn
  rw [cond_real_eq_div (μ : Measure _) hs_meas A, hlim_prod,
    mul_div_cancel_left₀ m_val hmass_pos.ne']

/-- Partition of a probability measure `μ` over all configurations on a finite set `V`. -/
private theorem measure_real_eq_sum_condOn (μ : ProbabilityMeasure (Site → Bool))
    (V : Finset Site) {A : Set (Site → Bool)} (hA : MeasurableSet A) :
    (μ : Measure (Site → Bool)).real A =
      ∑ ξ : V → Bool,
        (μ : Measure (Site → Bool)).real {σ : Site → Bool | ∀ x : V, σ x.1 = ξ x} *
          (condOn (μ : Measure (Site → Bool)) V (extend V ξ)).real A := by
  let E : (V → Bool) → Set (Site → Bool) := fun ξ => {σ : Site → Bool | ∀ x : V, σ x.1 = ξ x}
  have hE_eq_ext : ∀ ξ : V → Bool,
      {σ : Site → Bool | ∀ x ∈ V, σ x = extend V ξ x} = E ξ := fun ξ => by
    ext σ; simp only [Set.mem_setOf_eq, E]
    exact ⟨fun h x => by simpa [extend, x.2] using h x.1 x.2,
           fun h x hx => by simpa [extend, hx] using h ⟨x, hx⟩⟩
  have hE_meas : ∀ ξ : V → Bool, MeasurableSet (E ξ) := fun ξ => measurableSet_cyl_subtype V ξ
  have hind_part : A.indicator (fun _ => (1 : ℝ)) =
      fun σ : Site → Bool => ∑ ξ : V → Bool, (E ξ ∩ A).indicator (fun _ => (1 : ℝ)) σ := by
    funext σ
    let ξ₀ : V → Bool := fun x => σ x.1
    rw [Finset.sum_eq_single ξ₀]
    · by_cases hσ : σ ∈ A
      · have hm : σ ∈ E ξ₀ ∩ A := ⟨fun _ => rfl, hσ⟩
        rw [Set.indicator_of_mem hσ, Set.indicator_of_mem hm]
      · rw [Set.indicator_of_notMem hσ, Set.indicator_of_notMem (fun h => hσ h.2)]
    · intro ξ _ hne
      refine Set.indicator_of_notMem (fun h => hne ?_) _
      funext x; exact (h.1 x).symm
    · intro h; exact (h (Finset.mem_univ ξ₀)).elim
  have hint_A : (μ : Measure _).real A =
      ∑ ξ : V → Bool, (μ : Measure _).real (E ξ ∩ A) := by
    have h1 : (∫ σ, A.indicator (fun _ => (1 : ℝ)) σ ∂(μ : Measure _)) = (μ : Measure _).real A := by
      rw [integral_indicator_const (1 : ℝ) hA, smul_eq_mul, mul_one]
    rw [← h1, hind_part,
      MeasureTheory.integral_finsetSum Finset.univ fun ξ _ =>
        (integrable_const (1 : ℝ)).indicator ((hE_meas ξ).inter hA)]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [integral_indicator_const (1 : ℝ) ((hE_meas ξ).inter hA), smul_eq_mul, mul_one]
  rw [hint_A]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  unfold condOn
  rw [hE_eq_ext ξ, cond_real_eq_div (μ : Measure _) (hE_meas ξ) A]
  rcases eq_or_ne ((μ : Measure _).real (E ξ)) 0 with h0 | hne
  · rw [h0, zero_mul]
    have h0_enn : (μ : Measure _) (E ξ) = 0 := by
      by_contra hne_enn
      exact (ENNReal.toReal_pos hne_enn (measure_ne_top _ _)).ne' h0
    have hsub : (μ : Measure _) (E ξ ∩ A) = 0 := measure_mono_null Set.inter_subset_left h0_enn
    simp [Measure.real_def, hsub]
  · exact (mul_div_cancel₀ _ hne).symm

/-- Law of total probability bound on `tvDistOn Γ`: if `tvDistOn Γ (condOn Q V η₁) (condOn B V η₂) ≤ ε`
for all `η₁, η₂`, then `tvDistOn Γ Q B ≤ ε`. -/
private theorem tvDistOn_le_of_condOn_bound
    (Γ V : Finset Site) (Q B : ProbabilityMeasure (Site → Bool))
    {ε : ℝ} (_hε : 0 ≤ ε)
    (hcond : ∀ η₁ η₂ : Site → Bool,
      tvDistOn Γ (condOn (Q : Measure _) V η₁) (condOn (B : Measure _) V η₂) ≤ ε) :
    tvDistOn Γ (Q : Measure _) (B : Measure _) ≤ ε := by
  let p₁ : (V → Bool) → ℝ := fun ξ =>
    (Q : Measure _).real {σ : Site → Bool | ∀ x : V, σ x.1 = ξ x}
  let p₂ : (V → Bool) → ℝ := fun ξ =>
    (B : Measure _).real {σ : Site → Bool | ∀ x : V, σ x.1 = ξ x}
  have hp₁_nn : ∀ ξ, 0 ≤ p₁ ξ := fun _ => ENNReal.toReal_nonneg
  have hp₂_nn : ∀ ξ, 0 ≤ p₂ ξ := fun _ => ENNReal.toReal_nonneg
  have hp_sum1 : ∀ ν : ProbabilityMeasure (Site → Bool),
      ∑ ξ : V → Bool, (ν : Measure _).real {σ : Site → Bool | ∀ x : V, σ x.1 = ξ x} = 1 := by
    intro ν
    have hu := measure_real_eq_sum_condOn ν V MeasurableSet.univ
    rw [probReal_univ] at hu
    conv_rhs => rw [hu]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    unfold condOn
    have hEq : {σ : Site → Bool | ∀ x ∈ V, σ x = extend V ξ x} =
        {σ : Site → Bool | ∀ x : V, σ x.1 = ξ x} := by
      ext σ; simp only [Set.mem_setOf_eq]
      exact ⟨fun h x => by simpa [extend, x.2] using h x.1 x.2,
             fun h x hx => by simpa [extend, hx] using h ⟨x, hx⟩⟩
    rw [hEq, cond_real_eq_div (ν : Measure _) (measurableSet_cyl_subtype V ξ) Set.univ,
      Set.inter_univ]
    rcases eq_or_ne ((ν : Measure _).real {σ : Site → Bool | ∀ x : V, σ x.1 = ξ x}) 0 with h0 | hne
    · rw [h0]; ring
    · rw [div_self hne, mul_one]
  have hp₁_sum : ∑ ξ₁ : V → Bool, p₁ ξ₁ = 1 := hp_sum1 Q
  have hp₂_sum : ∑ ξ₂ : V → Bool, p₂ ξ₂ = 1 := hp_sum1 B
  unfold tvDistOn
  have hterm : ∀ τ : Γ → Bool,
      |(Q : Measure _).real {σ : Site → Bool | ∀ x : Γ, σ x.1 = τ x} -
       (B : Measure _).real {σ : Site → Bool | ∀ x : Γ, σ x.1 = τ x}| ≤
        ∑ ξ₁ : V → Bool, ∑ ξ₂ : V → Bool, p₁ ξ₁ * p₂ ξ₂ *
          |(condOn (Q : Measure _) V (extend V ξ₁)).real {σ : Site → Bool | ∀ x : Γ, σ x.1 = τ x} -
           (condOn (B : Measure _) V (extend V ξ₂)).real {σ : Site → Bool | ∀ x : Γ, σ x.1 = τ x}| := by
    intro τ
    let A_τ := {σ : Site → Bool | ∀ x : Γ, σ x.1 = τ x}
    have hA_meas := measurableSet_cyl_subtype Γ τ
    have hQ := measure_real_eq_sum_condOn Q V hA_meas
    have hB := measure_real_eq_sum_condOn B V hA_meas
    have hid : (Q : Measure _).real A_τ - (B : Measure _).real A_τ =
        ∑ ξ₁ : V → Bool, ∑ ξ₂ : V → Bool, p₁ ξ₁ * p₂ ξ₂ *
          ((condOn (Q : Measure _) V (extend V ξ₁)).real A_τ -
           (condOn (B : Measure _) V (extend V ξ₂)).real A_τ) := by
      calc (Q : Measure _).real A_τ - (B : Measure _).real A_τ
          = ((∑ ξ₁, p₁ ξ₁ * (condOn (Q : Measure _) V (extend V ξ₁)).real A_τ) * (∑ ξ₂, p₂ ξ₂)) -
            ((∑ ξ₁, p₁ ξ₁) * (∑ ξ₂, p₂ ξ₂ * (condOn (B : Measure _) V (extend V ξ₂)).real A_τ)) := by
              rw [hQ, hB, hp₁_sum, hp₂_sum, mul_one, one_mul]
        _ = ∑ ξ₁, ∑ ξ₂, p₁ ξ₁ * p₂ ξ₂ *
              ((condOn (Q : Measure _) V (extend V ξ₁)).real A_τ -
               (condOn (B : Measure _) V (extend V ξ₂)).real A_τ) := by
              rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun ξ₁ _ => by
                rw [← Finset.sum_sub_distrib]
                exact Finset.sum_congr rfl fun ξ₂ _ => by ring
    change |(Q : Measure _).real A_τ - (B : Measure _).real A_τ| ≤ _
    rw [hid]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ξ₁ _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ξ₂ _ => ?_)
    rw [abs_mul, abs_of_nonneg (mul_nonneg (hp₁_nn ξ₁) (hp₂_nn ξ₂))]
  calc (1 / 2 : ℝ) * ∑ τ : Γ → Bool,
        |(Q : Measure _).real {σ : Site → Bool | ∀ x : Γ, σ x.1 = τ x} -
         (B : Measure _).real {σ : Site → Bool | ∀ x : Γ, σ x.1 = τ x}|
      ≤ (1 / 2 : ℝ) * ∑ τ : Γ → Bool, ∑ ξ₁ : V → Bool, ∑ ξ₂ : V → Bool,
          p₁ ξ₁ * p₂ ξ₂ *
            |(condOn (Q : Measure _) V (extend V ξ₁)).real {σ : Site → Bool | ∀ x : Γ, σ x.1 = τ x} -
             (condOn (B : Measure _) V (extend V ξ₂)).real {σ : Site → Bool | ∀ x : Γ, σ x.1 = τ x}| :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun τ _ => hterm τ) (by positivity)
    _ = ∑ ξ₁ : V → Bool, ∑ ξ₂ : V → Bool, p₁ ξ₁ * p₂ ξ₂ *
          tvDistOn Γ (condOn (Q : Measure _) V (extend V ξ₁))
            (condOn (B : Measure _) V (extend V ξ₂)) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ξ₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ξ₂ _ => ?_
        unfold tvDistOn
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun τ _ => by ring
    _ ≤ ∑ ξ₁ : V → Bool, ∑ ξ₂ : V → Bool, p₁ ξ₁ * p₂ ξ₂ * ε :=
        Finset.sum_le_sum fun ξ₁ _ => Finset.sum_le_sum fun ξ₂ _ =>
          mul_le_mul_of_nonneg_left (hcond _ _) (mul_nonneg (hp₁_nn ξ₁) (hp₂_nn ξ₂))
    _ = ε := by
        have h1 : ∑ ξ₁ : V → Bool, ∑ ξ₂ : V → Bool, p₁ ξ₁ * p₂ ξ₂ * ε =
            (∑ ξ₁ : V → Bool, p₁ ξ₁) * (∑ ξ₂ : V → Bool, p₂ ξ₂) * ε := by
          rw [Finset.sum_mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun ξ₁ _ => (Finset.sum_mul _ _ _).symm
        rw [h1, hp₁_sum, hp₂_sum, one_mul, one_mul]

/-- Markov TV contraction: if `Q` and `B` have strictly positive probability on every `Γ`-cylinder
and identical conditional probabilities on `W` given `Γ`, then `tvDistOn W Q B ≤ tvDistOn Γ Q B`. -/
private theorem tvDistOn_le_of_markov_condOn_eq
    (W Γ : Finset Site) (Q B : ProbabilityMeasure (Site → Bool))
    (hQ_pos : ∀ ξ : Γ → Bool,
      0 < (Q : Measure _).real {σ : Site → Bool | ∀ x ∈ Γ, σ x = extend Γ ξ x})
    (hmarkov : ∀ (ξ : Γ → Bool) (ω : W → Bool),
      (condOn (Q : Measure _) Γ (extend Γ ξ)).real {σ : Site → Bool | ∀ x : W, σ x.1 = ω x} =
      (condOn (B : Measure _) Γ (extend Γ ξ)).real {σ : Site → Bool | ∀ x : W, σ x.1 = ω x}) :
    tvDistOn W (Q : Measure _) (B : Measure _) ≤ tvDistOn Γ (Q : Measure _) (B : Measure _) := by
  let κ : (Γ → Bool) → (W → Bool) → ℝ := fun ξ ω =>
    (condOn (Q : Measure _) Γ (extend Γ ξ)).real {σ : Site → Bool | ∀ x : W, σ x.1 = ω x}
  have hκ_nn : ∀ ξ ω, 0 ≤ κ ξ ω := fun _ _ => ENNReal.toReal_nonneg
  have hκ_sum1 : ∀ ξ : Γ → Bool, ∑ ω : W → Bool, κ ξ ω = 1 := by
    intro ξ
    have hpos_enn : (Q : Measure _) {σ : Site → Bool | ∀ x ∈ Γ, σ x = extend Γ ξ x} ≠ 0 := by
      intro h0
      have := hQ_pos ξ
      simp [Measure.real_def, h0] at this
    have hprob : IsProbabilityMeasure (condOn (Q : Measure _) Γ (extend Γ ξ)) :=
      ProbabilityTheory.cond_isProbabilityMeasure hpos_enn
    let ν : ProbabilityMeasure (Site → Bool) := ⟨condOn (Q : Measure _) Γ (extend Γ ξ), hprob⟩
    have hu := measure_real_eq_sum_condOn ν W MeasurableSet.univ
    rw [probReal_univ] at hu
    conv_rhs => rw [hu]
    refine Finset.sum_congr rfl fun ω _ => ?_
    dsimp only [κ]
    have hEq : {σ : Site → Bool | ∀ x ∈ W, σ x = extend W ω x} =
        {σ : Site → Bool | ∀ x : W, σ x.1 = ω x} := by
      ext σ; simp only [Set.mem_setOf_eq]
      exact ⟨fun h x => by simpa [extend, x.2] using h x.1 x.2,
             fun h x hx => by simpa [extend, hx] using h ⟨x, hx⟩⟩
    have hcond_W : (condOn (ν : Measure _) W (extend W ω)).real Set.univ =
        (ν : Measure _).real {σ : Site → Bool | ∀ x : W, σ x.1 = ω x} /
          (ν : Measure _).real {σ : Site → Bool | ∀ x : W, σ x.1 = ω x} := by
      unfold condOn
      rw [hEq, cond_real_eq_div (ν : Measure _) (measurableSet_cyl_subtype W ω) Set.univ,
        Set.inter_univ]
    rw [hcond_W]
    change (ν : Measure _).real {σ : Site → Bool | ∀ x : W, σ x.1 = ω x} = _
    rcases eq_or_ne ((ν : Measure _).real {σ : Site → Bool | ∀ x : W, σ x.1 = ω x}) 0 with h0 | hne
    · rw [h0]; ring
    · rw [div_self hne, mul_one]
  unfold tvDistOn
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hterm : ∀ ω : W → Bool,
      |(Q : Measure _).real {σ : Site → Bool | ∀ x : W, σ x.1 = ω x} -
       (B : Measure _).real {σ : Site → Bool | ∀ x : W, σ x.1 = ω x}| ≤
        ∑ ξ : Γ → Bool,
          |(Q : Measure _).real {σ : Site → Bool | ∀ x : Γ, σ x.1 = ξ x} -
           (B : Measure _).real {σ : Site → Bool | ∀ x : Γ, σ x.1 = ξ x}| * κ ξ ω := by
    intro ω
    have hA := measurableSet_cyl_subtype W ω
    rw [measure_real_eq_sum_condOn Q Γ hA, measure_real_eq_sum_condOn B Γ hA]
    have hdiff :
        (∑ ξ : Γ → Bool,
          (Q : Measure _).real {σ : Site → Bool | ∀ x : Γ, σ x.1 = ξ x} *
            (condOn (Q : Measure _) Γ (extend Γ ξ)).real {σ : Site → Bool | ∀ x : W, σ x.1 = ω x}) -
        (∑ ξ : Γ → Bool,
          (B : Measure _).real {σ : Site → Bool | ∀ x : Γ, σ x.1 = ξ x} *
            (condOn (B : Measure _) Γ (extend Γ ξ)).real {σ : Site → Bool | ∀ x : W, σ x.1 = ω x}) =
        ∑ ξ : Γ → Bool,
          ((Q : Measure _).real {σ : Site → Bool | ∀ x : Γ, σ x.1 = ξ x} -
           (B : Measure _).real {σ : Site → Bool | ∀ x : Γ, σ x.1 = ξ x}) * κ ξ ω := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      rw [← hmarkov ξ ω]
      dsimp [κ]; ring
    rw [hdiff]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ξ _ => ?_)
    rw [abs_mul, abs_of_nonneg (hκ_nn ξ ω)]
  calc ∑ ω : W → Bool,
        |(Q : Measure _).real {σ : Site → Bool | ∀ x : W, σ x.1 = ω x} -
         (B : Measure _).real {σ : Site → Bool | ∀ x : W, σ x.1 = ω x}|
      ≤ ∑ ω : W → Bool, ∑ ξ : Γ → Bool,
          |(Q : Measure _).real {σ : Site → Bool | ∀ x : Γ, σ x.1 = ξ x} -
           (B : Measure _).real {σ : Site → Bool | ∀ x : Γ, σ x.1 = ξ x}| * κ ξ ω :=
        Finset.sum_le_sum fun ω _ => hterm ω
    _ = ∑ ξ : Γ → Bool,
          |(Q : Measure _).real {σ : Site → Bool | ∀ x : Γ, σ x.1 = ξ x} -
           (B : Measure _).real {σ : Site → Bool | ∀ x : Γ, σ x.1 = ξ x}| := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ξ _ => ?_
        rw [← Finset.mul_sum, hκ_sum1 ξ, mul_one]

private theorem mem_cube_floor_of_norm_scaled_le {M R : ℝ} (_hM : 0 ≤ M) (hR : 0 < R)
    {z : Site} (hz : ‖scaled R z‖ ≤ M) : z ∈ cube ⌊M * R⌋₊ := by
  rw [cube, Fintype.mem_piFinset]
  intro i
  simp only [Finset.mem_Icc]
  have hcoord : |(z i : ℝ)| ≤ M * R := by
    have h1 := (PiLp.norm_apply_le (scaled R z) i).trans hz
    change ‖(z i : ℝ) / R‖ ≤ M at h1
    rwa [Real.norm_eq_abs, abs_div, abs_of_pos hR, div_le_iff₀ hR] at h1
  have hcast : (((z i).natAbs : ℕ) : ℝ) = |(z i : ℝ)| := by
    have h1 : ((z i).natAbs : ℤ) = |z i| := Int.natCast_natAbs (z i)
    have h2 : (((z i).natAbs : ℤ) : ℝ) = ((|z i| : ℤ) : ℝ) := by exact_mod_cast h1
    simpa only [Int.cast_natCast, Int.cast_abs] using h2
  have hfl : (z i).natAbs ≤ ⌊M * R⌋₊ := Nat.le_floor (hcast.trans_le hcoord)
  have h2 : |(z i : ℤ)| ≤ (⌊M * R⌋₊ : ℤ) := by
    rw [← Int.natCast_natAbs]; exact_mod_cast hfl
  exact abs_le.mp h2

private theorem norm_scaled_sub_le_of_adjacent {R : ℝ} (hR : 0 < R) {u v : Site}
    (hadj : Adjacent u v) : ‖scaled R u - scaled R v‖ ≤ 2 / R := by
  have h1 : ‖scaled R u - scaled R v‖ ≤ 2 * (1 / R) := by
    refine norm_space_le_sqrt3_mul_sup _ (by positivity) fun i => ?_
    change |(u i : ℝ) / R - (v i : ℝ) / R| ≤ 1 / R
    rw [← sub_div, abs_div, abs_of_pos hR]
    refine div_le_div_of_nonneg_right ?_ hR.le
    have hadj_i : |u i - v i| ≤ 1 := by
      have hle := Finset.single_le_sum (f := fun j : Fin 3 => |u j - v j|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
      unfold Adjacent at hadj; rw [hadj] at hle; exact hle
    exact_mod_cast hadj_i
  linarith [show 2 * (1 / R) = 2 / R by ring]

/-- Geometric inclusions, separation `(K / 10) * R ≤ supDist x y`, and `q ≤ 125 * K ^ 3` grid
covering of `Γ = outerBoundary W` for Step 2b (`Q → B`) when `1 ≤ L`, `4 * L ≤ K`, `10 ≤ K`, `100 ≤ R`. -/
private theorem step2_Q_to_B_geometry_and_cover
    {L K R : ℝ} {r : ℕ} (hR_eq : R = (r : ℝ))
    (hL1 : 1 ≤ L) (hLK : 4 * L ≤ K) (hK10 : 10 ≤ K) (hR100 : 100 ≤ R) :
    ∃ (W Sigma' : Finset Site) (q : ℕ) (centers : Fin q → Site),
      cube ⌊L * R⌋₊ ⊆ W ∧
      outerBoundary W ⊆ Sigma' ∧
      (∀ x ∈ outerBoundary W, ∀ y ∈ outerBoundary Sigma',
        (K / 10) * R ≤ (supDist x y : ℝ)) ∧
      (∀ u ∈ Sigma', K < ‖scaled R u‖ ∧ ‖scaled R u‖ ≤ 2 * K ∧
        ∀ w : Site, Adjacent u w → ‖scaled R u‖ < 2 * K ∧ ‖scaled R w‖ < 2 * K) ∧
      (∀ u ∈ W, ∀ w : Site, Adjacent u w → ‖scaled R u‖ < 2 * K ∧ ‖scaled R w‖ < 2 * K) ∧
      (q : ℝ) ≤ 125 * K ^ 3 ∧
      ∀ x ∈ outerBoundary W, ∃ j : Fin q, supDist x (centers j) ≤ r := by
  have hR_pos : 0 < R := by linarith
  have hK_nn : 0 ≤ K := by linarith
  have hr_ge1 : 1 ≤ r := by
    have : (1 : ℝ) ≤ (r : ℝ) := by rw [← hR_eq]; linarith
    exact Nat.one_le_cast.mp this
  have hinvR : 2 / R ≤ 2 / 100 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hR100
  let W : Finset Site := (cube ⌊2 * K * R⌋₊).filter (fun z => ‖scaled R z‖ < (3 / 2 : ℝ) * K)
  let Γ : Finset Site := outerBoundary W
  let Sigma' : Finset Site :=
    (cube ⌊2 * K * R⌋₊).filter
      (fun z => (5 / 4 : ℝ) * K < ‖scaled R z‖ ∧ ‖scaled R z‖ < (7 / 4 : ℝ) * K)
  let V : Finset Site := outerBoundary Sigma'
  have hW_iff : ∀ z : Site, z ∈ W ↔ ‖scaled R z‖ < (3 / 2 : ℝ) * K := fun z =>
    ⟨fun h => (Finset.mem_filter.mp h).2,
     fun h => Finset.mem_filter.mpr
       ⟨mem_cube_floor_of_norm_scaled_le (by positivity) hR_pos (h.le.trans (by linarith)), h⟩⟩
  have hSig_iff : ∀ z : Site, z ∈ Sigma' ↔
      (5 / 4 : ℝ) * K < ‖scaled R z‖ ∧ ‖scaled R z‖ < (7 / 4 : ℝ) * K := fun z =>
    ⟨fun h => (Finset.mem_filter.mp h).2,
     fun h => Finset.mem_filter.mpr
       ⟨mem_cube_floor_of_norm_scaled_le (by positivity) hR_pos (h.2.le.trans (by linarith)), h⟩⟩
  -- 1. `cube ⌊L * R⌋₊ ⊆ W`
  have hcube_W : cube ⌊L * R⌋₊ ⊆ W := by
    intro z hz
    rw [hW_iff]
    have hnorm : ‖scaled R z‖ ≤ 2 * L := by
      refine norm_space_le_sqrt3_mul_sup (scaled R z) (by linarith) fun i => ?_
      change |(z i : ℝ) / R| ≤ L
      rw [abs_div, abs_of_pos hR_pos, div_le_iff₀ hR_pos]
      rw [cube, Fintype.mem_piFinset] at hz
      have hzi := hz i; simp only [Finset.mem_Icc] at hzi
      have h1 : |z i| ≤ (⌊L * R⌋₊ : ℤ) := abs_le.mpr hzi
      have h2 : |(z i : ℝ)| ≤ (⌊L * R⌋₊ : ℝ) := by exact_mod_cast h1
      exact h2.trans (Nat.floor_le (by positivity))
    linarith
  -- 2. Bounds on `x ∈ Γ` and `Γ ⊆ Sigma'`
  have hΓ_bounds : ∀ x ∈ Γ,
      (3 / 2 : ℝ) * K ≤ ‖scaled R x‖ ∧ ‖scaled R x‖ ≤ (3 / 2 : ℝ) * K + 2 / 100 := by
    intro x hx
    obtain ⟨hx_nb, hx_notW⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨w, hwW, hxw_nb⟩ := Finset.mem_biUnion.mp hx_nb
    have hadj : Adjacent w x := (mem_neighbours_iff w x).mp hxw_nb
    have hlo : (3 / 2 : ℝ) * K ≤ ‖scaled R x‖ := not_lt.mp (mt (hW_iff x).mpr hx_notW)
    have htri : ‖scaled R x‖ ≤ ‖scaled R w‖ + ‖scaled R x - scaled R w‖ := by
      simpa using norm_add_le (scaled R w) (scaled R x - scaled R w)
    have hadj' : Adjacent x w := by
      unfold Adjacent at hadj ⊢
      exact (Finset.sum_congr rfl fun i _ => abs_sub_comm _ _).trans hadj
    have hstep := (norm_scaled_sub_le_of_adjacent hR_pos hadj').trans hinvR
    exact ⟨hlo, by linarith [(hW_iff w).mp hwW]⟩
  have hΓ_sub_Sig : Γ ⊆ Sigma' := fun x hx => by
    obtain ⟨h1, h2⟩ := hΓ_bounds x hx
    exact (hSig_iff x).mpr ⟨by linarith, by linarith⟩
  -- 3. Separation `(K / 10) * R ≤ supDist x y` for `x ∈ Γ`, `y ∈ V`
  have hsep : ∀ x ∈ Γ, ∀ y ∈ V, (K / 10) * R ≤ (supDist x y : ℝ) := by
    intro x hx y hy
    obtain ⟨hx1, hx2⟩ := hΓ_bounds x hx
    have hy_not : y ∉ Sigma' := (Finset.mem_sdiff.mp hy).2
    have hy_out : ‖scaled R y‖ ≤ (5 / 4 : ℝ) * K ∨ (7 / 4 : ℝ) * K ≤ ‖scaled R y‖ := by
      by_contra hboth
      push Not at hboth
      exact hy_not ((hSig_iff y).mpr ⟨hboth.1, hboth.2⟩)
    have hnorm_diff : K / 5 ≤ ‖scaled R x - scaled R y‖ := by
      rcases hy_out with hylo | hyhi
      · have htri : ‖scaled R x‖ ≤ ‖scaled R y‖ + ‖scaled R x - scaled R y‖ := by
          simpa using norm_add_le (scaled R y) (scaled R x - scaled R y)
        linarith
      · have htri : ‖scaled R y‖ ≤ ‖scaled R x‖ + ‖scaled R y - scaled R x‖ := by
          simpa using norm_add_le (scaled R x) (scaled R y - scaled R x)
        have hsym : ‖scaled R y - scaled R x‖ = ‖scaled R x - scaled R y‖ := norm_sub_rev _ _
        linarith
    have hdiff_sup : ‖scaled R x - scaled R y‖ ≤ 2 * ((supDist x y : ℝ) / R) := by
      refine norm_space_le_sqrt3_mul_sup _ (by positivity) fun j => ?_
      change |(x j : ℝ) / R - (y j : ℝ) / R| ≤ (supDist x y : ℝ) / R
      rw [← sub_div, abs_div, abs_of_pos hR_pos]
      refine div_le_div_of_nonneg_right ?_ hR_pos.le
      have h1 : ((x - y) j).natAbs ≤ supDist x y :=
        Finset.le_sup (f := fun k : Fin 3 => ((x - y) k).natAbs) (Finset.mem_univ j)
      have h2 : (((x - y) j).natAbs : ℝ) ≤ (supDist x y : ℝ) := Nat.cast_le.mpr h1
      have h3 : (((x - y) j).natAbs : ℝ) = |(x j : ℝ) - (y j : ℝ)| := by
        have hz : (((x - y) j).natAbs : ℤ) = |(x - y) j| := Int.natCast_natAbs _
        have hr : ((((x - y) j).natAbs : ℤ) : ℝ) = ((|(x - y) j| : ℤ) : ℝ) := by exact_mod_cast hz
        simpa only [Int.cast_natCast, Int.cast_abs, Pi.sub_apply, Int.cast_sub] using hr
      rwa [← h3]
    have hdiv : K / 10 ≤ (supDist x y : ℝ) / R := by linarith
    exact (le_div_iff₀ hR_pos).mp hdiv
  -- 4 & 5. Interior ball bounds on `Sigma'` and `W`
  have hSig_ball : ∀ u ∈ Sigma', K < ‖scaled R u‖ ∧ ‖scaled R u‖ ≤ 2 * K ∧
      ∀ w : Site, Adjacent u w → ‖scaled R u‖ < 2 * K ∧ ‖scaled R w‖ < 2 * K := by
    intro u hu
    obtain ⟨hu1, hu2⟩ := (hSig_iff u).mp hu
    refine ⟨by linarith, by linarith, fun w hadj => ⟨by linarith, ?_⟩⟩
    have htri : ‖scaled R w‖ ≤ ‖scaled R u‖ + ‖scaled R w - scaled R u‖ := by
      simpa using norm_add_le (scaled R u) (scaled R w - scaled R u)
    have hadj' : Adjacent w u := by
      unfold Adjacent at hadj ⊢
      exact (Finset.sum_congr rfl fun i _ => abs_sub_comm _ _).trans hadj
    have hstep := (norm_scaled_sub_le_of_adjacent hR_pos hadj').trans hinvR
    linarith
  have hW_ball : ∀ u ∈ W, ∀ w : Site, Adjacent u w →
      ‖scaled R u‖ < 2 * K ∧ ‖scaled R w‖ < 2 * K := by
    intro u hu w hadj
    have hu1 := (hW_iff u).mp hu
    refine ⟨by linarith, ?_⟩
    have htri : ‖scaled R w‖ ≤ ‖scaled R u‖ + ‖scaled R w - scaled R u‖ := by
      simpa using norm_add_le (scaled R u) (scaled R w - scaled R u)
    have hadj' : Adjacent w u := by
      unfold Adjacent at hadj ⊢
      exact (Finset.sum_congr rfl fun i _ => abs_sub_comm _ _).trans hadj
    have hstep := (norm_scaled_sub_le_of_adjacent hR_pos hadj').trans hinvR
    linarith
  -- 6. Coarse `r`-grid covering of `Γ ⊆ Sigma' ⊆ cube ⌊2 * K * R⌋₊` with `q ≤ 125 * K ^ 3`!
  let M_grid : ℕ := 2 * ⌈K⌉₊ + 1
  let S_grid : Finset Site := cube M_grid
  let q : ℕ := Fintype.card S_grid
  let e_grid : Fin q ≃ S_grid := (Fintype.equivFin S_grid).symm
  let centers : Fin q → Site := fun j i => (r : ℤ) * (e_grid j).1 i
  have hq_le : (q : ℝ) ≤ 125 * K ^ 3 := by
    have hq_eq : q = (2 * M_grid + 1) ^ 3 :=
      (Fintype.card_coe S_grid).trans (card_cube M_grid)
    rw [hq_eq]; push_cast
    dsimp [M_grid]; push_cast
    have hceil : (⌈K⌉₊ : ℝ) < K + 1 := Nat.ceil_lt_add_one hK_nn
    have hlin : 2 * (2 * (⌈K⌉₊ : ℝ) + 1) + 1 ≤ 5 * K := by linarith
    calc (2 * (2 * (⌈K⌉₊ : ℝ) + 1) + 1) ^ 3
        ≤ (5 * K) ^ 3 := pow_le_pow_left₀ (by positivity) hlin 3
      _ = 125 * K ^ 3 := by ring
  have hcover : ∀ x ∈ Γ, ∃ j : Fin q, supDist x (centers j) ≤ r := by
    intro x hx
    have hx_cube : x ∈ cube ⌊2 * K * R⌋₊ := (Finset.mem_filter.mp (hΓ_sub_Sig hx)).1
    let m_x : Site := fun i => x i / (r : ℤ)
    have hr_pos_z : (0 : ℤ) < (r : ℤ) := by omega
    have hfloor_le : (⌊2 * K * R⌋₊ : ℤ) ≤ (M_grid : ℤ) * (r : ℤ) := by
      have h1 : ⌊2 * K * R⌋₊ ≤ M_grid * r := by
        refine Nat.floor_le_of_le ?_
        rw [hR_eq]; push_cast; dsimp [M_grid]; push_cast
        have hK_le : K ≤ (⌈K⌉₊ : ℝ) := Nat.le_ceil K
        have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge1
        nlinarith
      exact_mod_cast h1
    have hmx_in : m_x ∈ S_grid := by
      dsimp [S_grid]
      rw [cube, Fintype.mem_piFinset] at hx_cube ⊢
      intro i
      have hxi := hx_cube i
      simp only [Finset.mem_Icc] at hxi ⊢
      have hdiv_eq := Int.mul_ediv_add_emod (x i) (r : ℤ)
      have hmod0 := Int.emod_nonneg (x i) (by omega : (r : ℤ) ≠ 0)
      have hmod_lt := Int.emod_lt_of_pos (x i) hr_pos_z
      dsimp [m_x]
      constructor <;> nlinarith
    let j₀ : Fin q := e_grid.symm ⟨m_x, hmx_in⟩
    refine ⟨j₀, ?_⟩
    have hctr_eq : centers j₀ = fun i => (r : ℤ) * m_x i := by
      funext i; dsimp [centers, j₀]; simp
    rw [hctr_eq]
    unfold supDist supNorm
    refine Finset.sup_le fun i _ => ?_
    change (x i - (r : ℤ) * (x i / (r : ℤ))).natAbs ≤ r
    have hdiv_eq := Int.mul_ediv_add_emod (x i) (r : ℤ)
    have hmod0 := Int.emod_nonneg (x i) (by omega : (r : ℤ) ≠ 0)
    have hmod_lt := Int.emod_lt_of_pos (x i) hr_pos_z
    omega
  exact ⟨W, Sigma', q, centers, hcube_W, hΓ_sub_Sig, hsep, hSig_ball, hW_ball, hq_le, hcover⟩

/-- **Theorem 3.1 Step 2b (`Q → B` comparison bound for `K ≥ 10`):**
Unconditional in `β > β_c` close to `β_c` (requires NO good-temperature hypothesis!):
combining Markov boundary conditioning on `Sigma'` and `W`, `NI_261G_Thm24_Lem32iv` TV decoupling
at `s = K / 10`, and `Sec3ThreeLawsCore.sec3_step2_tv_moment_diff` yields
`|(∫ smearBoundedProd R f ∂tiltedPlusState β K R) - (∫ smearBoundedProd R f ∂tiltedBallState β K R)| ≤ C_{f, QB} * exp(-c_QB * K)`
for all `K ≥ max (4 * L) 10`. -/
theorem step2_Q_to_B_bound {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ) :
    ∃ c_QB : ℝ, 0 < c_QB ∧
      ∀ {L : ℝ} (_hL1 : 1 ≤ L) {ℓ : ℕ} (f : Fin ℓ → Space → ℝ)
        (_hf : ∀ i : Fin ℓ, IsBallTest L (f i)),
        ∃ C_f : ℝ, 0 < C_f ∧
          ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
            let R : ℝ := (lengthScale β : ℝ)
            ∀ K : ℝ, 4 * L ≤ K → 10 ≤ K →
              |(∫ σ, smearBoundedProd R f σ ∂(tiltedPlusState β K R : Measure (Site → Bool))) -
               (∫ σ, smearBoundedProd R f σ ∂(tiltedBallState β K R : Measure (Site → Bool)))| ≤
                C_f * Real.exp (-(c_QB * K)) := by
  obtain ⟨ν, C_tv, R₀, hν_pos, hC_tv_pos, _, hthm24⟩ := h.p261G_thm24.exists_params
  obtain ⟨C_e1, C_e2, hCe1, hCe2, hexp_ev⟩ := thm_3_1_step1_three_laws_exp_moments h
  let c_QB : ℝ := ν / 40
  have hc_QB : 0 < c_QB := by dsimp [c_QB]; positivity
  refine ⟨c_QB, hc_QB, ?_⟩
  intro L hL1 ℓ f hf
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ_pos
  · refine ⟨1, zero_lt_one, ?_⟩
    filter_upwards with β _ K _ _
    have hprod1 : (smearBoundedProd (lengthScale β : ℝ) f) = fun _ => (1 : ℝ) := by
      funext σ; simp [smearBoundedProd]
    rw [hprod1, integral_const, probReal_univ, integral_const, probReal_univ, sub_self, abs_zero]
    positivity
  · choose Bf hBf using fun i : Fin ℓ => (hf i).1
    let B₀ : ℝ := max 1 (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hℓ_pos⟩⟩) Bf)
    have hB₀_ge1 : 1 ≤ B₀ := le_max_left _ _
    have hB₀_pos : 0 < B₀ := lt_of_lt_of_le zero_lt_one hB₀_ge1
    have hf_bdd : ∀ (i : Fin ℓ) (x : Space), |f i x| ≤ B₀ := fun i x =>
      (hBf i x).trans ((Finset.le_sup' Bf (Finset.mem_univ i)).trans (le_max_right _ _))
    have hf_supp : ∀ (i : Fin ℓ) (x : Space), L < ‖x‖ → f i x = 0 := fun i => (hf i).2.1
    let C_exp : ℝ := max (C_e1 * L ^ 3 * B₀) (C_e2 * (1 + L) ^ 8 * B₀ ^ 2)
    let E_mom : ℝ := ((2 * ℓ).factorial : ℝ) * (2 * Real.exp (2 * C_exp))
    let M₀ : ℝ := max 1 (E_mom + 1)
    have hM₀_ge1 : 1 ≤ M₀ := le_max_left _ _
    have hM₀_pow : E_mom ≤ M₀ ^ (2 * ℓ) := by
      have h1 : E_mom ≤ M₀ := (lt_add_one E_mom).le.trans (le_max_right _ _)
      calc E_mom ≤ M₀ ^ 1 := by simpa using h1
        _ ≤ M₀ ^ (2 * ℓ) := pow_le_pow_right₀ hM₀_ge1 (by omega)
    let A_tv : ℝ := C_tv * 125 * (6 * (20 / ν) ^ 3)
    have hA_tv_pos : 0 < A_tv := by dsimp [A_tv]; positivity
    let C_f : ℝ := 2 * M₀ ^ ℓ * √A_tv + 1
    have hCf_pos : 0 < C_f := by dsimp [C_f]; positivity
    refine ⟨C_f, hCf_pos, ?_⟩
    have hR_big : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        max 100 (R₀ : ℝ) ≤ (lengthScale β : ℝ) :=
      (lengthScale_tendsto_atTop h).eventually (eventually_ge_atTop _)
    filter_upwards [self_mem_nhdsWithin, hR_big, hexp_ev,
      h.upstream.plus_state_exists, tendsto_orderedBallState_uniform h] with
      β hβ_gt hR_bigβ hexpβ hplus_lim hball_unif
    intro R K hLK hK10
    have hβ_gt' : criticalCoupling < β := hβ_gt
    have hβ_nn : 0 ≤ β := criticalCoupling_nonneg.trans hβ_gt'.le
    have hR100 : 100 ≤ R := (le_max_left 100 (R₀ : ℝ)).trans hR_bigβ
    have hR1 : 1 ≤ R := by linarith
    have hR₀_le : R₀ ≤ lengthScale β :=
      Nat.cast_le.mp ((le_max_right 100 (R₀ : ℝ)).trans hR_bigβ)
    obtain ⟨hPR_lim, _, hPR_tv⟩ := hthm24 β hβ_gt' hR₀_le
    set P_R := fieldState β (fun _ => (criticalScale R)⁻¹)
    set Q := tiltedPlusState β K R
    set B := tiltedBallState β K R
    have hball_lim := hball_unif (2 * K) R
    have hQ_lim := tendsto_plusBoxLaw_tiltedPlusState (by linarith : 0 ≤ K) hR1 hplus_lim
    have hB_lim := tendsto_couplingLaw_tiltedBallState (by linarith : 0 ≤ K) hR1 hball_lim
    -- Unpack opaque geometry & cover for `(W, Γ, Sigma', V)`!
    obtain ⟨W, Sigma', q, centers, hcube_W, hΓ_Sig, hsep, hSig_ball, hW_ball, hq_le, hcover⟩ :=
      step2_Q_to_B_geometry_and_cover (r := lengthScale β) rfl hL1 hLK hK10 hR100
    let Γ : Finset Site := outerBoundary W
    let V : Finset Site := outerBoundary Sigma'
    -- Common coupling hypotheses for `coupling β` and `orderedBallCoupling β (2 * K) R`.
    have hJβ_symm : ∀ u v : Site, coupling β u v = coupling β v u := fun u v => by
      unfold coupling
      have : Adjacent u v ↔ Adjacent v u := by
        unfold Adjacent; exact Eq.congr (Finset.sum_congr rfl fun i _ => abs_sub_comm _ _) rfl
      simp [this]
    have hJβ_nn : ∀ u v : Site, ¬ Adjacent u v → coupling β u v = 0 := fun u v hnot => by
      unfold coupling; rw [if_neg hnot]
    have hJβ_bdd : ∀ u v : Site, |coupling β u v| ≤ β := fun u v => by
      unfold coupling; split_ifs <;> simp [abs_of_nonneg hβ_nn, hβ_nn]
    let J_ball := orderedBallCoupling β (2 * K) R
    have hJb_symm : ∀ u v : Site, J_ball u v = J_ball v u := fun u v => by
      dsimp [J_ball, orderedBallCoupling]
      have hadj : Adjacent u v ↔ Adjacent v u := by
        unfold Adjacent; exact Eq.congr (Finset.sum_congr rfl fun i _ => abs_sub_comm _ _) rfl
      by_cases h1 : Adjacent u v
      · rw [if_pos h1, if_pos (hadj.mp h1)]; simp [and_comm]
      · rw [if_neg h1, if_neg (mt hadj.mpr h1)]
    have hJb_nn : ∀ u v : Site, ¬ Adjacent u v → J_ball u v = 0 := fun u v hnot => by
      dsimp [J_ball, orderedBallCoupling]; rw [if_neg hnot]
    have hJb_bdd : ∀ u v : Site, |J_ball u v| ≤ β := fun u v => by
      dsimp [J_ball, orderedBallCoupling]
      split_ifs
      · exact (abs_of_nonneg hβ_nn).trans_le le_rfl
      · rw [abs_of_nonneg criticalCoupling_nonneg]; exact hβ_gt'.le
      · simpa using hβ_nn
    -- Stabilizing field lemma for `plusBoxLaw`: for `n ≥ T.sup supNorm + 2`, `boundaryField β (cube n) 1 = 0` on `T`!
    have hg_plus_stab : ∀ (T : Finset Site) (g_loc : Site → ℝ),
        ∀ᶠ n : ℕ in atTop, ∀ u ∈ T,
          g_loc u + boundaryField β (cube n) (fun _ => 1) u = g_loc u := by
      intro T g_loc
      filter_upwards [eventually_ge_atTop (T.sup supNorm + 2)] with n hn u hu
      have hemp : neighbours u \ cube n = ∅ := by
        rw [Finset.sdiff_eq_empty_iff_subset]
        intro w hw
        have hadj : Adjacent u w := (mem_neighbours_iff u w).mp hw
        rw [cube, Fintype.mem_piFinset]; intro i; simp only [Finset.mem_Icc]
        have hu_sup : (u i).natAbs ≤ n - 2 := by
          have h1 : supNorm u ≤ T.sup supNorm := Finset.le_sup hu
          have h2 : (u i).natAbs ≤ supNorm u :=
            Finset.le_sup (f := fun j : Fin 3 => (u j).natAbs) (Finset.mem_univ i)
          omega
        have hadj_i : |u i - w i| ≤ 1 := by
          have hle := Finset.single_le_sum (f := fun j : Fin 3 => |u j - w j|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
          unfold Adjacent at hadj; rw [hadj] at hle; exact hle
        have h3 : |u i| ≤ ((n - 2 : ℕ) : ℤ) := by
          rw [← Int.natCast_natAbs]; exact_mod_cast hu_sup
        have := abs_le.mp h3; have := abs_le.mp hadj_i; omega
      unfold boundaryField
      rw [hemp, Finset.sum_empty, mul_zero, add_zero]
    -- 1. Markov agreement on `Sigma'` (`V = outerBoundary Sigma'`): `condOn Q V η = condOn P_R V η = condOn B V η` on `Γ ⊆ Sigma'`!
    have hcond_Sig : ∀ (η : Site → Bool) (τ : Γ → Bool),
        (condOn (Q : Measure _) V η).real {σ : Site → Bool | ∀ x : Γ, σ x.1 = τ x} =
          (condOn (P_R : Measure _) V η).real {σ : Site → Bool | ∀ x : Γ, σ x.1 = τ x} ∧
        (condOn (B : Measure _) V η).real {σ : Site → Bool | ∀ x : Γ, σ x.1 = τ x} =
          (condOn (P_R : Measure _) V η).real {σ : Site → Bool | ∀ x : Γ, σ x.1 = τ x} := by
      intro η τ
      let A_τ := {σ : Site → Bool | ∀ x : Γ, σ x.1 = τ x}
      have hA_meas := measurableSet_cyl_subtype Γ τ
      have hA_dep : ∀ σ₁ σ₂ : Site → Bool, (∀ x ∈ Sigma', σ₁ x = σ₂ x) →
          (σ₁ ∈ A_τ ↔ σ₂ ∈ A_τ) := fun σ₁ σ₂ h =>
        ⟨fun h1 x => (h x.1 (hΓ_Sig x.2)).symm.trans (h1 x),
         fun h2 x => (h x.1 (hΓ_Sig x.2)).trans (h2 x)⟩
      have hQ_eq := (condOn_limit_eq_gibbsMean Sigma' (coupling β) β hJβ_symm hJβ_nn hJβ_bdd
        (fun n u => shellField K R u + boundaryField β (cube n) (fun _ => 1) u)
        (shellField K R) (hg_plus_stab _ _) Q hQ_lim η).2 A_τ hA_meas hA_dep
      have hPR_eq := (condOn_limit_eq_gibbsMean Sigma' (coupling β) β hJβ_symm hJβ_nn hJβ_bdd
        (fun _ _ => (criticalScale R)⁻¹) (fun _ => (criticalScale R)⁻¹)
        (Eventually.of_forall fun _ _ _ => rfl) P_R hPR_lim η).2 A_τ hA_meas hA_dep
      have hB_eq := (condOn_limit_eq_gibbsMean Sigma' J_ball β hJb_symm hJb_nn hJb_bdd
        (fun _ => shellField K R) (shellField K R)
        (Eventually.of_forall fun _ _ _ => rfl) B hB_lim η).2 A_τ hA_meas hA_dep
      have hJb_on_Sig : ∀ u : Sigma', ∀ w : Site, J_ball u.1 w = coupling β u.1 w := fun u w => by
        by_cases hadj : Adjacent u.1 w
        · obtain ⟨_, _, hnb⟩ := hSig_ball u.1 u.2
          obtain ⟨hu2, hw2⟩ := hnb w hadj
          dsimp [J_ball, orderedBallCoupling, coupling]
          rw [if_pos hadj, if_pos ⟨hu2.le, hw2.le⟩, if_pos hadj]
        · rw [hJb_nn _ _ hadj, hJβ_nn _ _ hadj]
      have hfield_on_Sig : ∀ u : Sigma', shellField K R u.1 = (criticalScale R)⁻¹ := fun u => by
        obtain ⟨hu1, hu2, _⟩ := hSig_ball u.1 u.2
        unfold shellField shellInd
        rw [if_pos ⟨hu1, hu2⟩, mul_one]
      have hJ_sub_eq : (fun u v : Sigma' => J_ball u.1 v.1) =
          (fun u v : Sigma' => coupling β u.1 v.1) :=
        funext fun u => funext fun v => hJb_on_Sig u v.1
      have hh_Q_PR : (fun u : Sigma' => shellField K R u.1 + ∑ w ∈ V, coupling β u.1 w * spin (η w)) =
          (fun u : Sigma' => (criticalScale R)⁻¹ + ∑ w ∈ V, coupling β u.1 w * spin (η w)) :=
        funext fun u => by rw [hfield_on_Sig u]
      have hh_B_PR : (fun u : Sigma' => shellField K R u.1 + ∑ w ∈ V, J_ball u.1 w * spin (η w)) =
          (fun u : Sigma' => (criticalScale R)⁻¹ + ∑ w ∈ V, coupling β u.1 w * spin (η w)) :=
        funext fun u => by
          rw [hfield_on_Sig u]
          congr 1
          exact Finset.sum_congr rfl fun w _ => by rw [hJb_on_Sig u w]
      rw [hQ_eq, hPR_eq, hB_eq, hJ_sub_eq, hh_Q_PR, hh_B_PR]
      exact ⟨rfl, rfl⟩
    -- Deduce `tvDistOn Γ Q B ≤ C_tv * (q : ℝ) * Real.exp (-(ν * (K / 10)))`!
    have hTV_Γ : tvDistOn Γ (Q : Measure _) (B : Measure _) ≤
        C_tv * (q : ℝ) * Real.exp (-(ν * (K / 10))) := by
      refine tvDistOn_le_of_condOn_bound Γ V Q B (by positivity) fun η₁ η₂ => ?_
      have heq_tv : tvDistOn Γ (condOn (Q : Measure _) V η₁) (condOn (B : Measure _) V η₂) =
          tvDistOn Γ (condOn (P_R : Measure _) V η₁) (condOn (P_R : Measure _) V η₂) := by
        unfold tvDistOn
        congr 1
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [(hcond_Sig η₁ τ).1, (hcond_Sig η₂ τ).2]
      rw [heq_tv]
      exact hPR_tv q centers Γ V (K / 10) (by linarith) hcover hsep η₁ η₂
    -- 2. Markov agreement on `W` (`Γ = outerBoundary W`): `tvDistOn W Q B ≤ tvDistOn Γ Q B`!
    have hTV_W : tvDistOn W (Q : Measure _) (B : Measure _) ≤
        C_tv * (q : ℝ) * Real.exp (-(ν * (K / 10))) := by
      refine (tvDistOn_le_of_markov_condOn_eq W Γ Q B ?_ ?_).trans hTV_Γ
      · intro ξ
        exact (condOn_limit_eq_gibbsMean W (coupling β) β hJβ_symm hJβ_nn hJβ_bdd
          (fun n u => shellField K R u + boundaryField β (cube n) (fun _ => 1) u)
          (shellField K R) (hg_plus_stab _ _) Q hQ_lim (extend Γ ξ)).1
      · intro ξ ω
        let A_ω := {σ : Site → Bool | ∀ x : W, σ x.1 = ω x}
        have hA_meas := measurableSet_cyl_subtype W ω
        have hA_dep : ∀ σ₁ σ₂ : Site → Bool, (∀ x ∈ W, σ₁ x = σ₂ x) →
            (σ₁ ∈ A_ω ↔ σ₂ ∈ A_ω) := fun σ₁ σ₂ h =>
          ⟨fun h1 x => (h x.1 x.2).symm.trans (h1 x),
           fun h2 x => (h x.1 x.2).trans (h2 x)⟩
        have hQ_W := (condOn_limit_eq_gibbsMean W (coupling β) β hJβ_symm hJβ_nn hJβ_bdd
          (fun n u => shellField K R u + boundaryField β (cube n) (fun _ => 1) u)
          (shellField K R) (hg_plus_stab _ _) Q hQ_lim (extend Γ ξ)).2 A_ω hA_meas hA_dep
        have hB_W := (condOn_limit_eq_gibbsMean W J_ball β hJb_symm hJb_nn hJb_bdd
          (fun _ => shellField K R) (shellField K R)
          (Eventually.of_forall fun _ _ _ => rfl) B hB_lim (extend Γ ξ)).2 A_ω hA_meas hA_dep
        have hJb_on_W : ∀ u : W, ∀ w : Site, J_ball u.1 w = coupling β u.1 w := fun u w => by
          by_cases hadj : Adjacent u.1 w
          · obtain ⟨hu2, hw2⟩ := hW_ball u.1 u.2 w hadj
            dsimp [J_ball, orderedBallCoupling, coupling]
            rw [if_pos hadj, if_pos ⟨hu2.le, hw2.le⟩, if_pos hadj]
          · rw [hJb_nn _ _ hadj, hJβ_nn _ _ hadj]
        have hJ_W_eq : (fun u v : W => J_ball u.1 v.1) = (fun u v : W => coupling β u.1 v.1) :=
          funext fun u => funext fun v => hJb_on_W u v.1
        have hh_W_eq : (fun u : W => shellField K R u.1 + ∑ w ∈ Γ, J_ball u.1 w * spin (extend Γ ξ w)) =
            (fun u : W => shellField K R u.1 + ∑ w ∈ Γ, coupling β u.1 w * spin (extend Γ ξ w)) :=
          funext fun u => by
            congr 1; exact Finset.sum_congr rfl fun w _ => by rw [hJb_on_W u w]
        rw [hQ_W, hB_W, hJ_W_eq, hh_W_eq]
    -- 3. Absorb `q ≤ 125 * K ^ 3` into `Real.exp (-((ν / 20) * K))` and apply `sec3_step2_tv_moment_diff`!
    have hε_bd : C_tv * (q : ℝ) * Real.exp (-(ν * (K / 10))) ≤
        A_tv * Real.exp (-((ν / 20) * K)) := by
      have hfac := Real.pow_div_factorial_le_exp (x := (ν / 20) * K) (by positivity) 3
      have hfac3 : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num
      rw [hfac3, div_le_iff₀ (by norm_num : (0 : ℝ) < 6)] at hfac
      have hK3 : K ^ 3 ≤ (6 * (20 / ν) ^ 3) * Real.exp ((ν / 20) * K) := by
        have hid : K ^ 3 = (20 / ν) ^ 3 * ((ν / 20) * K) ^ 3 := by field_simp [hν_pos.ne']
        rw [hid]
        calc (20 / ν) ^ 3 * ((ν / 20) * K) ^ 3
            ≤ (20 / ν) ^ 3 * (Real.exp ((ν / 20) * K) * 6) :=
              mul_le_mul_of_nonneg_left hfac (by positivity)
          _ = (6 * (20 / ν) ^ 3) * Real.exp ((ν / 20) * K) := by ring
      calc C_tv * (q : ℝ) * Real.exp (-(ν * (K / 10)))
          ≤ C_tv * (125 * K ^ 3) * Real.exp (-(ν * (K / 10))) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq_le hC_tv_pos.le)
              (Real.exp_pos _).le
        _ = (C_tv * 125) * (K ^ 3 * Real.exp (-(ν * (K / 10)))) := by ring
        _ ≤ (C_tv * 125) * ((6 * (20 / ν) ^ 3) * Real.exp ((ν / 20) * K) *
              Real.exp (-(ν * (K / 10)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hK3 (Real.exp_pos _).le) (by positivity)
        _ = A_tv * (Real.exp ((ν / 20) * K) * Real.exp (-(ν * (K / 10)))) := by
            dsimp [A_tv]; ring
        _ = A_tv * Real.exp (-((ν / 20) * K)) := by
            rw [← Real.exp_add]; congr 2; ring
    have hF_dep_W : ∀ σ τ : Site → Bool, (∀ x ∈ W, σ x = τ x) →
        smearBoundedProd R f σ = smearBoundedProd R f τ := fun σ τ h => by
      unfold smearBoundedProd
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [smearBounded_eq_finset_sum (by linarith : 0 ≤ L) hR1 (hf_supp i) hcube_W,
          smearBounded_eq_finset_sum (by linarith : 0 ≤ L) hR1 (hf_supp i) hcube_W]
      congr 1
      exact Finset.sum_congr rfl fun z hz => by rw [h z hz]
    -- Second moment bounds under `Q` and `B` from Step 1!
    have hQ2 : ∫ σ, (smearBoundedProd R f σ) ^ 2 ∂(Q : Measure _) ≤ (M₀ ^ ℓ) ^ 2 := by
      rw [← pow_mul, Nat.mul_comm ℓ 2]
      refine prod_sq_moment_le_of_even_moments (Q : Measure _) (fun i => smearBounded R (f i))
        hM₀_ge1
        (fun i => (continuous_and_bdd_smearBounded (by linarith : 0 ≤ L) hR1 (hf_supp i)).1.measurable)
        (fun i => by
          obtain ⟨_, B_i, _, hBi⟩ :=
            continuous_and_bdd_smearBounded (by linarith : 0 ≤ L) hR1 (hf_supp i)
          exact ⟨B_i, hBi⟩)
        fun i => ?_
      obtain ⟨hc_i, _, _, hb_i⟩ :=
        continuous_and_bdd_smearBounded (by linarith : 0 ≤ L) hR1 (hf_supp i)
      have hp := (hexpβ L K B₀ (f i) hL1 hLK hB₀_pos.le (hf_bdd i) (hf_supp i) 1).2.1
      have hm := (hexpβ L K B₀ (f i) hL1 hLK hB₀_pos.le (hf_bdd i) (hf_supp i) (-1)).2.1
      have h2C : C_exp * (|(1 : ℝ)| + (1 : ℝ) ^ 2) = 2 * C_exp := by norm_num; ring
      have h2Cn : C_exp * (|(-1 : ℝ)| + (-1 : ℝ) ^ 2) = 2 * C_exp := by norm_num; ring
      rw [h2C] at hp; rw [h2Cn] at hm
      exact (even_moment_le_of_exp_bound (Q : Measure _) hc_i hb_i hp hm ℓ).trans hM₀_pow
    have hB2 : ∫ σ, (smearBoundedProd R f σ) ^ 2 ∂(B : Measure _) ≤ (M₀ ^ ℓ) ^ 2 := by
      rw [← pow_mul, Nat.mul_comm ℓ 2]
      refine prod_sq_moment_le_of_even_moments (B : Measure _) (fun i => smearBounded R (f i))
        hM₀_ge1
        (fun i => (continuous_and_bdd_smearBounded (by linarith : 0 ≤ L) hR1 (hf_supp i)).1.measurable)
        (fun i => by
          obtain ⟨_, B_i, _, hBi⟩ :=
            continuous_and_bdd_smearBounded (by linarith : 0 ≤ L) hR1 (hf_supp i)
          exact ⟨B_i, hBi⟩)
        fun i => ?_
      obtain ⟨hc_i, _, _, hb_i⟩ :=
        continuous_and_bdd_smearBounded (by linarith : 0 ≤ L) hR1 (hf_supp i)
      have hp := (hexpβ L K B₀ (f i) hL1 hLK hB₀_pos.le (hf_bdd i) (hf_supp i) 1).2.2 hball_lim
      have hm := (hexpβ L K B₀ (f i) hL1 hLK hB₀_pos.le (hf_bdd i) (hf_supp i) (-1)).2.2 hball_lim
      have h2C : C_exp * (|(1 : ℝ)| + (1 : ℝ) ^ 2) = 2 * C_exp := by norm_num; ring
      have h2Cn : C_exp * (|(-1 : ℝ)| + (-1 : ℝ) ^ 2) = 2 * C_exp := by norm_num; ring
      rw [h2C] at hp; rw [h2Cn] at hm
      exact (even_moment_le_of_exp_bound (B : Measure _) hc_i hb_i hp hm ℓ).trans hM₀_pow
    have hdiff_tv := Sec3ThreeLawsCore.sec3_step2_tv_moment_diff W Q B
      (smearBoundedProd R f) hF_dep_W (by positivity) (by positivity : 0 ≤ M₀ ^ ℓ)
      (hTV_W.trans hε_bd) hQ2 hB2
    have hsqrt_eq : √(A_tv * Real.exp (-((ν / 20) * K))) = √A_tv * Real.exp (-(c_QB * K)) := by
      rw [Real.sqrt_mul hA_tv_pos.le]
      congr 1
      have hsq : Real.exp (-((ν / 20) * K)) = (Real.exp (-(c_QB * K))) ^ 2 := by
        rw [sq, ← Real.exp_add]; congr 1; dsimp [c_QB]; ring
      rw [hsq, Real.sqrt_sq (Real.exp_pos _).le]
    rw [hsqrt_eq] at hdiff_tv
    exact hdiff_tv.trans (by
      calc 2 * M₀ ^ ℓ * (√A_tv * Real.exp (-(c_QB * K)))
          = (2 * M₀ ^ ℓ * √A_tv) * Real.exp (-(c_QB * K)) := by ring
        _ ≤ C_f * Real.exp (-(c_QB * K)) :=
            mul_le_mul_of_nonneg_right (by dsimp [C_f]; linarith) (Real.exp_pos _).le)

/-- **Theorem 3.1 Step 2 (Full Three-Law Comparison, version 3 eq. `(3.3)`):**
For every `δ' ∈ (0, 1/2]` there exists `c > 0` (independent of `L`, `f`, `K`, `β`) such that for
every `1 ≤ L`, every `ℓ : ℕ`, and every `f : Fin ℓ → Space → ℝ` with `∀ i, IsBallTest L (f i)`,
there exists `C_f > 0` (independent of `K` and `β`) such that eventually as `β ↓ β_c`, whenever
`IsGoodTemp δ' β` holds and `4 * L ≤ K`:
`|(∫ σ, smearBoundedProd R f σ ∂plusState β) - (∫ σ, smearBoundedProd R f σ ∂tiltedBallState β K R)| ≤ C_f * Real.exp (-(c * K))`. -/
theorem thm_3_1_step2_three_laws_comparison {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ)
    (hGap : ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 ∧
      ∀ (δ' : ℝ), 0 < δ' → δ' ≤ 1 / 2 →
        ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
          ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
            IsGoodTemp δ' β →
            ∀ x : Site, ⌊c₁ * (firstExcessScale β δ : ℝ)⌋₊ ≤ supNorm x →
              0 ≤ truncPair β 0 x ∧
              truncPair β 0 x ≤
                C * criticalA (firstExcessScale β δ) *
                  Real.exp (-(c * (supNorm x : ℝ) / (firstExcessScale β δ : ℝ))))
    {δ' : ℝ} (hδ'0 : 0 < δ') (hδ'1 : δ' ≤ 1 / 2) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {L : ℝ} (_hL1 : 1 ≤ L) {ℓ : ℕ} (f : Fin ℓ → Space → ℝ)
        (_hf : ∀ i : Fin ℓ, IsBallTest L (f i)),
        ∃ C_f : ℝ, 0 < C_f ∧
          ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
            IsGoodTemp δ' β →
            let R : ℝ := (lengthScale β : ℝ)
            ∀ K : ℝ, 4 * L ≤ K →
              |(∫ σ, smearBoundedProd R f σ ∂(plusState β : Measure (Site → Bool))) -
               (∫ σ, smearBoundedProd R f σ ∂(tiltedBallState β K R : Measure (Site → Bool)))| ≤
                C_f * Real.exp (-(c * K)) := by
  obtain ⟨c_PQ, hc_PQ, hPQ_all⟩ := step2_P_to_Q_bound h hGap hδ'0 hδ'1
  obtain ⟨c_QB, hc_QB, hQB_all⟩ := step2_Q_to_B_bound h
  obtain ⟨C_e1, C_e2, _, _, hexp_ev⟩ := thm_3_1_step1_three_laws_exp_moments h
  let c : ℝ := min c_PQ c_QB
  have hc_pos : 0 < c := lt_min hc_PQ hc_QB
  refine ⟨c, hc_pos, ?_⟩
  intro L hL1 ℓ f hf
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ_pos
  · refine ⟨1, zero_lt_one, ?_⟩
    filter_upwards with β _ _ K _
    have hprod1 : (smearBoundedProd (lengthScale β : ℝ) f) = fun _ => (1 : ℝ) := by
      funext σ; simp [smearBoundedProd]
    rw [hprod1, integral_const, probReal_univ, integral_const, probReal_univ, sub_self, abs_zero]
    positivity
  · obtain ⟨C_PQ, hC_PQ, hPQ_ev⟩ := hPQ_all hL1 f hf
    obtain ⟨C_QB, hC_QB, hQB_ev⟩ := hQB_all hL1 f hf
    choose Bf hBf using fun i : Fin ℓ => (hf i).1
    let B₀ : ℝ := max 1 (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hℓ_pos⟩⟩) Bf)
    have hB₀_pos : 0 < B₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hf_bdd : ∀ (i : Fin ℓ) (x : Space), |f i x| ≤ B₀ := fun i x =>
      (hBf i x).trans ((Finset.le_sup' Bf (Finset.mem_univ i)).trans (le_max_right _ _))
    have hf_supp : ∀ (i : Fin ℓ) (x : Space), L < ‖x‖ → f i x = 0 := fun i => (hf i).2.1
    let C_exp : ℝ := max (C_e1 * L ^ 3 * B₀) (C_e2 * (1 + L) ^ 8 * B₀ ^ 2)
    let E_mom : ℝ := ((2 * ℓ).factorial : ℝ) * (2 * Real.exp (2 * C_exp))
    let M₀ : ℝ := max 1 (E_mom + 1)
    have hM₀_ge1 : 1 ≤ M₀ := le_max_left _ _
    have hM₀_pow : E_mom ≤ M₀ ^ (2 * ℓ) := by
      have h1 : E_mom ≤ M₀ := (lt_add_one E_mom).le.trans (le_max_right _ _)
      calc E_mom ≤ M₀ ^ 1 := by simpa using h1
        _ ≤ M₀ ^ (2 * ℓ) := pow_le_pow_right₀ hM₀_ge1 (by omega)
    let C_small : ℝ := (2 * M₀ ^ ℓ + 2) * Real.exp (10 * c)
    let C_f : ℝ := max (C_PQ + C_QB) C_small
    have hCf_pos : 0 < C_f := lt_of_lt_of_le (add_pos hC_PQ hC_QB) (le_max_left _ _)
    refine ⟨C_f, hCf_pos, ?_⟩
    have hR_ge1 : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, (1 : ℝ) ≤ (lengthScale β : ℝ) :=
      (lengthScale_tendsto_atTop h).eventually (eventually_ge_atTop 1)
    filter_upwards [hPQ_ev, hQB_ev, hexp_ev, hR_ge1, tendsto_orderedBallState_uniform h] with
      β hPQβ hQBβ hexpβ hR1 hball_unif hgood
    intro R K hLK
    have hK_nn : 0 ≤ K := by linarith
    by_cases hK10 : 10 ≤ K
    · -- Large `K ≥ 10`: combine `P → Q` and `Q → B`!
      have h1 := hPQβ hgood K hLK
      have h2 := hQBβ K hLK hK10
      have hexp1 : Real.exp (-(c_PQ * K)) ≤ Real.exp (-(c * K)) :=
        Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hK_nn))
      have hexp2 : Real.exp (-(c_QB * K)) ≤ Real.exp (-(c * K)) :=
        Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) hK_nn))
      set IP := ∫ σ, smearBoundedProd R f σ ∂(plusState β : Measure _)
      set IQ := ∫ σ, smearBoundedProd R f σ ∂(tiltedPlusState β K R : Measure _)
      set IB := ∫ σ, smearBoundedProd R f σ ∂(tiltedBallState β K R : Measure _)
      calc |IP - IB| = |(IP - IQ) + (IQ - IB)| := by ring_nf
        _ ≤ |IP - IQ| + |IQ - IB| := abs_add_le _ _
        _ ≤ C_PQ * Real.exp (-(c_PQ * K)) + C_QB * Real.exp (-(c_QB * K)) := add_le_add h1 h2
        _ ≤ C_PQ * Real.exp (-(c * K)) + C_QB * Real.exp (-(c * K)) :=
            add_le_add (mul_le_mul_of_nonneg_left hexp1 hC_PQ.le)
              (mul_le_mul_of_nonneg_left hexp2 hC_QB.le)
        _ = (C_PQ + C_QB) * Real.exp (-(c * K)) := by ring
        _ ≤ C_f * Real.exp (-(c * K)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    · -- Moderate `4 * L ≤ K < 10`: bound `|E_P|` and `|E_B|` directly via Step 1!
      push Not at hK10
      have hball_lim := hball_unif (2 * K) R
      have habs_le_of_sq : ∀ (ν : ProbabilityMeasure (Site → Bool)),
          (∀ i : Fin ℓ,
            (∫ σ, Real.exp (1 * smearBounded R (f i) σ) ∂(ν : Measure _)) ≤ Real.exp (2 * C_exp) ∧
            (∫ σ, Real.exp ((-1) * smearBounded R (f i) σ) ∂(ν : Measure _)) ≤ Real.exp (2 * C_exp)) →
          |∫ σ, smearBoundedProd R f σ ∂(ν : Measure _)| ≤ M₀ ^ ℓ + 1 := by
        intro ν hν_exp
        have hsq : ∫ σ, (smearBoundedProd R f σ) ^ 2 ∂(ν : Measure _) ≤ M₀ ^ (2 * ℓ) := by
          refine prod_sq_moment_le_of_even_moments (ν : Measure _) (fun i => smearBounded R (f i))
            hM₀_ge1
            (fun i => (continuous_and_bdd_smearBounded (by linarith : 0 ≤ L) hR1 (hf_supp i)).1.measurable)
            (fun i => by
              obtain ⟨_, B_i, _, hBi⟩ :=
                continuous_and_bdd_smearBounded (by linarith : 0 ≤ L) hR1 (hf_supp i)
              exact ⟨B_i, hBi⟩)
            fun i => ?_
          obtain ⟨hc_i, _, _, hb_i⟩ :=
            continuous_and_bdd_smearBounded (by linarith : 0 ≤ L) hR1 (hf_supp i)
          exact (even_moment_le_of_exp_bound (ν : Measure _) hc_i hb_i
            (hν_exp i).1 (hν_exp i).2 ℓ).trans hM₀_pow
        obtain ⟨hpr_c, M_pr, _, hpr_b⟩ :=
          continuous_and_bdd_smearBoundedProd (by linarith : 0 ≤ L) hR1 hf_supp
        have hint_abs : Integrable (fun σ => |smearBoundedProd R f σ|) (ν : Measure _) :=
          Integrable.of_bound (continuous_abs.comp hpr_c).aestronglyMeasurable M_pr
            (Eventually.of_forall fun σ => by rw [Real.norm_eq_abs, abs_abs]; exact hpr_b σ)
        have hint_sq : Integrable (fun σ => (smearBoundedProd R f σ) ^ 2) (ν : Measure _) :=
          Integrable.of_bound (hpr_c.pow 2).aestronglyMeasurable (M_pr ^ 2)
            (Eventually.of_forall fun σ => by
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
              simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hpr_b σ) 2)
        have hM_pos : 0 < M₀ ^ ℓ := pow_pos (lt_of_lt_of_le zero_lt_one hM₀_ge1) ℓ
        have hpt : ∀ σ : Site → Bool,
            |smearBoundedProd R f σ| ≤
              (1 / (2 * M₀ ^ ℓ)) * (smearBoundedProd R f σ) ^ 2 + M₀ ^ ℓ / 2 :=
          fun σ => by
            have hsq0 : 0 ≤ (|smearBoundedProd R f σ| - M₀ ^ ℓ) ^ 2 / (2 * M₀ ^ ℓ) := by positivity
            have halg : (1 / (2 * M₀ ^ ℓ)) * (smearBoundedProd R f σ) ^ 2 + M₀ ^ ℓ / 2 -
                |smearBoundedProd R f σ| =
                (|smearBoundedProd R f σ| - M₀ ^ ℓ) ^ 2 / (2 * M₀ ^ ℓ) := by
              rw [← sq_abs (smearBoundedProd R f σ)]; field_simp [hM_pos.ne']; ring
            linarith
        have hsum_int : Integrable
            (fun σ => (1 / (2 * M₀ ^ ℓ)) * (smearBoundedProd R f σ) ^ 2) (ν : Measure _) :=
          hint_sq.const_mul _
        have hrhs_int : Integrable
            (fun σ => (1 / (2 * M₀ ^ ℓ)) * (smearBoundedProd R f σ) ^ 2 + M₀ ^ ℓ / 2)
            (ν : Measure _) :=
          hsum_int.add (integrable_const _)
        have hmono := (abs_integral_le_integral_abs).trans
          (integral_mono hint_abs hrhs_int hpt)
        rw [integral_add hsum_int (integrable_const _), integral_const_mul,
          integral_const, probReal_univ, one_smul] at hmono
        have hdiv_le : (1 / (2 * M₀ ^ ℓ)) * ∫ σ, (smearBoundedProd R f σ) ^ 2 ∂(ν : Measure _) ≤
            M₀ ^ ℓ / 2 := by
          calc (1 / (2 * M₀ ^ ℓ)) * ∫ σ, (smearBoundedProd R f σ) ^ 2 ∂(ν : Measure _)
              ≤ (1 / (2 * M₀ ^ ℓ)) * M₀ ^ (2 * ℓ) :=
                mul_le_mul_of_nonneg_left hsq (by positivity)
            _ = (1 / (2 * M₀ ^ ℓ)) * (M₀ ^ ℓ) ^ 2 := by rw [← pow_mul, Nat.mul_comm ℓ 2]
            _ = M₀ ^ ℓ / 2 := by field_simp [hM_pos.ne']
        linarith
      have h2C : C_exp * (|(1 : ℝ)| + (1 : ℝ) ^ 2) = 2 * C_exp := by norm_num; ring
      have h2Cn : C_exp * (|(-1 : ℝ)| + (-1 : ℝ) ^ 2) = 2 * C_exp := by norm_num; ring
      have hP_abs : |∫ σ, smearBoundedProd R f σ ∂(plusState β : Measure _)| ≤ M₀ ^ ℓ + 1 :=
        habs_le_of_sq (plusState β) fun i => by
          have hp := (hexpβ L K B₀ (f i) hL1 hLK hB₀_pos.le (hf_bdd i) (hf_supp i) 1).1
          have hm := (hexpβ L K B₀ (f i) hL1 hLK hB₀_pos.le (hf_bdd i) (hf_supp i) (-1)).1
          rw [h2C] at hp; rw [h2Cn] at hm; exact ⟨hp, hm⟩
      have hB_abs : |∫ σ, smearBoundedProd R f σ ∂(tiltedBallState β K R : Measure _)| ≤ M₀ ^ ℓ + 1 :=
        habs_le_of_sq (tiltedBallState β K R) fun i => by
          have hp := (hexpβ L K B₀ (f i) hL1 hLK hB₀_pos.le (hf_bdd i) (hf_supp i) 1).2.2 hball_lim
          have hm := (hexpβ L K B₀ (f i) hL1 hLK hB₀_pos.le (hf_bdd i) (hf_supp i) (-1)).2.2 hball_lim
          rw [h2C] at hp; rw [h2Cn] at hm; exact ⟨hp, hm⟩
      have h1_le_exp : (1 : ℝ) ≤ Real.exp (10 * c) * Real.exp (-(c * K)) := by
        rw [← Real.exp_add, Real.one_le_exp_iff]
        nlinarith [hc_pos]
      calc |(∫ σ, smearBoundedProd R f σ ∂(plusState β : Measure _)) -
            (∫ σ, smearBoundedProd R f σ ∂(tiltedBallState β K R : Measure _))|
          ≤ |∫ σ, smearBoundedProd R f σ ∂(plusState β : Measure _)| +
            |∫ σ, smearBoundedProd R f σ ∂(tiltedBallState β K R : Measure _)| := abs_sub _ _
        _ ≤ (M₀ ^ ℓ + 1) + (M₀ ^ ℓ + 1) := add_le_add hP_abs hB_abs
        _ = (2 * M₀ ^ ℓ + 2) * 1 := by ring
        _ ≤ (2 * M₀ ^ ℓ + 2) * (Real.exp (10 * c) * Real.exp (-(c * K))) :=
            mul_le_mul_of_nonneg_left h1_le_exp (by positivity)
        _ = C_small * Real.exp (-(c * K)) := by dsimp [C_small]; ring
        _ ≤ C_f * Real.exp (-(c * K)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

/-! ### 7. Theorem 3.1 Step 3: Dominated Wick Series, Good-Temperature `O(3)` Moments, `m(β) b_R → M > 0`, and Post-Step-4 Consequences -/

private theorem doubleFactorial_odd_le : ∀ m : ℕ,
    Nat.doubleFactorial (2 * m - 1) ≤ 2 ^ m * m.factorial
  | 0 => by simp
  | k + 1 => by
    have h1 : 2 * (k + 1) - 1 = (2 * k) + 1 := by omega
    rw [h1, Nat.doubleFactorial_add_one (2 * k)]
    calc (2 * k + 1) * Nat.doubleFactorial (2 * k - 1)
        ≤ (2 * (k + 1)) * (2 ^ k * k.factorial) :=
          Nat.mul_le_mul (by omega) (doubleFactorial_odd_le k)
      _ = 2 ^ (k + 1) * (k + 1).factorial := by
          rw [Nat.pow_succ, Nat.factorial_succ]; ring

private theorem wick_term_le {A : ℝ} (_hA : 0 ≤ A) (m : ℕ) :
    √(Nat.doubleFactorial (2 * m - 1) : ℝ) * A ^ m / (m.factorial : ℝ) ≤
      (1 / 2 : ℝ) ^ m * √(Real.exp (8 * A ^ 2)) := by
  let lhs : ℝ := √(Nat.doubleFactorial (2 * m - 1) : ℝ) * A ^ m / (m.factorial : ℝ)
  let rhs : ℝ := (1 / 2 : ℝ) ^ m * √(Real.exp (8 * A ^ 2))
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hdf_le : (Nat.doubleFactorial (2 * m - 1) : ℝ) ≤ (2 : ℝ) ^ m * (m.factorial : ℝ) := by
    exact_mod_cast doubleFactorial_odd_le m
  have hrhs_nn : 0 ≤ rhs := by dsimp [rhs]; positivity
  have hpow_eq : (2 : ℝ) ^ m * (A ^ m) ^ 2 = ((1 / 2 : ℝ) ^ m) ^ 2 * (8 * A ^ 2) ^ m := by
    have h1 : (A ^ m) ^ 2 = (A ^ 2) ^ m := by rw [← pow_mul, mul_comm m 2, pow_mul]
    have h2 : ((1 / 2 : ℝ) ^ m) ^ 2 = (1 / 4 : ℝ) ^ m := by
      rw [← pow_mul, mul_comm m 2, pow_mul]; norm_num
    rw [h1, h2, ← mul_pow, ← mul_pow]; ring_nf
  have hsq : lhs ^ 2 ≤ rhs ^ 2 := by
    have hlhs2 : lhs ^ 2 =
        (Nat.doubleFactorial (2 * m - 1) : ℝ) * (A ^ m) ^ 2 / (m.factorial : ℝ) ^ 2 := by
      dsimp [lhs]; rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have halg : ((2 : ℝ) ^ m * (m.factorial : ℝ)) * (A ^ m) ^ 2 / (m.factorial : ℝ) ^ 2 =
        ((1 / 2 : ℝ) ^ m) ^ 2 * ((8 * A ^ 2) ^ m / (m.factorial : ℝ)) := by
      have h3 : ((2 : ℝ) ^ m * (m.factorial : ℝ)) * (A ^ m) ^ 2 / (m.factorial : ℝ) ^ 2 =
          ((2 : ℝ) ^ m * (A ^ m) ^ 2) / (m.factorial : ℝ) := by
        field_simp [hfac_pos.ne']
      rw [h3, hpow_eq, mul_div_assoc]
    calc lhs ^ 2
        = (Nat.doubleFactorial (2 * m - 1) : ℝ) * (A ^ m) ^ 2 / (m.factorial : ℝ) ^ 2 := hlhs2
      _ ≤ ((2 : ℝ) ^ m * (m.factorial : ℝ)) * (A ^ m) ^ 2 / (m.factorial : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hdf_le (sq_nonneg _)) (sq_nonneg _)
      _ = ((1 / 2 : ℝ) ^ m) ^ 2 * ((8 * A ^ 2) ^ m / (m.factorial : ℝ)) := halg
      _ ≤ ((1 / 2 : ℝ) ^ m) ^ 2 * Real.exp (8 * A ^ 2) :=
          mul_le_mul_of_nonneg_left
            (Real.pow_div_factorial_le_exp (x := 8 * A ^ 2) (by positivity) m) (sq_nonneg _)
      _ = rhs ^ 2 := by
          dsimp [rhs]; rw [mul_pow, Real.sq_sqrt (Real.exp_pos _).le]
  exact (le_abs_self lhs).trans (abs_le_of_sq_le_sq hsq hrhs_nn)

private theorem summable_wick_bound {M A : ℝ} (hM : 0 ≤ M) (hA : 0 ≤ A) :
    Summable fun m : ℕ =>
      (M * √(Nat.doubleFactorial (2 * m - 1) : ℝ) * A ^ m) / (m.factorial : ℝ) := by
  refine Summable.of_nonneg_of_le
    (fun m => by positivity)
    (fun m => ?_)
    ((summable_geometric_two.mul_right √(Real.exp (8 * A ^ 2))).mul_left M)
  rw [mul_assoc M, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (wick_term_le hA m) hM

private theorem one_le_gibbsMean_exp_odd {V : Type*} [Fintype V] [DecidableEq V]
    (J : V → V → ℝ) (Ψ : (V → Bool) → ℝ)
    (hodd : ∀ τ : V → Bool, Ψ (fun v => !τ v) = -Ψ τ) :
    1 ≤ gibbsMean J (fun _ => 0) (fun τ => Real.exp (Ψ τ)) := by
  have hflip := Sec3MinusAndNonVac.gibbsMean_neg_field_flip J (fun _ => 0)
    (fun τ => Real.exp (Ψ τ))
  simp only [neg_zero, hodd] at hflip
  have hpt : ∀ x : ℝ, 2 ≤ Real.exp x + Real.exp (-x) := fun x => by
    have h0 : 0 ≤ Real.exp (-x) * (Real.exp x - 1) ^ 2 := by positivity
    have h1 : Real.exp (-x) * Real.exp x = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have halg : Real.exp (-x) * (Real.exp x - 1) ^ 2 =
        (Real.exp (-x) * Real.exp x) * Real.exp x -
          2 * (Real.exp (-x) * Real.exp x) + Real.exp (-x) := by ring
    rw [h1] at halg
    linarith
  have hZ_pos : 0 < partitionFn J (fun _ => 0) := partitionFn_pos _ _
  have h2 : 2 ≤ gibbsMean J (fun _ => 0) (fun τ => Real.exp (Ψ τ)) +
      gibbsMean J (fun _ => 0) (fun τ => Real.exp (-Ψ τ)) := by
    unfold gibbsMean
    rw [← add_div, ← Finset.sum_add_distrib, le_div_iff₀ hZ_pos]
    unfold partitionFn
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun τ _ => ?_
    rw [← mul_add, mul_comm 2]
    exact mul_le_mul_of_nonneg_left (hpt (Ψ τ)) (weight_pos _ _ _).le
  linarith

/-- Spin-flip symmetry at zero external field gives `1 ≤ ∫ exp(X_R(1_Σ)) ∂μ_{2K, R}`. -/
private theorem one_le_integral_exp_orderedBallState {β K R : ℝ} (hK : 0 ≤ K) (hR : 1 ≤ R)
    (hball : Tendsto (fun n : ℕ => couplingLaw (orderedBallCoupling β (2 * K) R) (cube n) 0)
      atTop (𝓝 (orderedBallState β (2 * K) R))) :
    1 ≤ ∫ σ, Real.exp (smearBounded R (shellInd K) σ)
      ∂(orderedBallState β (2 * K) R : Measure (Site → Bool)) := by
  let Φ : (Site → Bool) → ℝ := smearBounded R (shellInd K)
  obtain ⟨hcont, M_Φ, _, hbdd⟩ :=
    continuous_and_bdd_smearBounded (mul_nonneg zero_le_two hK) hR
      (fun _ hx => shellInd_eq_zero_of_gt hx)
  have hexp_cont : Continuous fun σ : Site → Bool => Real.exp (Φ σ) :=
    Real.continuous_exp.comp hcont
  have hexp_bdd : ∀ σ : Site → Bool, ‖Real.exp (Φ σ)‖ ≤ Real.exp M_Φ := fun σ => by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hbdd σ))
  have hlim : Tendsto
      (fun n : ℕ => ∫ σ, Real.exp (Φ σ)
        ∂(couplingLaw (orderedBallCoupling β (2 * K) R) (cube n) 0 : Measure _))
      atTop
      (𝓝 (∫ σ, Real.exp (Φ σ) ∂(orderedBallState β (2 * K) R : Measure _))) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hball
      (BoundedContinuousFunction.ofNormedAddCommGroup _ hexp_cont (Real.exp M_Φ) hexp_bdd)
  have hn_ge : ∀ᶠ n : ℕ in atTop,
      1 ≤ ∫ σ, Real.exp (Φ σ)
        ∂(couplingLaw (orderedBallCoupling β (2 * K) R) (cube n) 0 : Measure _) := by
    filter_upwards [eventually_ge_atTop ⌊2 * K * R⌋₊] with n hn
    have hsub : cube ⌊2 * K * R⌋₊ ⊆ cube n := by
      intro z hz; rw [cube, Fintype.mem_piFinset] at hz ⊢
      intro i; have := hz i; simp only [Finset.mem_Icc] at this ⊢; omega
    rw [integral_couplingLaw]
    dsimp only [Pi.zero_apply]
    refine one_le_gibbsMean_exp_odd
      (fun u v : cube n => orderedBallCoupling β (2 * K) R u.1 v.1)
      (fun τ : cube n → Bool => Φ (extend (cube n) τ)) fun τ => ?_
    dsimp [Φ]
    rw [smearBounded_eq_finset_sum (mul_nonneg zero_le_two hK) hR
          (fun _ hx => shellInd_eq_zero_of_gt hx) hsub,
        smearBounded_eq_finset_sum (mul_nonneg zero_le_two hK) hR
          (fun _ hx => shellInd_eq_zero_of_gt hx) hsub]
    have hterm : ∀ z ∈ cube n,
        shellInd K (scaled R z) * spin (extend (cube n) (fun v => !τ v) z) =
          -(shellInd K (scaled R z) * spin (extend (cube n) τ z)) := fun z hz => by
      unfold extend
      rw [dif_pos hz, dif_pos hz, Sec3MinusAndNonVac.spin_not, mul_neg]
    rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, mul_neg]
  exact ge_of_tendsto hlim hn_ge

/-- Power-series expansion of `∫ exp(Y σ) * F σ ∂μ` for bounded continuous `Y, F`. -/
private theorem integral_exp_mul_eq_tsum (μ : Measure (Site → Bool)) [IsProbabilityMeasure μ]
    {Y F : (Site → Bool) → ℝ} (hY_cont : Continuous Y) (hF_cont : Continuous F)
    {M_Y M_F : ℝ} (hMY : 0 ≤ M_Y) (_hMF : 0 ≤ M_F)
    (hY_bdd : ∀ σ, |Y σ| ≤ M_Y) (hF_bdd : ∀ σ, |F σ| ≤ M_F) :
    (∫ σ, Real.exp (Y σ) * F σ ∂μ) =
      ∑' m : ℕ, (∫ σ, Y σ ^ m * F σ ∂μ) / (m.factorial : ℝ) := by
  let term : ℕ → (Site → Bool) → ℝ := fun m σ => (Y σ ^ m * F σ) / (m.factorial : ℝ)
  have hterm_cont : ∀ m : ℕ, Continuous (term m) := fun m =>
    ((hY_cont.pow m).mul hF_cont).div_const _
  have hterm_norm : ∀ (m : ℕ) (σ : Site → Bool),
      ‖term m σ‖ ≤ M_F * (M_Y ^ m / (m.factorial : ℝ)) := fun m σ => by
    have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_of_pos hfac_pos]
    calc |Y σ| ^ m * |F σ| / (m.factorial : ℝ)
        ≤ M_Y ^ m * M_F / (m.factorial : ℝ) :=
          div_le_div_of_nonneg_right
            (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hY_bdd σ) m) (hF_bdd σ)
              (abs_nonneg _) (pow_nonneg hMY m))
            hfac_pos.le
      _ = M_F * (M_Y ^ m / (m.factorial : ℝ)) := by ring
  have hterm_int : ∀ m : ℕ, Integrable (term m) μ := fun m =>
    Integrable.of_bound (hterm_cont m).aestronglyMeasurable
      (M_F * (M_Y ^ m / (m.factorial : ℝ))) (Eventually.of_forall (hterm_norm m))
  have hMY_sum : Summable fun m : ℕ => M_Y ^ m / (m.factorial : ℝ) :=
    (NormedSpace.expSeries_div_hasSum_exp M_Y).summable
  have hsum_norm : Summable fun m : ℕ => ∫ σ, ‖term m σ‖ ∂μ := by
    refine Summable.of_nonneg_of_le (fun m => integral_nonneg fun _ => norm_nonneg _)
      (fun m => ?_) (hMY_sum.mul_left M_F)
    refine (integral_mono (hterm_int m).norm (integrable_const _) (hterm_norm m)).trans_eq ?_
    rw [integral_const, probReal_univ, one_smul]
  have hhasSum := hasSum_integral_of_summable_integral_norm hterm_int hsum_norm
  have hpt : ∀ σ : Site → Bool, ∑' m : ℕ, term m σ = Real.exp (Y σ) * F σ := fun σ => by
    have h1 := (NormedSpace.expSeries_div_hasSum_exp (Y σ)).mul_right (F σ)
    rw [← Real.exp_eq_exp_ℝ] at h1
    refine (tsum_congr fun m => ?_).trans h1.tsum_eq
    dsimp [term]; ring
  simp only [hpt] at hhasSum
  rw [← hhasSum.tsum_eq]
  refine tsum_congr fun m => ?_
  dsimp [term]
  rw [integral_div]

private theorem smearBounded_pow_mul_prod_eq (R : ℝ) (g : Space → ℝ) (m : ℕ) {ℓ : ℕ}
    (f : Fin ℓ → Space → ℝ) (σ : Site → Bool) :
    (smearBounded R g σ) ^ m * smearBoundedProd R f σ =
      smearBoundedProd R (Fin.append (fun _ : Fin m => g) f) σ := by
  unfold smearBoundedProd
  rw [Fin.prod_univ_add]
  simp [Fin.append_left, Fin.append_right]

private theorem nhdsWithin_Ioi_neBot_self (a : ℝ) : (𝓝[>] a).NeBot := by
  refine ⟨fun hbot => ?_⟩
  have hemp : (∅ : Set ℝ) ∈ 𝓝[>] a := Filter.empty_mem_iff_bot.mpr hbot
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hemp
  have hmem : a + r / 2 ∈ Metric.ball a r ∩ Ioi a := by
    refine ⟨?_, by change a < a + r / 2; linarith⟩
    rw [Metric.mem_ball, Real.dist_eq,
      show (a + r / 2) - a = r / 2 by ring, abs_of_pos (by linarith)]
    linarith
  exact hsub hmem

private theorem neBot_goodTemp_of_dense {δ₁ : ℝ}
    (hdense : ∀ᶠ (t₀ : ℝ) in 𝓝[>] (0 : ℝ),
      ∃ t ∈ Icc t₀ ((1 + 1) * t₀), IsGoodTemp δ₁ (criticalCoupling + t)) :
    (𝓝[>] criticalCoupling ⊓ Filter.principal {β : ℝ | IsGoodTemp δ₁ β}).NeBot := by
  refine ⟨fun hbot => ?_⟩
  have hemp : (∅ : Set ℝ) ∈ 𝓝[>] criticalCoupling ⊓ Filter.principal {β : ℝ | IsGoodTemp δ₁ β} :=
    Filter.empty_mem_iff_bot.mpr hbot
  have hcompl : {β : ℝ | IsGoodTemp δ₁ β}ᶜ ∈ 𝓝[>] criticalCoupling := by
    simpa [Set.union_empty] using Filter.mem_inf_principal'.mp hemp
  obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhdsWithin_iff.mp hcompl
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.mem_nhdsWithin_iff.mp hdense
  let t₀ : ℝ := min (r₀ / 2) (r / 4)
  have ht₀_pos : 0 < t₀ := lt_min (by linarith) (by linarith)
  have ht₀_mem : t₀ ∈ Metric.ball (0 : ℝ) r₀ ∩ Ioi (0 : ℝ) := by
    refine ⟨?_, ht₀_pos⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
    exact (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨t, ⟨ht1, ht2⟩, hgood⟩ := hr₀_sub ht₀_mem
  have ht_pos : 0 < t := lt_of_lt_of_le ht₀_pos ht1
  have ht_lt : t < r := by
    have : t₀ ≤ r / 4 := min_le_right _ _
    linarith
  have hβ_mem : criticalCoupling + t ∈ Metric.ball criticalCoupling r ∩ Ioi criticalCoupling := by
    refine ⟨?_, by change criticalCoupling < criticalCoupling + t; linarith⟩
    rw [Metric.mem_ball, Real.dist_eq,
      show (criticalCoupling + t) - criticalCoupling = t by ring, abs_of_pos ht_pos]
    exact ht_lt
  exact hr_sub hβ_mem hgood

/-- Dominated Wick power-series limit for `∫ exp(X_R(1_Σ)) * ∏_i X_R(f_i ∘ U) ∂μ_{2K, R}`,
yielding a single `O(3)`-invariant limit independent of `U : Space ≃ₗᵢ[ℝ] Space`. -/
private theorem thm_3_1_step3_exp_mul_ball_tendsto {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ)
    {K : ℝ} (hK1 : 1 ≤ K) {ℓ : ℕ} (f : Fin ℓ → Space → ℝ)
    (hf : ∀ i, IsBallTest (2 * K) (f i)) :
    ∃ S_K : ℝ, ∀ U : Space ≃ₗᵢ[ℝ] Space,
      Tendsto (fun β : ℝ =>
          ∫ σ, Real.exp (smearBounded (lengthScale β : ℝ) (shellInd K) σ) *
              smearBoundedProd (lengthScale β : ℝ) (fun i x => f i (U x)) σ
            ∂(orderedBallState β (2 * K) (lengthScale β : ℝ) : Measure (Site → Bool)))
        (𝓝[>] criticalCoupling) (𝓝 S_K) := by
  have h2K1 : 1 ≤ 2 * K := by linarith
  have h2K_nn : 0 ≤ 2 * K := by linarith
  let g_m : ∀ m : ℕ, Fin (m + ℓ) → Space → ℝ := fun m =>
    Fin.append (fun _ : Fin m => shellInd K) f
  have hg_m : ∀ (m : ℕ) (j : Fin (m + ℓ)), IsBallTest (2 * K) (g_m m j) := fun m j =>
    Fin.addCases
      (fun i => by simpa [g_m, Fin.append_left] using (isBallTest_shellInd (K := K)))
      (fun i => by simpa [g_m, Fin.append_right] using hf i) j
  choose A hA using fun m : ℕ =>
    h.p261G_prop42.ball_moments_converge (2 * K) h2K1 (m + ℓ) (g_m m) (hg_m m)
  obtain ⟨C_W, hCW_pos, hwick_ev⟩ := h.p261G_prop42.wick_bound (2 * K) h2K1
  have hR_ge1 : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, (1 : ℝ) ≤ (lengthScale β : ℝ) :=
    (lengthScale_tendsto_atTop h).eventually (eventually_ge_atTop 1)
  choose Bf hBf using fun i : Fin ℓ => (hf i).1
  let B₀ : ℝ := 1 + ∑ i : Fin ℓ, |Bf i|
  have hB₀_ge1 : 1 ≤ B₀ :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hfU_bdd : ∀ (U : Space ≃ₗᵢ[ℝ] Space) (i : Fin ℓ) (x : Space), |f i (U x)| ≤ B₀ :=
    fun U i x =>
      ((hBf i (U x)).trans (le_abs_self _)).trans
        ((Finset.single_le_sum (f := fun j : Fin ℓ => |Bf j|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans
          (le_add_of_nonneg_left zero_le_one))
  have hfU_supp : ∀ (U : Space ≃ₗᵢ[ℝ] Space) (i : Fin ℓ) (x : Space),
      2 * K < ‖x‖ → f i (U x) = 0 :=
    fun U i x hx => (hf i).2.1 (U x) (by simpa [LinearIsometryEquiv.norm_map] using hx)
  let M_f : ℝ := 1 + (Nat.doubleFactorial (2 * ℓ - 1) : ℝ) * (C_W * B₀) ^ (2 * ℓ)
  have hMf_ge1 : 1 ≤ M_f := le_add_of_nonneg_right (by positivity)
  let M_P : ℝ := M_f ^ ℓ
  have hMP_ge1 : 1 ≤ M_P := one_le_pow₀ hMf_ge1
  have hMP_pos : 0 < M_P := lt_of_lt_of_le zero_lt_one hMP_ge1
  let B_dom : ℕ → ℝ := fun m => M_P * √(Nat.doubleFactorial (2 * m - 1) : ℝ) * C_W ^ m
  have hB_sum : Summable fun m : ℕ => B_dom m / (m.factorial : ℝ) :=
    summable_wick_bound hMP_pos.le hCW_pos.le
  refine ⟨∑' m : ℕ, A m / (m.factorial : ℝ), fun U => ?_⟩
  let a_U : ℝ → ℕ → ℝ := fun β m =>
    ∫ σ, (smearBounded (lengthScale β : ℝ) (shellInd K) σ) ^ m *
        smearBoundedProd (lengthScale β : ℝ) (fun i x => f i (U x)) σ
      ∂(orderedBallState β (2 * K) (lengthScale β : ℝ) : Measure (Site → Bool))
  have ha_lim : ∀ m : ℕ, Tendsto (fun β : ℝ => a_U β m) (𝓝[>] criticalCoupling) (𝓝 (A m)) := by
    intro m
    have happend_U : (fun (j : Fin (m + ℓ)) (x : Space) => g_m m j (U x)) =
        Fin.append (fun _ : Fin m => shellInd K) (fun i x => f i (U x)) := by
      funext j x
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simp [g_m, Fin.append_left, shellInd_comp_isometry]
      · simp [g_m, Fin.append_right]
    refine ((hA m).2 U).congr fun β => ?_
    rw [happend_U]
    exact integral_congr_ae (Eventually.of_forall fun σ =>
      (smearBounded_pow_mul_prod_eq (lengthScale β : ℝ) (shellInd K) m
        (fun i x => f i (U x)) σ).symm)
  have ha_dom : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, ∀ m : ℕ, |a_U β m| ≤ B_dom m := by
    filter_upwards [hwick_ev, hR_ge1] with β hwickβ hR1 m
    set R : ℝ := (lengthScale β : ℝ)
    set μ_β : Measure (Site → Bool) := (orderedBallState β (2 * K) R : Measure (Site → Bool))
    let Y : (Site → Bool) → ℝ := smearBounded R (shellInd K)
    let P : (Site → Bool) → ℝ := smearBoundedProd R (fun i x => f i (U x))
    obtain ⟨hY_cont, M_Y, _, hY_bdd⟩ :=
      continuous_and_bdd_smearBounded h2K_nn hR1 (fun _ hx => shellInd_eq_zero_of_gt hx)
    obtain ⟨hP_cont, M_Pb, _, hP_bdd⟩ :=
      continuous_and_bdd_smearBoundedProd h2K_nn hR1 (hfU_supp U)
    have hP_sq_le : ∫ σ, P σ ^ 2 ∂μ_β ≤ M_P ^ 2 := by
      rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ_pos
      · have hP1 : P = fun _ => (1 : ℝ) := funext fun σ => by simp [P, smearBoundedProd]
        rw [hP1]; simp [M_P, integral_const, probReal_univ]
      · have hMP_sq : M_P ^ 2 = M_f ^ (2 * ℓ) := by
          dsimp [M_P]; rw [← pow_mul, Nat.mul_comm ℓ 2]
        rw [hMP_sq]
        refine prod_sq_moment_le_of_even_moments μ_β
          (fun i => smearBounded R (fun x => f i (U x))) hMf_ge1
          (fun i => (continuous_and_bdd_smearBounded h2K_nn hR1 (hfU_supp U i)).1.measurable)
          (fun i => by
            obtain ⟨_, Bi, _, hBi⟩ := continuous_and_bdd_smearBounded h2K_nn hR1 (hfU_supp U i)
            exact ⟨Bi, hBi⟩)
          fun i => ?_
        have habs_pow : (fun σ : Site → Bool => |smearBounded R (fun x => f i (U x)) σ| ^ (2 * ℓ)) =
            fun σ : Site → Bool => (smearBounded R (fun x => f i (U x)) σ) ^ (2 * ℓ) :=
          funext fun σ => by rw [pow_mul, pow_mul, sq_abs]
        rw [habs_pow]
        have hw := hwickβ (fun x => f i (U x)) B₀ (by positivity) (hfU_bdd U i) (hfU_supp U i)
          ℓ hℓ_pos
        have h1 : (Nat.doubleFactorial (2 * ℓ - 1) : ℝ) * (C_W * B₀) ^ (2 * ℓ) ≤ M_f := by
          dsimp [M_f]; linarith
        exact (hw.trans h1).trans (by
          calc M_f = M_f ^ 1 := (pow_one M_f).symm
            _ ≤ M_f ^ (2 * ℓ) := pow_le_pow_right₀ hMf_ge1 (by omega))
    let D_m : ℝ := √(Nat.doubleFactorial (2 * m - 1) : ℝ) * C_W ^ m
    have hDm_pos : 0 < D_m :=
      mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.doubleFactorial_pos _)))
        (pow_pos hCW_pos m)
    have hDm_sq : D_m ^ 2 = (Nat.doubleFactorial (2 * m - 1) : ℝ) * C_W ^ (2 * m) := by
      dsimp [D_m]; rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← pow_mul, Nat.mul_comm m 2]
    have hY_2m_le : ∫ σ, Y σ ^ (2 * m) ∂μ_β ≤ D_m ^ 2 := by
      rw [hDm_sq]
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · simp [integral_const, probReal_univ]
      · simpa [mul_one] using hwickβ (shellInd K) 1 zero_le_one (abs_shellInd_le_one K)
          (fun _ hx => shellInd_eq_zero_of_gt hx) m hm_pos
    let α_m : ℝ := D_m / M_P
    have hα_pos : 0 < α_m := div_pos hDm_pos hMP_pos
    have hint_lhs : Integrable (fun σ => |Y σ ^ m * P σ|) μ_β :=
      Integrable.of_bound (continuous_abs.comp ((hY_cont.pow m).mul hP_cont)).aestronglyMeasurable
        (M_Y ^ m * M_Pb) (Eventually.of_forall fun σ => by
          rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_pow]
          exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hY_bdd σ) m) (hP_bdd σ)
            (abs_nonneg _) (pow_nonneg (by linarith [abs_nonneg (Y σ), hY_bdd σ]) m))
    have hint_Y2m : Integrable (fun σ => Y σ ^ (2 * m)) μ_β :=
      Integrable.of_bound (hY_cont.pow (2 * m)).aestronglyMeasurable (M_Y ^ (2 * m))
        (Eventually.of_forall fun σ => by
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hY_bdd σ) _)
    have hint_P2 : Integrable (fun σ => P σ ^ 2) μ_β :=
      Integrable.of_bound (hP_cont.pow 2).aestronglyMeasurable (M_Pb ^ 2)
        (Eventually.of_forall fun σ => by
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hP_bdd σ) 2)
    have hpt : ∀ σ : Site → Bool,
        |Y σ ^ m * P σ| ≤ (1 / (2 * α_m)) * Y σ ^ (2 * m) + (α_m / 2) * P σ ^ 2 := fun σ => by
      set u := |Y σ| ^ m
      set v := |P σ|
      have hu2 : Y σ ^ (2 * m) = u ^ 2 := by
        symm; dsimp [u]; rw [← pow_mul, Nat.mul_comm m 2, pow_mul, sq_abs, ← pow_mul]
      have hv2 : P σ ^ 2 = v ^ 2 := by dsimp [v]; rw [sq_abs]
      have huv : |Y σ ^ m * P σ| = u * v := by dsimp [u, v]; rw [abs_mul, abs_pow]
      rw [huv, hu2, hv2]
      have hsq0 : 0 ≤ (u - α_m * v) ^ 2 / (2 * α_m) := by positivity
      have halg : (1 / (2 * α_m)) * u ^ 2 + (α_m / 2) * v ^ 2 - u * v =
          (u - α_m * v) ^ 2 / (2 * α_m) := by
        field_simp [hα_pos.ne']; ring
      linarith
    have hsum1 : Integrable (fun σ => (1 / (2 * α_m)) * Y σ ^ (2 * m)) μ_β :=
      hint_Y2m.const_mul _
    have hsum2 : Integrable (fun σ => (α_m / 2) * P σ ^ 2) μ_β :=
      hint_P2.const_mul _
    have hrhs_int : Integrable
        (fun σ => (1 / (2 * α_m)) * Y σ ^ (2 * m) + (α_m / 2) * P σ ^ 2) μ_β :=
      hsum1.add hsum2
    have hmono := (abs_integral_le_integral_abs).trans (integral_mono hint_lhs hrhs_int hpt)
    rw [integral_add hsum1 hsum2, integral_const_mul, integral_const_mul] at hmono
    have hcomb : (1 / (2 * α_m)) * (∫ σ, Y σ ^ (2 * m) ∂μ_β) + (α_m / 2) * (∫ σ, P σ ^ 2 ∂μ_β) ≤
        B_dom m := by
      calc (1 / (2 * α_m)) * (∫ σ, Y σ ^ (2 * m) ∂μ_β) + (α_m / 2) * (∫ σ, P σ ^ 2 ∂μ_β)
          ≤ (1 / (2 * α_m)) * D_m ^ 2 + (α_m / 2) * M_P ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_left hY_2m_le (by positivity))
              (mul_le_mul_of_nonneg_left hP_sq_le (by positivity))
        _ = B_dom m := by
            dsimp [α_m, B_dom, D_m]
            field_simp [hDm_pos.ne', hMP_pos.ne']; ring
    exact hmono.trans hcomb
  have htsum := Sec3ThreeLawsCore.sec3_step3_exp_series_tendsto a_U A B_dom ha_lim ha_dom hB_sum
  refine htsum.congr' ?_
  filter_upwards [hR_ge1] with β hR1
  set R : ℝ := (lengthScale β : ℝ)
  obtain ⟨hY_cont, M_Y, hMY_nn, hY_bdd⟩ :=
    continuous_and_bdd_smearBounded h2K_nn hR1 (fun _ hx => shellInd_eq_zero_of_gt hx)
  obtain ⟨hP_cont, M_Pb, hMPb_nn, hP_bdd⟩ :=
    continuous_and_bdd_smearBoundedProd h2K_nn hR1 (hfU_supp U)
  exact (integral_exp_mul_eq_tsum (orderedBallState β (2 * K) R : Measure _)
    hY_cont hP_cont hMY_nn hMPb_nn hY_bdd hP_bdd).symm

/-- **Theorem 3.1 Step 3 (Tilted ball moment convergence & `O(3)` invariance):**
For every `K ≥ 1` and `f : Fin ℓ → Space → ℝ` with `∀ i, IsBallTest (2 * K) (f i)`,
`E_B[∏_i X_R(f_i)] = ∫ σ, smearBoundedProd R f σ ∂(tiltedBallState β K R)` converges as
`β ↓ β_c` (unrestricted!) to a finite limit `m_K`, and replacing `(f_1, ..., f_ℓ)` by
`(f_1 ∘ U, ..., f_ℓ ∘ U)` for any orthogonal transformation `U : Space ≃ₗᵢ[ℝ] Space` converges
to the exact same limit `m_K`. -/
theorem thm_3_1_step3_tilted_ball_tendsto {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ)
    {K : ℝ} (hK1 : 1 ≤ K) {ℓ : ℕ} (f : Fin ℓ → Space → ℝ)
    (hf : ∀ i, IsBallTest (2 * K) (f i)) :
    ∃ m_K : ℝ,
      Tendsto (fun β : ℝ =>
          ∫ σ, smearBoundedProd (lengthScale β : ℝ) f σ
            ∂(tiltedBallState β K (lengthScale β : ℝ) : Measure (Site → Bool)))
        (𝓝[>] criticalCoupling) (𝓝 m_K) ∧
      ∀ U : Space ≃ₗᵢ[ℝ] Space,
        Tendsto (fun β : ℝ =>
            ∫ σ, smearBoundedProd (lengthScale β : ℝ) (fun i x => f i (U x)) σ
              ∂(tiltedBallState β K (lengthScale β : ℝ) : Measure (Site → Bool)))
          (𝓝[>] criticalCoupling) (𝓝 m_K) := by
  obtain ⟨S_K, hS_K⟩ := thm_3_1_step3_exp_mul_ball_tendsto h hK1 f hf
  obtain ⟨Z_K, hZ_K_all⟩ :=
    thm_3_1_step3_exp_mul_ball_tendsto h hK1 (ℓ := 0) Fin.elim0 (fun i => i.elim0)
  have hZ_K : Tendsto (fun β : ℝ =>
      ∫ σ, Real.exp (smearBounded (lengthScale β : ℝ) (shellInd K) σ)
        ∂(orderedBallState β (2 * K) (lengthScale β : ℝ) : Measure (Site → Bool)))
      (𝓝[>] criticalCoupling) (𝓝 Z_K) := by
    refine (hZ_K_all (LinearIsometryEquiv.refl ℝ Space)).congr fun β => ?_
    refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
    simp [smearBoundedProd]
  have hR_ge1 : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, (1 : ℝ) ≤ (lengthScale β : ℝ) :=
    (lengthScale_tendsto_atTop h).eventually (eventually_ge_atTop 1)
  have hZ_ge1_ev : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
      1 ≤ ∫ σ, Real.exp (smearBounded (lengthScale β : ℝ) (shellInd K) σ)
        ∂(orderedBallState β (2 * K) (lengthScale β : ℝ) : Measure (Site → Bool)) := by
    filter_upwards [hR_ge1, tendsto_orderedBallState_uniform h] with β hR1 hball_unif
    exact one_le_integral_exp_orderedBallState (by linarith) hR1
      (hball_unif (2 * K) (lengthScale β : ℝ))
  have : (𝓝[>] criticalCoupling).NeBot := nhdsWithin_Ioi_neBot_self criticalCoupling
  have hZK_pos : 0 < Z_K := lt_of_lt_of_le zero_lt_one (ge_of_tendsto hZ_K hZ_ge1_ev)
  have hU_lim : ∀ U : Space ≃ₗᵢ[ℝ] Space,
      Tendsto (fun β : ℝ =>
          ∫ σ, smearBoundedProd (lengthScale β : ℝ) (fun i x => f i (U x)) σ
            ∂(tiltedBallState β K (lengthScale β : ℝ) : Measure (Site → Bool)))
        (𝓝[>] criticalCoupling) (𝓝 (S_K / Z_K)) := fun U => by
    refine ((hS_K U).div hZ_K hZK_pos.ne').congr' ?_
    filter_upwards [hR_ge1] with β hR1
    obtain ⟨hY_cont, _, _, hY_bdd⟩ :=
      continuous_and_bdd_smearBounded (by linarith : 0 ≤ 2 * K) hR1
        (fun _ hx => shellInd_eq_zero_of_gt hx)
    exact (integral_tiltProb (orderedBallState β (2 * K) (lengthScale β : ℝ))
      hY_cont hY_bdd _).symm
  exact ⟨S_K / Z_K, hU_lim (LinearIsometryEquiv.refl ℝ Space), hU_lim⟩

/-- **Theorem 3.1 Step 3 (Good-temperature moment convergence & `O(3)` invariance):**
Letting `K → ∞` via the three-law comparison `(3.3)` and using Corollary B.13 (`cor_B_13_of_thm_A_8`)
to anchor the Cauchy sequence `(m_K)_{K}` along one dense good-temperature filter `G_{δ₁}`,
for every `L ≥ 1` and `f : Fin ℓ → Space → ℝ` with `∀ i, IsBallTest L (f i)`, there exists a
single limit `m_lim : ℝ` (independent of `δ'` and `O(3)`-invariant!) such that for EVERY
`δ' ∈ (0, 1/2]` and EVERY `U : Space ≃ₗᵢ[ℝ] Space`,
`∫ σ, smearBoundedProd (lengthScale β : ℝ) (fun i x => f i (U x)) σ ∂(plusState β)` converges
to `m_lim` along `𝓝[>] criticalCoupling ⊓ Filter.principal {β | IsGoodTemp δ' β}`. -/
theorem thm_3_1_step3_good_temp_moments {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ)
    (hOrder : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        c * criticalA (firstExcessScale β δ) ≤ spontMag β ^ 2 ∧
        spontMag β ^ 2 ≤ C * criticalA (firstExcessScale β δ))
    (hGap : ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 ∧
      ∀ (δ' : ℝ), 0 < δ' → δ' ≤ 1 / 2 →
        ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
          ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
            IsGoodTemp δ' β →
            ∀ x : Site, ⌊c₁ * (firstExcessScale β δ : ℝ)⌋₊ ≤ supNorm x →
              0 ≤ truncPair β 0 x ∧
              truncPair β 0 x ≤
                C * criticalA (firstExcessScale β δ) *
                  Real.exp (-(c * (supNorm x : ℝ) / (firstExcessScale β δ : ℝ))))
    {L : ℝ} (hL1 : 1 ≤ L) {ℓ : ℕ} (f : Fin ℓ → Space → ℝ)
    (hf : ∀ i, IsBallTest L (f i)) :
    ∃ m_lim : ℝ,
      ∀ (δ' : ℝ), 0 < δ' → δ' ≤ 1 / 2 →
        Tendsto (fun β : ℝ =>
            ∫ σ, smearBoundedProd (lengthScale β : ℝ) f σ
              ∂(plusState β : Measure (Site → Bool)))
          (𝓝[>] criticalCoupling ⊓ Filter.principal {β : ℝ | IsGoodTemp δ' β}) (𝓝 m_lim) ∧
        ∀ U : Space ≃ₗᵢ[ℝ] Space,
          Tendsto (fun β : ℝ =>
              ∫ σ, smearBoundedProd (lengthScale β : ℝ) (fun i x => f i (U x)) σ
                ∂(plusState β : Measure (Site → Bool)))
            (𝓝[>] criticalCoupling ⊓ Filter.principal {β : ℝ | IsGoodTemp δ' β}) (𝓝 m_lim) := by
  obtain ⟨δ₁, hδ₁0, hδ₁1, hdense₁⟩ :=
    Sec3Assembly.cor_B_13_of_thm_A_8 h hOrder 1 zero_lt_one le_rfl
  have hne₁ : (𝓝[>] criticalCoupling ⊓ Filter.principal {β : ℝ | IsGoodTemp δ₁ β}).NeBot :=
    neBot_goodTemp_of_dense hdense₁
  let K_seq : ℕ → ℝ := fun n => 4 * L + (n : ℝ)
  have hK_ge4L : ∀ n : ℕ, 4 * L ≤ K_seq n := fun n => by
    dsimp [K_seq]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hK_ge1 : ∀ n : ℕ, 1 ≤ K_seq n := fun n => by linarith [hK_ge4L n]
  choose m_seq hm_seq using fun n : ℕ =>
    thm_3_1_step3_tilted_ball_tendsto h (hK_ge1 n) f
      (fun i => IsBallTest.mono (by linarith [hK_ge4L n]) (hf i))
  -- Show `CauchySeq m_seq` by comparing `m_seq n₁` and `m_seq n₂` along the `NeBot` filter `ℱ₁`.
  obtain ⟨c₁, hc₁, h3_all₁⟩ := thm_3_1_step2_three_laws_comparison h hGap hδ₁0 hδ₁1
  obtain ⟨C₁, hC₁, h3_ev₁⟩ := h3_all₁ hL1 f hf
  have hpair_diff : ∀ n₁ n₂ : ℕ,
      |m_seq n₁ - m_seq n₂| ≤
        C₁ * Real.exp (-(c₁ * K_seq n₁)) + C₁ * Real.exp (-(c₁ * K_seq n₂)) := by
    intro n₁ n₂
    by_contra hgt
    push Not at hgt
    let η : ℝ := (|m_seq n₁ - m_seq n₂| -
      (C₁ * Real.exp (-(c₁ * K_seq n₁)) + C₁ * Real.exp (-(c₁ * K_seq n₂)))) / 3
    have hη_pos : 0 < η := by dsimp [η]; linarith
    have hev_B1 : ∀ᶠ β in 𝓝[>] criticalCoupling,
        |(∫ σ, smearBoundedProd (lengthScale β : ℝ) f σ
            ∂(tiltedBallState β (K_seq n₁) (lengthScale β : ℝ) : Measure _)) - m_seq n₁| < η :=
      (Metric.tendsto_nhds.mp (hm_seq n₁).1 η hη_pos).mono fun _ h => by
        simpa [Real.dist_eq] using h
    have hev_B2 : ∀ᶠ β in 𝓝[>] criticalCoupling,
        |(∫ σ, smearBoundedProd (lengthScale β : ℝ) f σ
            ∂(tiltedBallState β (K_seq n₂) (lengthScale β : ℝ) : Measure _)) - m_seq n₂| < η :=
      (Metric.tendsto_nhds.mp (hm_seq n₂).1 η hη_pos).mono fun _ h => by
        simpa [Real.dist_eq] using h
    have hcomb : ∀ᶠ β in 𝓝[>] criticalCoupling ⊓ Filter.principal {β : ℝ | IsGoodTemp δ₁ β},
        |m_seq n₁ - m_seq n₂| <
          C₁ * Real.exp (-(c₁ * K_seq n₁)) + C₁ * Real.exp (-(c₁ * K_seq n₂)) + 2 * η := by
      filter_upwards [Filter.mem_inf_of_left h3_ev₁, Filter.mem_inf_of_left hev_B1,
        Filter.mem_inf_of_left hev_B2,
        Filter.mem_inf_of_right (Filter.mem_principal_self {β : ℝ | IsGoodTemp δ₁ β})] with
        β h3β hB1β hB2β hgoodβ
      have hP1 := h3β hgoodβ (K_seq n₁) (hK_ge4L n₁)
      have hP2 := h3β hgoodβ (K_seq n₂) (hK_ge4L n₂)
      set IP := ∫ σ, smearBoundedProd (lengthScale β : ℝ) f σ ∂(plusState β : Measure _)
      set IB1 := ∫ σ, smearBoundedProd (lengthScale β : ℝ) f σ
        ∂(tiltedBallState β (K_seq n₁) (lengthScale β : ℝ) : Measure _)
      set IB2 := ∫ σ, smearBoundedProd (lengthScale β : ℝ) f σ
        ∂(tiltedBallState β (K_seq n₂) (lengthScale β : ℝ) : Measure _)
      have htri : |m_seq n₁ - m_seq n₂| ≤
          (|IB1 - m_seq n₁| + |IP - IB1|) + (|IP - IB2| + |IB2 - m_seq n₂|) := by
        have hsplit : m_seq n₁ - m_seq n₂ =
            (-(IB1 - m_seq n₁) + -(IP - IB1)) + ((IP - IB2) + (IB2 - m_seq n₂)) := by ring
        rw [hsplit]
        refine (abs_add_le _ _).trans (add_le_add ?_ (abs_add_le _ _))
        refine (abs_add_le _ _).trans ?_
        rw [abs_neg, abs_neg]
      linarith
    have := hne₁
    obtain ⟨_, hβ⟩ := hcomb.exists
    dsimp [η] at hβ
    linarith
  have hexp_zero : ∀ {c₀ C₀ : ℝ}, 0 < c₀ →
      Tendsto (fun N : ℕ => C₀ * Real.exp (-(c₀ * K_seq N))) atTop (𝓝 0) := by
    intro c₀ C₀ hc₀
    have hatTop : Tendsto (fun N : ℕ => c₀ * K_seq N) atTop atTop := by
      rw [Filter.tendsto_atTop]
      intro b
      filter_upwards [eventually_ge_atTop ⌈b / c₀⌉₊] with N hN
      have hb : b / c₀ ≤ (N : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hN)
      have hb' : b ≤ (N : ℝ) * c₀ := (div_le_iff₀ hc₀).mp hb
      dsimp [K_seq]; nlinarith [hL1, hc₀]
    simpa [mul_zero] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp hatTop).const_mul C₀
  have hcauchy : CauchySeq m_seq := by
    refine cauchySeq_of_le_tendsto_0 (fun N : ℕ => 2 * C₁ * Real.exp (-(c₁ * K_seq N)))
      (fun n₁ n₂ N hN1 hN2 => ?_) (hexp_zero hc₁)
    rw [Real.dist_eq]
    have hex1 : Real.exp (-(c₁ * K_seq n₁)) ≤ Real.exp (-(c₁ * K_seq N)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
        (by dsimp [K_seq]; linarith [show (N : ℝ) ≤ (n₁ : ℝ) from Nat.cast_le.mpr hN1]) hc₁.le))
    have hex2 : Real.exp (-(c₁ * K_seq n₂)) ≤ Real.exp (-(c₁ * K_seq N)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
        (by dsimp [K_seq]; linarith [show (N : ℝ) ≤ (n₂ : ℝ) from Nat.cast_le.mpr hN2]) hc₁.le))
    calc |m_seq n₁ - m_seq n₂|
        ≤ C₁ * Real.exp (-(c₁ * K_seq n₁)) + C₁ * Real.exp (-(c₁ * K_seq n₂)) :=
          hpair_diff n₁ n₂
      _ ≤ C₁ * Real.exp (-(c₁ * K_seq N)) + C₁ * Real.exp (-(c₁ * K_seq N)) :=
          add_le_add (mul_le_mul_of_nonneg_left hex1 hC₁.le)
            (mul_le_mul_of_nonneg_left hex2 hC₁.le)
      _ = 2 * C₁ * Real.exp (-(c₁ * K_seq N)) := by ring
  obtain ⟨m_lim, hm_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hU_tend : ∀ (δ' : ℝ), 0 < δ' → δ' ≤ 1 / 2 → ∀ (U : Space ≃ₗᵢ[ℝ] Space),
      Tendsto (fun β : ℝ =>
          ∫ σ, smearBoundedProd (lengthScale β : ℝ) (fun i x => f i (U x)) σ
            ∂(plusState β : Measure (Site → Bool)))
        (𝓝[>] criticalCoupling ⊓ Filter.principal {β : ℝ | IsGoodTemp δ' β}) (𝓝 m_lim) := by
    intro δ' hδ'0 hδ'1 U
    obtain ⟨c', hc', h3_all'⟩ := thm_3_1_step2_three_laws_comparison h hGap hδ'0 hδ'1
    obtain ⟨C', hC', h3_ev'⟩ := h3_all' hL1 (fun i x => f i (U x))
      (fun i => IsBallTest.comp_isometry (hf i) U)
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hε3 : 0 < ε / 3 := by linarith
    have hev_n1 : ∀ᶠ n : ℕ in atTop, C' * Real.exp (-(c' * K_seq n)) < ε / 3 :=
      (hexp_zero hc').eventually (Iio_mem_nhds hε3)
    have hev_n2 : ∀ᶠ n : ℕ in atTop, |m_seq n - m_lim| < ε / 3 :=
      (Metric.tendsto_nhds.mp hm_lim (ε / 3) hε3).mono fun _ h => by
        simpa [Real.dist_eq] using h
    obtain ⟨n, hn1, hn2⟩ := (hev_n1.and hev_n2).exists
    have hev_Bn : ∀ᶠ β in 𝓝[>] criticalCoupling,
        |(∫ σ, smearBoundedProd (lengthScale β : ℝ) (fun i x => f i (U x)) σ
            ∂(tiltedBallState β (K_seq n) (lengthScale β : ℝ) : Measure _)) - m_seq n| < ε / 3 :=
      (Metric.tendsto_nhds.mp ((hm_seq n).2 U) (ε / 3) hε3).mono fun _ h => by
        simpa [Real.dist_eq] using h
    filter_upwards [Filter.mem_inf_of_left h3_ev', Filter.mem_inf_of_left hev_Bn,
      Filter.mem_inf_of_right (Filter.mem_principal_self {β : ℝ | IsGoodTemp δ' β})] with
      β h3β hBβ hgoodβ
    rw [Real.dist_eq]
    have hPB := h3β hgoodβ (K_seq n) (hK_ge4L n)
    set IP := ∫ σ, smearBoundedProd (lengthScale β : ℝ) (fun i x => f i (U x)) σ
      ∂(plusState β : Measure _)
    set IB := ∫ σ, smearBoundedProd (lengthScale β : ℝ) (fun i x => f i (U x)) σ
      ∂(tiltedBallState β (K_seq n) (lengthScale β : ℝ) : Measure _)
    have htri : |IP - m_lim| ≤ |IP - IB| + |IB - m_seq n| + |m_seq n - m_lim| := by
      have hsplit : IP - m_lim = ((IP - IB) + (IB - m_seq n)) + (m_seq n - m_lim) := by ring
      rw [hsplit]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    linarith
  exact ⟨m_lim, fun δ' hδ'0 hδ'1 =>
    ⟨hU_tend δ' hδ'0 hδ'1 (LinearIsometryEquiv.refl ℝ Space), hU_tend δ' hδ'0 hδ'1⟩⟩

/-- **Theorem 3.1 Step 3 (`m(β) b_{R(β)} → M > 0` along all good-temperature sets `G_{δ'}`):**
Specializing `thm_3_1_step3_good_temp_moments` to `ℓ = 1` and `f = ![unitCubeInd]` (`1_{[0, 1]³}`)
and combining with Theorem A.8 (`hOrder`) yields a strictly positive `M > 0` such that
`spontMag β * spinNorm (lengthScale β : ℝ) → M` along `𝓝[>] criticalCoupling ⊓ principal G_{δ'}`
for every `δ' ∈ (0, 1/2]` (matching `Sec3_Step4_And_Cor33.thm_3_1_step4_all_temps` verbatim). -/
theorem thm_3_1_step3_good_temp_mag_limit {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ)
    (hOrder : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        c * criticalA (firstExcessScale β δ) ≤ spontMag β ^ 2 ∧
        spontMag β ^ 2 ≤ C * criticalA (firstExcessScale β δ))
    (hGap : ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 ∧
      ∀ (δ' : ℝ), 0 < δ' → δ' ≤ 1 / 2 →
        ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
          ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
            IsGoodTemp δ' β →
            ∀ x : Site, ⌊c₁ * (firstExcessScale β δ : ℝ)⌋₊ ≤ supNorm x →
              0 ≤ truncPair β 0 x ∧
              truncPair β 0 x ≤
                C * criticalA (firstExcessScale β δ) *
                  Real.exp (-(c * (supNorm x : ℝ) / (firstExcessScale β δ : ℝ)))) :
    ∃ M : ℝ, 0 < M ∧
      ∀ δ' : ℝ, 0 < δ' → δ' ≤ 1 / 2 →
        Tendsto (fun β : ℝ => spontMag β * spinNorm (lengthScale β : ℝ))
          (𝓝[>] criticalCoupling ⊓ Filter.principal {β : ℝ | IsGoodTemp δ' β}) (𝓝 M) := by
  obtain ⟨M, hM_all⟩ := thm_3_1_step3_good_temp_moments h hOrder hGap
    (L := 2) (by norm_num) (ℓ := 1) ![unitCubeInd]
    (fun i => match i with | ⟨0, _⟩ => isBallTest_unitCubeInd)
  obtain ⟨c_b, _, hc_b, _, hS_inv⟩ := exists_criticalScale_inv_bounds h.critical
  have hR_ge1 : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, (1 : ℝ) ≤ (lengthScale β : ℝ) :=
    (lengthScale_tendsto_atTop h).eventually (eventually_ge_atTop 1)
  -- Exact evaluation of `∫ smearBoundedProd R ![unitCubeInd] ∂(plusState β)` for `R = r ≥ 1`.
  have hunit_eval : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
      (∫ σ, smearBoundedProd (lengthScale β : ℝ) ![unitCubeInd] σ
        ∂(plusState β : Measure (Site → Bool))) =
      (1 + ((lengthScale β : ℝ))⁻¹) ^ 3 *
        (spontMag β * spinNorm (lengthScale β : ℝ)) := by
    filter_upwards [hR_ge1, h.upstream.plus_state_trans_inv] with β hR1 htrans_st
    set r : ℕ := lengthScale β
    set R : ℝ := (r : ℝ)
    have hr_ge1 : 1 ≤ r := Nat.one_le_cast.mp hR1
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
    obtain ⟨_, hS_eq, _, _⟩ := hS_inv r hr_ge1
    have hprod1 : (fun σ : Site → Bool => smearBoundedProd R ![unitCubeInd] σ) =
        smearBounded R unitCubeInd := funext fun σ => by simp [smearBoundedProd]
    rw [hprod1]
    have hsm_eq : smearBounded R unitCubeInd = fun σ : Site → Bool =>
        (criticalScale R)⁻¹ * ∑ z ∈ cube ⌊2 * R⌋₊, unitCubeInd (scaled R z) * spin (σ z) :=
      funext fun σ => smearBounded_eq_finset_sum (by norm_num : (0 : ℝ) ≤ 2) hR1
        isBallTest_unitCubeInd.2.1 Finset.Subset.rfl σ
    rw [hsm_eq, integral_const_mul,
      MeasureTheory.integral_finsetSum (cube ⌊2 * R⌋₊)
        (f := fun z (σ : Site → Bool) => unitCubeInd (scaled R z) * spin (σ z))
        (fun z _ => Integrable.of_bound
          (continuous_const.mul ((continuous_of_discreteTopology (f := spin)).comp
            (continuous_apply z))).aestronglyMeasurable
          |unitCubeInd (scaled R z)| (Eventually.of_forall fun σ => by
            rw [Real.norm_eq_abs, abs_mul]; cases σ z <;> simp [spin]))]
    have hterm : ∀ z : Site,
        ∫ σ : Site → Bool, unitCubeInd (scaled R z) * spin (σ z)
          ∂(plusState β : Measure (Site → Bool)) =
        unitCubeInd (scaled R z) * spontMag β := fun z => by
      rw [integral_const_mul, integral_spin_plusState_eq_spontMag htrans_st z]
    simp_rw [hterm, ← Finset.sum_mul]
    let Q_r : Finset Site := Fintype.piFinset fun _ : Fin 3 => Finset.Icc (0 : ℤ) (r : ℤ)
    have hfloor : ⌊2 * R⌋₊ = 2 * r := by
      have : 2 * R = ((2 * r : ℕ) : ℝ) := by dsimp [R]; push_cast; ring
      rw [this, Nat.floor_natCast]
    have hQ_sub : Q_r ⊆ cube ⌊2 * R⌋₊ := by
      rw [hfloor]
      intro z hz
      dsimp only [Q_r] at hz
      rw [Fintype.mem_piFinset] at hz
      rw [cube, Fintype.mem_piFinset]
      intro i; have hi := hz i; simp only [Finset.mem_Icc] at hi ⊢; omega
    have hQ_iff : ∀ z : Site, (∀ i : Fin 3, 0 ≤ scaled R z i ∧ scaled R z i ≤ 1) ↔ z ∈ Q_r := by
      intro z
      dsimp only [Q_r]
      rw [Fintype.mem_piFinset]
      refine forall_congr' fun i => ?_
      simp only [Finset.mem_Icc]
      change (0 ≤ (z i : ℝ) / R ∧ (z i : ℝ) / R ≤ 1) ↔ (0 ≤ z i ∧ z i ≤ (r : ℤ))
      rw [div_nonneg_iff, div_le_one hR_pos]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · have hz0 : (0 : ℤ) ≤ z i := by exact_mod_cast h1.1
          dsimp only [R] at h2
          have hzr : z i ≤ (r : ℤ) := by exact_mod_cast h2
          exact ⟨hz0, hzr⟩
        · exfalso; linarith [h1.2]
      · rintro ⟨h1, h2⟩
        have h2' : (z i : ℝ) ≤ R := by dsimp only [R]; exact_mod_cast h2
        exact ⟨Or.inl ⟨by exact_mod_cast h1, hR_pos.le⟩, h2'⟩
    have hsum_Q : ∑ z ∈ cube ⌊2 * R⌋₊, unitCubeInd (scaled R z) = (R + 1) ^ 3 := by
      classical
      have hind : ∀ z : Site, unitCubeInd (scaled R z) = if z ∈ Q_r then 1 else 0 := fun z => by
        unfold unitCubeInd
        by_cases hz : z ∈ Q_r
        · rw [if_pos hz, if_pos ((hQ_iff z).mpr hz)]
        · rw [if_neg hz, if_neg (fun h => hz ((hQ_iff z).mp h))]
      simp_rw [hind]
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hQ_sub, Finset.sum_const, nsmul_eq_mul,
        mul_one]
      have hcard : Q_r.card = (r + 1) ^ 3 := by
        dsimp [Q_r]
        rw [Fintype.card_piFinset]
        simp [Int.card_Icc]
      rw [hcard]
      dsimp [R]; push_cast; rfl
    rw [hsum_Q, hS_eq]
    have hrat : (R + 1) / R = 1 + R⁻¹ := by field_simp [hR_pos.ne']
    calc (spinNorm R / R ^ 3) * ((R + 1) ^ 3 * spontMag β)
        = ((R + 1) / R) ^ 3 * (spontMag β * spinNorm R) := by field_simp [hR_pos.ne']
      _ = (1 + R⁻¹) ^ 3 * (spontMag β * spinNorm R) := by rw [hrat]
  have hfac_lim : Tendsto (fun β : ℝ => (1 + ((lengthScale β : ℝ))⁻¹) ^ 3)
      (𝓝[>] criticalCoupling) (𝓝 (1 : ℝ)) := by
    have h0 : Tendsto (fun β : ℝ => ((lengthScale β : ℝ))⁻¹) (𝓝[>] criticalCoupling) (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (lengthScale_tendsto_atTop h)
    have h1 : Tendsto (fun β : ℝ => (1 + ((lengthScale β : ℝ))⁻¹) ^ 3)
        (𝓝[>] criticalCoupling) (𝓝 ((1 + (0 : ℝ)) ^ 3)) :=
      (tendsto_const_nhds.add h0).pow 3
    simpa using h1
  have hmag_tend : ∀ δ' : ℝ, 0 < δ' → δ' ≤ 1 / 2 →
      Tendsto (fun β : ℝ => spontMag β * spinNorm (lengthScale β : ℝ))
        (𝓝[>] criticalCoupling ⊓ Filter.principal {β : ℝ | IsGoodTemp δ' β}) (𝓝 M) := by
    intro δ' hδ'0 hδ'1
    have hnum : Tendsto
        (fun β : ℝ => (1 + ((lengthScale β : ℝ))⁻¹) ^ 3 *
          (spontMag β * spinNorm (lengthScale β : ℝ)))
        (𝓝[>] criticalCoupling ⊓ Filter.principal {β : ℝ | IsGoodTemp δ' β}) (𝓝 M) :=
      (hM_all δ' hδ'0 hδ'1).1.congr' (Filter.mem_inf_of_left hunit_eval)
    have hden := hfac_lim.mono_left (inf_le_left :
      𝓝[>] criticalCoupling ⊓ Filter.principal {β : ℝ | IsGoodTemp δ' β} ≤
        𝓝[>] criticalCoupling)
    have hdiv := hnum.div hden one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [Filter.mem_inf_of_left hR_ge1] with β hR1
    have hpos : 0 < (1 + ((lengthScale β : ℝ))⁻¹) ^ 3 := by positivity
    exact mul_div_cancel_left₀ _ hpos.ne'
  -- Prove `0 < M` from `hOrder`, `spinNorm_asymp`, and `NeBot` of `ℱ_{δ₁}`.
  obtain ⟨δ₁, hδ₁0, hδ₁1, hdense₁⟩ :=
    Sec3Assembly.cor_B_13_of_thm_A_8 h hOrder 1 zero_lt_one le_rfl
  have : (𝓝[>] criticalCoupling ⊓ Filter.principal {β : ℝ | IsGoodTemp δ₁ β}).NeBot :=
    neBot_goodTemp_of_dense hdense₁
  obtain ⟨c_m, _, hc_m, _, hm_ord⟩ := hOrder
  obtain ⟨c_NR, _, hc_NR, _, hNR⟩ := h.p261G_prop41.part_i
  obtain ⟨pPlus, c_A, C_A, _, _, hc_A, _, _, hA_comp⟩ := exists_criticalA_ratio_bound h.critical
  let M_NR : ℝ := max 1 (1 / c_NR)
  let K_NR : ℝ := max (c_A⁻¹) (C_A * M_NR ^ pPlus)
  have hK_NR_pos : 0 < K_NR := lt_of_lt_of_le (inv_pos.mpr hc_A) (le_max_left _ _)
  let c_pos : ℝ := √(c_m / K_NR) * c_b
  have hc_pos : 0 < c_pos := mul_pos (Real.sqrt_pos.mpr (div_pos hc_m hK_NR_pos)) hc_b
  have hN_ge1 : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, (1 : ℝ) ≤ (firstExcessScale β δ : ℝ) :=
    h.upstream.firstExcess_atTop.eventually (eventually_ge_atTop 1)
  have hlow_ev : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
      c_pos ≤ spontMag β * spinNorm (lengthScale β : ℝ) := by
    filter_upwards [self_mem_nhdsWithin, hm_ord, hNR, hR_ge1, hN_ge1] with
      β hβ_gt hmβ hNRβ hR1 hN1
    set r : ℕ := lengthScale β
    set N : ℕ := firstExcessScale β δ
    set R : ℝ := (r : ℝ)
    have hr_ge1 : 1 ≤ r := Nat.one_le_cast.mp hR1
    have hN_ge1' : 1 ≤ N := Nat.one_le_cast.mp hN1
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
    have hAr_pos : 0 < criticalA r := h.critical.criticalA_pos r
    have hN_le_MR : (N : ℝ) ≤ M_NR * (r : ℝ) := by
      have h1 : (N : ℝ) ≤ (1 / c_NR) * R := by
        rw [one_div_mul_eq_div, le_div_iff₀ hc_NR]; linarith [hNRβ.2.2.1]
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right 1 (1 / c_NR)) hR_pos.le)
    have hAr_le : criticalA r ≤ K_NR * criticalA N :=
      hA_comp M_NR (le_max_left 1 (1 / c_NR)) N r hN_ge1' hr_ge1 hN_le_MR
    have hm_sq : (√(c_m / K_NR) * √(criticalA r)) ^ 2 ≤ spontMag β ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg hc_m.le hK_NR_pos.le), Real.sq_sqrt hAr_pos.le]
      have h1 : (c_m / K_NR) * criticalA r ≤ c_m * criticalA N := by
        have := mul_le_mul_of_nonneg_left hAr_le (div_nonneg hc_m.le hK_NR_pos.le)
        rwa [← mul_assoc, div_mul_cancel₀ _ hK_NR_pos.ne'] at this
      exact h1.trans hmβ.1
    have hm_nn : 0 ≤ spontMag β := h.upstream.mag_nonneg β hβ_gt
    have hm_ge : √(c_m / K_NR) * √(criticalA r) ≤ spontMag β := by
      have habs := abs_le_of_sq_le_sq hm_sq hm_nn
      exact (le_abs_self _).trans habs
    obtain ⟨_, hS_eq, hS_lo, _⟩ := hS_inv r hr_ge1
    have hspin_ge : c_b / √(criticalA r) ≤ spinNorm R := by
      rw [hS_eq] at hS_lo
      have hmul := mul_le_mul_of_nonneg_right hS_lo (pow_nonneg hR_pos.le 3)
      have h1 : c_b / (R ^ 3 * √(criticalA r)) * R ^ 3 = c_b / √(criticalA r) := by
        field_simp [hR_pos.ne']
      have h2 : spinNorm R / R ^ 3 * R ^ 3 = spinNorm R := div_mul_cancel₀ _ (pow_pos hR_pos 3).ne'
      rwa [h1, h2] at hmul
    calc c_pos = (√(c_m / K_NR) * √(criticalA r)) * (c_b / √(criticalA r)) := by
          dsimp [c_pos]; field_simp [(Real.sqrt_pos.mpr hAr_pos).ne']
      _ ≤ spontMag β * spinNorm R :=
          mul_le_mul hm_ge hspin_ge (by positivity) hm_nn
  have hM_ge : c_pos ≤ M :=
    ge_of_tendsto (hmag_tend δ₁ hδ₁0 hδ₁1) (Filter.mem_inf_of_left hlow_ev)
  exact ⟨M, lt_of_lt_of_le hc_pos hM_ge, hmag_tend⟩

private theorem nhdsWithin_inf_goodTemp_eq {δ₀ : ℝ}
    (hGood₀ : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, IsGoodTemp δ₀ β) :
    𝓝[>] criticalCoupling ⊓ Filter.principal {β : ℝ | IsGoodTemp δ₀ β} =
      𝓝[>] criticalCoupling :=
  inf_eq_left.mpr (Filter.le_principal_iff.mpr hGood₀)

/-- **Theorem 3.1(ii) (Unconditional piecewise `truncPair` decay `(3.1)` once `hGoodAll` holds):**
Matches `hDecay` of `Sec3_Step4_And_Cor33.cor_3_3_of_decay_and_cube_var` and the decay clause of
`Paper.Statements.theorem_3_1_pure_phase_limit` verbatim. -/
theorem thm_3_1_unconditional_truncPair_decay {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ)
    (hGap : ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 ∧
      ∀ (δ' : ℝ), 0 < δ' → δ' ≤ 1 / 2 →
        ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
          ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
            IsGoodTemp δ' β →
            ∀ x : Site, ⌊c₁ * (firstExcessScale β δ : ℝ)⌋₊ ≤ supNorm x →
              0 ≤ truncPair β 0 x ∧
              truncPair β 0 x ≤
                C * criticalA (firstExcessScale β δ) *
                  Real.exp (-(c * (supNorm x : ℝ) / (firstExcessScale β δ : ℝ))))
    (hGoodAll : ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 / 2 ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, IsGoodTemp δ₀ β) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, ∀ x y : Site,
        0 ≤ truncPair β x y ∧
        (supDist x y ≤ lengthScale β →
          truncPair β x y ≤ C * criticalA (max (supDist x y) 1)) ∧
        (lengthScale β ≤ supDist x y →
          truncPair β x y ≤
            C * criticalA (lengthScale β) *
              Real.exp (-(c * (supDist x y : ℝ) / (lengthScale β : ℝ)))) := by
  obtain ⟨δ₀, hδ₀0, hδ₀1, hGood₀⟩ := hGoodAll
  obtain ⟨c, C, hc, hC, hdec⟩ := truncPair_piecewise_at_good_temps h hGap hδ₀0 hδ₀1
  refine ⟨c, C, hc, hC, ?_⟩
  filter_upwards [hdec, hGood₀] with β h1 h2
  exact h1 h2

/-- **Theorem 3.1 Step 3 (Unconditional cube-variance convergence once `hGoodAll` holds):**
For every integer `L ≥ 1`, `(criticalScale (lengthScale β : ℝ))⁻¹ ^ 2 * ∑_{x, y ∈ closedCube 0 (L * R)} T_β(x, y)`
converges as `β ↓ β_c`, feeding directly into `Sec3_Step4_And_Cor33.cor_3_3_of_decay_and_cube_var`! -/
theorem thm_3_1_step3_cube_variance_tendsto {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ)
    (hOrder : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        c * criticalA (firstExcessScale β δ) ≤ spontMag β ^ 2 ∧
        spontMag β ^ 2 ≤ C * criticalA (firstExcessScale β δ))
    (hGap : ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 ∧
      ∀ (δ' : ℝ), 0 < δ' → δ' ≤ 1 / 2 →
        ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
          ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
            IsGoodTemp δ' β →
            ∀ x : Site, ⌊c₁ * (firstExcessScale β δ : ℝ)⌋₊ ≤ supNorm x →
              0 ≤ truncPair β 0 x ∧
              truncPair β 0 x ≤
                C * criticalA (firstExcessScale β δ) *
                  Real.exp (-(c * (supNorm x : ℝ) / (firstExcessScale β δ : ℝ))))
    (hGoodAll : ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 / 2 ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, IsGoodTemp δ₀ β)
    (L : ℕ) (hL : 1 ≤ L) :
    ∃ vL : ℝ,
      Tendsto (fun β : ℝ =>
          (criticalScale (lengthScale β : ℝ))⁻¹ ^ 2 *
            ∑ x ∈ closedCube 0 (L * lengthScale β),
            ∑ y ∈ closedCube 0 (L * lengthScale β), truncPair β x y)
        (𝓝[>] criticalCoupling) (𝓝 vL) := by
  obtain ⟨δ₀, hδ₀0, hδ₀1, hGood₀⟩ := hGoodAll
  have hℱ₀ := nhdsWithin_inf_goodTemp_eq hGood₀
  have h2L_ge1 : (1 : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * L)
  obtain ⟨m₂, hm₂_all⟩ := thm_3_1_step3_good_temp_moments h hOrder hGap h2L_ge1
    ![cubeInd L, cubeInd L] (fun i => match i with
      | ⟨0, _⟩ => isBallTest_cubeInd L
      | ⟨1, _⟩ => isBallTest_cubeInd L)
  obtain ⟨m₁, hm₁_all⟩ := thm_3_1_step3_good_temp_moments h hOrder hGap h2L_ge1
    ![cubeInd L] (fun i => match i with | ⟨0, _⟩ => isBallTest_cubeInd L)
  have hm₂ : Tendsto (fun β : ℝ =>
      ∫ σ, smearBoundedProd (lengthScale β : ℝ) ![cubeInd L, cubeInd L] σ
        ∂(plusState β : Measure (Site → Bool)))
      (𝓝[>] criticalCoupling) (𝓝 m₂) := by
    simpa [hℱ₀] using (hm₂_all δ₀ hδ₀0 hδ₀1).1
  have hm₁ : Tendsto (fun β : ℝ =>
      ∫ σ, smearBoundedProd (lengthScale β : ℝ) ![cubeInd L] σ
        ∂(plusState β : Measure (Site → Bool)))
      (𝓝[>] criticalCoupling) (𝓝 m₁) := by
    simpa [hℱ₀] using (hm₁_all δ₀ hδ₀0 hδ₀1).1
  refine ⟨m₂ - m₁ ^ 2, ?_⟩
  have hR_ge1 : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, (1 : ℝ) ≤ (lengthScale β : ℝ) :=
    (lengthScale_tendsto_atTop h).eventually (eventually_ge_atTop 1)
  refine (hm₂.sub (hm₁.pow 2)).congr' ?_
  filter_upwards [hR_ge1, h.upstream.plus_state_trans_inv] with β hR1 htrans_st
  set r : ℕ := lengthScale β
  set R : ℝ := (r : ℝ)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  let Q_Lr : Finset Site := closedCube 0 (L * r)
  have hsm_Q : ∀ σ : Site → Bool,
      smearBounded R (cubeInd L) σ = (criticalScale R)⁻¹ * ∑ x ∈ Q_Lr, spin (σ x) := by
    intro σ
    have hfloor : ⌊2 * (L : ℝ) * R⌋₊ = 2 * L * r := by
      have : 2 * (L : ℝ) * R = ((2 * L * r : ℕ) : ℝ) := by dsimp [R]; push_cast; ring
      rw [this, Nat.floor_natCast]
    have hsub : Q_Lr ⊆ cube ⌊2 * (L : ℝ) * R⌋₊ := by
      rw [hfloor]
      intro z hz
      dsimp only [Q_Lr] at hz
      rw [closedCube, Fintype.mem_piFinset] at hz
      rw [cube, Fintype.mem_piFinset]
      intro i; have hi := hz i; simp only [Finset.mem_Icc, Pi.zero_apply, zero_sub, zero_add] at hi ⊢
      have hle : ((L * r : ℕ) : ℤ) ≤ ((2 * L * r : ℕ) : ℤ) :=
        Int.ofNat_le.mpr (by nlinarith)
      exact ⟨(neg_le_neg hle).trans hi.1, hi.2.trans hle⟩
    rw [smearBounded_eq_finset_sum (by positivity : 0 ≤ 2 * (L : ℝ)) hR1
      (isBallTest_cubeInd L).2.1 Finset.Subset.rfl σ]
    congr 1
    have hQ_iff : ∀ z : Site,
        (∀ i : Fin 3, -(L : ℝ) ≤ scaled R z i ∧ scaled R z i ≤ (L : ℝ)) ↔ z ∈ Q_Lr := by
      intro z
      dsimp only [Q_Lr]
      rw [closedCube, Fintype.mem_piFinset]
      refine forall_congr' fun i => ?_
      simp only [Finset.mem_Icc, Pi.zero_apply, zero_sub, zero_add]
      change (-(L : ℝ) ≤ (z i : ℝ) / R ∧ (z i : ℝ) / R ≤ (L : ℝ)) ↔
        (-((L * r : ℕ) : ℤ) ≤ z i ∧ z i ≤ ((L * r : ℕ) : ℤ))
      rw [le_div_iff₀ hR_pos, div_le_iff₀ hR_pos]
      have hcast1 : -(L : ℝ) * R = (-((L * r : ℕ) : ℤ) : ℝ) := by dsimp [R]; push_cast; ring
      have hcast2 : (L : ℝ) * R = (((L * r : ℕ) : ℤ) : ℝ) := by dsimp [R]; push_cast; ring
      rw [hcast1, hcast2]
      exact ⟨fun ⟨h1, h2⟩ => ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩,
             fun ⟨h1, h2⟩ => ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩⟩
    classical
    have hind : ∀ z : Site,
        cubeInd L (scaled R z) * spin (σ z) = if z ∈ Q_Lr then spin (σ z) else 0 := fun z => by
      unfold cubeInd
      by_cases hz : z ∈ Q_Lr
      · rw [if_pos hz, if_pos ((hQ_iff z).mpr hz), one_mul]
      · rw [if_neg hz, if_neg (fun h => hz ((hQ_iff z).mp h)), zero_mul]
    simp_rw [hind]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
  have h1_eval : (∫ σ, smearBoundedProd R ![cubeInd L] σ ∂(plusState β : Measure _)) =
      (criticalScale R)⁻¹ * ∑ x ∈ Q_Lr, spontMag β := by
    have h1 : (fun σ : Site → Bool => smearBoundedProd R ![cubeInd L] σ) =
        fun σ : Site → Bool => (criticalScale R)⁻¹ * ∑ x ∈ Q_Lr, spin (σ x) :=
      funext fun σ => by simp [smearBoundedProd, hsm_Q σ]
    rw [h1, integral_const_mul,
      MeasureTheory.integral_finsetSum Q_Lr (f := fun x (σ : Site → Bool) => spin (σ x))
        (fun x _ => Integrable.of_bound
          ((continuous_of_discreteTopology (f := spin)).comp (continuous_apply x)).aestronglyMeasurable
          1 (Eventually.of_forall fun σ => by rw [Real.norm_eq_abs]; cases σ x <;> simp [spin]))]
    congr 1
    exact Finset.sum_congr rfl fun x _ => integral_spin_plusState_eq_spontMag htrans_st x
  have h2_eval : (∫ σ, smearBoundedProd R ![cubeInd L, cubeInd L] σ ∂(plusState β : Measure _)) =
      (criticalScale R)⁻¹ ^ 2 * ∑ x ∈ Q_Lr, ∑ y ∈ Q_Lr, plusPair β x y := by
    have h2 : (fun σ : Site → Bool => smearBoundedProd R ![cubeInd L, cubeInd L] σ) =
        fun σ : Site → Bool =>
          (criticalScale R)⁻¹ ^ 2 * ∑ x ∈ Q_Lr, ∑ y ∈ Q_Lr, spin (σ x) * spin (σ y) := by
      funext σ
      simp only [smearBoundedProd, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        hsm_Q σ]
      have hmul : (∑ x ∈ Q_Lr, (∑ y ∈ Q_Lr, spin (σ x) * spin (σ y))) =
          (∑ x ∈ Q_Lr, spin (σ x)) * (∑ y ∈ Q_Lr, spin (σ y)) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
      rw [hmul]; ring
    rw [h2, integral_const_mul,
      MeasureTheory.integral_finsetSum Q_Lr
        (f := fun x (σ : Site → Bool) => ∑ y ∈ Q_Lr, spin (σ x) * spin (σ y))
        (fun x _ => integrable_finsetSum Q_Lr fun y _ => Integrable.of_bound
          (((continuous_of_discreteTopology (f := spin)).comp (continuous_apply x)).mul
            ((continuous_of_discreteTopology (f := spin)).comp (continuous_apply y))).aestronglyMeasurable
          1 (Eventually.of_forall fun σ => by
            rw [Real.norm_eq_abs]; cases σ x <;> cases σ y <;> simp [spin]))]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [MeasureTheory.integral_finsetSum Q_Lr
      (f := fun y (σ : Site → Bool) => spin (σ x) * spin (σ y))
      (fun y _ => Integrable.of_bound
        (((continuous_of_discreteTopology (f := spin)).comp (continuous_apply x)).mul
          ((continuous_of_discreteTopology (f := spin)).comp (continuous_apply y))).aestronglyMeasurable
        1 (Eventually.of_forall fun σ => by
          rw [Real.norm_eq_abs]; cases σ x <;> cases σ y <;> simp [spin]))]
    rfl
  rw [h2_eval, h1_eval, mul_pow]
  have hsq_sum : (∑ x ∈ Q_Lr, spontMag β) ^ 2 = ∑ x ∈ Q_Lr, ∑ _y ∈ Q_Lr, spontMag β ^ 2 := by
    rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]; simp [sq]
  rw [hsq_sum, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun x _ => (Finset.sum_sub_distrib _ _).symm

/-- Uniform tail error bound between a Schwartz joint moment `∏_i X_R(f_i ∘ U)` and its ball-cutoff
approximation `∏_i X_R(ballCutoff L (f_i) ∘ U)` under `plusState β` (`1 ≤ ℓ`, `1 ≤ L`). -/
private theorem schwartz_cutoff_moment_diff_le {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (f : Fin ℓ → 𝓢(Space, ℝ)) :
    ∃ C_tail : ℝ, 0 ≤ C_tail ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        let R : ℝ := (lengthScale β : ℝ)
        ∀ (L : ℝ), 1 ≤ L → ∀ (U : Space ≃ₗᵢ[ℝ] Space),
          |(∫ σ, (∏ i : Fin ℓ, smearBounded R (fun x => f i (U x)) σ)
              ∂(plusState β : Measure (Site → Bool))) -
           (∫ σ, smearBoundedProd R (fun i x => ballCutoff L (f i) (U x)) σ
              ∂(plusState β : Measure (Site → Bool)))| ≤
            C_tail / √(1 + L) := by
  obtain ⟨C₀, _, hmom_dec⟩ := decayWeight_moments_le h
  have hR_ge1 : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, (1 : ℝ) ≤ (lengthScale β : ℝ) :=
    (lengthScale_tendsto_atTop h).eventually (eventually_ge_atTop 1)
  let b4 : Fin ℓ → ℝ := fun i =>
    2 ^ 4 * (Finset.Iic (4, 0)).sup (schwartzSeminormFamily ℝ Space ℝ) (f i)
  let b5 : Fin ℓ → ℝ := fun i =>
    2 ^ 5 * (Finset.Iic (5, 0)).sup (schwartzSeminormFamily ℝ Space ℝ) (f i)
  let B4 : ℝ := 1 + ∑ i : Fin ℓ, b4 i
  let B5 : ℝ := 1 + ∑ i : Fin ℓ, b5 i
  have hB4_nn : 0 ≤ B4 :=
    le_trans zero_le_one (le_add_of_nonneg_right
      (Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (apply_nonneg _ (f i))))
  have hB5_nn : 0 ≤ B5 :=
    le_trans zero_le_one (le_add_of_nonneg_right
      (Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (apply_nonneg _ (f i))))
  have hf_dec : ∀ (U : Space ≃ₗᵢ[ℝ] Space) (i : Fin ℓ) (x : Space),
      |f i (U x)| ≤ B4 * decayWeight x := fun U i x => by
    have h1 : |f i (U x)| ≤ b4 i * decayWeight (U x) := by
      simpa [spin, Real.norm_eq_abs, b4] using norm_schwartz_mul_spin_le (f i) (U x) true
    have hd : decayWeight (U x) = decayWeight x := by
      unfold decayWeight; rw [LinearIsometryEquiv.norm_map]
    have hb : b4 i ≤ B4 :=
      (Finset.single_le_sum (fun j _ => mul_nonneg (by positivity) (apply_nonneg _ (f j)))
        (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
    rw [hd] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hb (decayWeight_pos x).le)
  have hcut_dec : ∀ (L : ℝ) (U : Space ≃ₗᵢ[ℝ] Space) (i : Fin ℓ) (x : Space),
      |ballCutoff L (f i) (U x)| ≤ B4 * decayWeight x := fun L U i x => by
    unfold ballCutoff
    split_ifs
    · exact hf_dec U i x
    · rw [abs_zero]; exact mul_nonneg hB4_nn (decayWeight_pos x).le
  have hrem_dec : ∀ (L : ℝ), 1 ≤ L → ∀ (U : Space ≃ₗᵢ[ℝ] Space) (i : Fin ℓ) (x : Space),
      |f i (U x) - ballCutoff L (f i) (U x)| ≤ (B5 / (1 + L)) * decayWeight x := by
    intro L hL1 U i x
    have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
    unfold ballCutoff
    split_ifs with hx
    · rw [sub_self, abs_zero]
      exact mul_nonneg (div_nonneg hB5_nn (by positivity)) (decayWeight_pos x).le
    · rw [sub_zero]
      have hx' : L < ‖x‖ := by simpa [LinearIsometryEquiv.norm_map] using not_le.mp hx
      have hsem := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (5, 0))
        (k := 5) (n := 0) le_rfl le_rfl (f i) (U x)
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, LinearIsometryEquiv.norm_map] at hsem
      have hb5 : b5 i ≤ B5 :=
        (Finset.single_le_sum (fun j _ => mul_nonneg (by positivity) (apply_nonneg _ (f j)))
          (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
      have h5_le : ((1 + L) * (1 + ‖x‖) ^ 4) * |f i (U x)| ≤ B5 := by
        have h1L : 1 + L ≤ 1 + ‖x‖ := by linarith
        have hp : (1 + L) * (1 + ‖x‖) ^ 4 ≤ (1 + ‖x‖) ^ 5 :=
          (mul_le_mul_of_nonneg_right h1L (by positivity)).trans_eq (by ring)
        exact ((mul_le_mul_of_nonneg_right hp (abs_nonneg _)).trans hsem).trans hb5
      have hd_eq : decayWeight x = ((1 + ‖x‖) ^ 4)⁻¹ := by
        rw [decayWeight, Real.rpow_neg (by positivity)]; norm_cast
      have hden_pos : 0 < (1 + L) * (1 + ‖x‖) ^ 4 := by positivity
      rw [hd_eq, ← div_eq_mul_inv, div_div, le_div_iff₀ hden_pos]
      linarith
  let E_mom : ℝ := ((2 * ℓ).factorial : ℝ) * (2 * Real.exp (2 * C₀)) * B4 ^ (2 * ℓ)
  let M : ℝ := 1 + E_mom
  have hM_ge1 : 1 ≤ M := le_add_of_nonneg_right (by dsimp [E_mom]; positivity)
  have hE_le_Mpow : E_mom ≤ M ^ (2 * ℓ) := by
    have h1 : E_mom ≤ M := by dsimp [M]; linarith
    calc E_mom ≤ M ^ 1 := by simpa using h1
      _ ≤ M ^ (2 * ℓ) := pow_le_pow_right₀ hM_ge1 (by omega)
  let C_L1 : ℝ := √(4 * Real.exp (2 * C₀)) * B5
  have hCL1_nn : 0 ≤ C_L1 := by dsimp [C_L1]; positivity
  let C_tail : ℝ := 2 * (ℓ : ℝ) * M ^ ℓ * √C_L1
  refine ⟨C_tail, by dsimp [C_tail]; positivity, ?_⟩
  filter_upwards [hmom_dec, hR_ge1] with β hdecβ hR1
  intro R L hL1 U
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  let X : Fin ℓ → (Site → Bool) → ℝ := fun i => smearBounded R (fun x => f i (U x))
  let Y : Fin ℓ → (Site → Bool) → ℝ := fun i =>
    smearBounded R (fun x => ballCutoff L (f i) (U x))
  have hX_meas : ∀ i : Fin ℓ, Measurable (X i) := fun i => by
    have hpull : (fun x : Space => f i (U x)) =
        ⇑(pullTest U.toAffineIsometryEquiv (f i)) := rfl
    dsimp [X]
    rw [hpull]
    exact (continuous_const.mul
      (continuous_smear_eval hR1 (pullTest U.toAffineIsometryEquiv (f i)))).measurable
  have hX_bdd : ∀ i : Fin ℓ, ∃ B : ℝ, ∀ σ : Site → Bool, |X i σ| ≤ B := fun i => by
    refine ⟨|(criticalScale R)⁻¹| * (B4 * (79 * R ^ 3)), fun σ => ?_⟩
    dsimp [X, smearBounded]
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h1 := tsum_of_norm_bounded
      (f := fun z : Site => f i (U (scaled R z)) * spin (σ z))
      ((summable_decayWeight hR1).mul_left B4).hasSum fun z => by
        rw [Real.norm_eq_abs, abs_mul]
        have : |spin (σ z)| = 1 := by cases σ z <;> simp [spin]
        rw [this, mul_one]; exact hf_dec U i (scaled R z)
    rw [Real.norm_eq_abs, tsum_mul_left] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (tsum_decayWeight_le_cube_scale hR1) hB4_nn)
  have hY_cb : ∀ i : Fin ℓ, Continuous (Y i) ∧ ∃ B : ℝ, ∀ σ : Site → Bool, |Y i σ| ≤ B :=
    fun i => by
      obtain ⟨hc, B, _, hb⟩ := continuous_and_bdd_smearBounded (by linarith : 0 ≤ L) hR1
        (f := fun x => ballCutoff L (f i) (U x)) fun x hx => by
          unfold ballCutoff
          rw [LinearIsometryEquiv.norm_map, if_neg (not_le.mpr hx)]
      exact ⟨hc, B, hb⟩
  have hXY_sub : ∀ (i : Fin ℓ) (σ : Site → Bool),
      X i σ - Y i σ = smearBounded R (fun x => f i (U x) - ballCutoff L (f i) (U x)) σ := by
    intro i σ
    dsimp [X, Y, smearBounded]
    have hs1 : Summable fun z : Site => f i (U (scaled R z)) * spin (σ z) :=
      .of_norm_bounded ((summable_decayWeight hR1).mul_left B4) fun z => by
        rw [Real.norm_eq_abs, abs_mul]; cases σ z <;> simpa [spin] using hf_dec U i (scaled R z)
    have hs2 : Summable fun z : Site => ballCutoff L (f i) (U (scaled R z)) * spin (σ z) :=
      .of_norm_bounded ((summable_decayWeight hR1).mul_left B4) fun z => by
        rw [Real.norm_eq_abs, abs_mul]; cases σ z <;> simpa [spin] using hcut_dec L U i (scaled R z)
    rw [← mul_sub, ← hs1.tsum_sub hs2]
    congr 1
    exact tsum_congr fun z => by ring
  have hL1_bd : ∀ i : Fin ℓ,
      (∫ σ, |X i σ - Y i σ| ∂(plusState β : Measure _)) ≤ C_L1 / (1 + L) := fun i => by
    simp_rw [hXY_sub i]
    have h1 := (hdecβ (B5 / (1 + L)) (fun x => f i (U x) - ballCutoff L (f i) (U x))
      (div_nonneg hB5_nn (by positivity)) (hrem_dec L hL1 U i)).2.2
    simpa [C_L1, mul_div_assoc] using h1
  have hX_mom : ∀ i : Fin ℓ,
      (∫ σ, |X i σ| ^ (2 * ℓ) ∂(plusState β : Measure _)) ≤ M ^ (2 * ℓ) := fun i =>
    ((hdecβ B4 (fun x => f i (U x)) hB4_nn (hf_dec U i)).1 ℓ).2.trans hE_le_Mpow
  have hY_mom : ∀ i : Fin ℓ,
      (∫ σ, |Y i σ| ^ (2 * ℓ) ∂(plusState β : Measure _)) ≤ M ^ (2 * ℓ) := fun i =>
    ((hdecβ B4 (fun x => ballCutoff L (f i) (U x)) hB4_nn (hcut_dec L U i)).1 ℓ).2.trans hE_le_Mpow
  have hinterp := Sec3ThreeLawsCore.sec3_step2_product_interp hℓ X Y hM_ge1
    (div_nonneg hCL1_nn (by positivity)) hX_meas (fun i => (hY_cb i).1.measurable)
    hX_bdd (fun i => (hY_cb i).2) hL1_bd hX_mom hY_mom
  have hsqrt_div : 2 * (ℓ : ℝ) * M ^ ℓ * √(C_L1 / (1 + L)) = C_tail / √(1 + L) := by
    rw [Real.sqrt_div hCL1_nn]
    dsimp [C_tail]; ring
  rw [hsqrt_div] at hinterp
  exact hinterp

/-- **Theorem 3.1 Step 3 (Unconditional Schwartz joint moments convergence & `O(3)` invariance):**
Once `hGoodAll` holds, for every tuple `f : Fin ℓ → 𝓢(Space, ℝ)` of Schwartz test functions,
the joint moment `∫ ω, ∏_i ω (f i) ∂(orderedLaw β)` converges as `β ↓ β_c` to a finite limit
`m_lim`, and replacing each `f_i` by `pullTest U.toAffineIsometryEquiv (f i)` for any orthogonal
transformation `U : Space ≃ₗᵢ[ℝ] Space` converges to the exact same limit `m_lim`. -/
theorem thm_3_1_step3_schwartz_moments_and_O3 {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ)
    (hOrder : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        c * criticalA (firstExcessScale β δ) ≤ spontMag β ^ 2 ∧
        spontMag β ^ 2 ≤ C * criticalA (firstExcessScale β δ))
    (hGap : ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 ∧
      ∀ (δ' : ℝ), 0 < δ' → δ' ≤ 1 / 2 →
        ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
          ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
            IsGoodTemp δ' β →
            ∀ x : Site, ⌊c₁ * (firstExcessScale β δ : ℝ)⌋₊ ≤ supNorm x →
              0 ≤ truncPair β 0 x ∧
              truncPair β 0 x ≤
                C * criticalA (firstExcessScale β δ) *
                  Real.exp (-(c * (supNorm x : ℝ) / (firstExcessScale β δ : ℝ))))
    (hGoodAll : ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 / 2 ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, IsGoodTemp δ₀ β)
    {ℓ : ℕ} (f : Fin ℓ → 𝓢(Space, ℝ)) :
    ∃ m_lim : ℝ,
      Tendsto (fun β : ℝ =>
          ∫ ω : TemperedField, (∏ i : Fin ℓ, ω (f i))
            ∂(orderedLaw β : Measure TemperedField))
        (𝓝[>] criticalCoupling) (𝓝 m_lim) ∧
      ∀ U : Space ≃ₗᵢ[ℝ] Space,
        Tendsto (fun β : ℝ =>
            ∫ ω : TemperedField, (∏ i : Fin ℓ, ω (pullTest U.toAffineIsometryEquiv (f i)))
              ∂(orderedLaw β : Measure TemperedField))
          (𝓝[>] criticalCoupling) (𝓝 m_lim) := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ_pos
  · refine ⟨1, ?_, fun _ => ?_⟩
    · simp [integral_const, probReal_univ]
    · simp [integral_const, probReal_univ]
  · obtain ⟨δ₀, hδ₀0, hδ₀1, hGood₀⟩ := hGoodAll
    have hℱ₀ := nhdsWithin_inf_goodTemp_eq hGood₀
    have : (𝓝[>] criticalCoupling).NeBot := nhdsWithin_Ioi_neBot_self criticalCoupling
    let L_seq : ℕ → ℝ := fun n => (n : ℝ) + 1
    have hL_ge1 : ∀ n : ℕ, 1 ≤ L_seq n := fun n => by
      dsimp [L_seq]; linarith [Nat.cast_nonneg (α := ℝ) n]
    choose μ_seq hμ_seq using fun n : ℕ =>
      thm_3_1_step3_good_temp_moments h hOrder hGap (hL_ge1 n)
        (fun i => ballCutoff (L_seq n) (f i))
        (fun i => isBallTest_ballCutoff (L_seq n) (f i))
    have hμ_tend : ∀ (n : ℕ) (U : Space ≃ₗᵢ[ℝ] Space),
        Tendsto (fun β : ℝ =>
            ∫ σ, smearBoundedProd (lengthScale β : ℝ)
                (fun i x => ballCutoff (L_seq n) (f i) (U x)) σ
              ∂(plusState β : Measure (Site → Bool)))
          (𝓝[>] criticalCoupling) (𝓝 (μ_seq n)) := fun n U => by
      simpa [hℱ₀] using (hμ_seq n δ₀ hδ₀0 hδ₀1).2 U
    obtain ⟨C_tail, hC_tail, htail_ev⟩ := schwartz_cutoff_moment_diff_le h hℓ_pos f
    have htail_zero : Tendsto (fun N : ℕ => 2 * C_tail / √(1 + L_seq N)) atTop (𝓝 0) := by
      have hsqrt_top : Tendsto (fun N : ℕ => √(1 + L_seq N)) atTop atTop := by
        rw [Filter.tendsto_atTop]
        intro b
        filter_upwards [eventually_ge_atTop ⌈(max b 0) ^ 2⌉₊] with N hN
        have h1 : (max b 0) ^ 2 ≤ 1 + L_seq N := by
          have : (max b 0) ^ 2 ≤ (N : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hN)
          dsimp [L_seq]; linarith
        exact (le_max_left b 0).trans
          ((Real.sqrt_sq (le_max_right b 0)).symm.trans_le (Real.sqrt_le_sqrt h1))
      simpa [div_eq_mul_inv, mul_zero] using
        (tendsto_inv_atTop_zero.comp hsqrt_top).const_mul (2 * C_tail)
    have hpair_μ : ∀ n₁ n₂ : ℕ,
        |μ_seq n₁ - μ_seq n₂| ≤ C_tail / √(1 + L_seq n₁) + C_tail / √(1 + L_seq n₂) := by
      intro n₁ n₂
      by_contra hgt
      push Not at hgt
      let η : ℝ := (|μ_seq n₁ - μ_seq n₂| -
        (C_tail / √(1 + L_seq n₁) + C_tail / √(1 + L_seq n₂))) / 3
      have hη_pos : 0 < η := by dsimp [η]; linarith
      let U₀ := LinearIsometryEquiv.refl ℝ Space
      have hev1 : ∀ᶠ β in 𝓝[>] criticalCoupling,
          |(∫ σ, smearBoundedProd (lengthScale β : ℝ)
              (fun i x => ballCutoff (L_seq n₁) (f i) (U₀ x)) σ
              ∂(plusState β : Measure _)) - μ_seq n₁| < η :=
        (Metric.tendsto_nhds.mp (hμ_tend n₁ U₀) η hη_pos).mono fun _ h => by
          simpa [Real.dist_eq] using h
      have hev2 : ∀ᶠ β in 𝓝[>] criticalCoupling,
          |(∫ σ, smearBoundedProd (lengthScale β : ℝ)
              (fun i x => ballCutoff (L_seq n₂) (f i) (U₀ x)) σ
              ∂(plusState β : Measure _)) - μ_seq n₂| < η :=
        (Metric.tendsto_nhds.mp (hμ_tend n₂ U₀) η hη_pos).mono fun _ h => by
          simpa [Real.dist_eq] using h
      have hcomb : ∀ᶠ β in 𝓝[>] criticalCoupling,
          |μ_seq n₁ - μ_seq n₂| <
            C_tail / √(1 + L_seq n₁) + C_tail / √(1 + L_seq n₂) + 2 * η := by
        filter_upwards [htail_ev, hev1, hev2] with β htailβ h1β h2β
        have ht1 := htailβ (L_seq n₁) (hL_ge1 n₁) U₀
        have ht2 := htailβ (L_seq n₂) (hL_ge1 n₂) U₀
        set IF := ∫ σ, (∏ i : Fin ℓ, smearBounded (lengthScale β : ℝ) (fun x => f i (U₀ x)) σ)
          ∂(plusState β : Measure _)
        set IC1 := ∫ σ, smearBoundedProd (lengthScale β : ℝ)
          (fun i x => ballCutoff (L_seq n₁) (f i) (U₀ x)) σ ∂(plusState β : Measure _)
        set IC2 := ∫ σ, smearBoundedProd (lengthScale β : ℝ)
          (fun i x => ballCutoff (L_seq n₂) (f i) (U₀ x)) σ ∂(plusState β : Measure _)
        have htri : |μ_seq n₁ - μ_seq n₂| ≤
            (|IC1 - μ_seq n₁| + |IF - IC1|) + (|IF - IC2| + |IC2 - μ_seq n₂|) := by
          have hsplit : μ_seq n₁ - μ_seq n₂ =
              (-(IC1 - μ_seq n₁) + -(IF - IC1)) + ((IF - IC2) + (IC2 - μ_seq n₂)) := by ring
          rw [hsplit]
          refine (abs_add_le _ _).trans (add_le_add ?_ (abs_add_le _ _))
          refine (abs_add_le _ _).trans ?_
          rw [abs_neg, abs_neg]
        linarith
      obtain ⟨_, hβ⟩ := hcomb.exists
      dsimp [η] at hβ
      linarith
    have hcauchy : CauchySeq μ_seq := by
      refine cauchySeq_of_le_tendsto_0 (fun N : ℕ => 2 * C_tail / √(1 + L_seq N))
        (fun n₁ n₂ N hN1 hN2 => ?_) htail_zero
      rw [Real.dist_eq]
      have hd1 : C_tail / √(1 + L_seq n₁) ≤ C_tail / √(1 + L_seq N) :=
        div_le_div_of_nonneg_left hC_tail
          (Real.sqrt_pos.mpr (by linarith [hL_ge1 N]))
          (Real.sqrt_le_sqrt (by dsimp [L_seq]; linarith [show (N : ℝ) ≤ (n₁ : ℝ) from Nat.cast_le.mpr hN1]))
      have hd2 : C_tail / √(1 + L_seq n₂) ≤ C_tail / √(1 + L_seq N) :=
        div_le_div_of_nonneg_left hC_tail
          (Real.sqrt_pos.mpr (by linarith [hL_ge1 N]))
          (Real.sqrt_le_sqrt (by dsimp [L_seq]; linarith [show (N : ℝ) ≤ (n₂ : ℝ) from Nat.cast_le.mpr hN2]))
      calc |μ_seq n₁ - μ_seq n₂|
          ≤ C_tail / √(1 + L_seq n₁) + C_tail / √(1 + L_seq n₂) := hpair_μ n₁ n₂
        _ ≤ C_tail / √(1 + L_seq N) + C_tail / √(1 + L_seq N) := add_le_add hd1 hd2
        _ = 2 * C_tail / √(1 + L_seq N) := by ring
    obtain ⟨m_lim, hm_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hR_ge1 : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, (1 : ℝ) ≤ (lengthScale β : ℝ) :=
      (lengthScale_tendsto_atTop h).eventually (eventually_ge_atTop 1)
    have hU_ord : ∀ U : Space ≃ₗᵢ[ℝ] Space,
        Tendsto (fun β : ℝ =>
            ∫ ω : TemperedField, (∏ i : Fin ℓ, ω (pullTest U.toAffineIsometryEquiv (f i)))
              ∂(orderedLaw β : Measure TemperedField))
          (𝓝[>] criticalCoupling) (𝓝 m_lim) := by
      intro U
      have hsm_tend : Tendsto (fun β : ℝ =>
          ∫ σ : Site → Bool, (∏ i : Fin ℓ, smearBounded (lengthScale β : ℝ) (fun x => f i (U x)) σ)
            ∂(plusState β : Measure (Site → Bool)))
          (𝓝[>] criticalCoupling) (𝓝 m_lim) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        have hε3 : 0 < ε / 3 := by linarith
        have hn1_ev : ∀ᶠ n : ℕ in atTop, C_tail / √(1 + L_seq n) < ε / 3 := by
          have : Tendsto (fun n : ℕ => C_tail / √(1 + L_seq n)) atTop (𝓝 0) := by
            simpa [mul_div_assoc, mul_zero] using htail_zero.const_mul (1 / 2 : ℝ)
          exact this.eventually (Iio_mem_nhds hε3)
        have hn2_ev : ∀ᶠ n : ℕ in atTop, |μ_seq n - m_lim| < ε / 3 :=
          (Metric.tendsto_nhds.mp hm_lim (ε / 3) hε3).mono fun _ h => by
            simpa [Real.dist_eq] using h
        obtain ⟨n, hn1, hn2⟩ := (hn1_ev.and hn2_ev).exists
        have hCn_ev : ∀ᶠ β in 𝓝[>] criticalCoupling,
            |(∫ σ, smearBoundedProd (lengthScale β : ℝ)
                (fun i x => ballCutoff (L_seq n) (f i) (U x)) σ
                ∂(plusState β : Measure _)) - μ_seq n| < ε / 3 :=
          (Metric.tendsto_nhds.mp (hμ_tend n U) (ε / 3) hε3).mono fun _ h => by
            simpa [Real.dist_eq] using h
        filter_upwards [htail_ev, hCn_ev] with β htailβ hCnβ
        rw [Real.dist_eq]
        have ht := htailβ (L_seq n) (hL_ge1 n) U
        set IF := ∫ σ, (∏ i : Fin ℓ, smearBounded (lengthScale β : ℝ) (fun x => f i (U x)) σ)
          ∂(plusState β : Measure _)
        set IC := ∫ σ, smearBoundedProd (lengthScale β : ℝ)
          (fun i x => ballCutoff (L_seq n) (f i) (U x)) σ ∂(plusState β : Measure _)
        have htri : |IF - m_lim| ≤ |IF - IC| + |IC - μ_seq n| + |μ_seq n - m_lim| := by
          have hsplit : IF - m_lim = ((IF - IC) + (IC - μ_seq n)) + (μ_seq n - m_lim) := by ring
          rw [hsplit]
          exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        linarith
      refine hsm_tend.congr' ?_
      filter_upwards [hR_ge1] with β hR1
      set R : ℝ := (lengthScale β : ℝ)
      let g : Fin ℓ → 𝓢(Space, ℝ) := fun i => pullTest U.toAffineIsometryEquiv (f i)
      have hmeas_bf : Measurable (blockField (criticalScale R) R) := measurable_blockField _ hR1
      have hcont_prod : Continuous fun ω : TemperedField => ∏ i : Fin ℓ, ω (g i) :=
        continuous_finsetProd _ fun i _ =>
          (continuous_apply (g i)).comp
            (PointwiseConvergenceCLM.isEmbedding_coeFn (RingHom.id ℝ) 𝓢(Space, ℝ) ℝ).continuous
      have hmap_eq : (orderedLaw β : Measure TemperedField) =
          (plusState β : Measure (Site → Bool)).map (blockField (criticalScale R) R) := rfl
      rw [hmap_eq, integral_map hmeas_bf.aemeasurable hcont_prod.aestronglyMeasurable]
      refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [blockField_apply (criticalScale R) hR1 σ (g i)]
      rfl
    have hid_eq : ∀ i : Fin ℓ,
        pullTest (LinearIsometryEquiv.refl ℝ Space).toAffineIsometryEquiv (f i) = f i :=
      fun i => by ext x; rfl
    refine ⟨m_lim, ?_, hU_ord⟩
    simpa only [hid_eq] using hU_ord (LinearIsometryEquiv.refl ℝ Space)

/-- **Theorem 3.1 Step 3 (1D Schwartz moments & `O(3)` invariance under `orderedLaw β`):**
Direct `1D` specialization matching `hmom` (and orthogonal part of `heuclid_mom`) of
`Sec3_TightnessAndGap.isOrderedScalingLimit_of_tight_moments_and_decay`. -/
theorem thm_3_1_step3_schwartz_1d_moments {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ)
    (hOrder : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        c * criticalA (firstExcessScale β δ) ≤ spontMag β ^ 2 ∧
        spontMag β ^ 2 ≤ C * criticalA (firstExcessScale β δ))
    (hGap : ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 ∧
      ∀ (δ' : ℝ), 0 < δ' → δ' ≤ 1 / 2 →
        ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
          ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
            IsGoodTemp δ' β →
            ∀ x : Site, ⌊c₁ * (firstExcessScale β δ : ℝ)⌋₊ ≤ supNorm x →
              0 ≤ truncPair β 0 x ∧
              truncPair β 0 x ≤
                C * criticalA (firstExcessScale β δ) *
                  Real.exp (-(c * (supNorm x : ℝ) / (firstExcessScale β δ : ℝ))))
    (hGoodAll : ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 / 2 ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, IsGoodTemp δ₀ β)
    (f : 𝓢(Space, ℝ)) (k : ℕ) :
    ∃ m_lim : ℝ,
      Tendsto (fun β : ℝ =>
          ∫ T : TemperedField, (T f) ^ k ∂(orderedLaw β : Measure TemperedField))
        (𝓝[>] criticalCoupling) (𝓝 m_lim) ∧
      ∀ U : Space ≃ₗᵢ[ℝ] Space,
        Tendsto (fun β : ℝ =>
            ∫ T : TemperedField, (T (pullTest U.toAffineIsometryEquiv f)) ^ k
              ∂(orderedLaw β : Measure TemperedField))
          (𝓝[>] criticalCoupling) (𝓝 m_lim) := by
  obtain ⟨m_lim, hm1, hmU⟩ :=
    thm_3_1_step3_schwartz_moments_and_O3 h hOrder hGap hGoodAll (fun _ : Fin k => f)
  refine ⟨m_lim, ?_, fun U => ?_⟩
  · simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hm1
  · simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hmU U

end IsingOrderedGap.Sec3ThreeLawsComparison
