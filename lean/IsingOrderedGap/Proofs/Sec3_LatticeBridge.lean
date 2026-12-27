-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Earlier material and modification notices are listed in NOTICE.
module

public import IsingOrderedGap.Defs.Core
public import IsingOrderedGap.Defs.Inputs
public import IsingOrderedGap.Proofs.SpinNormAsymp
public import IsingOrderedGap.Proofs.FieldConstruction
public import IsingOrderedGap.Proofs.Sec3_MinusAndNonVac
public import IsingOrderedGap.Proofs.Sec3_TightnessAndGap
public import IsingOrderedGap.Proofs.Ising.Finite
public import IsingOrderedGap.Proofs.Ising.Griffiths
public import IsingOrderedGap.Proofs.Ising.DingSongSun
public import IsingOrderedGap.Proofs.Ising.Exponential
public import IsingOrderedGap.Proofs.Ising.OctantKernel

/-!
# Section 3 Lattice-to-Continuum Bridge (version 3, Stage 1)

Proofs of the Section 3 lattice-to-continuum bridge estimates supplying
the hypotheses of `IsingOrderedGap.isOrderedScalingLimit_of_tight_moments_and_decay`:
1. `tendsto_riemann_schwartz`: Riemann sum convergence on `ℤ³` at mesh `1 / R` for Schwartz tests.
2. `tendsto_mean_orderedLaw`: Convergence of `∫ ω, ω f ∂(orderedLaw β)` to `M * ∫ x, f x`.
3. `tight_orderedLaw_of_decay`: Uniform polar-set tightness of `orderedLaw β` via `OctantKernel`.
4. `exp_moment_orderedLaw_of_decay`: Uniform exponential moment bounds `exp(C_f (|a| + a²))`.
5. `reflection_positive_orderedLaw`: Reflection positivity of `orderedLaw β` on half-space cylinders.
6. `lipschitz_decay_orderedLaw`: Uniform exponential covariance decay of Lipschitz cylinders.
7. `nonvac_cov_orderedLaw`: Uniform positive reflection-covariance lower bound for a smooth bump.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap ComplexConjugate InnerProductSpace BigOperators ENNReal NNReal

namespace IsingOrderedGap

/-! ### 0. Basic coupling, scale, cube, and configuration-space lemmas -/

theorem criticalCoupling_nonneg : 0 ≤ criticalCoupling :=
  Real.sInf_nonneg fun _ h => h.1

theorem coupling_nonneg {β : ℝ} (hβ : 0 ≤ β) (u v : Site) : 0 ≤ coupling β u v := by
  unfold coupling
  split_ifs
  · exact hβ
  · exact le_rfl

theorem coupling_symm (β : ℝ) (u v : Site) : coupling β u v = coupling β v u := by
  have hadj : Adjacent u v ↔ Adjacent v u := by
    simp only [Adjacent, abs_sub_comm]
  simp only [coupling, hadj]

theorem coupling_self (β : ℝ) (u : Site) : coupling β u u = 0 := by
  rw [coupling, ite_eq_right_iff]
  intro h
  change ∑ i : Fin 3, |u i - u i| = 1 at h
  simp at h

theorem boundaryField_one_nonneg {β : ℝ} (hβ : 0 ≤ β) (Λ : Finset Site) (v : Site) :
    0 ≤ boundaryField β Λ (fun _ => 1) v := by
  unfold boundaryField
  exact mul_nonneg hβ (Finset.sum_nonneg fun _ _ => zero_le_one)

theorem tendsto_lengthScale_atTop {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ) :
    Tendsto (fun β : ℝ => (lengthScale β : ℝ)) (𝓝[>] criticalCoupling) atTop := by
  obtain ⟨c, _, hc, _, hpart⟩ := h.p261G_prop41.part_i
  exact tendsto_atTop_mono' _ (hpart.mono fun _ hβ => hβ.2.2.1)
    (h.upstream.firstExcess_atTop.const_mul_atTop hc)

theorem criticalScale_pos {Δ E : ℝ} (hcrit : CriticalTheoryInputs Δ E) {R : ℝ} (hR : 1 ≤ R) :
    0 < criticalScale R := by
  have h1 := hcrit.spinNorm_pos R hR
  unfold spinNorm at h1
  by_contra hle
  push Not at hle
  have hR3 : 0 ≤ R ^ 3 := by positivity
  linarith [div_nonpos_of_nonneg_of_nonpos hR3 hle]

theorem inv_criticalScale_eq {R : ℝ} (hR : 0 < R) :
    (criticalScale R)⁻¹ = spinNorm R * R ^ (-(3 : ℝ)) := by
  have hpow : R ^ (-(3 : ℝ)) = (R ^ 3)⁻¹ := by
    rw [Real.rpow_neg hR.le]
    norm_cast
  rw [spinNorm, hpow, div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ (pow_ne_zero 3 hR.ne'),
    one_mul]

theorem spinNorm_sq_mul_criticalA_le {Δ E : ℝ} (hcrit : CriticalTheoryInputs Δ E) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ r : ℕ, 1 ≤ r →
      c ^ 2 ≤ spinNorm (r : ℝ) ^ 2 * criticalA r ∧
      spinNorm (r : ℝ) ^ 2 * criticalA r ≤ C ^ 2 := by
  obtain ⟨c, C, hc, hC, hasymp⟩ := hcrit.spinNorm_asymp
  refine ⟨c, C, hc, hC, fun r hr => ?_⟩
  obtain ⟨hlo, hhi⟩ := hasymp r hr
  have hA : 0 < criticalA r := hcrit.criticalA_pos r
  have hb : 0 < spinNorm (r : ℝ) := hcrit.spinNorm_pos (r : ℝ) (Nat.one_le_cast.mpr hr)
  have hrpow_sq : ((criticalA r) ^ (-(1 / 2 : ℝ))) ^ 2 = (criticalA r)⁻¹ := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hA.le]
    have hexp : -(1 / 2 : ℝ) * (2 : ℕ) = -1 := by norm_num
    rw [hexp, Real.rpow_neg_one]
  have hlo_sq : (c * (criticalA r) ^ (-(1 / 2 : ℝ))) ^ 2 ≤ spinNorm (r : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hlo 2
  have hhi_sq : spinNorm (r : ℝ) ^ 2 ≤ (C * (criticalA r) ^ (-(1 / 2 : ℝ))) ^ 2 :=
    pow_le_pow_left₀ hb.le hhi 2
  rw [mul_pow, hrpow_sq] at hlo_sq hhi_sq
  refine ⟨?_, ?_⟩
  · have hm := mul_le_mul_of_nonneg_right hlo_sq hA.le
    rwa [mul_assoc, inv_mul_cancel₀ hA.ne', mul_one] at hm
  · have hm := mul_le_mul_of_nonneg_right hhi_sq hA.le
    rwa [mul_assoc, inv_mul_cancel₀ hA.ne', mul_one] at hm

theorem mem_cube_iff_supNorm {z : Site} {k : ℕ} : z ∈ cube k ↔ supNorm z ≤ k := by
  simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc, supNorm, Finset.sup_le_iff,
    Finset.mem_univ, forall_true_left]
  refine forall_congr' fun _ => ?_
  omega

theorem mem_cube_iff_abs {z : Site} {k : ℕ} : z ∈ cube k ↔ ∀ i : Fin 3, |z i| ≤ (k : ℤ) := by
  simp [cube, abs_le]

theorem cube_mono {m n : ℕ} (h : m ≤ n) : cube m ⊆ cube n := fun _ hz =>
  mem_cube_iff_supNorm.mpr ((mem_cube_iff_supNorm.mp hz).trans h)

theorem card_cube (k : ℕ) : (cube k).card = (2 * k + 1) ^ 3 := by
  unfold cube
  rw [Fintype.card_piFinset]
  simp [Int.card_Icc]
  omega

theorem supNorm_neg (z : Site) : supNorm (-z) = supNorm z := by
  simp only [supNorm, Pi.neg_apply, Int.natAbs_neg]

theorem supDist_zero_left (z : Site) : supDist 0 z = supNorm z := by
  change supNorm (0 - z) = supNorm z
  rw [zero_sub, supNorm_neg]

theorem card_cube_shell_le {m : ℕ} (hm : 1 ≤ m) :
    (((cube m \ cube (m - 1)).card : ℝ)) ≤ 26 * (m : ℝ) ^ 2 := by
  have hsub : cube (m - 1) ⊆ cube m := cube_mono (by omega)
  rw [Finset.card_sdiff_of_subset hsub, card_cube m, card_cube (m - 1)]
  have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hsub_nat : (2 * (m - 1) + 1) ^ 3 ≤ (2 * m + 1) ^ 3 :=
    Nat.pow_le_pow_left (by omega) 3
  rw [Nat.cast_sub hsub_nat]
  push_cast
  have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hm
  rw [hm1]
  nlinarith

theorem abs_spin (b : Bool) : |spin b| = 1 := by
  cases b <;> simp [spin]

theorem norm_mul_spin (a : ℝ) (b : Bool) : ‖a * spin b‖ = ‖a‖ := by
  rw [norm_mul, Real.norm_eq_abs (spin b), abs_spin, mul_one]

theorem continuous_spin_apply (z : Site) : Continuous fun σ : Site → Bool => spin (σ z) :=
  (continuous_of_discreteTopology (f := spin)).comp (continuous_apply z)

theorem integrable_of_continuous_config {E : Type*} [NormedAddCommGroup E]
    {F : (Site → Bool) → E} (hF : Continuous F) (μ : Measure (Site → Bool))
    [IsFiniteMeasure μ] : Integrable F μ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  exact Integrable.of_bound hF.aestronglyMeasurable C
    (Eventually.of_forall fun σ => hC σ trivial)

theorem integral_boxLaw_eq_boxExpect (β : ℝ) (Λ : Finset Site) (g : Site → ℝ)
    (G : (Site → Bool) → ℝ) :
    (∫ σ, G σ ∂(boxLaw β Λ g : Measure (Site → Bool))) = boxExpect β Λ g G := by
  change ∫ σ, G σ ∂(∑ τ : Λ → Bool,
    ENNReal.ofReal (weight (fun u v : Λ => coupling β u v) (fun u : Λ => g u) τ /
      partitionFn (fun u v : Λ => coupling β u v) (fun u : Λ => g u)) •
    Measure.dirac (extend Λ τ)) = _
  have hZ := partitionFn_pos (fun u v : Λ => coupling β u v) (fun u : Λ => g u)
  rw [integral_finsetSum_measure]
  · simp_rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal
      (div_nonneg (weight_pos _ _ _).le hZ.le), smul_eq_mul, div_mul_eq_mul_div,
      ← Finset.sum_div]
    rfl
  · intro τ _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem integral_plusBoxLaw_eq (β : ℝ) (Λ : Finset Site) (G : (Site → Bool) → ℝ) :
    (∫ σ, G σ ∂(plusBoxLaw β Λ 0 : Measure (Site → Bool))) =
      boxExpect β Λ (fun v => boundaryField β Λ (fun _ => 1) v) G := by
  unfold plusBoxLaw
  simpa only [Pi.zero_apply, zero_add] using
    integral_boxLaw_eq_boxExpect β Λ (fun v => (0 : Site → ℝ) v + boundaryField β Λ (fun _ => 1) v) G

theorem tendsto_integral_plusBoxLaw {β : ℝ}
    (hplus : Tendsto (fun n : ℕ => plusBoxLaw β (cube n) 0) atTop (𝓝 (plusState β)))
    {F : (Site → Bool) → ℝ} (hF : Continuous F) :
    Tendsto (fun n : ℕ => ∫ σ, F σ ∂(plusBoxLaw β (cube n) 0 : Measure (Site → Bool)))
      atTop (𝓝 (∫ σ, F σ ∂(plusState β : Measure (Site → Bool)))) := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  exact tendsto_integral_of_bounded hplus hF fun σ =>
    (Real.norm_eq_abs _).symm.trans_le (hM σ trivial)

theorem integral_re_eq {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ}
    (hf : Integrable f μ) : (∫ x, f x ∂μ).re = ∫ x, (f x).re ∂μ :=
  (Complex.reCLM.integral_comp_comm hf).symm

theorem integral_im_eq {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ}
    (hf : Integrable f μ) : (∫ x, f x ∂μ).im = ∫ x, (f x).im ∂μ :=
  (Complex.imCLM.integral_comp_comm hf).symm

theorem integral_tsum_mul_config {ι : Type*} [Countable ι] (μ : Measure (Site → Bool))
    [IsProbabilityMeasure μ] {a : ι → ℝ} (ha : Summable a) {X : ι → (Site → Bool) → ℝ}
    (hX : ∀ i, Continuous (X i)) (hb : ∀ i σ, |X i σ| ≤ 1) :
    ∫ σ, ∑' i, a i * X i σ ∂μ = ∑' i, a i * ∫ σ, X i σ ∂μ := by
  have hint : ∀ i, Integrable (fun σ => a i * X i σ) μ := fun i =>
    integrable_of_continuous_config (continuous_const.mul (hX i)) μ
  have hle : ∀ i, ∫ σ, ‖a i * X i σ‖ ∂μ ≤ |a i| := fun i => by
    have h1 : ∫ σ, ‖a i * X i σ‖ ∂μ ≤ ∫ _σ, |a i| ∂μ := by
      refine integral_mono (hint i).norm (integrable_const _) fun σ => ?_
      change ‖a i * X i σ‖ ≤ |a i|
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hb i σ)
    rwa [integral_const, probReal_univ, one_smul] at h1
  have hsum : Summable fun i => ∫ σ, ‖a i * X i σ‖ ∂μ :=
    Summable.of_nonneg_of_le (fun i => integral_nonneg fun _ => norm_nonneg _) hle ha.abs
  rw [← integral_tsum_of_summable_integral_norm hint hsum]
  exact tsum_congr fun i => integral_const_mul _ _

/-! ### 1. Riemann sum convergence on `ℤ³` (`tendsto_riemann_schwartz`) -/

/-- Unit lattice cell `⌊x⌋` of `x ∈ ℝ³`. -/
noncomputable def cellOf (x : Space) : Site := fun i => ⌊x i⌋

theorem decayWeight_eq (x : Space) : decayWeight x = ((1 + ‖x‖) ^ 4)⁻¹ := by
  rw [decayWeight, Real.rpow_neg (by positivity)]
  norm_cast

theorem decayWeight_integrable : Integrable decayWeight :=
  integrable_one_add_norm (by simp; norm_num)

theorem decayWeight_le_one (x : Space) : decayWeight x ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg x]) (by norm_num)

/-- Continuous function on `ℝ³` dominated by a multiple of `decayWeight`. -/
structure DecayTest (f : Space → ℝ) : Prop where
  cont : Continuous f
  bound : ∃ C, ∀ x, |f x| ≤ C * decayWeight x

theorem decayTest_decayWeight : DecayTest decayWeight :=
  ⟨by unfold decayWeight
      exact (continuous_const.add continuous_norm).rpow_const fun x =>
        Or.inl (by linarith [norm_nonneg x] : (0 : ℝ) < 1 + ‖x‖).ne',
    1, fun x => by rw [one_mul, abs_of_pos (decayWeight_pos x)]⟩

theorem abs_schwartz_le_decayWeight (f : 𝓢(Space, ℝ)) (x : Space) :
    |f x| ≤ 2 ^ 4 * (Finset.Iic (4, 0)).sup (schwartzSeminormFamily ℝ Space ℝ) f
      * decayWeight x := by
  have h := norm_schwartz_mul_spin_le f x true
  simpa [spin] using h

theorem decayTest_schwartz (f : 𝓢(Space, ℝ)) : DecayTest f :=
  ⟨f.continuous, _, abs_schwartz_le_decayWeight f⟩

/-- Lattice rounding `⌊R x⌋ / R` at mesh `1 / R`. -/
noncomputable def rounded (R : ℝ) (x : Space) : Space := scaled R (cellOf (R • x))

theorem norm_rounded_sub_le {R : ℝ} (hR : 0 < R) (x : Space) : ‖rounded R x - x‖ ≤ 2 / R := by
  have hcoord : ∀ i, |(rounded R x - x) i| ≤ 1 / R := by
    intro i
    have h1 := Int.floor_le (R * x i)
    have h2 := Int.lt_floor_add_one (R * x i)
    have hval : (rounded R x - x) i = ((⌊R * x i⌋ : ℝ) - R * x i) / R := by
      simp only [rounded, scaled, cellOf, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp
    rw [hval, abs_div, abs_of_pos hR]
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hR.le
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  calc ∑ i, ‖(rounded R x - x) i‖ ^ 2 ≤ ∑ _i : Fin 3, (1 / R) ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hcoord i) 2
    _ = 3 * (1 / R) ^ 2 := by simp
    _ ≤ (2 / R) ^ 2 := by rw [div_pow, div_pow]; ring_nf; gcongr; norm_num

theorem tendsto_rounded (x : Space) : Tendsto (fun R => rounded R x) atTop (𝓝 x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    ((eventually_gt_atTop 0).mono fun R hR => norm_rounded_sub_le hR x) ?_
  exact tendsto_const_nhds.div_atTop tendsto_id

theorem decayWeight_le_of_norm_sub_le {u v : Space} (h : ‖u - v‖ ≤ 2) :
    decayWeight u ≤ 81 * decayWeight v := by
  have htri : ‖v‖ ≤ ‖u‖ + 2 := by
    have := norm_sub_norm_le v u
    rw [norm_sub_rev] at this
    linarith
  have hle : (1 + ‖v‖) / 3 ≤ 1 + ‖u‖ := by linarith [norm_nonneg u]
  calc decayWeight u ≤ ((1 + ‖v‖) / 3) ^ (-(4 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hle (by norm_num)
    _ = 81 * decayWeight v := by
        rw [Real.div_rpow (by positivity) (by norm_num), decayWeight,
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
        norm_num
        ring

theorem decayWeight_rounded_le {R : ℝ} (hR : 1 ≤ R) (x : Space) :
    decayWeight (rounded R x) ≤ 81 * decayWeight x := by
  refine decayWeight_le_of_norm_sub_le ?_
  exact (norm_rounded_sub_le (by linarith) x).trans (by rw [div_le_iff₀ (by linarith)]; linarith)

theorem decayWeight_mul_le (x y : Space) :
    decayWeight x * decayWeight y ≤ decayWeight (x + y) := by
  rw [decayWeight_eq, decayWeight_eq, decayWeight_eq, ← mul_inv, ← mul_pow]
  refine inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) ?_ 4)
  nlinarith [norm_add_le x y, mul_nonneg (norm_nonneg x) (norm_nonneg y)]

theorem decayTest_decayWeight_sub (y : Space) : DecayTest fun x => decayWeight (x - y) := by
  refine ⟨decayTest_decayWeight.cont.comp (continuous_id.sub continuous_const),
    (decayWeight y)⁻¹, fun x => ?_⟩
  rw [abs_of_pos (decayWeight_pos _), ← div_eq_inv_mul, le_div_iff₀ (decayWeight_pos y)]
  simpa using decayWeight_mul_le (x - y) y

theorem cellOf_measurable : Measurable cellOf := by
  refine measurable_pi_iff.mpr fun i => Int.measurable_floor.comp ?_
  fun_prop

theorem rounded_measurable (R : ℝ) : Measurable (rounded R) :=
  (Measurable.of_discrete (f := scaled R)).comp (cellOf_measurable.comp (measurable_const_smul R))

theorem abs_rounded_le {f : Space → ℝ} {C : ℝ} (hC : ∀ x, |f x| ≤ C * decayWeight x)
    {R : ℝ} (hR : 1 ≤ R) (x : Space) : |f (rounded R x)| ≤ C * 81 * decayWeight x := by
  have hC0 : 0 ≤ C := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hC 0)) (decayWeight_pos 0)
  refine (hC _).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (decayWeight_rounded_le hR x) hC0

theorem rounded_integrable {f : Space → ℝ} (hf : DecayTest f) {R : ℝ} (hR : 1 ≤ R) :
    Integrable fun x => f (rounded R x) := by
  obtain ⟨C, hC⟩ := hf.bound
  exact (decayWeight_integrable.const_mul (C * 81)).mono'
    (hf.cont.measurable.comp (rounded_measurable R)).aestronglyMeasurable
    (Eventually.of_forall (abs_rounded_le hC hR))

theorem hasSum_scaled {f : Space → ℝ} (hf : DecayTest f) {R : ℝ} (hR : 1 ≤ R) :
    HasSum (fun z : Site => f (scaled R z)) (R ^ 3 * ∫ x, f (rounded R x)) := by
  have hR0 : (0 : ℝ) < R := by linarith
  let whole : Space → ℝ := fun x => f (scaled R (cellOf x))
  have hint : Integrable whole := by
    rw [← integrable_comp_smul_iff (volume : Measure Space) whole hR0.ne']
    exact rounded_integrable hf hR
  have hchange : ∫ x, whole x = R ^ 3 * ∫ x, f (rounded R x) := by
    have h := Measure.integral_comp_smul (volume : Measure Space) whole R
    have hdim : Module.finrank ℝ Space = 3 := by simp
    rw [hdim, abs_of_pos (by positivity), smul_eq_mul] at h
    change ∫ x, f (rounded R x) = _ at h
    rw [h]
    field_simp
  let fiber : Site → Set Space := fun z => {x | cellOf x = z}
  have hmeas : ∀ z, MeasurableSet (fiber z) := fun z =>
    cellOf_measurable (measurableSet_singleton z)
  have hdisj : Pairwise (Function.onFun Disjoint fiber) := fun z w hzw =>
    Set.disjoint_left.mpr fun p hz hw => hzw (hz.symm.trans hw)
  have hunion : ⋃ z, fiber z = univ := by
    ext p
    simp only [mem_iUnion, mem_univ, iff_true]
    exact ⟨_, rfl⟩
  have hvol : ∀ z, volume.real (fiber z) = 1 := by
    intro z
    have hbox : fiber z = (WithLp.ofLp : Space → Fin 3 → ℝ) ⁻¹'
        (univ.pi fun i => Ico (z i : ℝ) (z i + 1)) := by
      ext x
      simp only [fiber, mem_ofPred_eq, mem_preimage, mem_univ_pi, mem_Ico, funext_iff, cellOf,
        Int.floor_eq_iff]
    have hcube : MeasurableSet (univ.pi fun i => Ico (z i : ℝ) (z i + 1)) :=
      MeasurableSet.univ_pi fun _ => measurableSet_Ico
    rw [measureReal_def, hbox,
      (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage hcube.nullMeasurableSet,
      Real.volume_pi_Ico]
    simp
  have hsum := hasSum_integral_iUnion (μ := (volume : Measure Space)) hmeas hdisj
    (f := whole) (by rw [hunion]; exact hint.integrableOn)
  rw [hunion, setIntegral_univ, hchange] at hsum
  refine hsum.congr_fun fun z => ?_
  have hon : ∀ x ∈ fiber z, whole x = f (scaled R z) := by
    intro x hx
    have hx' : cellOf x = z := hx
    simp only [whole, hx']
  rw [setIntegral_congr_fun (hmeas z) hon, setIntegral_const, hvol, one_smul]

theorem tendsto_riemann_decayTest {f : Space → ℝ} (hf : DecayTest f) :
    Tendsto (fun R : ℝ => R ^ (-(3 : ℝ)) * ∑' z : Site, f (scaled R z))
      atTop (𝓝 (∫ x : Space, f x)) := by
  obtain ⟨C, hC⟩ := hf.bound
  have hlim : Tendsto (fun R : ℝ => ∫ x, f (rounded R x)) atTop (𝓝 (∫ x : Space, f x)) :=
    tendsto_integral_filter_of_dominated_convergence (fun x => C * 81 * decayWeight x)
      (Eventually.of_forall fun R =>
        (hf.cont.measurable.comp (rounded_measurable R)).aestronglyMeasurable)
      ((eventually_ge_atTop 1).mono fun R hR => Eventually.of_forall (abs_rounded_le hC hR))
      (decayWeight_integrable.const_mul _)
      (Eventually.of_forall fun x => (hf.cont.tendsto _).comp (tendsto_rounded x))
  refine hlim.congr' ((eventually_ge_atTop 1).mono fun R hR => ?_)
  have hR0 : (0 : ℝ) < R := by linarith
  have hpow : R ^ (-(3 : ℝ)) = (R ^ 3)⁻¹ := by
    rw [Real.rpow_neg hR0.le]
    norm_cast
  dsimp only
  rw [(hasSum_scaled hf hR).tsum_eq, hpow, inv_mul_cancel_left₀ (pow_ne_zero 3 hR0.ne')]

/-- **Theorem 1 (`tendsto_riemann_schwartz`):**
For every `f : 𝓢(Space, ℝ)`, the rescaled lattice Riemann sum `R^{-3} ∑_{z ∈ ℤ³} f(z / R)`
converges to `∫ x : Space, f x` as `R → ∞`. -/
theorem tendsto_riemann_schwartz (f : 𝓢(Space, ℝ)) :
    Tendsto (fun R : ℝ => R ^ (-(3 : ℝ)) * ∑' z : Site, f (scaled R z))
      atTop (𝓝 (∫ x : Space, f x)) :=
  tendsto_riemann_decayTest (decayTest_schwartz f)

theorem exists_tsum_decayWeight_le : ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → ∀ y : Space,
    Summable (fun z : Site => decayWeight (scaled R z - y)) ∧
      ∑' z : Site, decayWeight (scaled R z - y) ≤ C * R ^ 3 := by
  have hI : 0 ≤ ∫ x, decayWeight x := integral_nonneg fun x => (decayWeight_pos x).le
  refine ⟨81 * (∫ x, decayWeight x) + 1, by positivity, fun R hR y => ?_⟩
  have hsum := hasSum_scaled (decayTest_decayWeight_sub y) hR
  refine ⟨hsum.summable, ?_⟩
  rw [hsum.tsum_eq, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hint : Integrable fun x : Space => decayWeight (x - y) :=
    decayWeight_integrable.comp_sub_right y
  calc ∫ x, decayWeight (rounded R x - y) ≤ ∫ x, 81 * decayWeight (x - y) := by
        refine integral_mono (rounded_integrable (decayTest_decayWeight_sub y) hR)
          (hint.const_mul 81) fun x => decayWeight_le_of_norm_sub_le ?_
        rw [sub_sub_sub_cancel_right]
        exact (norm_rounded_sub_le (by linarith) x).trans
          (by rw [div_le_iff₀ (by linarith)]; linarith)
    _ = 81 * ∫ x, decayWeight x := by
        rw [integral_const_mul, integral_sub_right_eq_self (f := decayWeight)]
    _ ≤ _ := by linarith

/-! ### 2. Convergence of the mean of `orderedLaw β` (`tendsto_mean_orderedLaw`) -/

theorem plusState_spin_eq_spontMag {β : ℝ}
    (htrans : ∀ z : Site,
      (plusState β : Measure (Site → Bool)).map (fun σ x => σ (x + z)) =
        (plusState β : Measure (Site → Bool)))
    (z : Site) :
    ∫ σ, spin (σ z) ∂(plusState β : Measure (Site → Bool)) = spontMag β := by
  unfold spontMag plusExpect
  have hmeas : Measurable (fun (σ : Site → Bool) (x : Site) => σ (x + z)) :=
    (continuous_pi fun x => continuous_apply (x + z)).measurable
  conv_rhs => rw [← htrans z]
  rw [integral_map hmeas.aemeasurable (continuous_spin_apply 0).aestronglyMeasurable]
  simp only [zero_add]

/-- **Theorem 2 (`tendsto_mean_orderedLaw`):**
Convergence of the rescaled field mean `∫ ω, ω f ∂(orderedLaw β) → M * ∫ x : Space, f x`
as `β ↓ β_c`. -/
theorem tendsto_mean_orderedLaw {Δ E δ M : ℝ}
    (h : Stage1PublishedInputs Δ E δ)
    (hmag_lim : Tendsto (fun β : ℝ => spontMag β * spinNorm (lengthScale β : ℝ))
      (𝓝[>] criticalCoupling) (𝓝 M))
    (f : 𝓢(Space, ℝ)) :
    Tendsto (fun β : ℝ => ∫ ω : TemperedField, ω f ∂(orderedLaw β : Measure TemperedField))
      (𝓝[>] criticalCoupling) (𝓝 (M * ∫ x : Space, f x)) := by
  have hR_top := tendsto_lengthScale_atTop h
  have hriem := (tendsto_riemann_schwartz f).comp hR_top
  refine (hmag_lim.mul hriem).congr' ?_
  filter_upwards [hR_top.eventually (eventually_ge_atTop (1 : ℝ)),
    h.upstream.plus_state_trans_inv] with β hR htrans
  have hR0 : 0 < (lengthScale β : ℝ) := lt_of_lt_of_le zero_lt_one hR
  set R : ℝ := (lengthScale β : ℝ)
  set s : ℝ := criticalScale R
  unfold orderedLaw
  rw [ProbabilityMeasure.toMeasure_map,
    integral_map (measurable_blockField s hR).aemeasurable (continuous_eval f).aestronglyMeasurable]
  have heval : (fun σ : Site → Bool => blockField s R σ f) =
      fun σ => s⁻¹ * ∑' z : Site, f (scaled R z) * spin (σ z) :=
    funext fun σ => blockField_apply s hR σ f
  rw [heval, integral_const_mul]
  have hsum_f : Summable fun z : Site => f (scaled R z) :=
    (hasSum_scaled (decayTest_schwartz f) hR).summable
  rw [integral_tsum_mul_config (plusState β : Measure (Site → Bool)) hsum_f
    continuous_spin_apply (fun _ σ => (abs_spin (σ _)).le)]
  have hspins : (∑' z : Site, f (scaled R z) *
      ∫ σ, spin (σ z) ∂(plusState β : Measure (Site → Bool))) =
      (∑' z : Site, f (scaled R z)) * spontMag β := by
    rw [← tsum_mul_right]
    exact tsum_congr fun z => by rw [plusState_spin_eq_spontMag htrans z]
  rw [hspins, inv_criticalScale_eq hR0]
  dsimp only [Function.comp_apply]
  ring

/-! ### 3. Susceptibility bound, smear L²/L¹ bounds, and polar tightness (`tight_orderedLaw_of_decay`) -/

/-- Infinite linear combination of spins `∑' z, d z * spin (σ z)`. -/
noncomputable def spinSum (d : Site → ℝ) (σ : Site → Bool) : ℝ :=
  ∑' z : Site, d z * spin (σ z)

/-- Finite linear combination of spins `∑ z ∈ A, d z * spin (σ z)`. -/
noncomputable def linearSum (A : Finset Site) (d : Site → ℝ) (σ : Site → Bool) : ℝ :=
  ∑ z ∈ A, d z * spin (σ z)

theorem summable_mul_spin {d : Site → ℝ} (hd : Summable d) (σ : Site → Bool) :
    Summable fun z : Site => d z * spin (σ z) :=
  Summable.of_norm_bounded hd.norm fun z => (norm_mul_spin (d z) (σ z)).le

theorem continuous_spinSum {d : Site → ℝ} (hd : Summable d) : Continuous (spinSum d) :=
  continuous_tsum (fun z => continuous_const.mul (continuous_spin_apply z)) hd.norm
    fun _ _ => (norm_mul_spin _ _).le

theorem continuous_linearSum (A : Finset Site) (d : Site → ℝ) : Continuous (linearSum A d) :=
  continuous_finsetSum _ fun z _ => continuous_const.mul (continuous_spin_apply z)

theorem linearSum_mono (A : Finset Site) {d : Site → ℝ} (hd : ∀ x ∈ A, 0 ≤ d x) :
    Monotone (linearSum A d) := fun _ _ h =>
  Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (spin_mono (h x)) (hd x hx)

theorem abs_linearSum_le (A : Finset Site) {d : Site → ℝ} (hd : Summable d) (σ : Site → Bool) :
    |linearSum A d σ| ≤ ∑' z : Site, |d z| :=
  (Finset.abs_sum_le_sum_abs _ _).trans <|
    (Finset.sum_le_sum fun _ _ => (norm_mul_spin _ _).le).trans <|
      hd.abs.sum_le_tsum _ fun _ _ => abs_nonneg _

theorem tendsto_cube_atTop : Tendsto cube atTop (atTop : Filter (Finset Site)) :=
  tendsto_atTop_finset_of_monotone (fun _ _ h => cube_mono h) fun z =>
    ⟨supNorm z, mem_cube_iff_supNorm.mpr le_rfl⟩

theorem tendsto_linearSum_cube {d : Site → ℝ} (hd : Summable d) (σ : Site → Bool) :
    Tendsto (fun n : ℕ => linearSum (cube n) d σ) atTop (𝓝 (spinSum d σ)) :=
  (summable_mul_spin hd σ).hasSum.comp tendsto_cube_atTop

/-- Telescoping tail bound `∑_{m = R + 1}^{M} ((m : ℝ) ^ 2)⁻¹ ≤ (R : ℝ)⁻¹` for `1 ≤ R ≤ M`. -/
private theorem sum_inv_sq_tail_le {R M : ℕ} (_hR : 1 ≤ R) (hRM : R ≤ M) :
    ∑ m ∈ Finset.Icc (R + 1) M, (((m : ℝ) ^ 2)⁻¹) ≤ (R : ℝ)⁻¹ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hRM
  have htele : ∀ t : ℕ,
      ∑ m ∈ Finset.Icc (R + 1) (R + t), (((m : ℝ) ^ 2)⁻¹) ≤
        (R : ℝ)⁻¹ - ((R + t : ℕ) : ℝ)⁻¹ := by
    intro t
    induction t with
    | zero =>
      have hempty : Finset.Icc (R + 1) (R + 0) = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hempty, Finset.sum_empty]
      simp
    | succ t ih =>
      have hIcc : Finset.Icc (R + 1) (R + (t + 1)) =
          insert (R + t + 1) (Finset.Icc (R + 1) (R + t)) := by
        ext m
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hk_pos : (0 : ℝ) < ((R + t : ℕ) : ℝ) := by positivity
      have hk1_pos : (0 : ℝ) < ((R + t + 1 : ℕ) : ℝ) := by positivity
      have hstep : (((R + t + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤
          ((R + t : ℕ) : ℝ)⁻¹ - ((R + t + 1 : ℕ) : ℝ)⁻¹ := by
        have hle_prod : ((R + t : ℕ) : ℝ) * ((R + t + 1 : ℕ) : ℝ) ≤
            ((R + t + 1 : ℕ) : ℝ) ^ 2 := by
          push_cast
          nlinarith
        have h1 : (((R + t + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤
            (((R + t : ℕ) : ℝ) * ((R + t + 1 : ℕ) : ℝ))⁻¹ :=
          inv_anti₀ (mul_pos hk_pos hk1_pos) hle_prod
        have h2 : (((R + t : ℕ) : ℝ) * ((R + t + 1 : ℕ) : ℝ))⁻¹ =
            ((R + t : ℕ) : ℝ)⁻¹ - ((R + t + 1 : ℕ) : ℝ)⁻¹ := by
          field_simp [hk_pos.ne', hk1_pos.ne']
          push_cast
          ring
        exact h1.trans_eq h2
      have heq_cast : ((R + (t + 1) : ℕ) : ℝ) = ((R + t + 1 : ℕ) : ℝ) := by
        push_cast; ring
      rw [heq_cast]
      linarith
  have hinv_nn : (0 : ℝ) ≤ ((R + d : ℕ) : ℝ)⁻¹ := by positivity
  linarith [htele d]

/-- From the uniform truncated-pair decay `(3.1)`, `truncPair β 0` is summable and
`∑' w : Site, truncPair β 0 w ≤ C_chi * R^3 * A_R`. -/
theorem exists_tsum_truncPair_le {Δ E δ c_dec C_dec : ℝ}
    (h : Stage1PublishedInputs Δ E δ)
    (hc_dec : 0 < c_dec) (hC_dec : 0 < C_dec)
    (hdecay : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, ∀ x y : Site,
      0 ≤ truncPair β x y ∧
      (supDist x y ≤ lengthScale β →
        truncPair β x y ≤ C_dec * criticalA (max (supDist x y) 1)) ∧
      (lengthScale β ≤ supDist x y →
        truncPair β x y ≤
          C_dec * criticalA (lengthScale β) *
            Real.exp (-(c_dec * (supDist x y : ℝ) / (lengthScale β : ℝ))))) :
    ∃ C_chi : ℝ, 0 < C_chi ∧ ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
      Summable (fun w : Site => truncPair β 0 w) ∧
      ∑' w : Site, truncPair β 0 w ≤
        C_chi * (lengthScale β : ℝ) ^ 3 * criticalA (lengthScale β) := by
  let pMinus : ℝ := (1 + 2 * Δ) / 2
  let pPlus : ℝ := (2 * Δ + 3 / 2) / 2
  have hpM1 : 1 < pMinus := by dsimp [pMinus]; linarith [h.critical.delta_gt]
  have hpM2 : pMinus < 2 * Δ := by dsimp [pMinus]; linarith [h.critical.delta_gt]
  have hpP1 : 2 * Δ < pPlus := by dsimp [pPlus]; linarith [h.critical.delta_lt]
  have hpP2 : pPlus < 3 / 2 := by dsimp [pPlus]; linarith [h.critical.delta_lt]
  obtain ⟨_, C_A, _, hC_A, _, hA_ratio⟩ :=
    h.critical.critical_pair_bounds pMinus pPlus hpM1 hpM2 hpP1 hpP2
  let C_chi : ℝ := 27 * C_dec * C_A + 26 * 24 * C_dec / c_dec ^ 4
  have hC_chi_pos : 0 < C_chi := by dsimp [C_chi]; positivity
  refine ⟨C_chi, hC_chi_pos, ?_⟩
  have hR_top := tendsto_lengthScale_atTop h
  filter_upwards [hdecay, hR_top.eventually (eventually_ge_atTop (1 : ℝ))] with β hdec hR_ge1
  set R_nat : ℕ := lengthScale β
  have hR1 : 1 ≤ R_nat := Nat.one_le_cast.mp hR_ge1
  set R : ℝ := (R_nat : ℝ)
  have hR_pos : 0 < R := by positivity
  have hAR_pos : 0 < criticalA R_nat := h.critical.criticalA_pos R_nat
  have hA_le : ∀ m : ℕ, 1 ≤ m → m ≤ R_nat →
      criticalA m ≤ C_A * criticalA R_nat * (R ^ 2 / (m : ℝ) ^ 2) := by
    intro m hm hmR
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hrat := (hA_ratio m R_nat hm hmR).2
    have hge1 : (1 : ℝ) ≤ R / (m : ℝ) := (one_le_div hm_pos).mpr (Nat.cast_le.mpr hmR)
    have hpow2 : (R / (m : ℝ)) ^ pPlus ≤ R ^ 2 / (m : ℝ) ^ 2 := by
      calc (R / (m : ℝ)) ^ pPlus
          ≤ (R / (m : ℝ)) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hge1 (by linarith)
        _ = (R / (m : ℝ)) ^ (2 : ℕ) := by norm_cast
        _ = R ^ 2 / (m : ℝ) ^ 2 := div_pow R (m : ℝ) 2
    have h1 : criticalA m / criticalA R_nat ≤ C_A * (R ^ 2 / (m : ℝ) ^ 2) :=
      hrat.trans (mul_le_mul_of_nonneg_left hpow2 hC_A.le)
    have h2 := (div_le_iff₀ hAR_pos).mp h1
    linarith [show C_A * (R ^ 2 / (m : ℝ) ^ 2) * criticalA R_nat =
      C_A * criticalA R_nat * (R ^ 2 / (m : ℝ) ^ 2) by ring]
  have hcube_le : ∀ M : ℕ, R_nat ≤ M →
      ∑ w ∈ cube M, truncPair β 0 w ≤ C_chi * R ^ 3 * criticalA R_nat := by
    intro M hRM
    have hshell_decomp : ∀ K : ℕ,
        ∑ w ∈ cube K, truncPair β 0 w =
          truncPair β 0 0 +
            ∑ m ∈ Finset.Icc 1 K, ∑ w ∈ cube m \ cube (m - 1), truncPair β 0 w := by
      intro K
      induction K with
      | zero =>
        have h0 : cube 0 = {0} := by
          ext w
          simp only [mem_cube_iff_supNorm, Finset.mem_singleton]
          constructor
          · intro hw
            funext i
            have hi : (w i).natAbs ≤ supNorm w :=
              Finset.le_sup (f := fun j : Fin 3 => (w j).natAbs) (Finset.mem_univ i)
            have hz : (w i).natAbs = 0 := by omega
            simpa using Int.natAbs_eq_zero.mp hz
          · rintro rfl
            simp [supNorm]
        rw [h0, Finset.sum_singleton, Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty,
          add_zero]
      | succ K ih =>
        rw [← Finset.sum_sdiff (cube_mono (Nat.le_succ K)), ih]
        have hIcc : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        simp only [Nat.add_sub_cancel]
        ring
    rw [hshell_decomp M]
    have hIcc_split : Finset.Icc 1 M = Finset.Icc 1 R_nat ∪ Finset.Icc (R_nat + 1) M := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hIcc_disj : Disjoint (Finset.Icc 1 R_nat) (Finset.Icc (R_nat + 1) M) := by
      rw [Finset.disjoint_left]
      intro m h1 h2
      simp only [Finset.mem_Icc] at h1 h2
      omega
    rw [hIcc_split, Finset.sum_union hIcc_disj]
    have h0_bd : truncPair β 0 0 ≤ C_dec * C_A * R ^ 3 * criticalA R_nat := by
      have hd0 : supDist (0 : Site) 0 = 0 := by simp [supDist, supNorm]
      have h1 : truncPair β 0 0 ≤ C_dec * criticalA 1 := by
        simpa [hd0] using (hdec 0 0).2.1 (by rw [hd0]; omega)
      have h2 := hA_le 1 le_rfl hR1
      simp only [Nat.cast_one] at h2
      have hR2_le_R3 : R ^ 2 ≤ R ^ 3 := by
        have hR_ge : (1 : ℝ) ≤ R := hR_ge1
        nlinarith
      calc truncPair β 0 0
          ≤ C_dec * (C_A * criticalA R_nat * (R ^ 2 / (1 : ℝ) ^ 2)) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 hC_dec.le)
        _ = C_dec * C_A * criticalA R_nat * R ^ 2 := by ring
        _ ≤ C_dec * C_A * criticalA R_nat * R ^ 3 :=
            mul_le_mul_of_nonneg_left hR2_le_R3 (by positivity)
        _ = C_dec * C_A * R ^ 3 * criticalA R_nat := by ring
    have h1_bd : ∑ m ∈ Finset.Icc 1 R_nat, ∑ w ∈ cube m \ cube (m - 1), truncPair β 0 w ≤
        26 * C_dec * C_A * R ^ 3 * criticalA R_nat := by
      have hterm : ∀ m ∈ Finset.Icc 1 R_nat,
          ∑ w ∈ cube m \ cube (m - 1), truncPair β 0 w ≤
            26 * C_dec * C_A * R ^ 2 * criticalA R_nat := by
        intro m hm
        obtain ⟨hm1, hmR⟩ := Finset.mem_Icc.mp hm
        have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
        have hw_bd : ∀ w ∈ cube m \ cube (m - 1),
            truncPair β 0 w ≤ C_dec * C_A * criticalA R_nat * (R ^ 2 / (m : ℝ) ^ 2) := by
          intro w hw
          obtain ⟨hw1, hw2⟩ := Finset.mem_sdiff.mp hw
          have hwm : supNorm w = m := by
            have := mem_cube_iff_supNorm.mp hw1
            have := mt mem_cube_iff_supNorm.mpr hw2
            omega
          have hd : supDist 0 w = m := (supDist_zero_left w).trans hwm
          have hmax : max (supDist 0 w) 1 = m := by rw [hd, max_eq_left hm1]
          have ht := (hdec 0 w).2.1 (by rw [hd]; exact hmR)
          rw [hmax] at ht
          have hmul := mul_le_mul_of_nonneg_left (hA_le m hm1 hmR) hC_dec.le
          linarith
        calc ∑ w ∈ cube m \ cube (m - 1), truncPair β 0 w
            ≤ ((cube m \ cube (m - 1)).card : ℝ) *
                (C_dec * C_A * criticalA R_nat * (R ^ 2 / (m : ℝ) ^ 2)) := by
              simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul _ _ _ hw_bd
          _ ≤ (26 * (m : ℝ) ^ 2) *
                (C_dec * C_A * criticalA R_nat * (R ^ 2 / (m : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_right (card_cube_shell_le hm1) (by positivity)
          _ = 26 * C_dec * C_A * R ^ 2 * criticalA R_nat := by
              field_simp [hm_pos.ne']
      calc ∑ m ∈ Finset.Icc 1 R_nat, ∑ w ∈ cube m \ cube (m - 1), truncPair β 0 w
          ≤ ((Finset.Icc 1 R_nat).card : ℝ) * (26 * C_dec * C_A * R ^ 2 * criticalA R_nat) := by
            simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul _ _ _ hterm
        _ = R * (26 * C_dec * C_A * R ^ 2 * criticalA R_nat) := by
            rw [Nat.card_Icc, Nat.add_sub_cancel_right]
        _ = 26 * C_dec * C_A * R ^ 3 * criticalA R_nat := by ring
    have h2_bd : ∑ m ∈ Finset.Icc (R_nat + 1) M, ∑ w ∈ cube m \ cube (m - 1), truncPair β 0 w ≤
        (26 * 24 * C_dec / c_dec ^ 4) * R ^ 3 * criticalA R_nat := by
      have hterm : ∀ m ∈ Finset.Icc (R_nat + 1) M,
          ∑ w ∈ cube m \ cube (m - 1), truncPair β 0 w ≤
            ((26 * 24 * C_dec / c_dec ^ 4) * R ^ 4 * criticalA R_nat) * (((m : ℝ) ^ 2)⁻¹) := by
        intro m hm
        obtain ⟨hmR, _⟩ := Finset.mem_Icc.mp hm
        have hm1 : 1 ≤ m := by omega
        have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
        set u : ℝ := c_dec * (m : ℝ) / R
        have hu_pos : 0 < u := by dsimp [u]; positivity
        have hexp_bd : Real.exp (-u) ≤ 24 / u ^ 4 := by
          have hpow := Real.pow_div_factorial_le_exp (x := u) hu_pos.le 4
          have hfac : (Nat.factorial 4 : ℝ) = 24 := by norm_num
          rw [hfac, div_le_iff₀ (by norm_num : (0 : ℝ) < 24)] at hpow
          rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos u) (pow_pos hu_pos 4)]
          linarith
        have hw_bd : ∀ w ∈ cube m \ cube (m - 1),
            truncPair β 0 w ≤ C_dec * criticalA R_nat * (24 / u ^ 4) := by
          intro w hw
          obtain ⟨hw1, hw2⟩ := Finset.mem_sdiff.mp hw
          have hwm : supNorm w = m := by
            have := mem_cube_iff_supNorm.mp hw1
            have := mt mem_cube_iff_supNorm.mpr hw2
            omega
          have hd : supDist 0 w = m := (supDist_zero_left w).trans hwm
          have ht := (hdec 0 w).2.2 (by rw [hd]; omega)
          rw [hd] at ht
          exact ht.trans (mul_le_mul_of_nonneg_left hexp_bd (by positivity))
        calc ∑ w ∈ cube m \ cube (m - 1), truncPair β 0 w
            ≤ ((cube m \ cube (m - 1)).card : ℝ) * (C_dec * criticalA R_nat * (24 / u ^ 4)) := by
              simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul _ _ _ hw_bd
          _ ≤ (26 * (m : ℝ) ^ 2) * (C_dec * criticalA R_nat * (24 / u ^ 4)) :=
              mul_le_mul_of_nonneg_right (card_cube_shell_le hm1) (by positivity)
          _ = ((26 * 24 * C_dec / c_dec ^ 4) * R ^ 4 * criticalA R_nat) * (((m : ℝ) ^ 2)⁻¹) := by
              dsimp [u]
              field_simp [hm_pos.ne', hc_dec.ne', hR_pos.ne']
      calc ∑ m ∈ Finset.Icc (R_nat + 1) M, ∑ w ∈ cube m \ cube (m - 1), truncPair β 0 w
          ≤ ∑ m ∈ Finset.Icc (R_nat + 1) M,
              ((26 * 24 * C_dec / c_dec ^ 4) * R ^ 4 * criticalA R_nat) * (((m : ℝ) ^ 2)⁻¹) :=
            Finset.sum_le_sum hterm
        _ = ((26 * 24 * C_dec / c_dec ^ 4) * R ^ 4 * criticalA R_nat) *
              ∑ m ∈ Finset.Icc (R_nat + 1) M, (((m : ℝ) ^ 2)⁻¹) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ ((26 * 24 * C_dec / c_dec ^ 4) * R ^ 4 * criticalA R_nat) * R⁻¹ :=
            mul_le_mul_of_nonneg_left (sum_inv_sq_tail_le hR1 hRM) (by positivity)
        _ = (26 * 24 * C_dec / c_dec ^ 4) * R ^ 3 * criticalA R_nat := by
            field_simp [hR_pos.ne']
    dsimp [C_chi]
    linarith
  have hfin_le : ∀ s : Finset Site,
      ∑ w ∈ s, truncPair β 0 w ≤ C_chi * R ^ 3 * criticalA R_nat := by
    intro s
    let M : ℕ := max (s.sup supNorm) R_nat
    have hs_sub : s ⊆ cube M := fun w hw =>
      mem_cube_iff_supNorm.mpr ((Finset.le_sup hw).trans (le_max_left _ _))
    exact (Finset.sum_le_sum_of_subset_of_nonneg hs_sub fun w _ _ => (hdec 0 w).1).trans
      (hcube_le M (le_max_right _ _))
  have hsum : Summable fun w : Site => truncPair β 0 w :=
    summable_of_sum_le (fun w => (hdec 0 w).1) hfin_le
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin_le⟩

theorem plusState_spinSum_mean {β : ℝ}
    (htrans : ∀ z : Site,
      (plusState β : Measure (Site → Bool)).map (fun σ x => σ (x + z)) =
        (plusState β : Measure (Site → Bool)))
    {d : Site → ℝ} (hd : Summable d) :
    ∫ σ, spinSum d σ ∂(plusState β : Measure (Site → Bool)) = (∑' z : Site, d z) * spontMag β := by
  unfold spinSum
  rw [integral_tsum_mul_config (plusState β : Measure (Site → Bool)) hd
    continuous_spin_apply (fun _ σ => (abs_spin (σ _)).le), ← tsum_mul_right]
  exact tsum_congr fun z => by rw [plusState_spin_eq_spontMag htrans z]

theorem plusState_spinSum_cov {β : ℝ}
    (htrans : ∀ z : Site,
      (plusState β : Measure (Site → Bool)).map (fun σ x => σ (x + z)) =
        (plusState β : Measure (Site → Bool)))
    {d e : Site → ℝ} (hd : Summable d) (he : Summable e) :
    (∫ σ, spinSum d σ * spinSum e σ ∂(plusState β : Measure (Site → Bool))) -
      (∫ σ, spinSum d σ ∂(plusState β : Measure (Site → Bool))) *
        (∫ σ, spinSum e σ ∂(plusState β : Measure (Site → Bool))) =
      ∑' p : Site × Site, d p.1 * e p.2 * truncPair β p.1 p.2 := by
  have hde : Summable fun p : Site × Site => d p.1 * e p.2 :=
    summable_mul_of_summable_norm hd.norm he.norm
  have hprod : ∀ σ : Site → Bool, spinSum d σ * spinSum e σ =
      ∑' p : Site × Site, d p.1 * e p.2 * (spin (σ p.1) * spin (σ p.2)) := fun σ => by
    rw [spinSum, spinSum, tsum_mul_tsum_of_summable_norm (summable_mul_spin hd σ).norm
      (summable_mul_spin he σ).norm]
    exact tsum_congr fun p => by ring
  have h1 : (∫ σ, spinSum d σ * spinSum e σ ∂(plusState β : Measure (Site → Bool))) =
      ∑' p : Site × Site, d p.1 * e p.2 * plusPair β p.1 p.2 := by
    simp only [hprod]
    exact integral_tsum_mul_config (plusState β : Measure (Site → Bool)) hde
      (fun p => (continuous_spin_apply p.1).mul (continuous_spin_apply p.2))
      (fun p σ => by rw [abs_mul, abs_spin, abs_spin, one_mul])
  have hpair_bd : ∀ p : Site × Site, |plusPair β p.1 p.2| ≤ 1 := fun p => by
    have h2 := norm_integral_le_of_norm_le_const
      (μ := (plusState β : Measure (Site → Bool)))
      (f := fun σ => spin (σ p.1) * spin (σ p.2)) (C := 1)
      (Eventually.of_forall fun σ => by
        rw [Real.norm_eq_abs, abs_mul, abs_spin, abs_spin, one_mul])
    simpa [plusPair, plusExpect, probReal_univ] using h2
  have hsum1 : Summable fun p : Site × Site => d p.1 * e p.2 * plusPair β p.1 p.2 := by
    refine Summable.of_norm_bounded hde.norm fun p => ?_
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hpair_bd p)
  rw [h1, plusState_spinSum_mean htrans hd, plusState_spinSum_mean htrans he]
  have h3 : (∑' x : Site, d x) * spontMag β * ((∑' y : Site, e y) * spontMag β) =
      ∑' p : Site × Site, d p.1 * e p.2 * spontMag β ^ 2 := by
    rw [tsum_mul_right, ← tsum_mul_tsum_of_summable_norm hd.norm he.norm]
    ring
  rw [h3, ← hsum1.tsum_sub (hde.mul_right (spontMag β ^ 2))]
  exact tsum_congr fun p => by unfold truncPair; ring

theorem plusState_spinSum_var_le {β : ℝ}
    (htrans_state : ∀ z : Site,
      (plusState β : Measure (Site → Bool)).map (fun σ x => σ (x + z)) =
        (plusState β : Measure (Site → Bool)))
    (htrans_pair : ∀ x y z : Site,
      plusPair β (x + z) (y + z) = plusPair β x y ∧
      truncPair β (x + z) (y + z) = truncPair β x y)
    (htrunc_nn : ∀ x y : Site, 0 ≤ truncPair β x y)
    (htrunc_sum : Summable fun w : Site => truncPair β 0 w)
    {d : Site → ℝ} (hd : Summable d) :
    (∫ σ, (spinSum d σ) ^ 2 ∂(plusState β : Measure (Site → Bool))) -
      (∫ σ, spinSum d σ ∂(plusState β : Measure (Site → Bool))) ^ 2 ≤
      (∑' x : Site, d x ^ 2) * (∑' w : Site, truncPair β 0 w) := by
  have hcov := plusState_spinSum_cov htrans_state hd hd
  simp only [← sq] at hcov
  rw [hcov]
  have hde : Summable fun p : Site × Site => d p.1 * d p.2 :=
    summable_mul_of_summable_norm hd.norm hd.norm
  have htrunc_le1 : ∀ x y : Site, truncPair β x y ≤ 2 := fun x y => by
    unfold truncPair
    have h1 : plusPair β x y ≤ 1 := by
      have hb := norm_integral_le_of_norm_le_const
        (μ := (plusState β : Measure (Site → Bool)))
        (f := fun σ => spin (σ x) * spin (σ y)) (C := 1)
        (Eventually.of_forall fun σ => by
          rw [Real.norm_eq_abs, abs_mul, abs_spin, abs_spin, one_mul])
      have hb' : |plusPair β x y| ≤ 1 := by simpa [plusPair, plusExpect, probReal_univ] using hb
      exact (le_abs_self _).trans hb'
    nlinarith [sq_nonneg (spontMag β)]
  have hsum_pair : Summable fun p : Site × Site => d p.1 * d p.2 * truncPair β p.1 p.2 := by
    refine Summable.of_norm_bounded (hde.norm.mul_right 2) fun p => ?_
    rw [norm_mul, Real.norm_of_nonneg (htrunc_nn p.1 p.2)]
    exact mul_le_mul_of_nonneg_left (htrunc_le1 p.1 p.2) (norm_nonneg _)
  let φ : Site × Site ≃ Site × Site :=
    { toFun := fun q => (q.2, q.2 + q.1)
      invFun := fun p => (p.2 - p.1, p.1)
      left_inv := fun q => by simp
      right_inv := fun p => by simp }
  have hφ : ∀ q : Site × Site,
      d (φ q).1 * d (φ q).2 * truncPair β (φ q).1 (φ q).2 =
        truncPair β 0 q.1 * (d q.2 * d (q.2 + q.1)) := fun q => by
    change d q.2 * d (q.2 + q.1) * truncPair β q.2 (q.2 + q.1) = _
    have ht := (htrans_pair 0 q.1 q.2).2
    rw [zero_add, add_comm q.1 q.2] at ht
    rw [ht, mul_comm]
  have hsum_φ : Summable fun q : Site × Site => truncPair β 0 q.1 * (d q.2 * d (q.2 + q.1)) :=
    (φ.summable_iff.mpr hsum_pair).congr hφ
  rw [← φ.tsum_eq]
  simp only [hφ]
  rw [hsum_φ.tsum_prod]
  have hd2 : Summable fun x : Site => d x ^ 2 := by
    have hM := hd.abs
    refine Summable.of_nonneg_of_le (fun x => sq_nonneg (d x)) (fun x => ?_)
      (hM.mul_left (∑' z : Site, |d z|))
    have hx : |d x| ≤ ∑' z : Site, |d z| :=
      hM.le_tsum x fun _ _ => abs_nonneg _
    calc d x ^ 2 = |d x| ^ 2 := (sq_abs (d x)).symm
      _ = |d x| * |d x| := sq |d x|
      _ ≤ (∑' z : Site, |d z|) * |d x| := mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  have hinner_abs : ∀ w : Site, |∑' x : Site, d x * d (x + w)| ≤ ∑' x : Site, d x ^ 2 := by
    intro w
    have hdw2 : Summable fun x : Site => d (x + w) ^ 2 :=
      (Equiv.addRight w).summable_iff.mpr hd2
    have hdom_w : Summable fun x : Site => (1 / 2 : ℝ) * (d x ^ 2 + d (x + w) ^ 2) :=
      (hd2.add hdw2).mul_left (1 / 2 : ℝ)
    have hpt_w : ∀ x : Site, ‖d x * d (x + w)‖ ≤ (1 / 2 : ℝ) * (d x ^ 2 + d (x + w) ^ 2) := by
      intro x
      rw [Real.norm_eq_abs, abs_mul]
      nlinarith [sq_nonneg (|d x| - |d (x + w)|), sq_abs (d x), sq_abs (d (x + w))]
    have heq_shift : (∑' x : Site, d (x + w) ^ 2) = ∑' x : Site, d x ^ 2 :=
      (Equiv.addRight w).tsum_eq fun x => d x ^ 2
    calc |∑' x : Site, d x * d (x + w)|
        ≤ ∑' x : Site, (1 / 2 : ℝ) * (d x ^ 2 + d (x + w) ^ 2) := by
          rw [← Real.norm_eq_abs]
          exact tsum_of_norm_bounded hdom_w.hasSum hpt_w
      _ = (1 / 2 : ℝ) * (∑' x : Site, d x ^ 2 + ∑' x : Site, d (x + w) ^ 2) := by
          rw [tsum_mul_left, hd2.tsum_add hdw2]
      _ = ∑' x : Site, d x ^ 2 := by
          rw [heq_shift]
          ring
  have hsum_w : Summable fun w : Site => truncPair β 0 w * ∑' x : Site, d x * d (x + w) := by
    refine Summable.of_norm_bounded (htrunc_sum.mul_right (∑' x : Site, d x ^ 2)) fun w => ?_
    rw [norm_mul, Real.norm_of_nonneg (htrunc_nn 0 w), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hinner_abs w) (htrunc_nn 0 w)
  calc ∑' w : Site, ∑' x : Site, truncPair β 0 w * (d x * d (x + w))
      = ∑' w : Site, truncPair β 0 w * ∑' x : Site, d x * d (x + w) :=
        tsum_congr fun w => tsum_mul_left
    _ ≤ ∑' w : Site, truncPair β 0 w * ∑' x : Site, d x ^ 2 :=
        hsum_w.tsum_le_tsum
          (fun w => mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hinner_abs w))
            (htrunc_nn 0 w))
          (htrunc_sum.mul_right (∑' x : Site, d x ^ 2))
    _ = (∑' x : Site, d x ^ 2) * ∑' w : Site, truncPair β 0 w := by
        rw [tsum_mul_right, mul_comm]

/-- A rescaled smear of size `N` centered at `y ∈ ℝ³`:
`|d z| ≤ N * (criticalScale R)⁻¹ * decayWeight (scaled R z - y)`. -/
def IsRescaledSmear (R N : ℝ) (y : Space) (d : Site → ℝ) : Prop :=
  ∀ z : Site, |d z| ≤ N * (criticalScale R)⁻¹ * decayWeight (scaled R z - y)

theorem IsRescaledSmear.summable {R N : ℝ} {y : Space} {d : Site → ℝ} (hR : 1 ≤ R)
    (hd : IsRescaledSmear R N y d) : Summable d := by
  obtain ⟨C, -, hC⟩ := exists_tsum_decayWeight_le
  exact Summable.of_norm_bounded ((hC R hR y).1.mul_left _) hd

/-- Uniform first, second, and absolute moment bounds for all rescaled smears `d` under `plusState β`. -/
theorem exists_smear_moments_le {Δ E δ M c_dec C_dec : ℝ}
    (h : Stage1PublishedInputs Δ E δ)
    (hc_dec : 0 < c_dec) (hC_dec : 0 < C_dec)
    (hmag_lim : Tendsto (fun β : ℝ => spontMag β * spinNorm (lengthScale β : ℝ))
      (𝓝[>] criticalCoupling) (𝓝 M))
    (hdecay : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, ∀ x y : Site,
      0 ≤ truncPair β x y ∧
      (supDist x y ≤ lengthScale β →
        truncPair β x y ≤ C_dec * criticalA (max (supDist x y) 1)) ∧
      (lengthScale β ≤ supDist x y →
        truncPair β x y ≤
          C_dec * criticalA (lengthScale β) *
            Real.exp (-(c_dec * (supDist x y : ℝ) / (lengthScale β : ℝ))))) :
    ∃ C_sm : ℝ, 0 < C_sm ∧ ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
      ∀ (N : ℝ) (y : Space) (d : Site → ℝ), 0 ≤ N →
        IsRescaledSmear (lengthScale β : ℝ) N y d →
        |∫ σ, spinSum d σ ∂(plusState β : Measure (Site → Bool))| ≤ C_sm * N ∧
        ∫ σ, (spinSum d σ) ^ 2 ∂(plusState β : Measure (Site → Bool)) ≤ C_sm ^ 2 * N ^ 2 ∧
        ∫ σ, |spinSum d σ| ∂(plusState β : Measure (Site → Bool)) ≤ C_sm * N := by
  obtain ⟨C_dw, hC_dw, hdw⟩ := exists_tsum_decayWeight_le
  obtain ⟨C_chi, hC_chi, hchi⟩ := exists_tsum_truncPair_le h hc_dec hC_dec hdecay
  obtain ⟨_, C_b, _, hC_b, hb_asymp⟩ := spinNorm_sq_mul_criticalA_le h.critical
  let C₁ : ℝ := C_dw * (|M| + 1)
  let C_var : ℝ := C_dw * C_chi * C_b ^ 2
  let C_sm : ℝ := √(C_var + C₁ ^ 2) + C₁ + 1
  have hC_sm_pos : 0 < C_sm := by dsimp [C_sm, C_var, C₁]; positivity
  refine ⟨C_sm, hC_sm_pos, ?_⟩
  have hR_top := tendsto_lengthScale_atTop h
  have hmag_bdd : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
      |spontMag β * spinNorm (lengthScale β : ℝ)| ≤ |M| + 1 := by
    have hlt : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        dist (spontMag β * spinNorm (lengthScale β : ℝ)) M < 1 :=
      Metric.tendsto_nhds.mp hmag_lim 1 zero_lt_one
    filter_upwards [hlt] with β hβ
    rw [Real.dist_eq] at hβ
    have := abs_sub_abs_le_abs_sub (spontMag β * spinNorm (lengthScale β : ℝ)) M
    linarith
  filter_upwards [hR_top.eventually (eventually_ge_atTop (1 : ℝ)),
    h.upstream.plus_state_trans_inv, h.upstream.plus_trans_inv,
    hdecay, hchi, hmag_bdd] with β hR htrans_state htrans_pair hdec hchi_β hmag_β N y d hN hd
  set R_nat : ℕ := lengthScale β
  have hR1 : 1 ≤ R_nat := Nat.one_le_cast.mp hR
  set R : ℝ := (R_nat : ℝ)
  have hs_pos : 0 < criticalScale R := criticalScale_pos h.critical hR
  have hd_sum : Summable d := hd.summable hR
  have hsum_abs_d : ∑' z : Site, |d z| ≤ C_dw * N * spinNorm R := by
    have hdom := (hdw R hR y).1.mul_left (N * (criticalScale R)⁻¹)
    calc ∑' z : Site, |d z|
        ≤ ∑' z : Site, (N * (criticalScale R)⁻¹) * decayWeight (scaled R z - y) :=
          hd_sum.abs.tsum_le_tsum hd hdom
      _ = (N * (criticalScale R)⁻¹) * ∑' z : Site, decayWeight (scaled R z - y) := tsum_mul_left
      _ ≤ (N * (criticalScale R)⁻¹) * (C_dw * R ^ 3) :=
          mul_le_mul_of_nonneg_left (hdw R hR y).2 (by positivity)
      _ = C_dw * N * spinNorm R := by
          unfold spinNorm
          ring
  have hmean_le : |∫ σ, spinSum d σ ∂(plusState β : Measure (Site → Bool))| ≤ C₁ * N := by
    rw [plusState_spinSum_mean htrans_state hd_sum, abs_mul]
    have habs_tsum : |∑' z : Site, d z| ≤ ∑' z : Site, |d z| := by
      rw [← Real.norm_eq_abs]
      exact tsum_of_norm_bounded hd_sum.abs.hasSum fun z => (Real.norm_eq_abs (d z)).le
    have hb_pos : 0 < spinNorm R := h.critical.spinNorm_pos R hR
    calc |∑' z : Site, d z| * |spontMag β|
        ≤ (C_dw * N * spinNorm R) * |spontMag β| :=
          mul_le_mul_of_nonneg_right (habs_tsum.trans hsum_abs_d) (abs_nonneg _)
      _ = C_dw * N * |spontMag β * spinNorm R| := by
          rw [abs_mul, abs_of_pos hb_pos]
          ring
      _ ≤ C_dw * N * (|M| + 1) :=
          mul_le_mul_of_nonneg_left hmag_β (by positivity)
      _ = C₁ * N := by dsimp [C₁]; ring
  have hsum_d2 : ∑' z : Site, d z ^ 2 ≤ C_dw * N ^ 2 * (criticalScale R)⁻¹ ^ 2 * R ^ 3 := by
    have hdom := (hdw R hR y).1.mul_left ((N * (criticalScale R)⁻¹) ^ 2)
    have hd2_pt : ∀ z : Site, d z ^ 2 ≤
        (N * (criticalScale R)⁻¹) ^ 2 * decayWeight (scaled R z - y) := by
      intro z
      have h1 : d z ^ 2 ≤ (N * (criticalScale R)⁻¹ * decayWeight (scaled R z - y)) ^ 2 := by
        rw [← sq_abs (d z)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hd z) 2
      have hdw1 := decayWeight_le_one (scaled R z - y)
      have hdw0 := (decayWeight_pos (scaled R z - y)).le
      calc d z ^ 2
          ≤ (N * (criticalScale R)⁻¹) ^ 2 *
              (decayWeight (scaled R z - y) * decayWeight (scaled R z - y)) := by
            linarith [show (N * (criticalScale R)⁻¹ * decayWeight (scaled R z - y)) ^ 2 =
              (N * (criticalScale R)⁻¹) ^ 2 *
                (decayWeight (scaled R z - y) * decayWeight (scaled R z - y)) by ring]
        _ ≤ (N * (criticalScale R)⁻¹) ^ 2 * decayWeight (scaled R z - y) :=
            mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hdw0 hdw1) (sq_nonneg _)
    have hd2_sum : Summable fun z : Site => d z ^ 2 :=
      Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hd2_pt hdom
    calc ∑' z : Site, d z ^ 2
        ≤ ∑' z : Site, (N * (criticalScale R)⁻¹) ^ 2 * decayWeight (scaled R z - y) :=
          hd2_sum.tsum_le_tsum hd2_pt hdom
      _ = (N * (criticalScale R)⁻¹) ^ 2 * ∑' z : Site, decayWeight (scaled R z - y) :=
          tsum_mul_left
      _ ≤ (N * (criticalScale R)⁻¹) ^ 2 * (C_dw * R ^ 3) :=
          mul_le_mul_of_nonneg_left (hdw R hR y).2 (sq_nonneg _)
      _ = C_dw * N ^ 2 * (criticalScale R)⁻¹ ^ 2 * R ^ 3 := by ring
  have hvar_le : (∫ σ, (spinSum d σ) ^ 2 ∂(plusState β : Measure (Site → Bool))) -
      (∫ σ, spinSum d σ ∂(plusState β : Measure (Site → Bool))) ^ 2 ≤ C_var * N ^ 2 := by
    have hv := plusState_spinSum_var_le htrans_state htrans_pair
      (fun u v => (hdec u v).1) hchi_β.1 hd_sum
    have hchi_nn : 0 ≤ ∑' w : Site, truncPair β 0 w := tsum_nonneg fun w => (hdec 0 w).1
    have hb_hi := (hb_asymp R_nat hR1).2
    calc (∫ σ, (spinSum d σ) ^ 2 ∂(plusState β : Measure (Site → Bool))) -
          (∫ σ, spinSum d σ ∂(plusState β : Measure (Site → Bool))) ^ 2
        ≤ (C_dw * N ^ 2 * (criticalScale R)⁻¹ ^ 2 * R ^ 3) *
            (C_chi * R ^ 3 * criticalA R_nat) :=
          hv.trans (mul_le_mul hsum_d2 hchi_β.2 hchi_nn (by positivity))
      _ = C_dw * C_chi * N ^ 2 * (spinNorm R ^ 2 * criticalA R_nat) := by
          unfold spinNorm
          ring
      _ ≤ C_dw * C_chi * N ^ 2 * C_b ^ 2 :=
          mul_le_mul_of_nonneg_left hb_hi (by positivity)
      _ = C_var * N ^ 2 := by dsimp [C_var]; ring
  have hsq_le : ∫ σ, (spinSum d σ) ^ 2 ∂(plusState β : Measure (Site → Bool)) ≤
      C_sm ^ 2 * N ^ 2 := by
    have hm_sq : (∫ σ, spinSum d σ ∂(plusState β : Measure (Site → Bool))) ^ 2 ≤ C₁ ^ 2 * N ^ 2 := by
      rw [← sq_abs (∫ σ, spinSum d σ ∂_)]
      exact (pow_le_pow_left₀ (abs_nonneg _) hmean_le 2).trans_eq (by ring)
    have htot : ∫ σ, (spinSum d σ) ^ 2 ∂(plusState β : Measure (Site → Bool)) ≤
        (C_var + C₁ ^ 2) * N ^ 2 := by linarith
    have hCsm_sq : C_var + C₁ ^ 2 ≤ C_sm ^ 2 := by
      have hnn : 0 ≤ C_var + C₁ ^ 2 := by dsimp [C_var, C₁]; positivity
      have hle_sqrt : √(C_var + C₁ ^ 2) ≤ C_sm := by
        dsimp [C_sm]
        have : 0 ≤ C₁ := by dsimp [C₁]; positivity
        linarith
      calc C_var + C₁ ^ 2 = (√(C_var + C₁ ^ 2)) ^ 2 := (Real.sq_sqrt hnn).symm
        _ ≤ C_sm ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle_sqrt 2
    exact htot.trans (mul_le_mul_of_nonneg_right hCsm_sq (sq_nonneg N))
  have habs_le : ∫ σ, |spinSum d σ| ∂(plusState β : Measure (Site → Bool)) ≤ C_sm * N := by
    rcases hN.eq_or_lt with rfl | hN_pos
    · have hd0 : d = fun _ => 0 := funext fun z => by
        have hz := hd z
        rw [zero_mul, zero_mul] at hz
        exact abs_nonpos_iff.mp hz
      simp [hd0, spinSum]
    · set A : ℝ := C_sm * N
      have hA_pos : 0 < A := mul_pos hC_sm_pos hN_pos
      have hpt : ∀ σ : Site → Bool,
          |spinSum d σ| ≤ (spinSum d σ) ^ 2 / (2 * A) + A / 2 := fun σ => by
        have h1 : 0 ≤ (|spinSum d σ| - A) ^ 2 := sq_nonneg _
        rw [sub_sq, sq_abs] at h1
        have h3 := (le_div_iff₀ (show 0 < 2 * A by positivity)).mpr
          (by linarith : |spinSum d σ| * (2 * A) ≤ (spinSum d σ) ^ 2 + A ^ 2)
        refine h3.trans_eq ?_
        field_simp [hA_pos.ne']
      have hcont := continuous_spinSum hd_sum
      have hint_abs : Integrable (fun σ => |spinSum d σ|)
          (plusState β : Measure (Site → Bool)) :=
        integrable_of_continuous_config hcont.abs _
      have hint_sq : Integrable (fun σ => (spinSum d σ) ^ 2)
          (plusState β : Measure (Site → Bool)) :=
        integrable_of_continuous_config (hcont.pow 2) _
      calc ∫ σ, |spinSum d σ| ∂(plusState β : Measure (Site → Bool))
          ≤ ∫ σ, ((spinSum d σ) ^ 2 / (2 * A) + A / 2) ∂(plusState β : Measure (Site → Bool)) :=
            integral_mono hint_abs ((hint_sq.div_const (2 * A)).add (integrable_const (A / 2))) hpt
        _ = (∫ σ, (spinSum d σ) ^ 2 ∂(plusState β : Measure (Site → Bool))) / (2 * A) + A / 2 := by
            rw [integral_add (hint_sq.div_const (2 * A)) (integrable_const (A / 2)),
              integral_div, integral_const, probReal_univ, one_smul]
        _ ≤ A ^ 2 / (2 * A) + A / 2 := by
            have hA2 : A ^ 2 = C_sm ^ 2 * N ^ 2 := by dsimp [A]; ring
            rw [hA2]
            exact add_le_add (div_le_div_of_nonneg_right hsq_le (by positivity)) le_rfl
        _ = A := by field_simp [hA_pos.ne']; ring
  refine ⟨?_, hsq_le, habs_le⟩
  have hC1_le : C₁ ≤ C_sm := by
    dsimp [C_sm]
    linarith [Real.sqrt_nonneg (C_var + C₁ ^ 2)]
  exact hmean_le.trans (mul_le_mul_of_nonneg_right hC1_le hN)

/-! #### Octant-kernel seminorm and uniform polar tightness -/

/-- The operator `1 + ∂_i` as a continuous linear map on `𝓢(Space, ℝ)`. -/
noncomputable def onePlusDerivCLM (i : Fin 3) : 𝓢(Space, ℝ) →L[ℝ] 𝓢(Space, ℝ) :=
  ContinuousLinearMap.id ℝ _ +
    LineDeriv.lineDerivOpCLM ℝ 𝓢(Space, ℝ) (EuclideanSpace.single i (1 : ℝ) : Space)

/-- The differential operator `(1 + ∂₁)(1 + ∂₂)(1 + ∂₃)` as a continuous linear map. -/
noncomputable def kernelOpCLM : 𝓢(Space, ℝ) →L[ℝ] 𝓢(Space, ℝ) :=
  (onePlusDerivCLM 0).comp ((onePlusDerivCLM 1).comp (onePlusDerivCLM 2))

theorem kernelOpCLM_apply (f : 𝓢(Space, ℝ)) : kernelOpCLM f = kernelOp f := rfl

/-- Seminorm controlling `|f x| ≤ decaySeminorm f * decayWeight x`. -/
noncomputable def decaySeminorm : Seminorm ℝ 𝓢(Space, ℝ) :=
  (2 ^ 4 : NNReal) • (Finset.Iic (4, 0)).sup (schwartzSeminormFamily ℝ Space ℝ)

theorem abs_le_decaySeminorm (f : 𝓢(Space, ℝ)) (x : Space) :
    |f x| ≤ decaySeminorm f * decayWeight x :=
  abs_schwartz_le_decayWeight f x

theorem continuous_decaySeminorm : Continuous decaySeminorm := by
  have h1 : Continuous (⇑((Finset.Iic (4, 0)).sup (schwartzSeminormFamily ℝ Space ℝ) :
      Seminorm ℝ 𝓢(Space, ℝ))) := by
    induction (Finset.Iic (4, 0) : Finset (ℕ × ℕ)) using Finset.induction_on with
    | empty => exact continuous_const
    | insert a s _ ih =>
      rw [Finset.sup_insert]
      exact ((schwartz_withSeminorms ℝ Space ℝ).continuous_seminorm a).max ih
  exact continuous_const.mul h1

/-- Continuous seminorm `p(f) = decaySeminorm (kernelOp f)` used for polar tightness. -/
noncomputable def kernelSeminorm : Seminorm ℝ 𝓢(Space, ℝ) :=
  decaySeminorm.comp kernelOpCLM.toLinearMap

theorem continuous_kernelSeminorm : Continuous kernelSeminorm :=
  continuous_decaySeminorm.comp kernelOpCLM.continuous

theorem abs_kernelOp_le (f : 𝓢(Space, ℝ)) (y : Space) :
    |kernelOp f y| ≤ kernelSeminorm f * decayWeight y :=
  abs_le_decaySeminorm (kernelOp f) y

theorem exists_octantKernel_le_decayWeight :
    ∃ K : ℝ, 0 < K ∧ ∀ u : Space, octantKernel u ≤ K * decayWeight u := by
  refine ⟨Nat.factorial 4 * Real.exp 1, by positivity, fun u => (octantKernel_le u).trans ?_⟩
  have h1 := Real.pow_div_factorial_le_exp (x := 1 + ‖u‖) (by positivity) 4
  rw [div_le_iff₀ (by positivity)] at h1
  rw [decayWeight_eq, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc Real.exp (-‖u‖) * (1 + ‖u‖) ^ 4
      ≤ Real.exp (-‖u‖) * (Real.exp (1 + ‖u‖) * Nat.factorial 4) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = Nat.factorial 4 * (Real.exp (-‖u‖) * Real.exp (1 + ‖u‖)) := by ring
    _ = Nat.factorial 4 * Real.exp 1 := by rw [← Real.exp_add]; congr 2; ring

/-- Lattice coefficients of `(criticalScale R)⁻¹ * f(z / R)`. -/
noncomputable def rescaledSmearCoef (R : ℝ) (f : Space → ℝ) (z : Site) : ℝ :=
  (criticalScale R)⁻¹ * f (scaled R z)

/-- Lattice coefficients of `X_R(κ(· - y))`. -/
noncomputable def rescaledKernelCoef (R : ℝ) (y : Space) (z : Site) : ℝ :=
  rescaledSmearCoef R (fun x => octantKernel (x - y)) z

theorem exists_isRescaledSmear_kernelCoef {Δ E : ℝ} (hcrit : CriticalTheoryInputs Δ E) :
    ∃ K : ℝ, 0 < K ∧ ∀ (R : ℝ) (y : Space), 1 ≤ R →
      IsRescaledSmear R K y (rescaledKernelCoef R y) := by
  obtain ⟨K, hK0, hK⟩ := exists_octantKernel_le_decayWeight
  refine ⟨K, hK0, fun R y hR z => ?_⟩
  have hs := criticalScale_pos hcrit hR
  unfold rescaledKernelCoef rescaledSmearCoef
  rw [abs_mul, abs_of_pos (inv_pos.mpr hs), abs_of_nonneg (octantKernel_nonneg _)]
  calc (criticalScale R)⁻¹ * octantKernel (scaled R z - y)
      ≤ (criticalScale R)⁻¹ * (K * decayWeight (scaled R z - y)) :=
        mul_le_mul_of_nonneg_left (hK _) (inv_pos.mpr hs).le
    _ = K * (criticalScale R)⁻¹ * decayWeight (scaled R z - y) := by ring

theorem measurable_rescaledKernelCoef (R : ℝ) (z : Site) :
    Measurable fun y : Space => rescaledKernelCoef R y z := by
  unfold rescaledKernelCoef rescaledSmearCoef
  exact (octantKernel_measurable.comp (measurable_const.sub measurable_id)).const_mul _

theorem measurable_spinSum_rescaledKernel {Δ E : ℝ} (hcrit : CriticalTheoryInputs Δ E)
    {R : ℝ} (hR : 1 ≤ R) :
    Measurable fun p : Space × (Site → Bool) => spinSum (rescaledKernelCoef R p.1) p.2 := by
  obtain ⟨K, -, hK⟩ := exists_isRescaledSmear_kernelCoef hcrit
  refine measurable_of_tendsto_metrizable
    (f := fun (n : ℕ) (p : Space × (Site → Bool)) =>
      linearSum (cube n) (rescaledKernelCoef R p.1) p.2)
    (fun n => ?_)
    (tendsto_pi_nhds.mpr fun p => tendsto_linearSum_cube ((hK R p.1 hR).summable hR) p.2)
  unfold linearSum
  exact Finset.measurable_sum _ fun z _ =>
    ((measurable_rescaledKernelCoef R z).comp measurable_fst).mul
      ((continuous_spin_apply z).measurable.comp measurable_snd)

/-- Random variable `∫⁻ y, decayWeight y * |X_R(κ(· - y))|` controlling `|X_R(f)|` uniformly in `f`. -/
noncomputable def rescaledKernelBound (R : ℝ) (σ : Site → Bool) : ℝ≥0∞ :=
  ∫⁻ y : Space, ENNReal.ofReal (decayWeight y * |spinSum (rescaledKernelCoef R y) σ|)

theorem measurable_rescaledKernelBound {Δ E : ℝ} (hcrit : CriticalTheoryInputs Δ E)
    {R : ℝ} (hR : 1 ≤ R) :
    Measurable (rescaledKernelBound R) := by
  have hm2 : Measurable fun p : (Site → Bool) × Space =>
      ENNReal.ofReal (decayWeight p.2 * |spinSum (rescaledKernelCoef R p.2) p.1|) :=
    ((decayTest_decayWeight.cont.measurable.comp measurable_snd).mul
      ((measurable_spinSum_rescaledKernel hcrit hR).comp measurable_swap).abs).ennreal_ofReal
  exact hm2.lintegral_prod_right'

private theorem decayWeight_mul_decayWeight_sub_le (x y : Space) :
    decayWeight (x - y) * decayWeight y ≤
      16 * decayWeight x * (decayWeight (x - y) + decayWeight y) := by
  have key : ∀ u v : Space, ‖v‖ ≤ ‖u‖ → u + v = x →
      decayWeight u * decayWeight v ≤ 16 * decayWeight x * decayWeight v := by
    intro u v _ h2
    refine mul_le_mul_of_nonneg_right ?_ (decayWeight_pos v).le
    rw [decayWeight_eq, decayWeight_eq, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
      inv_mul_le_iff₀ (by positivity)]
    have h3 : 1 + ‖x‖ ≤ 2 * (1 + ‖u‖) := by
      rw [← h2]; linarith [norm_add_le u v, norm_nonneg u]
    calc (1 + ‖x‖) ^ 4 ≤ (2 * (1 + ‖u‖)) ^ 4 := pow_le_pow_left₀ (by positivity) h3 4
      _ = (1 + ‖u‖) ^ 4 * 16 := by ring
  have hx := decayWeight_pos x
  have h1 := decayWeight_pos (x - y)
  have h2 := decayWeight_pos y
  rcases le_total ‖y‖ ‖x - y‖ with h | h
  · refine (key (x - y) y h (sub_add_cancel x y)).trans ?_
    nlinarith [mul_pos hx h1]
  · rw [mul_comm (decayWeight (x - y))]
    refine (key y (x - y) h (add_sub_cancel y x)).trans ?_
    nlinarith [mul_pos hx h2]

theorem blockField_eq_integral_rescaledKernel {Δ E : ℝ} (hcrit : CriticalTheoryInputs Δ E)
    {R : ℝ} (hR : 1 ≤ R) (f : 𝓢(Space, ℝ)) (σ : Site → Bool) :
    blockField (criticalScale R) R σ f =
      ∫ y : Space, spinSum (rescaledKernelCoef R y) σ * kernelOp f y := by
  obtain ⟨K, hK0, hK⟩ := exists_octantKernel_le_decayWeight
  have hs := criticalScale_pos hcrit hR
  set s := criticalScale R
  set P := kernelSeminorm f
  have hP : 0 ≤ P := apply_nonneg _ _
  let F : Site → Space → ℝ := fun z y => rescaledKernelCoef R y z * spin (σ z) * kernelOp f y
  have hmeas : ∀ z, AEStronglyMeasurable (F z) volume := fun z =>
    (((measurable_rescaledKernelCoef R z).mul_const _).mul
      (kernelOp f).continuous.measurable).aestronglyMeasurable
  have hbound : ∀ z y, ‖F z y‖ ≤ s⁻¹ * K * P * 16 * decayWeight (scaled R z) *
      (decayWeight (scaled R z - y) + decayWeight y) := by
    intro z y
    have h1 : ‖F z y‖ = s⁻¹ * octantKernel (scaled R z - y) * |kernelOp f y| := by
      simp only [F, rescaledKernelCoef, rescaledSmearCoef]
      rw [norm_mul, norm_mul_spin, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
        abs_of_pos (inv_pos.mpr hs), abs_of_nonneg (octantKernel_nonneg _)]
    rw [h1]
    have hle1 : s⁻¹ * octantKernel (scaled R z - y) ≤ s⁻¹ * (K * decayWeight (scaled R z - y)) :=
      mul_le_mul_of_nonneg_left (hK (scaled R z - y)) (inv_pos.mpr hs).le
    have hnn2 : 0 ≤ s⁻¹ * (K * decayWeight (scaled R z - y)) :=
      mul_nonneg (inv_pos.mpr hs).le (mul_nonneg hK0.le (decayWeight_pos _).le)
    calc s⁻¹ * octantKernel (scaled R z - y) * |kernelOp f y|
        ≤ s⁻¹ * (K * decayWeight (scaled R z - y)) * (P * decayWeight y) :=
          mul_le_mul hle1 (abs_kernelOp_le f y) (abs_nonneg _) hnn2
      _ = s⁻¹ * K * P * (decayWeight (scaled R z - y) * decayWeight y) := by ring
      _ ≤ s⁻¹ * K * P *
            (16 * decayWeight (scaled R z) * (decayWeight (scaled R z - y) + decayWeight y)) :=
          mul_le_mul_of_nonneg_left (decayWeight_mul_decayWeight_sub_le _ _)
            (mul_nonneg (mul_nonneg (inv_pos.mpr hs).le hK0.le) hP)
      _ = _ := by ring
  have hshift : ∀ x : Space, Integrable fun y => decayWeight (x - y) := fun x =>
    decayWeight_integrable.comp_sub_left x
  have hdom : ∀ z, Integrable fun y => s⁻¹ * K * P * 16 * decayWeight (scaled R z) *
      (decayWeight (scaled R z - y) + decayWeight y) := fun z =>
    ((hshift _).add decayWeight_integrable).const_mul _
  have hint : ∀ z, Integrable (F z) := fun z =>
    (hdom z).mono' (hmeas z) (Eventually.of_forall (hbound z))
  have hsum : Summable fun z => ∫ y, ‖F z y‖ := by
    refine Summable.of_nonneg_of_le (fun z => integral_nonneg fun _ => norm_nonneg _) (fun z => ?_)
      ((hasSum_scaled decayTest_decayWeight hR).summable.mul_left
        (s⁻¹ * K * P * 16 * (2 * ∫ y, decayWeight y)))
    refine (integral_mono (hint z).norm (hdom z) (hbound z)).trans (le_of_eq ?_)
    rw [integral_const_mul, integral_add (hshift _) decayWeight_integrable,
      integral_sub_left_eq_self decayWeight volume (scaled R z)]
    ring
  have h := hasSum_integral_of_summable_integral_norm hint hsum
  have h1 : ∀ z, ∫ y, F z y = s⁻¹ * (f (scaled R z) * spin (σ z)) := fun z => by
    have h2 : ∀ y, F z y = (s⁻¹ * spin (σ z)) * (octantKernel (scaled R z - y) * kernelOp f y) :=
      fun y => by simp only [F, rescaledKernelCoef, rescaledSmearCoef]; ring
    simp only [h2]
    rw [integral_const_mul, ← eq_integral_octantKernel]
    ring
  have h3 : ∀ y, ∑' z, F z y = spinSum (rescaledKernelCoef R y) σ * kernelOp f y := fun y => by
    simp only [F, tsum_mul_right, spinSum]
  simp only [h1, h3] at h
  rw [blockField_apply s hR σ f, ← tsum_mul_left]
  exact h.tsum_eq

theorem abs_blockField_le_rescaledKernelBound {Δ E : ℝ} (hcrit : CriticalTheoryInputs Δ E)
    {R : ℝ} (hR : 1 ≤ R) (f : 𝓢(Space, ℝ)) (σ : Site → Bool)
    (hσ : rescaledKernelBound R σ ≠ ∞) :
    |blockField (criticalScale R) R σ f| ≤ kernelSeminorm f * (rescaledKernelBound R σ).toReal := by
  have hm : Measurable fun y => decayWeight y * |spinSum (rescaledKernelCoef R y) σ| :=
    decayTest_decayWeight.cont.measurable.mul
      ((measurable_spinSum_rescaledKernel hcrit hR).comp
        (measurable_id.prodMk measurable_const)).abs
  have hn : ∀ y, 0 ≤ decayWeight y * |spinSum (rescaledKernelCoef R y) σ| := fun y =>
    mul_nonneg (decayWeight_pos y).le (abs_nonneg _)
  have hi : Integrable fun y => decayWeight y * |spinSum (rescaledKernelCoef R y) σ| := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hn)]
    exact lt_top_iff_ne_top.mpr hσ
  rw [blockField_eq_integral_rescaledKernel hcrit hR f σ, rescaledKernelBound,
    ← integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hn) hm.aestronglyMeasurable,
    ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hi.const_mul _) (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  calc |spinSum (rescaledKernelCoef R y) σ| * |kernelOp f y|
      ≤ |spinSum (rescaledKernelCoef R y) σ| * (kernelSeminorm f * decayWeight y) :=
        mul_le_mul_of_nonneg_left (abs_kernelOp_le f y) (abs_nonneg _)
    _ = _ := by ring

/-- **Theorem 3 (`tight_orderedLaw_of_decay`):**
Uniform polar tightness of `orderedLaw β` along `𝓝[>] criticalCoupling` on compact polar sets
`polarSet (K • kernelSeminorm)`. -/
theorem tight_orderedLaw_of_decay {Δ E δ M c_dec C_dec : ℝ}
    (h : Stage1PublishedInputs Δ E δ)
    (hc_dec : 0 < c_dec) (hC_dec : 0 < C_dec)
    (hmag_lim : Tendsto (fun β : ℝ => spontMag β * spinNorm (lengthScale β : ℝ))
      (𝓝[>] criticalCoupling) (𝓝 M))
    (hdecay : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, ∀ x y : Site,
      0 ≤ truncPair β x y ∧
      (supDist x y ≤ lengthScale β →
        truncPair β x y ≤ C_dec * criticalA (max (supDist x y) 1)) ∧
      (lengthScale β ≤ supDist x y →
        truncPair β x y ≤
          C_dec * criticalA (lengthScale β) *
            Real.exp (-(c_dec * (supDist x y : ℝ) / (lengthScale β : ℝ))))) :
    ∃ p : Seminorm ℝ 𝓢(Space, ℝ), Continuous p ∧ ∀ ε > 0, ∃ K : NNReal,
      ∀ᶠ β in 𝓝[>] criticalCoupling,
        (orderedLaw β : Measure TemperedField) (polarSet (K • p))ᶜ ≤ ENNReal.ofReal ε := by
  obtain ⟨K_oct, hK_oct, hoct⟩ := exists_isRescaledSmear_kernelCoef h.critical
  obtain ⟨C_sm, hC_sm, hmom⟩ := exists_smear_moments_le h hc_dec hC_dec hmag_lim hdecay
  have hI : 0 ≤ ∫ y : Space, decayWeight y := integral_nonneg fun y => (decayWeight_pos y).le
  let C_tot : ℝ := (∫ y : Space, decayWeight y) * (C_sm * K_oct) + 1
  have hC_tot_pos : 0 < C_tot := by dsimp [C_tot]; positivity
  refine ⟨kernelSeminorm, continuous_kernelSeminorm, fun ε hε => ?_⟩
  let K_val : ℝ := C_tot / ε + 1
  have hK_pos : 0 < K_val := by dsimp [K_val]; positivity
  let K : NNReal := ⟨K_val, hK_pos.le⟩
  have hK_coe : 0 < (K : ℝ) := hK_pos
  refine ⟨K, ?_⟩
  have hR_top := tendsto_lengthScale_atTop h
  filter_upwards [hR_top.eventually (eventually_ge_atTop (1 : ℝ)), hmom] with β hR hmom_β
  set R : ℝ := (lengthScale β : ℝ)
  set μ : Measure (Site → Bool) := (plusState β : Measure (Site → Bool))
  have hlint_le : ∫⁻ σ, rescaledKernelBound R σ ∂μ ≤ ENNReal.ofReal C_tot := by
    have hm := measurable_spinSum_rescaledKernel h.critical hR
    have hm2 : Measurable fun p : (Site → Bool) × Space =>
        ENNReal.ofReal (decayWeight p.2 * |spinSum (rescaledKernelCoef R p.2) p.1|) :=
      ((decayTest_decayWeight.cont.measurable.comp measurable_snd).mul
        (hm.comp measurable_swap).abs).ennreal_ofReal
    unfold rescaledKernelBound
    rw [lintegral_lintegral_swap
      (f := fun σ y => ENNReal.ofReal (decayWeight y * |spinSum (rescaledKernelCoef R y) σ|))
      hm2.aemeasurable]
    have hinner : ∀ y : Space,
        ∫⁻ σ, ENNReal.ofReal (decayWeight y * |spinSum (rescaledKernelCoef R y) σ|) ∂μ ≤
          ENNReal.ofReal (decayWeight y * (C_sm * K_oct)) := fun y => by
      have hc := continuous_spinSum ((hoct R y hR).summable hR)
      have hint_y : Integrable
          (fun σ : Site → Bool => decayWeight y * |spinSum (rescaledKernelCoef R y) σ|) μ :=
        integrable_of_continuous_config (hc.abs.const_mul (decayWeight y)) μ
      rw [← ofReal_integral_eq_lintegral_ofReal hint_y
        (Eventually.of_forall fun _ => mul_nonneg (decayWeight_pos y).le (abs_nonneg _)),
        integral_const_mul]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (hmom_β K_oct y _ hK_oct.le (hoct R y hR)).2.2 (decayWeight_pos y).le)
    refine (lintegral_mono hinner).trans ?_
    have hint_dw : Integrable (fun y : Space => decayWeight y * (C_sm * K_oct)) volume :=
      decayWeight_integrable.mul_const (C_sm * K_oct)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_dw
      (Eventually.of_forall fun y => mul_nonneg (decayWeight_pos y).le (by positivity)),
      integral_mul_const]
    exact ENNReal.ofReal_le_ofReal (by dsimp [C_tot]; linarith)
  unfold orderedLaw
  rw [ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (measurable_blockField (criticalScale R) hR)
      (isClosed_polarSet _).measurableSet.compl]
  have hK_ne : ENNReal.ofReal (K : ℝ) ≠ 0 := (ENNReal.ofReal_pos.mpr hK_coe).ne'
  refine (measure_mono (t := {σ : Site → Bool | ENNReal.ofReal (K : ℝ) ≤ rescaledKernelBound R σ})
    fun σ hσ => ?_).trans
    ((meas_ge_le_lintegral_div (measurable_rescaledKernelBound h.critical hR).aemeasurable
      hK_ne ENNReal.ofReal_ne_top).trans ?_)
  · by_contra hlt
    have hlt' : rescaledKernelBound R σ < ENNReal.ofReal (K : ℝ) := not_le.mp hlt
    refine hσ fun f => ?_
    refine (abs_blockField_le_rescaledKernelBound h.critical hR f σ
      (hlt'.trans ENNReal.ofReal_lt_top).ne).trans ?_
    change kernelSeminorm f * (rescaledKernelBound R σ).toReal ≤ (K : ℝ) * kernelSeminorm f
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (apply_nonneg _ _)
    exact ENNReal.toReal_le_of_le_ofReal hK_coe.le hlt'.le
  · have hdiv : C_tot / (K : ℝ) ≤ ε := by
      have hgt : C_tot / ε < (K : ℝ) := by change C_tot / ε < C_tot / ε + 1; linarith
      rw [div_le_iff₀ hK_coe]
      have := mul_lt_mul_of_pos_left hgt hε
      rw [mul_div_cancel₀ _ hε.ne'] at this
      exact this.le
    calc (∫⁻ σ, rescaledKernelBound R σ ∂μ) / ENNReal.ofReal (K : ℝ)
        ≤ ENNReal.ofReal C_tot / ENNReal.ofReal (K : ℝ) :=
          ENNReal.div_le_div_right hlint_le _
      _ = ENNReal.ofReal (C_tot / (K : ℝ)) :=
          (ENNReal.ofReal_div_of_pos hK_coe).symm
      _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hdiv

/-! ### 4. Uniform exponential moment bounds (`exp_moment_orderedLaw_of_decay`) -/

section FiniteFieldExpMoment

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Logarithmic derivative of the tilted partition function with arbitrary base field `g`. -/
noncomputable def fieldTiltMean (J : V → V → ℝ) (g φ : V → ℝ) (u : ℝ) : ℝ :=
  gibbsMean J (fun v => g v + u * φ v) (linearSpin φ)

/-- Exponential moment `E_{J, g}[exp(u * linearSpin φ)]` with arbitrary base field `g`. -/
noncomputable def fieldExpMoment (J : V → V → ℝ) (g φ : V → ℝ) (u : ℝ) : ℝ :=
  gibbsMean J g fun σ => Real.exp (u * linearSpin φ σ)

theorem fieldExpMoment_pos (J : V → V → ℝ) (g φ : V → ℝ) (u : ℝ) :
    0 < fieldExpMoment J g φ u :=
  div_pos (Finset.sum_pos (fun σ _ => mul_pos (weight_pos _ _ σ) (Real.exp_pos _))
    Finset.univ_nonempty) (partitionFn_pos _ _)

omit [DecidableEq V] in
theorem weight_add_tilt (J : V → V → ℝ) (g φ : V → ℝ) (u : ℝ) (σ : V → Bool) :
    weight J (fun v => g v + u * φ v) σ =
      weight J g σ * Real.exp (u * linearSpin φ σ) := by
  rw [weight, weight, ← Real.exp_add]
  congr 1
  simp only [interaction, linearSpin, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  ring

theorem gibbsMean_add_tilt (J : V → V → ℝ) (g φ : V → ℝ) (u : ℝ) (F : (V → Bool) → ℝ) :
    gibbsMean J (fun v => g v + u * φ v) F =
      gibbsMean J g (fun σ => F σ * Real.exp (u * linearSpin φ σ)) / fieldExpMoment J g φ u := by
  have hZ := (partitionFn_pos J g).ne'
  unfold fieldExpMoment gibbsMean
  rw [div_div_div_cancel_right₀ hZ, partitionFn]
  simp only [weight_add_tilt]
  congr 1
  exact Finset.sum_congr rfl fun σ _ => by ring

theorem hasDerivAt_fieldExpMoment (J : V → V → ℝ) (g φ : V → ℝ) (u : ℝ) :
    HasDerivAt (fieldExpMoment J g φ) (fieldExpMoment J g φ u * fieldTiltMean J g φ u) u := by
  have hderiv : HasDerivAt (fieldExpMoment J g φ)
      (gibbsMean J g fun σ => linearSpin φ σ * Real.exp (u * linearSpin φ σ)) u := by
    unfold fieldExpMoment gibbsMean
    refine HasDerivAt.div_const (HasDerivAt.fun_sum fun σ _ => ?_) _
    have h : HasDerivAt (fun x : ℝ => Real.exp (x * linearSpin φ σ))
        (Real.exp (u * linearSpin φ σ) * (1 * linearSpin φ σ)) u :=
      ((hasDerivAt_id u).mul_const _).exp
    have hmul := h.const_mul (weight J g σ)
    refine hmul.congr_deriv ?_
    ring
  have hval : fieldExpMoment J g φ u * fieldTiltMean J g φ u =
      gibbsMean J g fun σ => linearSpin φ σ * Real.exp (u * linearSpin φ σ) := by
    rw [fieldTiltMean, gibbsMean_add_tilt]
    exact mul_div_cancel₀ _ (fieldExpMoment_pos J g φ u).ne'
  rwa [hval]

/-- Ding–Song–Sun + zero-field `tiltMean_le` bounds the tilted mean increment in ANY base field `g`! -/
theorem fieldTiltMean_sub_le (J : V → V → ℝ) (hJ : ∀ u v, J u v = J v u)
    (hJ' : ∀ u, J u u = 0) (hJ0 : ∀ u v, 0 ≤ J u v) (g φ : V → ℝ) (hφ : ∀ v, 0 ≤ φ v)
    {u : ℝ} (hu : 0 ≤ u) :
    fieldTiltMean J g φ u - fieldTiltMean J g φ 0 ≤ u * secondMoment J φ ∧
    fieldTiltMean J g φ 0 - fieldTiltMean J g φ (-u) ≤ u * secondMoment J φ := by
  have he : 0 ≤ u / 2 := div_nonneg hu zero_le_two
  have htle := tiltMean_le J hJ hJ' hJ0 φ hφ he
  have hstep : ∀ a : ℝ,
      fieldTiltMean J g φ (a + u / 2) - fieldTiltMean J g φ (a - u / 2) ≤
        u * secondMoment J φ := by
    intro a
    have hsum : fieldTiltMean J g φ (a + u / 2) - fieldTiltMean J g φ (a - u / 2) ≤
        2 * tiltMean J φ (u / 2) := by
      simp only [fieldTiltMean, tiltMean, gibbsMean_linearSpin, ← Finset.sum_sub_distrib,
        Finset.mul_sum]
      refine Finset.sum_le_sum fun v _ => ?_
      have hdss := dingSongSunComparison V J hJ hJ' hJ0
        (fun w => g w + a * φ w) (fun w => (u / 2) * φ w)
        (fun w => mul_nonneg he (hφ w)) v
      rw [spinMean_neg] at hdss
      have heq1 : (fun w => g w + a * φ w + u / 2 * φ w) =
          fun w => g w + (a + u / 2) * φ w := funext fun w => by ring
      have heq2 : (fun w => g w + a * φ w - u / 2 * φ w) =
          fun w => g w + (a - u / 2) * φ w := funext fun w => by ring
      rw [heq1, heq2] at hdss
      calc φ v * spinMean J (fun w => g w + (a + u / 2) * φ w) v -
            φ v * spinMean J (fun w => g w + (a - u / 2) * φ w) v
          = φ v * (spinMean J (fun w => g w + (a + u / 2) * φ w) v -
              spinMean J (fun w => g w + (a - u / 2) * φ w) v) := by ring
        _ ≤ φ v * (2 * spinMean J (fun w => (u / 2) * φ w) v) :=
            mul_le_mul_of_nonneg_left (by linarith) (hφ v)
        _ = 2 * (φ v * spinMean J (fun w => (u / 2) * φ w) v) := by ring
    linarith
  refine ⟨?_, ?_⟩
  · have h1 := hstep (u / 2)
    have e1 : u / 2 + u / 2 = u := add_halves u
    have e2 : u / 2 - u / 2 = 0 := sub_self _
    rwa [e1, e2] at h1
  · have h2 := hstep (-(u / 2))
    have e1 : -(u / 2) + u / 2 = 0 := neg_add_cancel _
    have e2 : -(u / 2) - u / 2 = -u := by ring
    rwa [e1, e2] at h2

/-- Sub-Gaussian exponential moment bound for `linearSpin φ` (`φ ≥ 0`) in ANY base field `g`
and for ALL real `a ∈ ℝ` (both positive and negative!). -/
theorem fieldExpMoment_le (J : V → V → ℝ) (hJ : ∀ u v, J u v = J v u)
    (hJ' : ∀ u, J u u = 0) (hJ0 : ∀ u v, 0 ≤ J u v) (g φ : V → ℝ) (hφ : ∀ v, 0 ≤ φ v)
    (a : ℝ) :
    fieldExpMoment J g φ a ≤
      Real.exp (a * gibbsMean J g (linearSpin φ) + a ^ 2 * secondMoment J φ / 2) := by
  set m₀ := gibbsMean J g (linearSpin φ)
  set c := secondMoment J φ
  have hm₀_eq : fieldTiltMean J g φ 0 = m₀ := by
    simp [fieldTiltMean, m₀]
  have hone : fieldExpMoment J g φ 0 = 1 := by
    simp [fieldExpMoment, gibbsMean_const]
  rcases le_total 0 a with ha | ha
  · have hderiv : ∀ x : ℝ, HasDerivAt
        (fun x => fieldExpMoment J g φ x * Real.exp (-(x * m₀ + x ^ 2 * c / 2)))
        (fieldExpMoment J g φ x * Real.exp (-(x * m₀ + x ^ 2 * c / 2)) *
          (fieldTiltMean J g φ x - m₀ - x * c)) x := by
      intro x
      have h1 : HasDerivAt (fun x : ℝ => -(x * m₀ + x ^ 2 * c / 2)) (-(m₀ + x * c)) x := by
        have hraw := (((hasDerivAt_id x).mul_const m₀).add
          (((hasDerivAt_pow 2 x).mul_const c).div_const 2)).neg
        refine hraw.congr_deriv ?_
        push_cast
        ring
      exact ((hasDerivAt_fieldExpMoment J g φ x).mul h1.exp).congr_deriv (by ring)
    have hanti : AntitoneOn
        (fun x => fieldExpMoment J g φ x * Real.exp (-(x * m₀ + x ^ 2 * c / 2))) (Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
        (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt) fun x hx => ?_
      rw [interior_Ici] at hx
      rw [(hderiv x).deriv]
      have hsub := (fieldTiltMean_sub_le J hJ hJ' hJ0 g φ hφ (le_of_lt hx)).1
      rw [hm₀_eq] at hsub
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (fieldExpMoment_pos J g φ x).le (Real.exp_pos _).le)
        (by linarith)
    have h := hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr ha) ha
    simp only [hone, zero_mul, zero_pow two_ne_zero, zero_div, add_zero, neg_zero,
      Real.exp_zero, one_mul] at h
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)] at h
    exact h
  · set u : ℝ := -a
    have hu : 0 ≤ u := neg_nonneg.mpr ha
    have hderiv : ∀ x : ℝ, HasDerivAt
        (fun x => fieldExpMoment J g φ (-x) * Real.exp (-((-x) * m₀ + x ^ 2 * c / 2)))
        (fieldExpMoment J g φ (-x) * Real.exp (-((-x) * m₀ + x ^ 2 * c / 2)) *
          (m₀ - fieldTiltMean J g φ (-x) - x * c)) x := by
      intro x
      have hf1 : HasDerivAt (fun x : ℝ => fieldExpMoment J g φ (-x))
          (-(fieldExpMoment J g φ (-x) * fieldTiltMean J g φ (-x))) x := by
        have hc1 := (hasDerivAt_fieldExpMoment J g φ (-x)).comp x (hasDerivAt_id x).neg
        exact hc1.congr_deriv (by ring)
      have hf2 : HasDerivAt (fun x : ℝ => -((-x) * m₀ + x ^ 2 * c / 2)) (m₀ - x * c) x := by
        have hraw := (((hasDerivAt_id x).neg.mul_const m₀).add
          (((hasDerivAt_pow 2 x).mul_const c).div_const 2)).neg
        refine hraw.congr_deriv ?_
        push_cast
        ring
      exact (hf1.mul hf2.exp).congr_deriv (by ring)
    have hanti : AntitoneOn
        (fun x => fieldExpMoment J g φ (-x) * Real.exp (-((-x) * m₀ + x ^ 2 * c / 2)))
        (Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
        (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt) fun x hx => ?_
      rw [interior_Ici] at hx
      rw [(hderiv x).deriv]
      have hsub := (fieldTiltMean_sub_le J hJ hJ' hJ0 g φ hφ (le_of_lt hx)).2
      rw [hm₀_eq] at hsub
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (fieldExpMoment_pos J g φ (-x)).le (Real.exp_pos _).le)
        (by linarith)
    have h := hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hu) hu
    simp only [neg_zero, hone, zero_mul, zero_pow two_ne_zero, zero_div, add_zero,
      Real.exp_zero, one_mul] at h
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)] at h
    have hu_neg : -u = a := neg_neg a
    have hu_sq : u ^ 2 = a ^ 2 := neg_sq a
    rwa [hu_neg, hu_sq] at h

/-- By Griffiths' second inequality, for `J ≥ 0`, `g ≥ 0`, and `φ ≥ 0`, the zero-field second moment
`secondMoment J φ` is bounded above by the second moment under field `g`. -/
theorem secondMoment_le_gibbsMean_sq (J : V → V → ℝ) (hJ0 : ∀ u v, 0 ≤ J u v)
    (g φ : V → ℝ) (hg : ∀ v, 0 ≤ g v) (hφ : ∀ v, 0 ≤ φ v) :
    secondMoment J φ ≤ gibbsMean J g (fun σ => linearSpin φ σ ^ 2) := by
  have hexpand : ∀ h : V → ℝ,
      gibbsMean J h (fun σ => linearSpin φ σ ^ 2) =
        ∑ u : V, ∑ v : V, φ u * φ v * gibbsMean J h (fun σ => spin (σ u) * spin (σ v)) := by
    intro h
    have hsq : (fun σ : V → Bool => linearSpin φ σ ^ 2) =
        fun σ => ∑ u : V, ∑ v : V, (φ u * φ v) * (spin (σ u) * spin (σ v)) := by
      funext σ
      unfold linearSpin
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
    rw [hsq, gibbsMean_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [gibbsMean_sum]
    exact Finset.sum_congr rfl fun v _ => gibbsMean_const_mul J h _ _
  unfold secondMoment
  rw [hexpand (fun _ => 0), hexpand g]
  refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
    mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hφ u) (hφ v))
  have hprod_eq : (fun σ : V → Bool => spin (σ u) * spin (σ v)) =
      spinProd (∑ i : Fin 2, Pi.single (![u, v] i) 1) := by
    funext σ
    simpa [Fin.prod_univ_two] using (prod_spin_eq_spinProd ![u, v] σ)
  rw [hprod_eq]
  exact gibbsMean_spinProd_mono J J hJ0 (fun _ _ => le_rfl) (fun _ => 0) g
    (fun _ => le_rfl) hg _

end FiniteFieldExpMoment

/-- Passing the finite-volume sub-Gaussian bound from `plusBoxLaw β (cube n) 0` to `plusState β`
for any nonnegative summable weight `d : Site → ℝ`. -/
theorem plusState_exp_spinSum_le {β : ℝ} (hβ : 0 ≤ β)
    (hplus : Tendsto (fun n : ℕ => plusBoxLaw β (cube n) 0) atTop (𝓝 (plusState β)))
    {d : Site → ℝ} (hd : Summable d) (hd0 : ∀ z : Site, 0 ≤ d z) (a : ℝ) :
    ∫ σ, Real.exp (a * spinSum d σ) ∂(plusState β : Measure (Site → Bool)) ≤
      Real.exp (a * (∫ σ, spinSum d σ ∂(plusState β : Measure (Site → Bool))) +
        a ^ 2 * (∫ σ, (spinSum d σ) ^ 2 ∂(plusState β : Measure (Site → Bool))) / 2) := by
  have hfinite : ∀ m : ℕ,
      ∫ σ, Real.exp (a * linearSum (cube m) d σ) ∂(plusState β : Measure (Site → Bool)) ≤
        Real.exp (a * (∫ σ, linearSum (cube m) d σ ∂(plusState β : Measure (Site → Bool))) +
          a ^ 2 * (∫ σ, (linearSum (cube m) d σ) ^ 2
            ∂(plusState β : Measure (Site → Bool))) / 2) := by
    intro m
    have hc_lin := continuous_linearSum (cube m) d
    have hlim_lhs := tendsto_integral_plusBoxLaw hplus
      (F := fun σ => Real.exp (a * linearSum (cube m) d σ))
      (Real.continuous_exp.comp (hc_lin.const_mul a))
    have hlim_m1 := tendsto_integral_plusBoxLaw hplus hc_lin
    have hlim_m2 := tendsto_integral_plusBoxLaw hplus (hc_lin.pow 2)
    have hlim_rhs : Tendsto (fun n : ℕ =>
        Real.exp (a * (∫ σ, linearSum (cube m) d σ
            ∂(plusBoxLaw β (cube n) 0 : Measure (Site → Bool))) +
          a ^ 2 * (∫ σ, (linearSum (cube m) d σ) ^ 2
            ∂(plusBoxLaw β (cube n) 0 : Measure (Site → Bool))) / 2))
        atTop
        (𝓝 (Real.exp (a * (∫ σ, linearSum (cube m) d σ
            ∂(plusState β : Measure (Site → Bool))) +
          a ^ 2 * (∫ σ, (linearSum (cube m) d σ) ^ 2
            ∂(plusState β : Measure (Site → Bool))) / 2))) :=
      (Real.continuous_exp.tendsto _).comp
        ((hlim_m1.const_mul a).add ((hlim_m2.const_mul (a ^ 2)).div_const 2))
    refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs ((eventually_ge_atTop m).mono fun n hmn => ?_)
    let J_n : cube n → cube n → ℝ := fun u v => coupling β u v
    let g_n : cube n → ℝ := fun v => boundaryField β (cube n) (fun _ => 1) v
    let φ_n : cube n → ℝ := fun v => if (v : Site) ∈ cube m then d v else 0
    have hφ_nn : ∀ v : cube n, 0 ≤ φ_n v := fun v => by
      dsimp [φ_n]
      split_ifs
      · exact hd0 v
      · exact le_rfl
    have hlin_eq : ∀ σ : cube n → Bool,
        linearSum (cube m) d (extend (cube n) σ) = linearSpin φ_n σ := by
      intro σ
      unfold linearSum linearSpin
      have hsub := cube_mono hmn
      symm
      calc ∑ v : cube n, φ_n v * spin (σ v)
          = ∑ v ∈ (cube n).attach,
              (if (v : Site) ∈ cube m then d v else 0) * spin (extend (cube n) σ v) := by
            rw [Finset.univ_eq_attach]
            refine Finset.sum_congr rfl fun v _ => ?_
            simp only [φ_n, extend, v.2, dite_true]
        _ = ∑ x ∈ cube n, (if x ∈ cube m then d x else 0) * spin (extend (cube n) σ x) :=
            Finset.sum_attach (cube n)
              (fun x => (if x ∈ cube m then d x else 0) * spin (extend (cube n) σ x))
        _ = ∑ x ∈ cube m, d x * spin (extend (cube n) σ x) := by
            rw [← Finset.sum_subset hsub]
            · exact Finset.sum_congr rfl fun x hx => by simp [hx]
            · intro x _ hxm; simp [hxm]
    simp only [integral_plusBoxLaw_eq]
    unfold boxExpect
    simp_rw [hlin_eq]
    have h1 := fieldExpMoment_le J_n (fun u v => coupling_symm β u v)
      (fun u => coupling_self β u) (fun u v => coupling_nonneg hβ u v) g_n φ_n hφ_nn a
    have h2 := secondMoment_le_gibbsMean_sq J_n (fun u v => coupling_nonneg hβ u v) g_n φ_n
      (fun v => boundaryField_one_nonneg hβ (cube n) v) hφ_nn
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    have ha2 : 0 ≤ a ^ 2 / 2 := by positivity
    nlinarith
  set B : ℝ := ∑' z : Site, |d z|
  set μ : Measure (Site → Bool) := (plusState β : Measure (Site → Bool))
  have hlim_exp : Tendsto (fun m : ℕ => ∫ σ, Real.exp (a * linearSum (cube m) d σ) ∂μ)
      atTop (𝓝 (∫ σ, Real.exp (a * spinSum d σ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => Real.exp (|a| * B))
      (fun m => (Real.continuous_exp.comp
        ((continuous_linearSum (cube m) d).const_mul a)).aestronglyMeasurable)
      (integrable_const _)
      (fun m => Eventually.of_forall fun σ => ?_)
      (Eventually.of_forall fun σ =>
        (Real.continuous_exp.tendsto _).comp ((tendsto_linearSum_cube hd σ).const_mul a))
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_linearSum_le (cube m) hd σ) (abs_nonneg a)
  have hlim_1 : Tendsto (fun m : ℕ => ∫ σ, linearSum (cube m) d σ ∂μ)
      atTop (𝓝 (∫ σ, spinSum d σ ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => B)
      (fun m => (continuous_linearSum (cube m) d).aestronglyMeasurable)
      (integrable_const _)
      (fun m => Eventually.of_forall fun σ =>
        (Real.norm_eq_abs _).trans_le (abs_linearSum_le (cube m) hd σ))
      (Eventually.of_forall fun σ => tendsto_linearSum_cube hd σ)
  have hlim_2 : Tendsto (fun m : ℕ => ∫ σ, (linearSum (cube m) d σ) ^ 2 ∂μ)
      atTop (𝓝 (∫ σ, (spinSum d σ) ^ 2 ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => B ^ 2)
      (fun m => ((continuous_linearSum (cube m) d).pow 2).aestronglyMeasurable)
      (integrable_const _)
      (fun m => Eventually.of_forall fun σ => ?_)
      (Eventually.of_forall fun σ => (tendsto_linearSum_cube hd σ).pow 2)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_linearSum_le (cube m) hd σ) 2
  have hlim_rhs : Tendsto (fun m : ℕ =>
      Real.exp (a * (∫ σ, linearSum (cube m) d σ ∂μ) +
        a ^ 2 * (∫ σ, (linearSum (cube m) d σ) ^ 2 ∂μ) / 2))
      atTop
      (𝓝 (Real.exp (a * (∫ σ, spinSum d σ ∂μ) +
        a ^ 2 * (∫ σ, (spinSum d σ) ^ 2 ∂μ) / 2))) :=
    (Real.continuous_exp.tendsto _).comp
      ((hlim_1.const_mul a).add ((hlim_2.const_mul (a ^ 2)).div_const 2))
  exact le_of_tendsto_of_tendsto' hlim_exp hlim_rhs hfinite

/-- **Theorem 4 (`exp_moment_orderedLaw_of_decay`):**
Uniform sub-Gaussian exponential moment bounds `∫ exp(a T(f)) ∂(orderedLaw β) ≤ exp(C_f (|a| + a²))`
for every `f : 𝓢(Space, ℝ)` and all `a ∈ ℝ`. -/
theorem exp_moment_orderedLaw_of_decay {Δ E δ M c_dec C_dec : ℝ}
    (h : Stage1PublishedInputs Δ E δ)
    (hc_dec : 0 < c_dec) (hC_dec : 0 < C_dec)
    (hmag_lim : Tendsto (fun β : ℝ => spontMag β * spinNorm (lengthScale β : ℝ))
      (𝓝[>] criticalCoupling) (𝓝 M))
    (hdecay : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, ∀ x y : Site,
      0 ≤ truncPair β x y ∧
      (supDist x y ≤ lengthScale β →
        truncPair β x y ≤ C_dec * criticalA (max (supDist x y) 1)) ∧
      (lengthScale β ≤ supDist x y →
        truncPair β x y ≤
          C_dec * criticalA (lengthScale β) *
            Real.exp (-(c_dec * (supDist x y : ℝ) / (lengthScale β : ℝ)))))
    (f : 𝓢(Space, ℝ)) :
    ∃ C_f : ℝ, 0 ≤ C_f ∧ ∀ a : ℝ, ∀ᶠ β in 𝓝[>] criticalCoupling,
      Integrable (fun T : TemperedField => Real.exp (a * T f))
        (orderedLaw β : Measure TemperedField) ∧
      ∫ T : TemperedField, Real.exp (a * T f) ∂(orderedLaw β : Measure TemperedField) ≤
        Real.exp (C_f * (|a| + a ^ 2)) := by
  obtain ⟨C_sm, hC_sm, hmom⟩ := exists_smear_moments_le h hc_dec hC_dec hmag_lim hdecay
  let N_f : ℝ := decaySeminorm f
  have hN_f : 0 ≤ N_f := apply_nonneg _ _
  let C_half : ℝ := max (C_sm * N_f) ((C_sm ^ 2 * N_f ^ 2) / 2)
  let C_f : ℝ := 4 * C_half
  have hC_half : 0 ≤ C_half := le_trans (mul_nonneg hC_sm.le hN_f) (le_max_left _ _)
  refine ⟨C_f, by dsimp [C_f]; positivity, fun a => ?_⟩
  have hR_top := tendsto_lengthScale_atTop h
  filter_upwards [self_mem_nhdsWithin,
    hR_top.eventually (eventually_ge_atTop (1 : ℝ)),
    h.upstream.plus_state_exists, hmom] with β hβ_gt hR hplus hmom_β
  have hβ0 : 0 ≤ β := criticalCoupling_nonneg.trans (le_of_lt hβ_gt)
  set R : ℝ := (lengthScale β : ℝ)
  set s : ℝ := criticalScale R
  have hs_pos : 0 < s := criticalScale_pos h.critical hR
  have hcont_exp : Continuous fun T : TemperedField => Real.exp (a * T f) :=
    Real.continuous_exp.comp ((continuous_eval f).const_mul a)
  have hint_cfg : Integrable (fun σ : Site → Bool => Real.exp (a * blockField s R σ f))
      (plusState β : Measure (Site → Bool)) :=
    integrable_of_continuous_config
      (F := fun σ : Site → Bool => Real.exp (a * blockField s R σ f))
      (hcont_exp.comp (continuous_blockField s hR)) _
  have hint_ord : Integrable (fun T : TemperedField => Real.exp (a * T f))
      (orderedLaw β : Measure TemperedField) := by
    unfold orderedLaw
    rw [ProbabilityMeasure.toMeasure_map]
    exact (integrable_map_measure hcont_exp.aestronglyMeasurable
      (measurable_blockField s hR).aemeasurable).mpr hint_cfg
  refine ⟨hint_ord, ?_⟩
  let d_pos : Site → ℝ := fun z => s⁻¹ * max (f (scaled R z)) 0
  let d_neg : Site → ℝ := fun z => s⁻¹ * max (-f (scaled R z)) 0
  have hd_pos_nn : ∀ z : Site, 0 ≤ d_pos z := fun z =>
    mul_nonneg (inv_pos.mpr hs_pos).le (le_max_right _ _)
  have hd_neg_nn : ∀ z : Site, 0 ≤ d_neg z := fun z =>
    mul_nonneg (inv_pos.mpr hs_pos).le (le_max_right _ _)
  have hd_pos_sm : IsRescaledSmear R N_f 0 d_pos := fun z => by
    rw [abs_of_nonneg (hd_pos_nn z), sub_zero]
    have h1 : max (f (scaled R z)) 0 ≤ N_f * decayWeight (scaled R z) :=
      max_le ((le_abs_self _).trans (abs_le_decaySeminorm f (scaled R z)))
        (mul_nonneg hN_f (decayWeight_pos _).le)
    calc s⁻¹ * max (f (scaled R z)) 0
        ≤ s⁻¹ * (N_f * decayWeight (scaled R z)) :=
          mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hs_pos).le
      _ = N_f * s⁻¹ * decayWeight (scaled R z) := by ring
  have hd_neg_sm : IsRescaledSmear R N_f 0 d_neg := fun z => by
    rw [abs_of_nonneg (hd_neg_nn z), sub_zero]
    have h1 : max (-f (scaled R z)) 0 ≤ N_f * decayWeight (scaled R z) :=
      max_le ((neg_le_abs _).trans (abs_le_decaySeminorm f (scaled R z)))
        (mul_nonneg hN_f (decayWeight_pos _).le)
    calc s⁻¹ * max (-f (scaled R z)) 0
        ≤ s⁻¹ * (N_f * decayWeight (scaled R z)) :=
          mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hs_pos).le
      _ = N_f * s⁻¹ * decayWeight (scaled R z) := by ring
  have hd_pos_sum := hd_pos_sm.summable hR
  have hd_neg_sum := hd_neg_sm.summable hR
  have hsplit_bf : ∀ σ : Site → Bool,
      blockField s R σ f = spinSum d_pos σ - spinSum d_neg σ := fun σ => by
    rw [blockField_apply s hR σ f, ← tsum_mul_left, spinSum, spinSum,
      ← (summable_mul_spin hd_pos_sum σ).tsum_sub (summable_mul_spin hd_neg_sum σ)]
    refine tsum_congr fun z => ?_
    dsimp [d_pos, d_neg]
    rcases le_total 0 (f (scaled R z)) with hfz | hfz
    · rw [max_eq_left hfz, max_eq_right (by linarith)]; ring
    · rw [max_eq_right hfz, max_eq_left (by linarith)]; ring
  have hsubg : ∀ (d : Site → ℝ), Summable d → (∀ z, 0 ≤ d z) → IsRescaledSmear R N_f 0 d →
      ∀ b : ℝ, ∫ σ, Real.exp (b * spinSum d σ) ∂(plusState β : Measure (Site → Bool)) ≤
        Real.exp (C_half * (|b| + b ^ 2)) := by
    intro d hd_s hd_0 hd_sm b
    have hexp1 := plusState_exp_spinSum_le hβ0 hplus hd_s hd_0 b
    obtain ⟨hm1, hm2, _⟩ := hmom_β N_f 0 d hN_f hd_sm
    have hb_m1 : b * (∫ σ, spinSum d σ ∂(plusState β : Measure (Site → Bool))) ≤
        C_half * |b| := by
      calc b * (∫ σ, spinSum d σ ∂(plusState β : Measure (Site → Bool)))
          ≤ |b * (∫ σ, spinSum d σ ∂(plusState β : Measure (Site → Bool)))| := le_abs_self _
        _ = |∫ σ, spinSum d σ ∂(plusState β : Measure (Site → Bool))| * |b| := by
            rw [abs_mul, mul_comm]
        _ ≤ C_half * |b| :=
            mul_le_mul (hm1.trans (le_max_left _ _)) le_rfl (abs_nonneg b) hC_half
    have hb_m2 : b ^ 2 * (∫ σ, (spinSum d σ) ^ 2 ∂(plusState β : Measure (Site → Bool))) / 2 ≤
        C_half * b ^ 2 := by
      calc b ^ 2 * (∫ σ, (spinSum d σ) ^ 2 ∂(plusState β : Measure (Site → Bool))) / 2
          ≤ b ^ 2 * (C_sm ^ 2 * N_f ^ 2) / 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm2 (sq_nonneg b)) zero_le_two
        _ = ((C_sm ^ 2 * N_f ^ 2) / 2) * b ^ 2 := by ring
        _ ≤ C_half * b ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg b)
    exact hexp1.trans (Real.exp_le_exp.mpr (by linarith))
  unfold orderedLaw
  rw [ProbabilityMeasure.toMeasure_map,
    integral_map (measurable_blockField s hR).aemeasurable hcont_exp.aestronglyMeasurable]
  have hpt : ∀ σ : Site → Bool,
      Real.exp (a * blockField s R σ f) ≤
        (1 / 2 : ℝ) * (Real.exp ((2 * a) * spinSum d_pos σ) +
          Real.exp (((-2 * a) * spinSum d_neg σ))) := by
    intro σ
    rw [hsplit_bf σ]
    set u : ℝ := a * spinSum d_pos σ
    set v : ℝ := (-a) * spinSum d_neg σ
    have huv : a * (spinSum d_pos σ - spinSum d_neg σ) = u + v := by dsimp [u, v]; ring
    have h2u : (2 * a) * spinSum d_pos σ = 2 * u := by dsimp [u]; ring
    have h2v : (-2 * a) * spinSum d_neg σ = 2 * v := by dsimp [v]; ring
    rw [huv, h2u, h2v]
    have hsq : 0 ≤ (Real.exp u - Real.exp v) ^ 2 := sq_nonneg _
    have he1 : Real.exp (2 * u) = Real.exp u ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have he2 : Real.exp (2 * v) = Real.exp v ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have he3 : Real.exp (u + v) = Real.exp u * Real.exp v := Real.exp_add u v
    rw [he1, he2, he3]
    linarith
  have hi_pos := integrable_of_continuous_config
    (F := fun σ : Site → Bool => Real.exp ((2 * a) * spinSum d_pos σ))
    (Real.continuous_exp.comp ((continuous_spinSum hd_pos_sum).const_mul (2 * a)))
    (plusState β : Measure (Site → Bool))
  have hi_neg := integrable_of_continuous_config
    (F := fun σ : Site → Bool => Real.exp ((-2 * a) * spinSum d_neg σ))
    (Real.continuous_exp.comp ((continuous_spinSum hd_neg_sum).const_mul (-2 * a)))
    (plusState β : Measure (Site → Bool))
  have hb_pos := hsubg d_pos hd_pos_sum hd_pos_nn hd_pos_sm (2 * a)
  have hb_neg := hsubg d_neg hd_neg_sum hd_neg_nn hd_neg_sm (-2 * a)
  have hexp_le1 : C_half * (|2 * a| + (2 * a) ^ 2) ≤ C_f * (|a| + a ^ 2) := by
    have h2a : |2 * a| = 2 * |a| := by rw [abs_mul, abs_of_pos two_pos]
    rw [h2a]
    dsimp [C_f]
    nlinarith [abs_nonneg a, sq_nonneg a, hC_half]
  have hexp_le2 : C_half * (|-2 * a| + (-2 * a) ^ 2) ≤ C_f * (|a| + a ^ 2) := by
    have h2a : |-2 * a| = 2 * |a| := by
      rw [show -2 * a = -(2 * a) by ring, abs_neg, abs_mul, abs_of_pos two_pos]
    rw [h2a]
    dsimp [C_f]
    nlinarith [abs_nonneg a, sq_nonneg a, hC_half]
  calc ∫ σ, Real.exp (a * blockField s R σ f) ∂(plusState β : Measure (Site → Bool))
      ≤ ∫ σ, (1 / 2 : ℝ) * (Real.exp ((2 * a) * spinSum d_pos σ) +
          Real.exp (((-2 * a) * spinSum d_neg σ))) ∂(plusState β : Measure (Site → Bool)) :=
        integral_mono hint_cfg ((hi_pos.add hi_neg).const_mul (1 / 2 : ℝ)) hpt
    _ = (1 / 2 : ℝ) *
          ((∫ σ, Real.exp ((2 * a) * spinSum d_pos σ) ∂(plusState β : Measure (Site → Bool))) +
           (∫ σ, Real.exp ((-2 * a) * spinSum d_neg σ) ∂(plusState β : Measure (Site → Bool)))) := by
        rw [integral_const_mul, integral_add hi_pos hi_neg]
    _ ≤ (1 / 2 : ℝ) * (Real.exp (C_f * (|a| + a ^ 2)) + Real.exp (C_f * (|a| + a ^ 2))) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (hb_pos.trans (Real.exp_le_exp.mpr hexp_le1))
            (hb_neg.trans (Real.exp_le_exp.mpr hexp_le2)))
          (by norm_num)
    _ = Real.exp (C_f * (|a| + a ^ 2)) := by ring

/-! ### 5. Reflection symmetry and reflection positivity (`reflection_positive_orderedLaw`) -/

/-- Lattice reflection `z₀ ↦ -z₀` through the `z₀ = 0` plane. -/
def mirror (z : Site) : Site := fun i => if i = 0 then -z i else z i

theorem mirror_mirror (z : Site) : mirror (mirror z) = z := by
  funext i
  simp only [mirror]
  split_ifs <;> simp

theorem mirror_involutive : Function.Involutive mirror := mirror_mirror

theorem continuous_mirror_config : Continuous fun (σ : Site → Bool) z => σ (mirror z) :=
  continuous_pi fun z => continuous_apply (mirror z)

theorem mirror_mem_cube {z : Site} {n : ℕ} : mirror z ∈ cube n ↔ z ∈ cube n := by
  rw [mem_cube_iff_abs, mem_cube_iff_abs]
  refine forall_congr' fun i => ?_
  simp only [mirror]
  split_ifs <;> simp [abs_neg]

theorem adjacent_mirror (u v : Site) : Adjacent (mirror u) (mirror v) ↔ Adjacent u v := by
  have h : ∀ i : Fin 3, |mirror u i - mirror v i| = |u i - v i| := fun i => by
    simp only [mirror]
    split_ifs
    · rw [neg_sub_neg, abs_sub_comm]
    · rfl
  simp only [Adjacent, h]

theorem coupling_mirror (β : ℝ) (u v : Site) :
    coupling β (mirror u) (mirror v) = coupling β u v := by
  simp only [coupling, adjacent_mirror]

theorem mem_neighbours_iff {v u : Site} : u ∈ neighbours v ↔ Adjacent v u := by
  simp only [neighbours, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
    and_iff_right_iff_imp]
  intro hadj i
  have hle : |v i - u i| ≤ 1 := by
    have hs : |v i - u i| ≤ ∑ j : Fin 3, |v j - u j| :=
      Finset.single_le_sum (f := fun j : Fin 3 => |v j - u j|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have hsum : ∑ j : Fin 3, |v j - u j| = 1 := hadj
    omega
  have := abs_le.mp hle
  omega

theorem boundaryField_mirror (β : ℝ) (n : ℕ) (v : Site) :
    boundaryField β (cube n) (fun _ => 1) (mirror v) =
      boundaryField β (cube n) (fun _ => 1) v := by
  unfold boundaryField
  congr 1
  refine Finset.sum_nbij' mirror mirror (fun u hu => ?_) (fun u hu => ?_)
    (fun u _ => mirror_mirror u) (fun u _ => mirror_mirror u) (fun _ _ => rfl)
  · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hu
    have hadj : Adjacent v (mirror u) := by
      have := (adjacent_mirror (mirror v) u).mpr (mem_neighbours_iff.mp h1)
      rwa [mirror_mirror v] at this
    exact Finset.mem_sdiff.mpr ⟨mem_neighbours_iff.mpr hadj, fun hc => h2 (mirror_mem_cube.mp hc)⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hu
    exact Finset.mem_sdiff.mpr ⟨mem_neighbours_iff.mpr ((adjacent_mirror v u).mpr
      (mem_neighbours_iff.mp h1)), fun hc => h2 (mirror_mem_cube.mp hc)⟩

theorem scaled_mirror (R : ℝ) (z : Site) :
    scaled R (mirror z) = timeReflection (scaled R z) := by
  ext i
  rw [timeReflection_coord]
  simp only [scaled, mirror]
  split_ifs
  · push_cast; ring
  · rfl

theorem blockField_mirror (s : ℝ) {R : ℝ} (hR : 1 ≤ R) (σ : Site → Bool) :
    blockField s R (fun z => σ (mirror z)) = pullField timeReflection (blockField s R σ) := by
  refine field_ext fun f => ?_
  rw [pullField_apply, blockField_apply s hR, blockField_apply s hR,
    ← mirror_involutive.toPerm.tsum_eq fun z => f (scaled R z) * spin (σ (mirror z))]
  congr 1
  refine tsum_congr fun z => ?_
  change f (scaled R (mirror z)) * spin (σ (mirror (mirror z))) = _
  rw [mirror_mirror, scaled_mirror, pullTest_apply]

/-- Reflection involution `z₀ ↦ -z₀` restricted to `cube n`. -/
def boxMirror (n : ℕ) (v : cube n) : cube n := ⟨mirror v, mirror_mem_cube.mpr v.2⟩

theorem boxMirror_involutive (n : ℕ) : Function.Involutive (boxMirror n) :=
  fun v => Subtype.ext (mirror_mirror v.1)

theorem extend_boxMirror (n : ℕ) (σ : cube n → Bool) :
    extend (cube n) (fun v => σ (boxMirror n v)) = fun z => extend (cube n) σ (mirror z) := by
  funext z
  by_cases hz : z ∈ cube n
  · have hz' : mirror z ∈ cube n := mirror_mem_cube.mpr hz
    simp only [extend, hz, hz', dite_true, boxMirror]
  · have hz' : mirror z ∉ cube n := fun h => hz (mirror_mem_cube.mp h)
    simp only [extend, hz, hz', dite_false]

theorem weight_plusBox_boxMirror (β : ℝ) (n : ℕ) (σ : cube n → Bool) :
    weight (fun u v : cube n => coupling β u v)
      (fun v : cube n => boundaryField β (cube n) (fun _ => 1) v)
      (fun v => σ (boxMirror n v)) =
    weight (fun u v : cube n => coupling β u v)
      (fun v : cube n => boundaryField β (cube n) (fun _ => 1) v) σ := by
  let e : cube n ≃ cube n := (boxMirror_involutive n).toPerm
  have hsum : ∀ φ : cube n → ℝ, (∑ v : cube n, φ (boxMirror n v)) = ∑ v : cube n, φ v :=
    fun φ => Equiv.sum_comp e φ
  have hquad :
      (∑ u : cube n, ∑ v : cube n,
        coupling β u v * (spin (σ (boxMirror n u)) * spin (σ (boxMirror n v)))) =
      ∑ u : cube n, ∑ v : cube n, coupling β u v * (spin (σ u) * spin (σ v)) := by
    calc _ = ∑ u : cube n, ∑ v : cube n,
          coupling β (boxMirror n u) (boxMirror n v) *
            (spin (σ (boxMirror n u)) * spin (σ (boxMirror n v))) := by
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
            change coupling β u v * _ = coupling β (mirror u) (mirror v) * _
            rw [coupling_mirror]
      _ = ∑ u : cube n, ∑ v : cube n,
          coupling β (boxMirror n u) v * (spin (σ (boxMirror n u)) * spin (σ v)) :=
          Finset.sum_congr rfl fun u _ =>
            hsum fun v => coupling β (boxMirror n u) v * (spin (σ (boxMirror n u)) * spin (σ v))
      _ = _ := hsum fun u => ∑ v : cube n, coupling β u v * (spin (σ u) * spin (σ v))
  have hlin :
      (∑ u : cube n, boundaryField β (cube n) (fun _ => 1) u * spin (σ (boxMirror n u))) =
      ∑ u : cube n, boundaryField β (cube n) (fun _ => 1) u * spin (σ u) := by
    calc _ = ∑ u : cube n,
          boundaryField β (cube n) (fun _ => 1) (boxMirror n u) * spin (σ (boxMirror n u)) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            change boundaryField β (cube n) (fun _ => 1) u * _ =
              boundaryField β (cube n) (fun _ => 1) (mirror u) * _
            rw [boundaryField_mirror]
      _ = _ := hsum fun u => boundaryField β (cube n) (fun _ => 1) u * spin (σ u)
  unfold weight interaction
  rw [hquad, hlin]

/-- Reflection invariance of `plusState β` under `mirror` (`z₀ ↦ -z₀`). -/
theorem plusState_mirror_integral_eq {β : ℝ}
    (hplus : Tendsto (fun n : ℕ => plusBoxLaw β (cube n) 0) atTop (𝓝 (plusState β)))
    {F : (Site → Bool) → ℝ} (hF : Continuous F) :
    (∫ σ, F (fun z => σ (mirror z)) ∂(plusState β : Measure (Site → Bool))) =
      ∫ σ, F σ ∂(plusState β : Measure (Site → Bool)) := by
  have h1 := tendsto_integral_plusBoxLaw hplus (hF.comp continuous_mirror_config)
  have h2 := tendsto_integral_plusBoxLaw hplus hF
  refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
  rw [integral_plusBoxLaw_eq, integral_plusBoxLaw_eq]
  unfold boxExpect gibbsMean
  congr 1
  let R_cfg : (cube n → Bool) → (cube n → Bool) := fun σ v => σ (boxMirror n v)
  have hR_inv : Function.Involutive R_cfg := fun σ => funext fun v =>
    congrArg σ (boxMirror_involutive n v)
  rw [← Equiv.sum_comp hR_inv.toPerm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  change weight _ _ (fun v => σ (boxMirror n v)) *
      F (extend (cube n) (fun v => σ (boxMirror n v))) = _
  rw [weight_plusBox_boxMirror, extend_boxMirror]
  rfl

/-- Positive-time sites and zero-time sites inside `cube n`. -/
abbrev PosCube (n : ℕ) := {v : cube n // 0 < (v : Site) 0}
abbrev ZeroCube (n : ℕ) := {v : cube n // (v : Site) 0 = 0}

/-- Bijection splitting a configuration on `cube n` into its `z₀ = 0`, `z₀ > 0`, and
mirror-reflected `z₀ < 0` restrictions. -/
def splitCubeConfig (n : ℕ) :
    (cube n → Bool) ≃ (ZeroCube n → Bool) × (PosCube n → Bool) × (PosCube n → Bool) where
  toFun σ := (fun s => σ s.1, fun u => σ u.1, fun u => σ (boxMirror n u.1))
  invFun p v :=
    if hpos : 0 < (v : Site) 0 then p.2.1 ⟨v, hpos⟩
    else if hzero : (v : Site) 0 = 0 then p.1 ⟨v, hzero⟩
    else p.2.2 ⟨boxMirror n v, by
      change 0 < mirror v.1 0
      simp only [mirror, ite_true]
      omega⟩
  left_inv σ := by
    funext v
    dsimp only
    split_ifs with hpos hzero
    · rfl
    · rfl
    · exact congrArg σ (boxMirror_involutive n v)
  right_inv := by
    rintro ⟨η, τ₁, τ₂⟩
    refine Prod.ext (funext fun s => ?_) (Prod.ext (funext fun u => ?_) (funext fun u => ?_))
    · dsimp only
      simp [s.2]
    · dsimp only
      simp [u.2]
    · dsimp only
      have hval : (boxMirror n u.1 : Site) 0 = -(u.1 : Site) 0 := by
        change mirror u.1.1 0 = _
        simp [mirror]
      have hnp : ¬ 0 < (boxMirror n u.1 : Site) 0 := by have := u.2; omega
      have hnz : ¬ (boxMirror n u.1 : Site) 0 = 0 := by have := u.2; omega
      simp only [hnp, dite_false, hnz]
      exact congrArg τ₂ (Subtype.ext (boxMirror_involutive n u.1))

theorem splitCubeConfig_symm_zero (n : ℕ) (η : ZeroCube n → Bool) (τ₁ τ₂ : PosCube n → Bool)
    (s : ZeroCube n) : ((splitCubeConfig n).symm (η, τ₁, τ₂)) s.1 = η s :=
  congrFun (congrArg Prod.fst ((splitCubeConfig n).apply_symm_apply (η, τ₁, τ₂))) s

theorem splitCubeConfig_symm_pos (n : ℕ) (η : ZeroCube n → Bool) (τ₁ τ₂ : PosCube n → Bool)
    (u : PosCube n) : ((splitCubeConfig n).symm (η, τ₁, τ₂)) u.1 = τ₁ u :=
  congrFun (congrArg (fun p => p.2.1) ((splitCubeConfig n).apply_symm_apply (η, τ₁, τ₂))) u

theorem splitCubeConfig_symm_neg (n : ℕ) (η : ZeroCube n → Bool) (τ₁ τ₂ : PosCube n → Bool)
    (u : PosCube n) : ((splitCubeConfig n).symm (η, τ₁, τ₂)) (boxMirror n u.1) = τ₂ u :=
  congrFun (congrArg (fun p => p.2.2) ((splitCubeConfig n).apply_symm_apply (η, τ₁, τ₂))) u

/-- Factorization of `interaction` on `cube n` into `z₀ = 0` plane + symmetric `z₀ > 0` and
`z₀ < 0` half-space terms. -/
private theorem interaction_splitCubeConfig (β : ℝ) (n : ℕ)
    (η : ZeroCube n → Bool) (τ₁ τ₂ : PosCube n → Bool) :
    let J : cube n → cube n → ℝ := fun u v => coupling β u v
    let g : cube n → ℝ := fun v => boundaryField β (cube n) (fun _ => 1) v
    let H₀ : ℝ :=
      (1 / 2 : ℝ) * ∑ s₁ : ZeroCube n, ∑ s₂ : ZeroCube n,
        J s₁.1 s₂.1 * (spin (η s₁) * spin (η s₂)) +
      ∑ s : ZeroCube n, g s.1 * spin (η s)
    let H_half : (PosCube n → Bool) → ℝ := fun τ =>
      (1 / 2 : ℝ) * ∑ u₁ : PosCube n, ∑ u₂ : PosCube n,
        J u₁.1 u₂.1 * (spin (τ u₁) * spin (τ u₂)) +
      ∑ u : PosCube n, ∑ s : ZeroCube n,
        J u.1 s.1 * (spin (τ u) * spin (η s)) +
      ∑ u : PosCube n, g u.1 * spin (τ u)
    interaction J g ((splitCubeConfig n).symm (η, τ₁, τ₂)) =
      H₀ + H_half τ₁ + H_half τ₂ := by
  intro J g H₀ H_half
  set σ := (splitCubeConfig n).symm (η, τ₁, τ₂)
  have hσ_zero : ∀ s : ZeroCube n, σ s.1 = η s := splitCubeConfig_symm_zero n η τ₁ τ₂
  have hσ_pos : ∀ u : PosCube n, σ u.1 = τ₁ u := splitCubeConfig_symm_pos n η τ₁ τ₂
  have hσ_neg : ∀ u : PosCube n, σ (boxMirror n u.1) = τ₂ u := splitCubeConfig_symm_neg n η τ₁ τ₂
  -- Partition `univ : Finset (cube n)` into `P`, `Z`, and `N = P.map boxMirror`.
  let P : Finset (cube n) := Finset.univ.filter fun v => 0 < (v : Site) 0
  let Z : Finset (cube n) := Finset.univ.filter fun v => (v : Site) 0 = 0
  let N : Finset (cube n) := Finset.univ.filter fun v => (v : Site) 0 < 0
  have hPZ : Disjoint P Z := Finset.disjoint_filter.mpr fun _ h1 h2 => by omega
  have hPN : Disjoint P N := Finset.disjoint_filter.mpr fun _ h1 h2 => by omega
  have hZN : Disjoint Z N := Finset.disjoint_filter.mpr fun _ h1 h2 => by omega
  have huniv : (Finset.univ : Finset (cube n)) = (P ∪ Z) ∪ N := by
    ext v
    simp only [P, Z, N, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, true_iff]
    omega
  have hsum3 : ∀ φ : cube n → ℝ,
      ∑ v : cube n, φ v = (∑ v ∈ P, φ v) + (∑ v ∈ Z, φ v) + (∑ v ∈ N, φ v) := fun φ => by
    conv_lhs => rw [huniv]
    rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hPN, hZN⟩), Finset.sum_union hPZ]
  have hN_sum : ∀ φ : cube n → ℝ, (∑ v ∈ N, φ v) = ∑ u ∈ P, φ (boxMirror n u) := fun φ => by
    refine Finset.sum_nbij' (boxMirror n) (boxMirror n)
      (fun v hv => ?_) (fun u hu => ?_)
      (fun v _ => boxMirror_involutive n v) (fun u _ => boxMirror_involutive n u)
      (fun v _ => by rw [boxMirror_involutive n v])
    · have hv' : (v : Site) 0 < 0 := (Finset.mem_filter.mp hv).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change 0 < mirror v.1 0
      simp only [mirror, ite_true]; omega
    · have hu' : 0 < (u : Site) 0 := (Finset.mem_filter.mp hu).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change mirror u.1 0 < 0
      simp only [mirror, ite_true]; omega
  -- Cross couplings between `P` (`z₀ > 0`) and `N` (`z₀ < 0`) vanish!
  have hJ_PN : ∀ u ∈ P, ∀ w ∈ N, J u w = 0 ∧ J w u = 0 := by
    intro u hu w hw
    have hu0 : 0 < (u : Site) 0 := (Finset.mem_filter.mp hu).2
    have hw0 : (w : Site) 0 < 0 := (Finset.mem_filter.mp hw).2
    have hnot : ¬ Adjacent u.1 w.1 := by
      intro hadj
      have h0 : |(u : Site) 0 - (w : Site) 0| ≤ ∑ i : Fin 3, |(u : Site) i - (w : Site) i| :=
        Finset.single_le_sum (f := fun i : Fin 3 => |(u : Site) i - (w : Site) i|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ 0)
      have h1 : ∑ i : Fin 3, |(u : Site) i - (w : Site) i| = 1 := hadj
      rw [h1, abs_le] at h0
      omega
    have hjuw : J u w = 0 := by simp [J, coupling, hnot]
    exact ⟨hjuw, (coupling_symm β w.1 u.1).trans hjuw⟩
  have hZ_fix : ∀ s ∈ Z, boxMirror n s = s := by
    intro s hs
    have hs0 : (s : Site) 0 = 0 := (Finset.mem_filter.mp hs).2
    apply Subtype.ext
    funext i
    change mirror s.1 i = s.1 i
    simp only [mirror]
    split_ifs with hi
    · rw [hi, hs0, neg_zero]
    · rfl
  -- Convert subtype sums over `PosCube n` and `ZeroCube n` to filtered sums over `P` and `Z`.
  have hP_coe : ∀ f : cube n → ℝ, (∑ u : PosCube n, f u.1) = ∑ v ∈ P, f v := fun f =>
    Finset.sum_bij (fun (u : PosCube n) _ => u.1)
      (fun u _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun v hv => ⟨⟨v, (Finset.mem_filter.mp hv).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  have hZ_coe : ∀ f : cube n → ℝ, (∑ s : ZeroCube n, f s.1) = ∑ v ∈ Z, f v := fun f =>
    Finset.sum_bij (fun (s : ZeroCube n) _ => s.1)
      (fun s _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun v hv => ⟨⟨v, (Finset.mem_filter.mp hv).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  -- Rewrite `H₀`, `H_half τ₁`, `H_half τ₂` in terms of `σ` and `P, Z, N`!
  have hH0_eq : H₀ = (1 / 2 : ℝ) * ∑ s₁ ∈ Z, ∑ s₂ ∈ Z, J s₁ s₂ * (spin (σ s₁) * spin (σ s₂)) +
      ∑ s ∈ Z, g s * spin (σ s) := by
    dsimp [H₀]
    simp_rw [← hσ_zero]
    refine congrArg₂ (· + ·) (congrArg ((1 / 2 : ℝ) * ·) ?_) (hZ_coe fun s => g s * spin (σ s))
    rw [← hZ_coe (fun s₁ => ∑ s₂ ∈ Z, J s₁ s₂ * (spin (σ s₁) * spin (σ s₂)))]
    exact Finset.sum_congr rfl fun s₁ _ =>
      hZ_coe fun s₂ => J s₁.1 s₂ * (spin (σ s₁.1) * spin (σ s₂))
  have hH1_eq : H_half τ₁ =
      (1 / 2 : ℝ) * ∑ u₁ ∈ P, ∑ u₂ ∈ P, J u₁ u₂ * (spin (σ u₁) * spin (σ u₂)) +
      ∑ u ∈ P, ∑ s ∈ Z, J u s * (spin (σ u) * spin (σ s)) +
      ∑ u ∈ P, g u * spin (σ u) := by
    dsimp [H_half]
    simp_rw [← hσ_pos, ← hσ_zero]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg ((1 / 2 : ℝ) * ·) ?_) ?_)
      (hP_coe fun u => g u * spin (σ u))
    · rw [← hP_coe (fun u₁ => ∑ u₂ ∈ P, J u₁ u₂ * (spin (σ u₁) * spin (σ u₂)))]
      exact Finset.sum_congr rfl fun u₁ _ =>
        hP_coe fun u₂ => J u₁.1 u₂ * (spin (σ u₁.1) * spin (σ u₂))
    · rw [← hP_coe (fun u => ∑ s ∈ Z, J u s * (spin (σ u) * spin (σ s)))]
      exact Finset.sum_congr rfl fun u _ =>
        hZ_coe fun s => J u.1 s * (spin (σ u.1) * spin (σ s))
  have hH2_eq : H_half τ₂ =
      (1 / 2 : ℝ) * ∑ w₁ ∈ N, ∑ w₂ ∈ N, J w₁ w₂ * (spin (σ w₁) * spin (σ w₂)) +
      ∑ w ∈ N, ∑ s ∈ Z, J w s * (spin (σ w) * spin (σ s)) +
      ∑ w ∈ N, g w * spin (σ w) := by
    dsimp [H_half]
    simp_rw [← hσ_neg, ← hσ_zero]
    have hg_bm : ∀ u : cube n, g (boxMirror n u) = g u := fun u =>
      boundaryField_mirror β n u.1
    have hJ_bm : ∀ u v : cube n, J (boxMirror n u) (boxMirror n v) = J u v := fun u v =>
      coupling_mirror β u.1 v.1
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg ((1 / 2 : ℝ) * ·) ?_) ?_) ?_
    · rw [hN_sum, ← hP_coe (fun u₁ => ∑ w₂ ∈ N, J (boxMirror n u₁) w₂ *
          (spin (σ (boxMirror n u₁)) * spin (σ w₂)))]
      refine Finset.sum_congr rfl fun u₁ _ => ?_
      rw [hN_sum]
      simp_rw [hJ_bm]
      exact hP_coe fun u₂ => J u₁.1 u₂ * (spin (σ (boxMirror n u₁.1)) * spin (σ (boxMirror n u₂)))
    · rw [hN_sum, ← hP_coe (fun u => ∑ s ∈ Z, J (boxMirror n u) s *
          (spin (σ (boxMirror n u)) * spin (σ s)))]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [hZ_coe fun s => J u.1 s * (spin (σ (boxMirror n u.1)) * spin (σ s))]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hJs : J (boxMirror n u.1) s = J u.1 s := by
        calc J (boxMirror n u.1) s
            = J (boxMirror n u.1) (boxMirror n s) := by rw [hZ_fix s hs]
          _ = J u.1 s := hJ_bm u.1 s
      rw [hJs]
    · rw [hN_sum, hP_coe (fun u => g u * spin (σ (boxMirror n u)))]
      exact Finset.sum_congr rfl fun u _ => by rw [hg_bm]
  -- Expand `interaction J g σ` over `P ∪ Z ∪ N` and match!
  unfold interaction
  rw [hH0_eq, hH1_eq, hH2_eq, hsum3 (fun u => g u * spin (σ u)),
    hsum3 (fun u => ∑ v : cube n, J u v * (spin (σ u) * spin (σ v)))]
  have hinner3 : ∀ S : Finset (cube n),
      (∑ u ∈ S, ∑ v : cube n, J u v * (spin (σ u) * spin (σ v))) =
        (∑ u ∈ S, ∑ v ∈ P, J u v * (spin (σ u) * spin (σ v))) +
        (∑ u ∈ S, ∑ v ∈ Z, J u v * (spin (σ u) * spin (σ v))) +
        (∑ u ∈ S, ∑ v ∈ N, J u v * (spin (σ u) * spin (σ v))) := fun S => by
    simp_rw [hsum3 (fun v => J _ v * _), Finset.sum_add_distrib]
  rw [hinner3 P, hinner3 Z, hinner3 N]
  have hPN0 : ∑ u ∈ P, ∑ w ∈ N, J u w * (spin (σ u) * spin (σ w)) = 0 :=
    Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun w hw => by
      rw [(hJ_PN u hu w hw).1, zero_mul]
  have hNP0 : ∑ w ∈ N, ∑ u ∈ P, J w u * (spin (σ w) * spin (σ u)) = 0 :=
    Finset.sum_eq_zero fun w hw => Finset.sum_eq_zero fun u hu => by
      rw [(hJ_PN u hu w hw).2, zero_mul]
  have hZP_eq : ∑ s ∈ Z, ∑ u ∈ P, J s u * (spin (σ s) * spin (σ u)) =
      ∑ u ∈ P, ∑ s ∈ Z, J u s * (spin (σ u) * spin (σ s)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun s _ => by
      dsimp [J]; rw [coupling_symm β s.1 u.1]; ring
  have hZN_eq : ∑ s ∈ Z, ∑ w ∈ N, J s w * (spin (σ s) * spin (σ w)) =
      ∑ w ∈ N, ∑ s ∈ Z, J w s * (spin (σ w) * spin (σ s)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun s _ => by
      dsimp [J]; rw [coupling_symm β s.1 w.1]; ring
  rw [hPN0, hNP0, hZP_eq, hZN_eq]
  ring

/-- Finite-volume site-reflection positivity on `cube n` with plus boundary condition for any
complex observable `K : (cube n → Bool) → ℂ` depending only on `z₀ > 0`. -/
theorem plusBox_siteReflect_nonneg (β : ℝ) (n : ℕ) {K : (cube n → Bool) → ℂ}
    (hK : ∀ σ₁ σ₂ : cube n → Bool, (∀ u : PosCube n, σ₁ u.1 = σ₂ u.1) → K σ₁ = K σ₂) :
    0 ≤ gibbsMean (fun u v : cube n => coupling β u v)
      (fun v : cube n => boundaryField β (cube n) (fun _ => 1) v)
      (fun σ => (conj (K (fun v => σ (boxMirror n v))) * K σ).re) := by
  let J : cube n → cube n → ℝ := fun u v => coupling β u v
  let g : cube n → ℝ := fun v => boundaryField β (cube n) (fun _ => 1) v
  refine div_nonneg ?_ (partitionFn_pos J g).le
  let k : (PosCube n → Bool) → ℂ := fun τ =>
    K ((splitCubeConfig n).symm (fun _ => true, τ, fun _ => true))
  have hK_pos : ∀ η τ₁ τ₂, K ((splitCubeConfig n).symm (η, τ₁, τ₂)) = k τ₁ := by
    intro η τ₁ τ₂
    refine hK _ _ fun u => ?_
    exact (splitCubeConfig_symm_pos n η τ₁ τ₂ u).trans
      (splitCubeConfig_symm_pos n (fun _ => true) τ₁ (fun _ => true) u).symm
  have hK_neg : ∀ η τ₁ τ₂,
      K (fun v => ((splitCubeConfig n).symm (η, τ₁, τ₂)) (boxMirror n v)) = k τ₂ := by
    intro η τ₁ τ₂
    refine hK _ _ fun u => ?_
    exact (splitCubeConfig_symm_neg n η τ₁ τ₂ u).trans
      (splitCubeConfig_symm_pos n (fun _ => true) τ₂ (fun _ => true) u).symm
  rw [← Equiv.sum_comp (splitCubeConfig n).symm]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_nonneg fun η _ => ?_
  let H₀ : ℝ :=
    (1 / 2 : ℝ) * ∑ s₁ : ZeroCube n, ∑ s₂ : ZeroCube n,
      J s₁.1 s₂.1 * (spin (η s₁) * spin (η s₂)) +
    ∑ s : ZeroCube n, g s.1 * spin (η s)
  let H_half : (PosCube n → Bool) → ℝ := fun τ =>
    (1 / 2 : ℝ) * ∑ u₁ : PosCube n, ∑ u₂ : PosCube n,
      J u₁.1 u₂.1 * (spin (τ u₁) * spin (τ u₂)) +
    ∑ u : PosCube n, ∑ s : ZeroCube n,
      J u.1 s.1 * (spin (τ u) * spin (η s)) +
    ∑ u : PosCube n, g u.1 * spin (τ u)
  have hinner_eq :
      (∑ p : (PosCube n → Bool) × (PosCube n → Bool),
        weight J g ((splitCubeConfig n).symm (η, p)) *
          (conj (K (fun v => ((splitCubeConfig n).symm (η, p)) (boxMirror n v))) *
            K ((splitCubeConfig n).symm (η, p))).re) =
      Real.exp H₀ *
        ((∑ τ : PosCube n → Bool, Real.exp (H_half τ) * (k τ).re) ^ 2 +
         (∑ τ : PosCube n → Bool, Real.exp (H_half τ) * (k τ).im) ^ 2) := by
    rw [Fintype.sum_prod_type]
    have hterm : ∀ τ₁ τ₂ : PosCube n → Bool,
        weight J g ((splitCubeConfig n).symm (η, τ₁, τ₂)) *
          (conj (K (fun v => ((splitCubeConfig n).symm (η, τ₁, τ₂)) (boxMirror n v))) *
            K ((splitCubeConfig n).symm (η, τ₁, τ₂))).re =
        Real.exp H₀ *
          ((Real.exp (H_half τ₁) * (k τ₁).re) * (Real.exp (H_half τ₂) * (k τ₂).re) +
           (Real.exp (H_half τ₁) * (k τ₁).im) * (Real.exp (H_half τ₂) * (k τ₂).im)) := by
      intro τ₁ τ₂
      rw [hK_pos η τ₁ τ₂, hK_neg η τ₁ τ₂]
      unfold weight
      rw [interaction_splitCubeConfig β n η τ₁ τ₂, Real.exp_add, Real.exp_add,
        Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, sq, Finset.sum_mul_sum]
  rw [hinner_eq]
  exact mul_nonneg (Real.exp_pos H₀).le (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem onRight_blockField (s : ℝ) {R : ℝ} (hR : 1 ≤ R) {f : 𝓢(Space, ℝ)}
    (hf : tsupport f ⊆ {x : Space | 0 < x 0})
    {σ τ : Site → Bool} (h : ∀ z : Site, 0 < z 0 → σ z = τ z) :
    blockField s R σ f = blockField s R τ f := by
  rw [blockField_apply s hR, blockField_apply s hR]
  congr 1
  refine tsum_congr fun z => ?_
  by_cases hz : f (scaled R z) = 0
  · rw [hz, zero_mul, zero_mul]
  · have h1 : 0 < scaled R z 0 := hf (subset_tsupport f hz)
    have h2 : (0 : ℝ) < (z 0 : ℝ) := by
      have h3 : 0 < (z 0 : ℝ) / R := h1
      exact (div_pos_iff_of_pos_right (lt_of_lt_of_le zero_lt_one hR)).mp h3
    rw [h z (by exact_mod_cast h2)]

theorem IsHalfSpaceCylinder.onRight {F : TemperedField → ℂ} (hF : IsHalfSpaceCylinder F)
    (s : ℝ) {R : ℝ} (hR : 1 ≤ R)
    {σ τ : Site → Bool} (h : ∀ z : Site, 0 < z 0 → σ z = τ z) :
    F (blockField s R σ) = F (blockField s R τ) := by
  obtain ⟨m, f, φ, -, hf, -, -, rfl⟩ := hF
  exact congrArg φ (funext fun i => onRight_blockField s hR (hf i) h)

/-- **Theorem 5 (`reflection_positive_orderedLaw`):**
Reflection positivity of `orderedLaw β` on all positive-time half-space cylinders `F`. -/
theorem reflection_positive_orderedLaw {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ)
    (F : TemperedField → ℂ) (hF : IsHalfSpaceCylinder F) :
    ∀ᶠ β in 𝓝[>] criticalCoupling,
      0 ≤ (∫ ω : TemperedField, conj (F (pullField timeReflection ω)) * F ω
        ∂(orderedLaw β : Measure TemperedField)).re := by
  have hR_top := tendsto_lengthScale_atTop h
  filter_upwards [hR_top.eventually (eventually_ge_atTop (1 : ℝ)),
    h.upstream.plus_state_exists] with β hR hplus
  set R : ℝ := (lengthScale β : ℝ)
  set s : ℝ := criticalScale R
  let Fcyl : halfSpaceCylinders := ⟨F, hF⟩
  have hcont_form : Continuous fun ω : TemperedField =>
      conj (F (pullField timeReflection ω)) * F ω := continuous_form Fcyl Fcyl
  obtain ⟨B, hB⟩ := exists_form_bound Fcyl Fcyl
  have hint_ord : Integrable (fun ω : TemperedField =>
      conj (F (pullField timeReflection ω)) * F ω)
      (orderedLaw β : Measure TemperedField) :=
    integrable_field hcont_form (fun ω => hB _ _) _
  rw [integral_re_eq hint_ord]
  have hcont_re_field : Continuous fun x : TemperedField =>
      (conj (F (pullField timeReflection x)) * F x).re :=
    Complex.continuous_re.comp hcont_form
  unfold orderedLaw
  rw [ProbabilityMeasure.toMeasure_map,
    integral_map (measurable_blockField s hR).aemeasurable hcont_re_field.aestronglyMeasurable]
  let G : (Site → Bool) → ℂ := fun σ => F (blockField s R σ)
  have hG_cont : Continuous G := hF.continuous.comp (continuous_blockField s hR)
  have hrew : (fun σ : Site → Bool =>
      (conj (F (pullField timeReflection (blockField s R σ))) * F (blockField s R σ)).re) =
      fun σ => (conj (G (fun z => σ (mirror z))) * G σ).re := by
    funext σ
    dsimp [G]
    rw [blockField_mirror s hR σ]
  rw [hrew]
  have hcont_re : Continuous fun σ : Site → Bool =>
      (conj (G (fun z => σ (mirror z))) * G σ).re :=
    Complex.continuous_re.comp
      ((Complex.continuous_conj.comp (hG_cont.comp continuous_mirror_config)).mul hG_cont)
  refine ge_of_tendsto' (tendsto_integral_plusBoxLaw hplus hcont_re) fun n => ?_
  rw [integral_plusBoxLaw_eq]
  unfold boxExpect
  let K_n : (cube n → Bool) → ℂ := fun σ => G (extend (cube n) σ)
  have hK_dep : ∀ σ₁ σ₂ : cube n → Bool,
      (∀ u : PosCube n, σ₁ u.1 = σ₂ u.1) → K_n σ₁ = K_n σ₂ := by
    intro σ₁ σ₂ h12
    refine hF.onRight s hR fun z hz => ?_
    by_cases hzn : z ∈ cube n
    · simp only [extend, hzn, dite_true]
      exact h12 ⟨⟨z, hzn⟩, hz⟩
    · simp [extend, hzn]
  have hnn := plusBox_siteReflect_nonneg β n hK_dep
  refine hnn.trans_eq (congrArg _ (funext fun σ => ?_))
  dsimp [K_n, G]
  rw [extend_boxMirror]

/-! ### 6. FKG association and Lipschitz cylinder exponential decay (`lipschitz_decay_orderedLaw`) -/

/-- Finite-volume FKG inequality for any pair of monotone functions on `V → Bool` under arbitrary
external field `g` and nonnegative couplings `J ≥ 0`. -/
theorem gibbsCov_nonneg_of_monotone {V : Type*} [Fintype V] [DecidableEq V]
    (J : V → V → ℝ) (hJ : ∀ u v, 0 ≤ J u v) (g : V → ℝ)
    {F G : (V → Bool) → ℝ} (hF : Monotone F) (hG : Monotone G) :
    gibbsMean J g F * gibbsMean J g G ≤ gibbsMean J g (fun σ => F σ * G σ) := by
  set f₀ : ℝ := F (fun _ => false)
  set g₀ : ℝ := G (fun _ => false)
  let F' : (V → Bool) → ℝ := fun σ => F σ - f₀
  let G' : (V → Bool) → ℝ := fun σ => G σ - g₀
  have hbot : ∀ σ : V → Bool, (fun _ : V => false) ≤ σ := fun σ _ => Bool.false_le (σ _)
  have hF'_nn : ∀ σ, 0 ≤ F' σ := fun σ => sub_nonneg.mpr (hF (hbot σ))
  have hG'_nn : ∀ σ, 0 ≤ G' σ := fun σ => sub_nonneg.mpr (hG (hbot σ))
  have hF'_mono : Monotone F' := fun _ _ h => sub_le_sub_right (hF h) f₀
  have hG'_mono : Monotone G' := fun _ _ h => sub_le_sub_right (hG h) g₀
  have hfkg := fkg (μ := weight J g) (f := F') (g := G')
    (fun σ => (weight_pos J g σ).le)
    hF'_nn hG'_nn hF'_mono hG'_mono
    (fun a b => by
      rw [weight, weight, weight, weight, ← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (interaction_add_le J hJ g a b))
  have hZ := partitionFn_pos J g
  have hdiv : gibbsMean J g F' * gibbsMean J g G' ≤ gibbsMean J g (fun σ => F' σ * G' σ) := by
    unfold gibbsMean
    rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hZ hZ) hZ]
    have hsumZ : ∑ σ : V → Bool, weight J g σ = partitionFn J g := rfl
    rw [hsumZ] at hfkg
    nlinarith [hfkg]
  have hlin_sub : ∀ (H : (V → Bool) → ℝ) (c : ℝ),
      gibbsMean J g (fun σ => H σ - c) = gibbsMean J g H - c := by
    intro H c
    unfold gibbsMean
    have h1 : ∑ σ : V → Bool, weight J g σ * (H σ - c) =
        (∑ σ : V → Bool, weight J g σ * H σ) - c * partitionFn J g := by
      simp only [mul_sub, Finset.sum_sub_distrib, partitionFn, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun σ _ => mul_comm _ _
    rw [h1, sub_div, mul_div_cancel_right₀ c hZ.ne']
  have hlin_add : ∀ H₁ H₂ : (V → Bool) → ℝ,
      gibbsMean J g (fun σ => H₁ σ + H₂ σ) = gibbsMean J g H₁ + gibbsMean J g H₂ := by
    intro H₁ H₂
    unfold gibbsMean
    simp only [mul_add, Finset.sum_add_distrib, add_div]
  have hprod_eq : (fun σ : V → Bool => F' σ * G' σ) =
      fun σ => (F σ * G σ + (-g₀) * F σ) + ((-f₀) * G σ - (- (f₀ * g₀))) := by
    funext σ; dsimp [F', G']; ring
  rw [hlin_sub F f₀, hlin_sub G g₀, hprod_eq, hlin_add, hlin_add, hlin_sub,
    gibbsMean_const_mul, gibbsMean_const_mul] at hdiv
  linarith

/-- Infinite-volume FKG inequality in `plusState β` for any pair of continuous monotone functions. -/
theorem plusState_fkg {β : ℝ} (hβ : 0 ≤ β)
    (hplus : Tendsto (fun n : ℕ => plusBoxLaw β (cube n) 0) atTop (𝓝 (plusState β)))
    {F G : (Site → Bool) → ℝ} (hFc : Continuous F) (hGc : Continuous G)
    (hFm : Monotone F) (hGm : Monotone G) :
    (∫ σ, F σ ∂(plusState β : Measure (Site → Bool))) *
      (∫ σ, G σ ∂(plusState β : Measure (Site → Bool))) ≤
      ∫ σ, F σ * G σ ∂(plusState β : Measure (Site → Bool)) := by
  have hlimF := tendsto_integral_plusBoxLaw hplus hFc
  have hlimG := tendsto_integral_plusBoxLaw hplus hGc
  have hlimFG := tendsto_integral_plusBoxLaw hplus (hFc.mul hGc)
  refine le_of_tendsto_of_tendsto' (hlimF.mul hlimG) hlimFG fun n => ?_
  simp only [integral_plusBoxLaw_eq]
  unfold boxExpect
  have hext_mono : Monotone (extend (cube n)) := by
    intro σ τ h x
    by_cases hx : x ∈ cube n
    · simp only [extend, hx, dite_true]
      exact h ⟨x, hx⟩
    · simp [extend, hx]
  exact gibbsCov_nonneg_of_monotone
    (fun u v : cube n => coupling β u v)
    (fun u v => coupling_nonneg hβ u v)
    (fun v : cube n => boundaryField β (cube n) (fun _ => 1) v)
    (hFm.comp hext_mono) (hGm.comp hext_mono)

/-- Continuous observable dominated in spin differences by `linearSum A d`. -/
structure SpinDominated (A : Finset Site) (d : Site → ℝ) (F : (Site → Bool) → ℝ) : Prop where
  nonneg : ∀ x ∈ A, 0 ≤ d x
  cont : Continuous F
  add_mono : Monotone fun σ => linearSum A d σ + F σ
  sub_mono : Monotone fun σ => linearSum A d σ - F σ

theorem SpinDominated.relabel {A : Finset Site} {d : Site → ℝ} {G : (Site → Bool) → ℝ}
    (hG : SpinDominated A d G) (e : Site ≃ Site) :
    SpinDominated (A.map e.toEmbedding) (fun z => d (e.symm z))
      (fun σ => G fun z => σ (e z)) := by
  have hsum : ∀ σ : Site → Bool,
      linearSum (A.map e.toEmbedding) (fun z => d (e.symm z)) σ =
        linearSum A d fun z => σ (e z) := fun σ => by
    simp only [linearSum, Finset.sum_map, Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
  have hmono : Monotone fun (σ : Site → Bool) z => σ (e z) := fun _ _ h z => h (e z)
  have hcont_e : Continuous fun (σ : Site → Bool) z => σ (e z) :=
    continuous_pi fun z => continuous_apply (e z)
  refine ⟨fun x hx => ?_, hG.cont.comp hcont_e, ?_, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    simpa using hG.nonneg y hy
  · simp only [hsum]
    exact hG.add_mono.comp hmono
  · simp only [hsum]
    exact hG.sub_mono.comp hmono

/-- Four-signs FKG linear-majorant covariance bound in `plusState β`. -/
theorem plusState_abs_cov_le_linear {β : ℝ} (hβ : 0 ≤ β)
    (hplus : Tendsto (fun n : ℕ => plusBoxLaw β (cube n) 0) atTop (𝓝 (plusState β)))
    (htrans : ∀ z : Site,
      (plusState β : Measure (Site → Bool)).map (fun σ x => σ (x + z)) =
        (plusState β : Measure (Site → Bool)))
    {A B : Finset Site} {d e : Site → ℝ} {D E : (Site → Bool) → ℝ}
    (hD : SpinDominated A d D) (hE : SpinDominated B e E) :
    |(∫ σ, D σ * E σ ∂(plusState β : Measure (Site → Bool))) -
      (∫ σ, D σ ∂(plusState β : Measure (Site → Bool))) *
        (∫ σ, E σ ∂(plusState β : Measure (Site → Bool)))| ≤
      ∑ x ∈ A, ∑ y ∈ B, d x * e y * truncPair β x y := by
  set μ : Measure (Site → Bool) := (plusState β : Measure (Site → Bool))
  set LA := linearSum A d
  set LB := linearSum B e
  have hLAc := continuous_linearSum A d
  have hLBc := continuous_linearSum B e
  have hDc := hD.cont
  have hEc := hE.cont
  have hp1 := hLAc.add hDc
  have hm1 := hLAc.sub hDc
  have hp2 := hLBc.add hEc
  have hm2 := hLBc.sub hEc
  have f1 := plusState_fkg hβ hplus hp1 hp2 hD.add_mono hE.add_mono
  have f2 := plusState_fkg hβ hplus hm1 hm2 hD.sub_mono hE.sub_mono
  have f3 := plusState_fkg hβ hplus hp1 hm2 hD.add_mono hE.sub_mono
  have f4 := plusState_fkg hβ hplus hm1 hp2 hD.sub_mono hE.add_mono
  have iLA : Integrable LA μ := integrable_of_continuous_config hLAc μ
  have iLB : Integrable LB μ := integrable_of_continuous_config hLBc μ
  have iD : Integrable D μ := integrable_of_continuous_config hDc μ
  have iE : Integrable E μ := integrable_of_continuous_config hEc μ
  have iLALB : Integrable (fun σ => LA σ * LB σ) μ :=
    integrable_of_continuous_config (hLAc.mul hLBc) μ
  have iLAE : Integrable (fun σ => LA σ * E σ) μ :=
    integrable_of_continuous_config (hLAc.mul hEc) μ
  have iDLB : Integrable (fun σ => D σ * LB σ) μ :=
    integrable_of_continuous_config (hDc.mul hLBc) μ
  have iDE : Integrable (fun σ => D σ * E σ) μ :=
    integrable_of_continuous_config (hDc.mul hEc) μ
  have i1_pp : Integrable (fun σ => LA σ * LB σ + LA σ * E σ) μ := iLALB.add iLAE
  have i2_pp : Integrable (fun σ => D σ * LB σ + D σ * E σ) μ := iDLB.add iDE
  have i1_pm : Integrable (fun σ => LA σ * LB σ - LA σ * E σ) μ := iLALB.sub iLAE
  have i2_pm : Integrable (fun σ => D σ * LB σ - D σ * E σ) μ := iDLB.sub iDE
  have e_pp : ∫ σ, (LA σ + D σ) * (LB σ + E σ) ∂μ =
      (∫ σ, LA σ * LB σ ∂μ) + (∫ σ, LA σ * E σ ∂μ) +
        ((∫ σ, D σ * LB σ ∂μ) + (∫ σ, D σ * E σ ∂μ)) := by
    have hfun : (fun σ => (LA σ + D σ) * (LB σ + E σ)) =
        fun σ => (LA σ * LB σ + LA σ * E σ) + (D σ * LB σ + D σ * E σ) := by
      funext σ; ring
    rw [hfun, integral_add i1_pp i2_pp, integral_add iLALB iLAE, integral_add iDLB iDE]
  have e_mm : ∫ σ, (LA σ - D σ) * (LB σ - E σ) ∂μ =
      (∫ σ, LA σ * LB σ ∂μ) - (∫ σ, LA σ * E σ ∂μ) -
        ((∫ σ, D σ * LB σ ∂μ) - (∫ σ, D σ * E σ ∂μ)) := by
    have hfun : (fun σ => (LA σ - D σ) * (LB σ - E σ)) =
        fun σ => (LA σ * LB σ - LA σ * E σ) - (D σ * LB σ - D σ * E σ) := by
      funext σ; ring
    rw [hfun, integral_sub i1_pm i2_pm, integral_sub iLALB iLAE, integral_sub iDLB iDE]
  have e_pm : ∫ σ, (LA σ + D σ) * (LB σ - E σ) ∂μ =
      (∫ σ, LA σ * LB σ ∂μ) - (∫ σ, LA σ * E σ ∂μ) +
        ((∫ σ, D σ * LB σ ∂μ) - (∫ σ, D σ * E σ ∂μ)) := by
    have hfun : (fun σ => (LA σ + D σ) * (LB σ - E σ)) =
        fun σ => (LA σ * LB σ - LA σ * E σ) + (D σ * LB σ - D σ * E σ) := by
      funext σ; ring
    rw [hfun, integral_add i1_pm i2_pm, integral_sub iLALB iLAE, integral_sub iDLB iDE]
  have e_mp : ∫ σ, (LA σ - D σ) * (LB σ + E σ) ∂μ =
      (∫ σ, LA σ * LB σ ∂μ) + (∫ σ, LA σ * E σ ∂μ) -
        ((∫ σ, D σ * LB σ ∂μ) + (∫ σ, D σ * E σ ∂μ)) := by
    have hfun : (fun σ => (LA σ - D σ) * (LB σ + E σ)) =
        fun σ => (LA σ * LB σ + LA σ * E σ) - (D σ * LB σ + D σ * E σ) := by
      funext σ; ring
    rw [hfun, integral_sub i1_pp i2_pp, integral_add iLALB iLAE, integral_add iDLB iDE]
  change (∫ σ, (LA σ + D σ) ∂μ) * (∫ σ, (LB σ + E σ) ∂μ) ≤ ∫ σ, (LA σ + D σ) * (LB σ + E σ) ∂μ at f1
  change (∫ σ, (LA σ - D σ) ∂μ) * (∫ σ, (LB σ - E σ) ∂μ) ≤ ∫ σ, (LA σ - D σ) * (LB σ - E σ) ∂μ at f2
  change (∫ σ, (LA σ + D σ) ∂μ) * (∫ σ, (LB σ - E σ) ∂μ) ≤ ∫ σ, (LA σ + D σ) * (LB σ - E σ) ∂μ at f3
  change (∫ σ, (LA σ - D σ) ∂μ) * (∫ σ, (LB σ + E σ) ∂μ) ≤ ∫ σ, (LA σ - D σ) * (LB σ + E σ) ∂μ at f4
  rw [integral_add iLA iD, integral_add iLB iE, e_pp] at f1
  rw [integral_sub iLA iD, integral_sub iLB iE, e_mm] at f2
  rw [integral_add iLA iD, integral_sub iLB iE, e_pm] at f3
  rw [integral_sub iLA iD, integral_add iLB iE, e_mp] at f4
  have hcov_le : |(∫ σ, D σ * E σ ∂μ) - (∫ σ, D σ ∂μ) * (∫ σ, E σ ∂μ)| ≤
      (∫ σ, LA σ * LB σ ∂μ) - (∫ σ, LA σ ∂μ) * (∫ σ, LB σ ∂μ) := by
    rw [abs_le]
    constructor <;> nlinarith [f1, f2, f3, f4]
  -- Evaluate `Cov(LA, LB) = ∑_{x ∈ A} ∑_{y ∈ B} d x * e y * truncPair β x y`.
  refine hcov_le.trans_eq ?_
  let d' : Site → ℝ := fun x => if x ∈ A then d x else 0
  let e' : Site → ℝ := fun y => if y ∈ B then e y else 0
  have hd'_sum : Summable d' := summable_of_ne_finset_zero (s := A) fun x hx => by simp [d', hx]
  have he'_sum : Summable e' := summable_of_ne_finset_zero (s := B) fun y hy => by simp [e', hy]
  have hLA_eq : LA = spinSum d' := funext fun σ => by
    unfold LA linearSum spinSum
    symm
    rw [tsum_eq_sum (s := A) fun x hx => by simp [d', hx]]
    exact Finset.sum_congr rfl fun x hx => by simp [d', hx]
  have hLB_eq : LB = spinSum e' := funext fun σ => by
    unfold LB linearSum spinSum
    symm
    rw [tsum_eq_sum (s := B) fun y hy => by simp [e', hy]]
    exact Finset.sum_congr rfl fun y hy => by simp [e', hy]
  rw [hLA_eq, hLB_eq, plusState_spinSum_cov htrans hd'_sum he'_sum]
  rw [tsum_eq_sum (s := A ×ˢ B)]
  · rw [Finset.sum_product]
    exact Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => by
      simp [d', e', hx, hy]
  · intro p hp
    rw [Finset.mem_product, not_and_or] at hp
    rcases hp with hx | hy
    · simp [d', hx]
    · simp [e', hy]

/-- Lattice sites `z` whose scaled point `z / R` lies in the closed cube of radius `ρ` around `a`. -/
noncomputable def siteBall (a : Space) (ρ R : ℝ) : Finset Site :=
  Fintype.piFinset fun i : Fin 3 => Finset.Icc ⌈(a i - ρ) * R⌉ ⌊(a i + ρ) * R⌋

theorem mem_siteBall {a : Space} {ρ R : ℝ} (hR : 0 < R) {z : Site}
    (h : ‖scaled R z - a‖ ≤ ρ) : z ∈ siteBall a ρ R := by
  refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_
  have h1 : |(z i : ℝ) / R - a i| ≤ ρ :=
    ((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le (scaled R z - a) i)).trans h
  rw [abs_le] at h1
  rw [Int.ceil_le, Int.le_floor, ← le_div_iff₀ hR, ← div_le_iff₀ hR]
  constructor <;> linarith [h1.1, h1.2]

theorem card_siteBall_le (a : Space) {ρ R : ℝ} (hρ : 0 ≤ ρ) (hR : 1 ≤ R) :
    ((siteBall a ρ R).card : ℝ) ≤ (2 * ρ + 1) ^ 3 * R ^ 3 := by
  unfold siteBall
  rw [Fintype.card_piFinset, Nat.cast_prod]
  have hcoord : ∀ i : Fin 3,
      ((Finset.Icc ⌈(a i - ρ) * R⌉ ⌊(a i + ρ) * R⌋).card : ℝ) ≤ (2 * ρ + 1) * R := by
    intro i
    rw [Int.card_Icc]
    set m : ℤ := ⌊(a i + ρ) * R⌋ + 1 - ⌈(a i - ρ) * R⌉
    have hB_nn : 0 ≤ (2 * ρ + 1) * R := by positivity
    by_cases hm : m ≤ 0
    · rw [Int.toNat_of_nonpos hm, Nat.cast_zero]
      exact hB_nn
    · push Not at hm
      have hcast : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by
        have h1 : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg hm.le
        exact_mod_cast h1
      rw [hcast]
      have hfl : (⌊(a i + ρ) * R⌋ : ℝ) ≤ (a i + ρ) * R := Int.floor_le _
      have hcl : (a i - ρ) * R ≤ (⌈(a i - ρ) * R⌉ : ℝ) := Int.le_ceil _
      have hm_real : (m : ℝ) = (⌊(a i + ρ) * R⌋ : ℝ) + 1 - (⌈(a i - ρ) * R⌉ : ℝ) := by
        dsimp [m]; push_cast; ring
      rw [hm_real]
      nlinarith
  calc ∏ i : Fin 3, ((Finset.Icc ⌈(a i - ρ) * R⌉ ⌊(a i + ρ) * R⌋).card : ℝ)
      ≤ ∏ _i : Fin 3, ((2 * ρ + 1) * R) :=
        Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => hcoord i)
    _ = (2 * ρ + 1) ^ 3 * R ^ 3 := by simp; ring

theorem blockField_eq_finset_sum (s : ℝ) {R : ℝ} (hR : 1 ≤ R) (σ : Site → Bool)
    (f : 𝓢(Space, ℝ)) {A : Finset Site} (hA : ∀ z : Site, z ∉ A → f (scaled R z) = 0) :
    blockField s R σ f = ∑ z ∈ A, s⁻¹ * f (scaled R z) * spin (σ z) := by
  rw [blockField_apply s hR σ f, tsum_eq_sum (s := A) fun z hz => by rw [hA z hz, zero_mul],
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem spinDominated_of_lipschitz_smear {m : ℕ} {f : Fin m → 𝓢(Space, ℝ)}
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ i x, |f i x| ≤ M)
    {s R : ℝ} (hs : 0 < s) (hR : 1 ≤ R)
    {A : Finset Site} (hA : ∀ i, ∀ z : Site, z ∉ A → f i (scaled R z) = 0)
    {Φ : (Fin m → ℝ) → ℝ} {K : ℝ≥0} (hΦ : LipschitzWith K Φ) :
    SpinDominated A (fun _ => (K : ℝ) * (s⁻¹ * M))
      (fun σ => Φ fun i => blockField s R σ (f i)) := by
  have hd : 0 ≤ s⁻¹ * M := mul_nonneg (inv_pos.mpr hs).le hM0
  have hbf_sub : ∀ (i : Fin m) {σ τ : Site → Bool}, σ ≤ τ →
      |blockField s R τ (f i) - blockField s R σ (f i)| ≤
        linearSum A (fun _ => s⁻¹ * M) τ - linearSum A (fun _ => s⁻¹ * M) σ := by
    intro i σ τ h
    rw [blockField_eq_finset_sum s hR τ (f i) (hA i),
      blockField_eq_finset_sum s hR σ (f i) (hA i),
      linearSum, linearSum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
    have h1 : 0 ≤ spin (τ z) - spin (σ z) := sub_nonneg.mpr (spin_mono (h z))
    rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg h1, abs_of_pos (inv_pos.mpr hs)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hM i _) (inv_pos.mpr hs).le) h1
  have key : ∀ {σ τ : Site → Bool}, σ ≤ τ →
      |(Φ fun i => blockField s R τ (f i)) - Φ fun i => blockField s R σ (f i)| ≤
        linearSum A (fun _ => (K : ℝ) * (s⁻¹ * M)) τ -
          linearSum A (fun _ => (K : ℝ) * (s⁻¹ * M)) σ := by
    intro σ τ h
    have h0 : 0 ≤ linearSum A (fun _ => s⁻¹ * M) τ - linearSum A (fun _ => s⁻¹ * M) σ :=
      sub_nonneg.mpr (linearSum_mono A (fun _ _ => hd) h)
    have h1 := hΦ.dist_le_mul (fun i => blockField s R τ (f i))
      (fun i => blockField s R σ (f i))
    have h2 : dist (fun i => blockField s R τ (f i)) (fun i => blockField s R σ (f i)) ≤
        linearSum A (fun _ => s⁻¹ * M) τ - linearSum A (fun _ => s⁻¹ * M) σ :=
      (dist_pi_le_iff h0).mpr fun i => by
        rw [Real.dist_eq]
        exact hbf_sub i h
    have h3 : linearSum A (fun _ => (K : ℝ) * (s⁻¹ * M)) τ -
        linearSum A (fun _ => (K : ℝ) * (s⁻¹ * M)) σ =
        (K : ℝ) * (linearSum A (fun _ => s⁻¹ * M) τ - linearSum A (fun _ => s⁻¹ * M) σ) := by
      have h4 : ∀ ξ, linearSum A (fun _ => (K : ℝ) * (s⁻¹ * M)) ξ =
          (K : ℝ) * linearSum A (fun _ => s⁻¹ * M) ξ := fun ξ => by
        rw [linearSum, linearSum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [h4, h4, mul_sub]
    rw [h3, ← Real.dist_eq]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 K.2)
  have hcont : Continuous fun σ : Site → Bool => Φ fun i => blockField s R σ (f i) :=
    hΦ.continuous.comp (continuous_pi fun i =>
      (continuous_eval (f i)).comp (continuous_blockField s hR))
  refine ⟨fun _ _ => mul_nonneg K.2 hd, hcont, fun σ τ h => ?_, fun σ τ h => ?_⟩
  · have := abs_le.mp (key h)
    linarith [this.1]
  · have := abs_le.mp (key h)
    linarith [this.2]

/-- Shift of a lattice configuration by `k e₀`. -/
def timeStep (k : ℕ) (σ : Site → Bool) : Site → Bool := fun z => σ (z + axisPoint k)

theorem continuous_timeStep (k : ℕ) : Continuous (timeStep k) :=
  continuous_pi fun z => continuous_apply (z + axisPoint k)

theorem shift_scaled {R : ℝ} (k : ℕ) (z : Site) :
    timeShift ((k : ℝ) / R) (scaled R (z + axisPoint k)) = scaled R z := by
  ext i
  rw [timeShift_coord]
  by_cases hi : i = 0
  · subst hi
    have hax : axisPoint k 0 = (k : ℤ) := by simp [axisPoint]
    simp only [scaled, Pi.add_apply, hax, ite_true]
    push_cast
    ring
  · simp [scaled, axisPoint, hi]

theorem blockField_timeStep (s : ℝ) {R : ℝ} (hR : 1 ≤ R) (k : ℕ) (σ : Site → Bool) :
    blockField s R (timeStep k σ) =
      pullField (timeShift ((k : ℝ) / R)) (blockField s R σ) := by
  refine field_ext fun f => ?_
  rw [pullField_apply, blockField_apply s hR, blockField_apply s hR,
    ← (Equiv.addRight (axisPoint k)).tsum_eq fun z =>
      pullTest (timeShift ((k : ℝ) / R)) f (scaled R z) * spin (σ z)]
  congr 1
  refine tsum_congr fun z => ?_
  rw [Equiv.coe_addRight, pullTest_apply, shift_scaled]
  rfl

theorem exists_ball_bound {m : ℕ} (f : Fin m → 𝓢(Space, ℝ))
    (hf : ∀ i, HasCompactSupport (f i)) :
    ∃ ρ M : ℝ, 0 ≤ ρ ∧ 0 ≤ M ∧ (∀ i x, f i x ≠ 0 → ‖x‖ ≤ ρ) ∧ ∀ i x, |f i x| ≤ M := by
  have h1 : ∀ i, ∃ ρ : ℝ, ∀ x, f i x ≠ 0 → ‖x‖ ≤ ρ := fun i => by
    obtain ⟨ρ, hρ⟩ := (hf i).isCompact.isBounded.exists_norm_le
    exact ⟨ρ, fun x hx => hρ x (subset_tsupport _ hx)⟩
  have h2 : ∀ i, ∃ M : ℝ, ∀ x, |f i x| ≤ M := fun i => by
    obtain ⟨M, hM⟩ := (hf i).exists_bound_of_continuous (f i).continuous
    exact ⟨M, hM⟩
  choose ρ hρ using h1
  choose M hM using h2
  refine ⟨∑ i, |ρ i|, ∑ i, |M i|, Finset.sum_nonneg fun _ _ => abs_nonneg _,
    Finset.sum_nonneg fun _ _ => abs_nonneg _, fun i x hx => ?_, fun i x => ?_⟩
  · exact ((hρ i x hx).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun j => |ρ j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  · exact ((hM i x).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun j => |M j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))

/-- Sublinear growth `spinNorm (lengthScale β : ℝ) / (lengthScale β : ℝ) → 0` as `β ↓ β_c`
(since `Δ < 3 / 4 < 1`). -/
theorem tendsto_spinNorm_div_lengthScale_zero {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ) :
    Tendsto (fun β : ℝ => spinNorm (lengthScale β : ℝ) / (lengthScale β : ℝ))
      (𝓝[>] criticalCoupling) (𝓝 0) := by
  let pMinus : ℝ := (1 + 2 * Δ) / 2
  let pPlus : ℝ := (2 * Δ + 3 / 2) / 2
  have hpM1 : 1 < pMinus := by dsimp [pMinus]; linarith [h.critical.delta_gt]
  have hpM2 : pMinus < 2 * Δ := by dsimp [pMinus]; linarith [h.critical.delta_gt]
  have hpP1 : 2 * Δ < pPlus := by dsimp [pPlus]; linarith [h.critical.delta_lt]
  have hpP2 : pPlus < 3 / 2 := by dsimp [pPlus]; linarith [h.critical.delta_lt]
  obtain ⟨_, C_A, _, hC_A, _, hA_ratio⟩ :=
    h.critical.critical_pair_bounds pMinus pPlus hpM1 hpM2 hpP1 hpP2
  obtain ⟨_, C_b, _, hC_b, hb_asymp⟩ := spinNorm_sq_mul_criticalA_le h.critical
  have hA1_pos : 0 < criticalA 1 := h.critical.criticalA_pos 1
  let K_sq : ℝ := C_b ^ 2 * C_A / criticalA 1
  have hR_top := tendsto_lengthScale_atTop h
  have hpow_neg : Tendsto (fun R : ℝ => K_sq * R ^ (pPlus - 2)) atTop (𝓝 0) := by
    have h0 := (tendsto_rpow_neg_atTop (show 0 < 2 - pPlus by linarith)).const_mul K_sq
    rw [mul_zero] at h0
    refine h0.congr fun R => ?_
    congr 2; ring
  have hsq_zero : Tendsto
      (fun β : ℝ => (spinNorm (lengthScale β : ℝ) / (lengthScale β : ℝ)) ^ 2)
      (𝓝[>] criticalCoupling) (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) ?_ (hpow_neg.comp hR_top)
    filter_upwards [hR_top.eventually (eventually_ge_atTop (1 : ℝ))] with β hR
    set r : ℕ := lengthScale β
    have hr1 : 1 ≤ r := Nat.one_le_cast.mp hR
    set R : ℝ := (r : ℝ)
    have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
    have hAr : 0 < criticalA r := h.critical.criticalA_pos r
    have hrat := (hA_ratio 1 r le_rfl hr1).2
    simp only [Nat.cast_one, div_one] at hrat
    have hinv_A : (criticalA r)⁻¹ ≤ (C_A / criticalA 1) * R ^ pPlus := by
      have h1 : criticalA 1 ≤ C_A * R ^ pPlus * criticalA r := (div_le_iff₀ hAr).mp hrat
      rw [inv_eq_one_div, div_le_iff₀ hAr]
      have h2 : 1 ≤ (C_A * R ^ pPlus * criticalA r) / criticalA 1 :=
        (le_div_iff₀ hA1_pos).mpr (by linarith)
      linarith [show (C_A * R ^ pPlus * criticalA r) / criticalA 1 =
        (C_A / criticalA 1) * R ^ pPlus * criticalA r by ring]
    have hb2 : spinNorm R ^ 2 ≤ C_b ^ 2 * (criticalA r)⁻¹ := by
      have := mul_le_mul_of_nonneg_right (hb_asymp r hr1).2 (inv_nonneg.mpr hAr.le)
      rwa [mul_assoc, mul_inv_cancel₀ hAr.ne', mul_one] at this
    calc (spinNorm R / R) ^ 2
        = spinNorm R ^ 2 * (R ^ (2 : ℕ))⁻¹ := by rw [div_pow, div_eq_mul_inv]
      _ ≤ (C_b ^ 2 * ((C_A / criticalA 1) * R ^ pPlus)) * (R ^ (2 : ℕ))⁻¹ :=
          mul_le_mul_of_nonneg_right
            (hb2.trans (mul_le_mul_of_nonneg_left hinv_A (sq_nonneg C_b))) (by positivity)
      _ = K_sq * (R ^ pPlus * R ^ (-(2 : ℝ))) := by
          have hr2 : (R ^ (2 : ℕ))⁻¹ = R ^ (-(2 : ℝ)) := by
            rw [Real.rpow_neg hR0.le]; norm_cast
          rw [hr2]; dsimp [K_sq]; ring
      _ = K_sq * R ^ (pPlus - 2) := by
          rw [← Real.rpow_add hR0]
          congr 2
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_zero
  rw [Real.sqrt_zero] at hsqrt
  refine squeeze_zero' ?_ ?_ (by simpa using hsqrt)
  · filter_upwards [hR_top.eventually (eventually_ge_atTop (1 : ℝ))] with β hR
    exact div_nonneg (h.critical.spinNorm_pos _ hR).le (lt_of_lt_of_le zero_lt_one hR).le
  · filter_upwards [hR_top.eventually (eventually_ge_atTop (1 : ℝ))] with β hR
    have hnn : 0 ≤ spinNorm (lengthScale β : ℝ) / (lengthScale β : ℝ) :=
      div_nonneg (h.critical.spinNorm_pos _ hR).le (lt_of_lt_of_le zero_lt_one hR).le
    dsimp only [Function.comp_apply]
    rw [Real.sqrt_sq hnn]

/-- **Theorem 6 (`lipschitz_decay_orderedLaw`):**
Uniform exponential covariance decay at rate `c_gap = c_dec > 0` on all Lipschitz half-space
cylinders under `orderedLaw β`. -/
theorem lipschitz_decay_orderedLaw {Δ E δ c_dec C_dec : ℝ}
    (h : Stage1PublishedInputs Δ E δ)
    (hc_dec : 0 < c_dec) (hC_dec : 0 < C_dec)
    (hdecay : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, ∀ x y : Site,
      0 ≤ truncPair β x y ∧
      (supDist x y ≤ lengthScale β →
        truncPair β x y ≤ C_dec * criticalA (max (supDist x y) 1)) ∧
      (lengthScale β ≤ supDist x y →
        truncPair β x y ≤
          C_dec * criticalA (lengthScale β) *
            Real.exp (-(c_dec * (supDist x y : ℝ) / (lengthScale β : ℝ))))) :
    ∃ c_gap : ℝ, 0 < c_gap ∧
      ∀ F : TemperedField → ℂ, IsLipschitzCylinder F →
        ∃ C : ℝ, ∀ u : ℝ, 1 ≤ u →
          ∀ᶠ β in 𝓝[>] criticalCoupling,
            ‖(∫ ω : TemperedField,
                conj (F (pullField timeReflection ω)) * F (pullField (timeShift u) ω)
                ∂(orderedLaw β : Measure TemperedField)) -
              conj (∫ ω : TemperedField, F ω ∂(orderedLaw β : Measure TemperedField)) *
                ∫ ω : TemperedField, F ω ∂(orderedLaw β : Measure TemperedField)‖ ≤
              C * Real.exp (-(c_gap * u)) := by
  obtain ⟨_, C_b, _, hC_b, hb_asymp⟩ := spinNorm_sq_mul_criticalA_le h.critical
  refine ⟨c_dec, hc_dec, fun F hFlip => ?_⟩
  have hFcyl_prop : IsHalfSpaceCylinder F := hFlip.isHalfSpaceCylinder
  obtain ⟨m, f, φ, K, hf_supp, hf_pos, hφ_lip, ⟨B_raw, hB_raw⟩, rfl⟩ := hFlip
  let B_φ : ℝ := max B_raw 0
  have hB_φ_nn : 0 ≤ B_φ := le_max_right _ _
  have hB_φ : ∀ y, ‖φ y‖ ≤ B_φ := fun y => (hB_raw y).trans (le_max_left _ _)
  obtain ⟨ρ, M_f, hρ0, hM0, hρ, hM⟩ := exists_ball_bound f hf_supp
  -- Uniform derivative bound `|f i x - f i y| ≤ L_f * ‖x - y‖`.
  let L_f : ℝ := ∑ i : Fin m, SchwartzMap.seminorm ℝ 0 1 (f i)
  have hL_f_nn : 0 ≤ L_f := Finset.sum_nonneg fun i _ => apply_nonneg _ _
  have hf_lip : ∀ (i : Fin m) (x y : Space), |f i x - f i y| ≤ L_f * ‖x - y‖ := by
    intro i x y
    have hdiff : Differentiable ℝ (f i) := ((f i).smooth 1).differentiable one_ne_zero
    have hfd_le : ∀ z : Space, ‖fderiv ℝ (f i) z‖ ≤ L_f := fun z => by
      have h1 := SchwartzMap.le_seminorm ℝ 0 1 (f i) z
      simp only [pow_zero, one_mul, norm_iteratedFDeriv_one] at h1
      exact h1.trans (Finset.single_le_sum
        (f := fun j : Fin m => SchwartzMap.seminorm ℝ 0 1 (f j))
        (fun _ _ => apply_nonneg _ _) (Finset.mem_univ i))
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (s := univ)
      (fun z _ => hdiff z) (fun z _ => hfd_le z) convex_univ (mem_univ y) (mem_univ x)
    simpa only [Real.norm_eq_abs] using hmvt
  let C_cov : ℝ := 4 * ((2 * ρ + 1) ^ 6 * (K : ℝ) ^ 2 * M_f ^ 2 * C_dec * C_b ^ 2)
  let C_err : ℝ := B_φ * (K : ℝ) * (2 * (ρ + 1) + 1) ^ 3 * L_f
  refine ⟨C_cov + 1, fun u hu => ?_⟩
  have hR_top := tendsto_lengthScale_atTop h
  have herr_small : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
      C_err * (spinNorm (lengthScale β : ℝ) / (lengthScale β : ℝ)) ≤
        Real.exp (-(c_dec * u)) := by
    have hlim0 : Tendsto
        (fun β : ℝ => C_err * (spinNorm (lengthScale β : ℝ) / (lengthScale β : ℝ)))
        (𝓝[>] criticalCoupling) (𝓝 0) := by
      simpa using (tendsto_spinNorm_div_lengthScale_zero h).const_mul C_err
    exact (hlim0.eventually (Iio_mem_nhds (Real.exp_pos (-(c_dec * u))))).mono fun _ hlt => hlt.le
  filter_upwards [self_mem_nhdsWithin,
    hR_top.eventually (eventually_ge_atTop (1 : ℝ)),
    h.upstream.plus_state_exists,
    h.upstream.plus_state_trans_inv,
    hdecay, herr_small] with β hβ_gt hR hplus htrans_state hdec herr_β
  have hβ0 : 0 ≤ β := criticalCoupling_nonneg.trans (le_of_lt hβ_gt)
  set R_nat : ℕ := lengthScale β
  have hR1 : 1 ≤ R_nat := Nat.one_le_cast.mp hR
  set R : ℝ := (R_nat : ℝ)
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
  set s : ℝ := criticalScale R
  have hs_pos : 0 < s := criticalScale_pos h.critical hR
  set μ : Measure (Site → Bool) := (plusState β : Measure (Site → Bool))
  set k : ℕ := ⌊u * R⌋₊
  set u_β : ℝ := (k : ℝ) / R
  have huR_nn : 0 ≤ u * R := by positivity
  have hRk : R_nat ≤ k := Nat.le_floor (by change (R_nat : ℝ) ≤ u * R; nlinarith)
  have hu_sub_nn : 0 ≤ u - u_β := by
    dsimp [u_β]
    rw [sub_nonneg, div_le_iff₀ hR0]
    exact Nat.floor_le huR_nn
  have hu_sub_le : u - u_β ≤ 1 / R := by
    dsimp [u_β]
    have hlt : u * R < (k : ℝ) + 1 := Nat.lt_floor_add_one (u * R)
    rw [le_div_iff₀ hR0, sub_mul, div_mul_cancel₀ _ hR0.ne']
    linarith
  -- Push forward from `orderedLaw β` to `plusState β`.
  let X : (Site → Bool) → ℂ := fun σ =>
    φ (fun i => blockField s R σ (pullTest timeReflection (f i)))
  let Y_u : (Site → Bool) → ℂ := fun σ =>
    φ (fun i => blockField s R σ (pullTest (timeShift u) (f i)))
  let Y_k : (Site → Bool) → ℂ := fun σ =>
    φ (fun i => blockField s R σ (pullTest (timeShift u_β) (f i)))
  let Z : (Site → Bool) → ℂ := fun σ =>
    φ (fun i => blockField s R σ (f i))
  have hX_cont : Continuous X :=
    hφ_lip.continuous.comp (continuous_pi fun i =>
      (continuous_eval _).comp (continuous_blockField s hR))
  have hYu_cont : Continuous Y_u :=
    hφ_lip.continuous.comp (continuous_pi fun i =>
      (continuous_eval _).comp (continuous_blockField s hR))
  have hYk_cont : Continuous Y_k :=
    hφ_lip.continuous.comp (continuous_pi fun i =>
      (continuous_eval _).comp (continuous_blockField s hR))
  have hZ_cont : Continuous Z :=
    hφ_lip.continuous.comp (continuous_pi fun i =>
      (continuous_eval _).comp (continuous_blockField s hR))
  have hord_prod :
      (∫ ω : TemperedField,
        conj (φ (fun i => (pullField timeReflection ω) (f i))) *
          φ (fun i => (pullField (timeShift u) ω) (f i))
        ∂(orderedLaw β : Measure TemperedField)) =
      ∫ σ : Site → Bool, conj (X σ) * Y_u σ ∂μ := by
    unfold orderedLaw
    have hcont_w : Continuous fun ω : TemperedField =>
        conj (φ (fun i => (pullField timeReflection ω) (f i))) *
          φ (fun i => (pullField (timeShift u) ω) (f i)) :=
      (Complex.continuous_conj.comp (hFcyl_prop.continuous.comp
        (continuous_pullField timeReflection))).mul
        (hFcyl_prop.continuous.comp (continuous_pullField (timeShift u)))
    rw [ProbabilityMeasure.toMeasure_map,
      integral_map (measurable_blockField s hR).aemeasurable hcont_w.aestronglyMeasurable]
    rfl
  have hord_mean :
      (∫ ω : TemperedField, φ (fun i => ω (f i))
        ∂(orderedLaw β : Measure TemperedField)) =
      ∫ σ : Site → Bool, Z σ ∂μ := by
    unfold orderedLaw
    rw [ProbabilityMeasure.toMeasure_map,
      integral_map (measurable_blockField s hR).aemeasurable hFcyl_prop.continuous.aestronglyMeasurable]
  rw [hord_prod, hord_mean]
  -- Split into discretization error `(Y_u - Y_k)` and lattice-aligned covariance `(X, Y_k)`.
  have hsplit_norm :
      ‖(∫ σ, conj (X σ) * Y_u σ ∂μ) - conj (∫ σ, Z σ ∂μ) * (∫ σ, Z σ ∂μ)‖ ≤
        ‖(∫ σ, conj (X σ) * Y_u σ ∂μ) - (∫ σ, conj (X σ) * Y_k σ ∂μ)‖ +
        ‖(∫ σ, conj (X σ) * Y_k σ ∂μ) - conj (∫ σ, Z σ ∂μ) * (∫ σ, Z σ ∂μ)‖ := by
    have heq : (∫ σ, conj (X σ) * Y_u σ ∂μ) - conj (∫ σ, Z σ ∂μ) * (∫ σ, Z σ ∂μ) =
        ((∫ σ, conj (X σ) * Y_u σ ∂μ) - (∫ σ, conj (X σ) * Y_k σ ∂μ)) +
        ((∫ σ, conj (X σ) * Y_k σ ∂μ) - conj (∫ σ, Z σ ∂μ) * (∫ σ, Z σ ∂μ)) := by ring
    rw [heq]
    exact norm_add_le _ _
  -- Part A: Bound discretization error `‖∫ conj(X) * Y_u - ∫ conj(X) * Y_k‖ ≤ Real.exp (-(c_dec * u))`.
  have herr_bound :
      ‖(∫ σ, conj (X σ) * Y_u σ ∂μ) - (∫ σ, conj (X σ) * Y_k σ ∂μ)‖ ≤
        Real.exp (-(c_dec * u)) := by
    have hi_u : Integrable (fun σ => conj (X σ) * Y_u σ) μ :=
      integrable_of_continuous_config ((Complex.continuous_conj.comp hX_cont).mul hYu_cont) μ
    have hi_k : Integrable (fun σ => conj (X σ) * Y_k σ) μ :=
      integrable_of_continuous_config ((Complex.continuous_conj.comp hX_cont).mul hYk_cont) μ
    rw [← integral_sub hi_u hi_k]
    let S_u : Finset Site := siteBall (EuclideanSpace.single 0 u) (ρ + 1) R
    have hSu_card : (S_u.card : ℝ) ≤ (2 * (ρ + 1) + 1) ^ 3 * R ^ 3 :=
      card_siteBall_le _ (by positivity) hR
    have hdiff_i : ∀ (i : Fin m) (σ : Site → Bool),
        |blockField s R σ (pullTest (timeShift u) (f i)) -
          blockField s R σ (pullTest (timeShift u_β) (f i))| ≤
          (2 * (ρ + 1) + 1) ^ 3 * L_f * (spinNorm R / R) := by
      intro i σ
      have hvan_u : ∀ z : Site, z ∉ S_u →
          pullTest (timeShift u) (f i) (scaled R z) = 0 := by
        intro z hz
        by_contra hne
        apply hz
        refine mem_siteBall hR0 ?_
        have h1 := hρ i _ hne
        rw [pullTest_apply, timeShift_apply] at hne
        have h2 := hρ i _ hne
        exact h2.trans (by linarith)
      have hvan_k : ∀ z : Site, z ∉ S_u →
          pullTest (timeShift u_β) (f i) (scaled R z) = 0 := by
        intro z hz
        by_contra hne
        apply hz
        refine mem_siteBall hR0 ?_
        rw [pullTest_apply, timeShift_apply] at hne
        have h1 := hρ i _ hne
        have h2 : ‖scaled R z - EuclideanSpace.single 0 u‖ ≤
            ‖scaled R z - EuclideanSpace.single 0 u_β‖ +
            ‖(EuclideanSpace.single 0 u_β : Space) - EuclideanSpace.single 0 u‖ := by
          have := norm_add_le (scaled R z - EuclideanSpace.single 0 u_β)
            (EuclideanSpace.single 0 u_β - EuclideanSpace.single 0 u)
          simpa only [sub_add_sub_cancel] using this
        have h3 : ‖(EuclideanSpace.single 0 u_β : Space) - EuclideanSpace.single 0 u‖ ≤ 1 := by
          rw [← PiLp.single_sub, norm_time, abs_sub_comm, abs_of_nonneg hu_sub_nn]
          exact hu_sub_le.trans (div_le_one_of_le₀ hR hR0.le)
        linarith
      rw [blockField_eq_finset_sum s hR σ _ hvan_u,
        blockField_eq_finset_sum s hR σ _ hvan_k, ← Finset.sum_sub_distrib]
      have hterm_le : ∀ z ∈ S_u,
          |s⁻¹ * pullTest (timeShift u) (f i) (scaled R z) * spin (σ z) -
            s⁻¹ * pullTest (timeShift u_β) (f i) (scaled R z) * spin (σ z)| ≤
            s⁻¹ * (L_f / R) := by
        intro z _
        have hrew_z : s⁻¹ * pullTest (timeShift u) (f i) (scaled R z) * spin (σ z) -
            s⁻¹ * pullTest (timeShift u_β) (f i) (scaled R z) * spin (σ z) =
            s⁻¹ * (f i (scaled R z - EuclideanSpace.single 0 u) -
              f i (scaled R z - EuclideanSpace.single 0 u_β)) * spin (σ z) := by
          simp only [pullTest_apply, timeShift_apply]
          ring
        rw [hrew_z, abs_mul, abs_spin, mul_one, abs_mul, abs_of_pos (inv_pos.mpr hs_pos)]
        refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hs_pos).le
        refine (hf_lip i _ _).trans ?_
        have hnorm_diff :
            ‖(scaled R z - EuclideanSpace.single 0 u : Space) -
              (scaled R z - EuclideanSpace.single 0 u_β)‖ ≤ 1 / R := by
          rw [sub_sub_sub_cancel_left, ← PiLp.single_sub, norm_time,
            abs_sub_comm, abs_of_nonneg hu_sub_nn]
          exact hu_sub_le
        calc L_f * ‖(scaled R z - EuclideanSpace.single 0 u : Space) -
              (scaled R z - EuclideanSpace.single 0 u_β)‖
            ≤ L_f * (1 / R) := mul_le_mul_of_nonneg_left hnorm_diff hL_f_nn
          _ = L_f / R := mul_one_div L_f R
      calc |∑ z ∈ S_u, (s⁻¹ * pullTest (timeShift u) (f i) (scaled R z) * spin (σ z) -
              s⁻¹ * pullTest (timeShift u_β) (f i) (scaled R z) * spin (σ z))|
          ≤ ∑ z ∈ S_u, |s⁻¹ * pullTest (timeShift u) (f i) (scaled R z) * spin (σ z) -
              s⁻¹ * pullTest (timeShift u_β) (f i) (scaled R z) * spin (σ z)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ (S_u.card : ℝ) * (s⁻¹ * (L_f / R)) := by
            simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul _ _ _ hterm_le
        _ ≤ ((2 * (ρ + 1) + 1) ^ 3 * R ^ 3) * (s⁻¹ * (L_f / R)) :=
            mul_le_mul_of_nonneg_right hSu_card (by positivity)
        _ = (2 * (ρ + 1) + 1) ^ 3 * L_f * (spinNorm R / R) := by
            dsimp [s]
            unfold spinNorm
            field_simp [hR0.ne', hs_pos.ne']
    have hpt_err : ∀ σ : Site → Bool,
        ‖conj (X σ) * Y_u σ - conj (X σ) * Y_k σ‖ ≤
          C_err * (spinNorm R / R) := by
      intro σ
      rw [← mul_sub, norm_mul, RCLike.norm_conj]
      have hY_diff : ‖Y_u σ - Y_k σ‖ ≤
          (K : ℝ) * ((2 * (ρ + 1) + 1) ^ 3 * L_f * (spinNorm R / R)) := by
        rw [← dist_eq_norm]
        refine (hφ_lip.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ K.2)
        refine (dist_pi_le_iff (by
          have := (h.critical.spinNorm_pos R hR).le
          positivity)).mpr fun i => ?_
        rw [Real.dist_eq]
        exact hdiff_i i σ
      calc ‖X σ‖ * ‖Y_u σ - Y_k σ‖
          ≤ B_φ * ((K : ℝ) * ((2 * (ρ + 1) + 1) ^ 3 * L_f * (spinNorm R / R))) :=
            mul_le_mul (hB_φ _) hY_diff (norm_nonneg _) hB_φ_nn
        _ = C_err * (spinNorm R / R) := by dsimp [C_err]; ring
    have h1 := norm_integral_le_of_norm_le_const (μ := μ)
      (C := C_err * (spinNorm R / R)) (Eventually.of_forall hpt_err)
    rw [probReal_univ, mul_one] at h1
    exact h1.trans herr_β
  -- Part B: Bound lattice-aligned covariance `‖∫ conj(X) * Y_k - conj(∫ Z) * (∫ Z)‖ ≤ C_cov * exp(-(c_dec * u))`.
  have hcov_bound :
      ‖(∫ σ, conj (X σ) * Y_k σ ∂μ) - conj (∫ σ, Z σ ∂μ) * (∫ σ, Z σ ∂μ)‖ ≤
        C_cov * Real.exp (-(c_dec * u)) := by
    have hX_eq : X = fun σ => Z (fun z => σ (mirror z)) := funext fun σ => by
      dsimp [X, Z]
      congr 1
      funext i
      rw [← pullField_apply, ← blockField_mirror s hR σ]
    have hYk_eq : Y_k = fun σ => Z (timeStep k σ) := funext fun σ => by
      dsimp [Y_k, Z, u_β]
      congr 1
      funext i
      rw [← pullField_apply, ← blockField_timeStep s hR k σ]
    -- Mean invariance under `mirror` and `timeStep k`.
    have hZ_re_int := integrable_of_continuous_config (Complex.continuous_re.comp hZ_cont) μ
    have hZ_im_int := integrable_of_continuous_config (Complex.continuous_im.comp hZ_cont) μ
    have hZ_int := integrable_of_continuous_config hZ_cont μ
    have hX_int := integrable_of_continuous_config hX_cont μ
    have hYk_int := integrable_of_continuous_config hYk_cont μ
    have hmean_X : ∫ σ, X σ ∂μ = ∫ σ, Z σ ∂μ := by
      apply Complex.ext
      · rw [integral_re_eq hX_int, integral_re_eq hZ_int]
        simp only [hX_eq]
        exact plusState_mirror_integral_eq hplus (Complex.continuous_re.comp hZ_cont)
      · rw [integral_im_eq hX_int, integral_im_eq hZ_int]
        simp only [hX_eq]
        exact plusState_mirror_integral_eq hplus (Complex.continuous_im.comp hZ_cont)
    have hmean_Yk : ∫ σ, Y_k σ ∂μ = ∫ σ, Z σ ∂μ := by
      rw [hYk_eq]
      conv_rhs => rw [← htrans_state (axisPoint k)]
      exact (integral_map (continuous_timeStep k).measurable.aemeasurable
        hZ_cont.aestronglyMeasurable).symm
    have hprod_means : conj (∫ σ, Z σ ∂μ) * (∫ σ, Z σ ∂μ) =
        conj (∫ σ, X σ ∂μ) * (∫ σ, Y_k σ ∂μ) := by
      rw [hmean_X, hmean_Yk]
    rw [hprod_means]
    -- Active positive-time lattice support `A_R`.
    let A_R : Finset Site := (siteBall 0 ρ R).filter fun z => 0 < z 0
    have hAR_van : ∀ (i : Fin m) (z : Site), z ∉ A_R → f i (scaled R z) = 0 := by
      intro i z hz
      by_contra hne
      apply hz
      refine Finset.mem_filter.mpr ⟨mem_siteBall hR0 ?_, ?_⟩
      · simpa only [sub_zero] using hρ i _ hne
      · have hpos : 0 < scaled R z 0 := hf_pos i (subset_tsupport (f i) hne)
        have hpos' : (0 : ℝ) < (z 0 : ℝ) :=
          (div_pos_iff_of_pos_right hR0).mp hpos
        exact_mod_cast hpos'
    have hAR_card : (A_R.card : ℝ) ≤ (2 * ρ + 1) ^ 3 * R ^ 3 :=
      (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans (card_siteBall_le 0 hρ0 hR)
    -- Lipschitz real/imag parts of `φ`.
    have hlip_re : LipschitzWith K (fun y => (φ y).re) :=
      LipschitzWith.of_dist_le_mul fun y₁ y₂ => by
        rw [Real.dist_eq, ← Complex.sub_re]
        exact (Complex.abs_re_le_norm _).trans
          ((dist_eq_norm _ _).symm.trans_le (hφ_lip.dist_le_mul y₁ y₂))
    have hlip_im : LipschitzWith K (fun y => (φ y).im) :=
      LipschitzWith.of_dist_le_mul fun y₁ y₂ => by
        rw [Real.dist_eq, ← Complex.sub_im]
        exact (Complex.abs_im_le_norm _).trans
          ((dist_eq_norm _ _).symm.trans_le (hφ_lip.dist_le_mul y₁ y₂))
    -- Single real covariance bound for any two `K`-Lipschitz projections `Φ₁, Φ₂`.
    have hreal_cov : ∀ (Φ₁ Φ₂ : (Fin m → ℝ) → ℝ),
        LipschitzWith K Φ₁ → LipschitzWith K Φ₂ →
        |(∫ σ, Φ₁ (fun i => blockField s R (fun z => σ (mirror z)) (f i)) *
              Φ₂ (fun i => blockField s R (timeStep k σ) (f i)) ∂μ) -
          (∫ σ, Φ₁ (fun i => blockField s R (fun z => σ (mirror z)) (f i)) ∂μ) *
            (∫ σ, Φ₂ (fun i => blockField s R (timeStep k σ) (f i)) ∂μ)| ≤
          ((2 * ρ + 1) ^ 6 * (K : ℝ) ^ 2 * M_f ^ 2 * C_dec * C_b ^ 2) *
            Real.exp (-(c_dec * u)) := by
      intro Φ₁ Φ₂ hΦ₁ hΦ₂
      have hdom₁ := (spinDominated_of_lipschitz_smear hM0 hM hs_pos hR hAR_van hΦ₁).relabel
        mirror_involutive.toPerm
      have hdom₂ := (spinDominated_of_lipschitz_smear hM0 hM hs_pos hR hAR_van hΦ₂).relabel
        (Equiv.addRight (axisPoint k))
      have hlin_cov := plusState_abs_cov_le_linear hβ0 hplus htrans_state hdom₁ hdom₂
      refine hlin_cov.trans ?_
      rw [Finset.sum_map]
      simp_rw [Finset.sum_map]
      simp only [Equiv.coe_toEmbedding]
      have hpair_le : ∀ x ∈ A_R, ∀ y ∈ A_R,
          ((K : ℝ) * (s⁻¹ * M_f)) * ((K : ℝ) * (s⁻¹ * M_f)) *
            truncPair β (mirror x) (y + axisPoint k) ≤
          ((K : ℝ) ^ 2 * M_f ^ 2 * s⁻¹ ^ 2) *
            (C_dec * criticalA R_nat * Real.exp (-(c_dec * u))) := by
        intro x hx y hy
        have hx0 : 0 < x 0 := (Finset.mem_filter.mp hx).2
        have hy0 : 0 < y 0 := (Finset.mem_filter.mp hy).2
        have hdist_ge : k + 2 ≤ supDist (mirror x) (y + axisPoint k) := by
          have h0 : ((mirror x - (y + axisPoint k)) 0).natAbs ≤
              supDist (mirror x) (y + axisPoint k) :=
            Finset.le_sup
              (f := fun j : Fin 3 => ((mirror x - (y + axisPoint k)) j).natAbs)
              (Finset.mem_univ 0)
          have hcoord : (mirror x - (y + axisPoint k)) 0 = -(x 0 + y 0 + (k : ℤ)) := by
            have hax : axisPoint k 0 = (k : ℤ) := by simp [axisPoint]
            simp only [Pi.sub_apply, Pi.add_apply, mirror, ite_true, hax]
            ring
          rw [hcoord, Int.natAbs_neg] at h0
          omega
        have hdist_R : R_nat ≤ supDist (mirror x) (y + axisPoint k) := by omega
        have hu_le_dist : u ≤ (supDist (mirror x) (y + axisPoint k) : ℝ) / R := by
          rw [le_div_iff₀ hR0]
          have hfl : u * R < (k : ℝ) + 1 := Nat.lt_floor_add_one (u * R)
          have hd_cast : (k : ℝ) + 2 ≤ (supDist (mirror x) (y + axisPoint k) : ℝ) := by
            exact_mod_cast hdist_ge
          linarith
        have hdec_xy := (hdec (mirror x) (y + axisPoint k)).2.2 hdist_R
        have hexp_mono :
            Real.exp (-(c_dec * (supDist (mirror x) (y + axisPoint k) : ℝ) / R)) ≤
              Real.exp (-(c_dec * u)) := by
          apply Real.exp_le_exp.mpr
          rw [mul_div_assoc]
          exact neg_le_neg (mul_le_mul_of_nonneg_left hu_le_dist hc_dec.le)
        calc ((K : ℝ) * (s⁻¹ * M_f)) * ((K : ℝ) * (s⁻¹ * M_f)) *
              truncPair β (mirror x) (y + axisPoint k)
            = ((K : ℝ) ^ 2 * M_f ^ 2 * s⁻¹ ^ 2) *
                truncPair β (mirror x) (y + axisPoint k) := by ring
          _ ≤ ((K : ℝ) ^ 2 * M_f ^ 2 * s⁻¹ ^ 2) *
                (C_dec * criticalA R_nat * Real.exp (-(c_dec * u))) :=
              mul_le_mul_of_nonneg_left
                (hdec_xy.trans (mul_le_mul_of_nonneg_left hexp_mono (by
                  have := h.critical.criticalA_pos R_nat; positivity)))
                (by positivity)
      have hdouble_sum :
          ∑ x ∈ A_R, ∑ y ∈ A_R,
            ((K : ℝ) * (s⁻¹ * M_f)) * ((K : ℝ) * (s⁻¹ * M_f)) *
              truncPair β (mirror x) (y + axisPoint k) ≤
          (A_R.card : ℝ) * ((A_R.card : ℝ) *
            (((K : ℝ) ^ 2 * M_f ^ 2 * s⁻¹ ^ 2) *
              (C_dec * criticalA R_nat * Real.exp (-(c_dec * u))))) := by
        calc ∑ x ∈ A_R, ∑ y ∈ A_R,
              ((K : ℝ) * (s⁻¹ * M_f)) * ((K : ℝ) * (s⁻¹ * M_f)) *
                truncPair β (mirror x) (y + axisPoint k)
            ≤ ∑ _x ∈ A_R, ∑ _y ∈ A_R,
                (((K : ℝ) ^ 2 * M_f ^ 2 * s⁻¹ ^ 2) *
                  (C_dec * criticalA R_nat * Real.exp (-(c_dec * u)))) :=
              Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => hpair_le x hx y hy
          _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]
      have hcard_sq : (A_R.card : ℝ) * (A_R.card : ℝ) ≤ (2 * ρ + 1) ^ 6 * R ^ 6 := by
        have hsq := mul_le_mul hAR_card hAR_card (Nat.cast_nonneg _) (by positivity)
        exact hsq.trans_eq (by ring)
      have hb_hi := (hb_asymp R_nat hR1).2
      have hAR_pos := h.critical.criticalA_pos R_nat
      calc ∑ x ∈ A_R, ∑ y ∈ A_R,
            ((K : ℝ) * (s⁻¹ * M_f)) * ((K : ℝ) * (s⁻¹ * M_f)) *
              truncPair β (mirror x) (y + axisPoint k)
          ≤ ((A_R.card : ℝ) * (A_R.card : ℝ)) *
              (((K : ℝ) ^ 2 * M_f ^ 2 * s⁻¹ ^ 2) *
                (C_dec * criticalA R_nat * Real.exp (-(c_dec * u)))) := by
            linarith [hdouble_sum]
        _ ≤ ((2 * ρ + 1) ^ 6 * R ^ 6) *
              (((K : ℝ) ^ 2 * M_f ^ 2 * s⁻¹ ^ 2) *
                (C_dec * criticalA R_nat * Real.exp (-(c_dec * u)))) :=
            mul_le_mul_of_nonneg_right hcard_sq (by positivity)
        _ = (2 * ρ + 1) ^ 6 * (K : ℝ) ^ 2 * M_f ^ 2 * C_dec *
              (spinNorm R ^ 2 * criticalA R_nat) * Real.exp (-(c_dec * u)) := by
            dsimp [s]; unfold spinNorm; ring
        _ ≤ ((2 * ρ + 1) ^ 6 * (K : ℝ) ^ 2 * M_f ^ 2 * C_dec * C_b ^ 2) *
              Real.exp (-(c_dec * u)) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            have hm := mul_le_mul_of_nonneg_left hb_hi
              (show 0 ≤ (2 * ρ + 1) ^ 6 * (K : ℝ) ^ 2 * M_f ^ 2 * C_dec by positivity)
            linarith
    -- Assemble the 4 real/imaginary covariances into the complex covariance norm.
    have hprod_int : Integrable (fun σ => conj (X σ) * Y_k σ) μ :=
      integrable_of_continuous_config
        ((Complex.continuous_conj.comp hX_cont).mul hYk_cont) μ
    have hre_re := hreal_cov (fun y => (φ y).re) (fun y => (φ y).re) hlip_re hlip_re
    have him_im := hreal_cov (fun y => (φ y).im) (fun y => (φ y).im) hlip_im hlip_im
    have hre_im := hreal_cov (fun y => (φ y).re) (fun y => (φ y).im) hlip_re hlip_im
    have him_re := hreal_cov (fun y => (φ y).im) (fun y => (φ y).re) hlip_im hlip_re
    set Δ_c : ℂ := (∫ σ, conj (X σ) * Y_k σ ∂μ) - conj (∫ σ, X σ ∂μ) * (∫ σ, Y_k σ ∂μ)
    have hΔ_re : Δ_c.re =
        ((∫ σ, (X σ).re * (Y_k σ).re ∂μ) - (∫ σ, (X σ).re ∂μ) * (∫ σ, (Y_k σ).re ∂μ)) +
        ((∫ σ, (X σ).im * (Y_k σ).im ∂μ) - (∫ σ, (X σ).im ∂μ) * (∫ σ, (Y_k σ).im ∂μ)) := by
      dsimp [Δ_c]
      rw [integral_re_eq hprod_int,
        Complex.mul_re, Complex.conj_re, Complex.conj_im,
        integral_re_eq hX_int, integral_im_eq hX_int,
        integral_re_eq hYk_int, integral_im_eq hYk_int]
      have hfun_re : (fun σ : Site → Bool => (conj (X σ) * Y_k σ).re) =
          fun σ => (X σ).re * (Y_k σ).re + (X σ).im * (Y_k σ).im := by
        funext σ; simp [Complex.mul_re]
      have ire1 : Integrable (fun σ => (X σ).re * (Y_k σ).re) μ :=
        integrable_of_continuous_config
          ((Complex.continuous_re.comp hX_cont).mul (Complex.continuous_re.comp hYk_cont)) μ
      have ire2 : Integrable (fun σ => (X σ).im * (Y_k σ).im) μ :=
        integrable_of_continuous_config
          ((Complex.continuous_im.comp hX_cont).mul (Complex.continuous_im.comp hYk_cont)) μ
      rw [hfun_re, integral_add ire1 ire2]
      ring
    have hΔ_im : Δ_c.im =
        ((∫ σ, (X σ).re * (Y_k σ).im ∂μ) - (∫ σ, (X σ).re ∂μ) * (∫ σ, (Y_k σ).im ∂μ)) -
        ((∫ σ, (X σ).im * (Y_k σ).re ∂μ) - (∫ σ, (X σ).im ∂μ) * (∫ σ, (Y_k σ).re ∂μ)) := by
      dsimp [Δ_c]
      rw [integral_im_eq hprod_int,
        Complex.mul_im, Complex.conj_re, Complex.conj_im,
        integral_re_eq hX_int, integral_im_eq hX_int,
        integral_re_eq hYk_int, integral_im_eq hYk_int]
      have hfun_im : (fun σ : Site → Bool => (conj (X σ) * Y_k σ).im) =
          fun σ => (X σ).re * (Y_k σ).im - (X σ).im * (Y_k σ).re := by
        funext σ; simp [Complex.mul_im]; ring
      have iim1 : Integrable (fun σ => (X σ).re * (Y_k σ).im) μ :=
        integrable_of_continuous_config
          ((Complex.continuous_re.comp hX_cont).mul (Complex.continuous_im.comp hYk_cont)) μ
      have iim2 : Integrable (fun σ => (X σ).im * (Y_k σ).re) μ :=
        integrable_of_continuous_config
          ((Complex.continuous_im.comp hX_cont).mul (Complex.continuous_re.comp hYk_cont)) μ
      rw [hfun_im, integral_sub iim1 iim2]
      ring
    have hX_eval : ∀ σ, X σ = φ (fun i => blockField s R (fun z => σ (mirror z)) (f i)) := by
      intro σ; rw [hX_eq]
    have hYk_eval : ∀ σ, Y_k σ = φ (fun i => blockField s R (timeStep k σ) (f i)) := by
      intro σ; rw [hYk_eq]
    have habs_sub_le : ∀ a b : ℝ, |a - b| ≤ |a| + |b| := fun a b => by
      have h := norm_sub_le a b
      rwa [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs] at h
    simp_rw [hX_eval, hYk_eval] at hΔ_re hΔ_im
    calc ‖Δ_c‖ ≤ |Δ_c.re| + |Δ_c.im| := Complex.norm_le_abs_re_add_abs_im Δ_c
      _ ≤ (|((∫ σ, (φ (fun i => blockField s R (fun z => σ (mirror z)) (f i))).re *
                (φ (fun i => blockField s R (timeStep k σ) (f i))).re ∂μ) -
              (∫ σ, (φ (fun i => blockField s R (fun z => σ (mirror z)) (f i))).re ∂μ) *
                (∫ σ, (φ (fun i => blockField s R (timeStep k σ) (f i))).re ∂μ))| +
           |((∫ σ, (φ (fun i => blockField s R (fun z => σ (mirror z)) (f i))).im *
                (φ (fun i => blockField s R (timeStep k σ) (f i))).im ∂μ) -
              (∫ σ, (φ (fun i => blockField s R (fun z => σ (mirror z)) (f i))).im ∂μ) *
                (∫ σ, (φ (fun i => blockField s R (timeStep k σ) (f i))).im ∂μ))|) +
          (|((∫ σ, (φ (fun i => blockField s R (fun z => σ (mirror z)) (f i))).re *
                (φ (fun i => blockField s R (timeStep k σ) (f i))).im ∂μ) -
              (∫ σ, (φ (fun i => blockField s R (fun z => σ (mirror z)) (f i))).re ∂μ) *
                (∫ σ, (φ (fun i => blockField s R (timeStep k σ) (f i))).im ∂μ))| +
           |((∫ σ, (φ (fun i => blockField s R (fun z => σ (mirror z)) (f i))).im *
                (φ (fun i => blockField s R (timeStep k σ) (f i))).re ∂μ) -
              (∫ σ, (φ (fun i => blockField s R (fun z => σ (mirror z)) (f i))).im ∂μ) *
                (∫ σ, (φ (fun i => blockField s R (timeStep k σ) (f i))).re ∂μ))|) := by
          rw [hΔ_re, hΔ_im]
          exact add_le_add (abs_add_le _ _) (habs_sub_le _ _)
      _ ≤ C_cov * Real.exp (-(c_dec * u)) := by
          dsimp [C_cov]
          linarith [hre_re, him_im, hre_im, him_re]
  linarith [hsplit_norm, herr_bound, hcov_bound]

/-! ### 7. Smooth positive-time bump and non-vacuum covariance lower bound (`nonvac_cov_orderedLaw`) -/

/-- Smooth radial bump profile `1` on `‖x‖ ≤ 1` and `0` on `‖x‖ ≥ 2`. -/
noncomputable def radialBumpProfile (x : Space) : ℝ :=
  Real.smoothTransition ((4 - ‖x‖ ^ 2) / 3)

/-- Center `(3 r, 0, 0) ∈ ℝ³` of the positive-time bump at scale `r`. -/
noncomputable def bumpCenter (r : ℝ) : Space :=
  EuclideanSpace.single 0 (3 * r)

/-- Smooth bump profile centered at `(3 r, 0, 0)` with inner radius `r` and outer radius `2 r`. -/
noncomputable def posBumpProfile (r : ℝ) (x : Space) : ℝ :=
  radialBumpProfile (r⁻¹ • (x - bumpCenter r))

open scoped ContDiff in
theorem contDiff_radialBumpProfile : ContDiff ℝ ∞ radialBumpProfile :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const 3)

open scoped ContDiff in
theorem contDiff_posBumpProfile (r : ℝ) : ContDiff ℝ ∞ (posBumpProfile r) := by
  unfold posBumpProfile
  exact contDiff_radialBumpProfile.comp
    ((contDiff_id.sub contDiff_const).const_smul r⁻¹)

theorem posBumpProfile_eq_zero {r : ℝ} (hr : 0 < r) {x : Space}
    (hx : 2 * r ≤ ‖x - bumpCenter r‖) : posBumpProfile r x = 0 := by
  unfold posBumpProfile radialBumpProfile
  apply Real.smoothTransition.zero_of_nonpos
  have hnorm : 2 ≤ ‖r⁻¹ • (x - bumpCenter r)‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr).le]
    exact (le_inv_mul_iff₀ hr).mpr (by linarith)
  nlinarith

theorem hasCompactSupport_posBumpProfile {r : ℝ} (hr : 0 < r) :
    HasCompactSupport (posBumpProfile r) :=
  HasCompactSupport.intro (isCompact_closedBall (bumpCenter r) (2 * r)) fun x hx => by
    rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hx
    exact posBumpProfile_eq_zero hr hx.le

open scoped ContDiff in
/-- Schwartz bump function supported in `{x | 0 < x 0}` around `(3 r, 0, 0)`. -/
noncomputable def posBumpTest (r : ℝ) (hr : 0 < r) : 𝓢(Space, ℝ) :=
  (hasCompactSupport_posBumpProfile hr).toSchwartzMap (contDiff_posBumpProfile r)

theorem posBumpTest_apply {r : ℝ} (hr : 0 < r) (x : Space) :
    posBumpTest r hr x = posBumpProfile r x := rfl

theorem hasCompactSupport_posBumpTest {r : ℝ} (hr : 0 < r) :
    HasCompactSupport (posBumpTest r hr) :=
  hasCompactSupport_posBumpProfile hr

theorem posBumpTest_nonneg {r : ℝ} (hr : 0 < r) (x : Space) :
    0 ≤ posBumpTest r hr x :=
  Real.smoothTransition.nonneg _

theorem posBumpTest_eq_one_of_coord_le {r : ℝ} (hr : 0 < r) {x : Space}
    (hx : ∀ i : Fin 3, |(x - bumpCenter r) i| ≤ r / 2) :
    posBumpTest r hr x = 1 := by
  rw [posBumpTest_apply]
  unfold posBumpProfile radialBumpProfile
  apply Real.smoothTransition.one_of_one_le
  have hnorm_le : ‖x - bumpCenter r‖ ≤ r := by
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_iff.mpr ⟨hr.le, ?_⟩
    calc ∑ i : Fin 3, ‖(x - bumpCenter r) i‖ ^ 2
        ≤ ∑ _i : Fin 3, (r / 2) ^ 2 :=
          Finset.sum_le_sum fun i _ =>
            pow_le_pow_left₀ (norm_nonneg _) (by simpa [Real.norm_eq_abs] using hx i) 2
      _ = 3 * (r / 2) ^ 2 := by simp
      _ ≤ r ^ 2 := by nlinarith
  have hscaled : ‖r⁻¹ • (x - bumpCenter r)‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr).le]
    exact (inv_mul_le_one₀ hr).mpr hnorm_le
  nlinarith [norm_nonneg (r⁻¹ • (x - bumpCenter r))]

theorem tsupport_posBumpTest_subset {r : ℝ} (hr : 0 < r) :
    tsupport (posBumpTest r hr) ⊆ {x : Space | 0 < x 0} := by
  have hball : tsupport (posBumpTest r hr) ⊆ Metric.closedBall (bumpCenter r) (2 * r) := by
    refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
    rw [Metric.mem_closedBall, dist_eq_norm]
    by_contra hnot
    exact hx (posBumpProfile_eq_zero hr (not_le.mp hnot).le)
  intro x hx
  have h1 := hball hx
  rw [Metric.mem_closedBall, dist_eq_norm] at h1
  have h2 : |(x - bumpCenter r) 0| ≤ 2 * r :=
    ((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le (x - bumpCenter r) 0)).trans h1
  have hc0 : (bumpCenter r) 0 = 3 * r := by simp [bumpCenter]
  rw [PiLp.sub_apply, hc0, abs_le] at h2
  change 0 < x 0
  linarith [h2.1]

/-- Number of integers in `[⌈a⌉, ⌊b⌋]` is at least `(b - a) / 2` whenever `2 ≤ b - a`. -/
private theorem card_Icc_ceil_floor_ge {a b : ℝ} (hab : 2 ≤ b - a) :
    (b - a) / 2 ≤ ((Finset.Icc ⌈a⌉ ⌊b⌋).card : ℝ) := by
  rw [Int.card_Icc]
  set m : ℤ := ⌊b⌋ + 1 - ⌈a⌉
  have hfl : b - 1 < (⌊b⌋ : ℝ) := Int.sub_one_lt_floor b
  have hcl : (⌈a⌉ : ℝ) < a + 1 := Int.ceil_lt_add_one a
  have hm_real : (b - a) - 1 < (m : ℝ) := by
    have : (m : ℝ) = (⌊b⌋ : ℝ) + 1 - (⌈a⌉ : ℝ) := by dsimp [m]; push_cast; ring
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm_int_nn : 0 ≤ m := by
    have : (0 : ℤ) < m := by exact_mod_cast hm_pos
    omega
  have hcast : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by
    have h1 : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg hm_int_nn
    exact_mod_cast h1
  rw [hcast]
  linarith

/-- Inner lattice box inside `{y | posBumpTest r₀ hr₀_pos (scaled R y) = 1}` with volume
`≥ (1 / 8) * r₀ ^ 3 * R ^ 3` and pairwise mirror separation in `[1, 7 * r₀ * R]`. -/
private theorem exists_posBump_innerBox {r₀ R : ℝ} (hr₀_pos : 0 < r₀)
    (hR0 : 0 < R) (hr₀R_ge4 : 4 ≤ r₀ * R) :
    ∃ B_plus : Finset Site,
      ((1 / 8 : ℝ) * r₀ ^ 3 * R ^ 3 ≤ (B_plus.card : ℝ)) ∧
      (∀ y ∈ B_plus, posBumpTest r₀ hr₀_pos (scaled R y) = 1) ∧
      (∀ x' ∈ B_plus, ∀ y ∈ B_plus,
        y - mirror x' ≠ 0 ∧
        1 ≤ supNorm (y - mirror x') ∧
        (supNorm (y - mirror x') : ℝ) ≤ 7 * r₀ * R) := by
  let I₀ : Finset ℤ := Finset.Icc ⌈(5 * r₀ / 2) * R⌉ ⌊(7 * r₀ / 2) * R⌋
  let I_perp : Finset ℤ := Finset.Icc ⌈(-(r₀ / 2)) * R⌉ ⌊(r₀ / 2) * R⌋
  let B_plus : Finset Site := Fintype.piFinset fun i : Fin 3 => if i = 0 then I₀ else I_perp
  have hmem_coord : ∀ z ∈ B_plus,
      ((5 * r₀ / 2) * R ≤ (z 0 : ℝ) ∧ (z 0 : ℝ) ≤ (7 * r₀ / 2) * R) ∧
      ∀ i : Fin 3, i ≠ 0 → (-(r₀ / 2)) * R ≤ (z i : ℝ) ∧ (z i : ℝ) ≤ (r₀ / 2) * R := by
    intro z hz
    have h0 := (Fintype.mem_piFinset.mp hz) 0
    simp only [ite_true, I₀, Finset.mem_Icc] at h0
    refine ⟨⟨(Int.le_ceil _).trans (Int.cast_le.mpr h0.1),
      (Int.cast_le.mpr h0.2).trans (Int.floor_le _)⟩, fun i hi => ?_⟩
    have hzi := (Fintype.mem_piFinset.mp hz) i
    simp only [hi, ite_false, I_perp, Finset.mem_Icc] at hzi
    exact ⟨(Int.le_ceil _).trans (Int.cast_le.mpr hzi.1),
      (Int.cast_le.mpr hzi.2).trans (Int.floor_le _)⟩
  have hcard : (1 / 8 : ℝ) * r₀ ^ 3 * R ^ 3 ≤ (B_plus.card : ℝ) := by
    have hI0_card : (r₀ * R) / 2 ≤ (I₀.card : ℝ) := by
      have hlen : (7 * r₀ / 2) * R - (5 * r₀ / 2) * R = r₀ * R := by ring
      have h1 := card_Icc_ceil_floor_ge (a := (5 * r₀ / 2) * R) (b := (7 * r₀ / 2) * R)
        (by linarith)
      rwa [hlen] at h1
    have hIp_card : (r₀ * R) / 2 ≤ (I_perp.card : ℝ) := by
      have hlen : (r₀ / 2) * R - (-(r₀ / 2)) * R = r₀ * R := by ring
      have h1 := card_Icc_ceil_floor_ge (a := (-(r₀ / 2)) * R) (b := (r₀ / 2) * R)
        (by linarith)
      rwa [hlen] at h1
    have hcard_prod : (B_plus.card : ℝ) =
        (I₀.card : ℝ) * (I_perp.card : ℝ) * (I_perp.card : ℝ) := by
      dsimp [B_plus]
      rw [Fintype.card_piFinset, Fin.prod_univ_three]
      push_cast
      simp
    rw [hcard_prod]
    have hnn : 0 ≤ (r₀ * R) / 2 := by linarith
    calc (1 / 8 : ℝ) * r₀ ^ 3 * R ^ 3
        = ((r₀ * R) / 2) * ((r₀ * R) / 2) * ((r₀ * R) / 2) := by ring
      _ ≤ (I₀.card : ℝ) * (I_perp.card : ℝ) * (I_perp.card : ℝ) :=
          mul_le_mul (mul_le_mul hI0_card hIp_card hnn (Nat.cast_nonneg _))
            hIp_card hnn (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  refine ⟨B_plus, hcard, fun y hy => ?_, fun x' hx' y hy => ?_⟩
  · obtain ⟨⟨h1, h2⟩, hperp⟩ := hmem_coord y hy
    clear B_plus I₀ I_perp hy hcard hmem_coord
    refine posBumpTest_eq_one_of_coord_le hr₀_pos fun i => ?_
    by_cases hi : i = 0
    · subst hi
      have hc0 : (scaled R y - bumpCenter r₀) 0 = (y 0 : ℝ) / R - 3 * r₀ := by
        simp [scaled, bumpCenter]
      rw [hc0, abs_le]
      rw [← le_div_iff₀ hR0] at h1
      rw [← div_le_iff₀ hR0] at h2
      constructor <;> linarith
    · obtain ⟨hp1, hp2⟩ := hperp i hi
      have hci : (scaled R y - bumpCenter r₀) i = (y i : ℝ) / R := by
        simp [scaled, bumpCenter, hi]
      rw [hci, abs_le]
      rw [← le_div_iff₀ hR0] at hp1
      rw [← div_le_iff₀ hR0] at hp2
      constructor <;> linarith
  · obtain ⟨⟨hy0_lo, hy0_hi⟩, hy_perp⟩ := hmem_coord y hy
    obtain ⟨⟨hx0_lo, hx0_hi⟩, hx_perp⟩ := hmem_coord x' hx'
    clear B_plus I₀ I_perp hx' hy hcard hmem_coord
    set w : Site := y - mirror x'
    have hw0_val : (w 0 : ℝ) = (y 0 : ℝ) + (x' 0 : ℝ) := by
      change ((y 0 - mirror x' 0 : ℤ) : ℝ) = _
      simp only [mirror, ite_true]
      push_cast; ring
    have hw0_lo : 20 ≤ (w 0 : ℝ) := by linarith
    have hw_ne : w ≠ 0 := by
      intro h0
      rw [h0] at hw0_lo
      simp at hw0_lo
      linarith
    have hL_ge1 : 1 ≤ supNorm w := by
      have h0 : (w 0).natAbs ≤ supNorm w :=
        Finset.le_sup (f := fun j : Fin 3 => (w j).natAbs) (Finset.mem_univ 0)
      have hw0_int : (20 : ℤ) ≤ w 0 := by exact_mod_cast hw0_lo
      omega
    have hL_real_le : (supNorm w : ℝ) ≤ 7 * r₀ * R := by
      have hcoord : ∀ i : Fin 3, ((w i).natAbs : ℝ) ≤ 7 * r₀ * R := by
        intro i
        have hnat_abs : ((w i).natAbs : ℝ) = |(w i : ℝ)| := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        rw [hnat_abs]
        by_cases hi : i = 0
        · subst hi
          rw [hw0_val, abs_of_pos (by linarith)]
          linarith
        · obtain ⟨h1, h2⟩ := hy_perp i hi
          obtain ⟨h3, h4⟩ := hx_perp i hi
          have hwi : (w i : ℝ) = (y i : ℝ) - (x' i : ℝ) := by
            change ((y i - mirror x' i : ℤ) : ℝ) = _
            simp only [mirror, hi, ite_false]
            push_cast; rfl
          rw [hwi, abs_le]
          constructor <;> linarith
      have hL_nat : supNorm w ≤ ⌊7 * r₀ * R⌋₊ :=
        Finset.sup_le fun i _ => Nat.le_floor (hcoord i)
      exact (Nat.cast_le.mpr hL_nat).trans (Nat.floor_le (by linarith))
    exact ⟨hw_ne, hL_ge1, hL_real_le⟩

/-- **Theorem 7 (`nonvac_cov_orderedLaw`):**
Existence of a compactly supported positive-time Schwartz bump `f₀` and `c₀ > 0` such that
`Cov_{orderedLaw β}(T (pullTest timeReflection f₀), T f₀) ≥ c₀` eventually as `β ↓ β_c`. -/
theorem nonvac_cov_orderedLaw {Δ E δ M : ℝ}
    (h : Stage1PublishedInputs Δ E δ)
    (hM_pos : 0 < M)
    (hmag_lim : Tendsto (fun β : ℝ => spontMag β * spinNorm (lengthScale β : ℝ))
      (𝓝[>] criticalCoupling) (𝓝 M)) :
    ∃ (f₀ : 𝓢(Space, ℝ)) (c₀ : ℝ),
      HasCompactSupport f₀ ∧
      tsupport f₀ ⊆ {x : Space | 0 < x 0} ∧
      0 < c₀ ∧
      ∀ᶠ β in 𝓝[>] criticalCoupling,
        c₀ ≤ (∫ T : TemperedField, T (pullTest timeReflection f₀) * T f₀
            ∂(orderedLaw β : Measure TemperedField)) -
          (∫ T : TemperedField, T (pullTest timeReflection f₀)
            ∂(orderedLaw β : Measure TemperedField)) *
          (∫ T : TemperedField, T f₀ ∂(orderedLaw β : Measure TemperedField)) := by
  let pMinus : ℝ := (1 + 2 * Δ) / 2
  let pPlus : ℝ := (2 * Δ + 3 / 2) / 2
  have hpM1 : 1 < pMinus := by dsimp [pMinus]; linarith [h.critical.delta_gt]
  have hpM2 : pMinus < 2 * Δ := by dsimp [pMinus]; linarith [h.critical.delta_gt]
  have hpP1 : 2 * Δ < pPlus := by dsimp [pPlus]; linarith [h.critical.delta_lt]
  have hpP2 : pPlus < 3 / 2 := by dsimp [pPlus]; linarith [h.critical.delta_lt]
  have hpM_pos : 0 < pMinus := by linarith
  obtain ⟨c_A, _, hc_A, _, _, hA_ratio⟩ :=
    h.critical.critical_pair_bounds pMinus pPlus hpM1 hpM2 hpP1 hpP2
  obtain ⟨c_pair, _, hc_pair, _, hpair_near⟩ := h.upstream.pair_near_critical
  obtain ⟨c_b, _, hc_b, _, hb_asymp⟩ := spinNorm_sq_mul_criticalA_le h.critical
  let c_low : ℝ := c_pair * c_A * (7 : ℝ) ^ (-pMinus)
  have hc_low : 0 < c_low := by
    dsimp [c_low]
    exact mul_pos (mul_pos hc_pair hc_A) (Real.rpow_pos_of_pos (by norm_num) _)
  let C_mag : ℝ := (M + 1) ^ 2 / c_b ^ 2
  have hC_mag : 0 ≤ C_mag := by dsimp [C_mag]; positivity
  obtain ⟨r₁, hr₁_pos, _, hr₁_cov⟩ :=
    Sec3MinusAndNonVac.non_vacuum_covariance_pos hpM_pos hc_low hC_mag
  let r₀ : ℝ := min r₁ (1 / 8)
  have hr₀_pos : 0 < r₀ := lt_min hr₁_pos (by norm_num)
  have hr₀_le8 : r₀ ≤ 1 / 8 := min_le_right _ _
  have hr₀_ler₁ : r₀ ≤ r₁ := min_le_left _ _
  let δ_pos : ℝ := c_low * r₀ ^ (-pMinus) - C_mag
  have hδ_pos : 0 < δ_pos := by
    have hrpow : r₁ ^ (-pMinus) ≤ r₀ ^ (-pMinus) :=
      Real.rpow_le_rpow_of_nonpos hr₀_pos hr₀_ler₁ (neg_nonpos.mpr hpM_pos.le)
    have hmul : c_low * r₁ ^ (-pMinus) ≤ c_low * r₀ ^ (-pMinus) :=
      mul_le_mul_of_nonneg_left hrpow hc_low.le
    dsimp [δ_pos]
    linarith
  let f₀ : 𝓢(Space, ℝ) := posBumpTest r₀ hr₀_pos
  let c₀ : ℝ := (1 / 64 : ℝ) * r₀ ^ 6 * δ_pos * c_b ^ 2
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  refine ⟨f₀, c₀, hasCompactSupport_posBumpTest hr₀_pos,
    tsupport_posBumpTest_subset hr₀_pos, hc₀_pos, ?_⟩
  have hR_top := tendsto_lengthScale_atTop h
  have hmag_bdd : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
      |spontMag β * spinNorm (lengthScale β : ℝ)| ≤ M + 1 := by
    have hlt : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        dist (spontMag β * spinNorm (lengthScale β : ℝ)) M < 1 :=
      Metric.tendsto_nhds.mp hmag_lim 1 zero_lt_one
    filter_upwards [hlt] with β hβ
    rw [Real.dist_eq] at hβ
    have := abs_sub_abs_le_abs_sub (spontMag β * spinNorm (lengthScale β : ℝ)) M
    rw [abs_of_pos hM_pos] at this
    linarith
  filter_upwards [hR_top.eventually (eventually_ge_atTop (max (1 : ℝ) (4 / r₀))),
    h.upstream.plus_state_trans_inv,
    h.upstream.plus_trans_inv,
    h.upstream.truncPair_nonneg,
    hpair_near, hmag_bdd] with β hR_big htrans_state htrans_pair htrunc_nn hpair_β hmag_β
  have hR : 1 ≤ (lengthScale β : ℝ) := (le_max_left _ _).trans hR_big
  have hR_r₀ : 4 / r₀ ≤ (lengthScale β : ℝ) := (le_max_right _ _).trans hR_big
  set R_nat : ℕ := lengthScale β
  have hR1 : 1 ≤ R_nat := Nat.one_le_cast.mp hR
  set R : ℝ := (R_nat : ℝ)
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hr₀R_ge4 : 4 ≤ r₀ * R := by
    have := mul_le_mul_of_nonneg_left hR_r₀ hr₀_pos.le
    rwa [mul_div_cancel₀ _ hr₀_pos.ne'] at this
  set s : ℝ := criticalScale R
  have hs_pos : 0 < s := criticalScale_pos h.critical hR
  -- Rewrite covariance on `orderedLaw β` as `plusState_spinSum_cov`.
  let d_refl : Site → ℝ := fun x => s⁻¹ * (pullTest timeReflection f₀) (scaled R x)
  let d_orig : Site → ℝ := fun y => s⁻¹ * f₀ (scaled R y)
  have hd_refl_sum : Summable d_refl :=
    ((hasSum_scaled (decayTest_schwartz (pullTest timeReflection f₀)) hR).summable).mul_left s⁻¹
  have hd_orig_sum : Summable d_orig :=
    ((hasSum_scaled (decayTest_schwartz f₀) hR).summable).mul_left s⁻¹
  have hcov_eq :
      (∫ T : TemperedField, T (pullTest timeReflection f₀) * T f₀
        ∂(orderedLaw β : Measure TemperedField)) -
      (∫ T : TemperedField, T (pullTest timeReflection f₀)
        ∂(orderedLaw β : Measure TemperedField)) *
      (∫ T : TemperedField, T f₀ ∂(orderedLaw β : Measure TemperedField)) =
      ∑' p : Site × Site, d_refl p.1 * d_orig p.2 * truncPair β p.1 p.2 := by
    unfold orderedLaw
    have hc_prod : Continuous fun T : TemperedField =>
        T (pullTest timeReflection f₀) * T f₀ :=
      (continuous_eval _).mul (continuous_eval _)
    rw [ProbabilityMeasure.toMeasure_map,
      integral_map (measurable_blockField s hR).aemeasurable hc_prod.aestronglyMeasurable,
      integral_map (measurable_blockField s hR).aemeasurable
        (continuous_eval (pullTest timeReflection f₀)).aestronglyMeasurable,
      integral_map (measurable_blockField s hR).aemeasurable
        (continuous_eval f₀).aestronglyMeasurable]
    have hbf1 : (fun σ : Site → Bool => blockField s R σ (pullTest timeReflection f₀)) =
        spinSum d_refl := funext fun σ => by
      rw [blockField_apply s hR, spinSum, ← tsum_mul_left]
      exact tsum_congr fun x => by dsimp [d_refl]; ring
    have hbf2 : (fun σ : Site → Bool => blockField s R σ f₀) =
        spinSum d_orig := funext fun σ => by
      rw [blockField_apply s hR, spinSum, ← tsum_mul_left]
      exact tsum_congr fun y => by dsimp [d_orig]; ring
    have hbf_prod : (fun σ : Site → Bool =>
        blockField s R σ (pullTest timeReflection f₀) * blockField s R σ f₀) =
        fun σ => spinSum d_refl σ * spinSum d_orig σ := funext fun σ => by
      rw [← congrFun hbf1 σ, ← congrFun hbf2 σ]
    rw [hbf_prod, hbf1, hbf2]
    exact plusState_spinSum_cov htrans_state hd_refl_sum hd_orig_sum
  rw [hcov_eq]
  -- Summability and nonnegativity of the product series.
  have hterm_nn : ∀ p : Site × Site, 0 ≤ d_refl p.1 * d_orig p.2 * truncPair β p.1 p.2 := by
    intro p
    have h1 : 0 ≤ d_refl p.1 :=
      mul_nonneg (inv_pos.mpr hs_pos).le (posBumpTest_nonneg hr₀_pos _)
    have h2 : 0 ≤ d_orig p.2 :=
      mul_nonneg (inv_pos.mpr hs_pos).le (posBumpTest_nonneg hr₀_pos _)
    exact mul_nonneg (mul_nonneg h1 h2) (htrunc_nn p.1 p.2)
  have hprod_sum : Summable fun p : Site × Site =>
      d_refl p.1 * d_orig p.2 * truncPair β p.1 p.2 := by
    have hde := summable_mul_of_summable_norm hd_refl_sum.norm hd_orig_sum.norm
    refine Summable.of_nonneg_of_le hterm_nn (fun p => ?_) (hde.mul_right 2)
    have h1 : 0 ≤ d_refl p.1 :=
      mul_nonneg (inv_pos.mpr hs_pos).le (posBumpTest_nonneg hr₀_pos _)
    have h2 : 0 ≤ d_orig p.2 :=
      mul_nonneg (inv_pos.mpr hs_pos).le (posBumpTest_nonneg hr₀_pos _)
    have ht_le2 : truncPair β p.1 p.2 ≤ 2 := by
      unfold truncPair
      have hb := norm_integral_le_of_norm_le_const
        (μ := (plusState β : Measure (Site → Bool)))
        (f := fun σ => spin (σ p.1) * spin (σ p.2)) (C := 1)
        (Eventually.of_forall fun σ => by
          rw [Real.norm_eq_abs, abs_mul, abs_spin, abs_spin, one_mul])
      have hb' : |plusPair β p.1 p.2| ≤ 1 := by simpa [plusPair, plusExpect, probReal_univ] using hb
      have hb'' : plusPair β p.1 p.2 ≤ 1 := (le_abs_self _).trans hb'
      nlinarith [sq_nonneg (spontMag β)]
    exact mul_le_mul_of_nonneg_left ht_le2 (mul_nonneg h1 h2)
  -- Obtain inner boxes `B_plus` and `B_minus` where `f₀ = 1`.
  obtain ⟨B_plus, hBplus_card, hBplus_f1, hBplus_sep⟩ :=
    exists_posBump_innerBox hr₀_pos hR0 hr₀R_ge4
  let B_minus : Finset Site := B_plus.map mirror_involutive.toPerm.toEmbedding
  have hBminus_f1 : ∀ x ∈ B_minus, (pullTest timeReflection f₀) (scaled R x) = 1 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    change f₀ (timeReflection (scaled R (mirror y))) = 1
    rw [scaled_mirror, timeReflection_involutive]
    exact hBplus_f1 y hy
  -- Lower bound `truncPair β x y ≥ δ_pos * criticalA R_nat` on `B_minus × B_plus`.
  have hAR_pos : 0 < criticalA R_nat := h.critical.criticalA_pos R_nat
  have hmag_sq_le : spontMag β ^ 2 ≤ C_mag * criticalA R_nat := by
    have hb_lo := (hb_asymp R_nat hR1).1
    have h1 : (spontMag β * spinNorm R) ^ 2 ≤ (M + 1) ^ 2 := by
      rw [← sq_abs (spontMag β * spinNorm R)]
      exact pow_le_pow_left₀ (abs_nonneg _) hmag_β 2
    have h2 : spontMag β ^ 2 * c_b ^ 2 ≤ (M + 1) ^ 2 * criticalA R_nat := by
      calc spontMag β ^ 2 * c_b ^ 2
          ≤ spontMag β ^ 2 * (spinNorm R ^ 2 * criticalA R_nat) :=
            mul_le_mul_of_nonneg_left hb_lo (sq_nonneg _)
        _ = (spontMag β * spinNorm R) ^ 2 * criticalA R_nat := by ring
        _ ≤ (M + 1) ^ 2 * criticalA R_nat :=
            mul_le_mul_of_nonneg_right h1 hAR_pos.le
    rw [show C_mag * criticalA R_nat = ((M + 1) ^ 2 * criticalA R_nat) / c_b ^ 2 by
      dsimp [C_mag]; ring]
    exact (le_div_iff₀ (pow_pos hc_b 2)).mpr h2
  have htrunc_box_ge : ∀ x ∈ B_minus, ∀ y ∈ B_plus,
      δ_pos * criticalA R_nat ≤ truncPair β x y := by
    intro x hx y hy
    obtain ⟨x', hx', rfl⟩ := Finset.mem_map.mp hx
    change δ_pos * criticalA R_nat ≤ truncPair β (mirror x') y
    set w : Site := y - mirror x'
    have htrans_xy : truncPair β (mirror x') y = truncPair β 0 w := by
      have ht := (htrans_pair 0 w (mirror x')).2
      have hw : w + mirror x' = y := sub_add_cancel y (mirror x')
      rw [zero_add, hw] at ht
      exact ht
    rw [htrans_xy]
    obtain ⟨hw_ne, hL_ge1, hL_real_le⟩ := hBplus_sep x' hx' y hy
    set L : ℕ := supNorm w
    have hL_le_R : L ≤ R_nat := by
      have h7 : 7 * r₀ * R ≤ R := by
        have := mul_le_mul_of_nonneg_right (show 7 * r₀ ≤ 1 by linarith) hR0.le
        linarith
      exact Nat.cast_le.mp (hL_real_le.trans h7)
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hL_ge1)
    have h7r₀_pos : 0 < 7 * r₀ := mul_pos (by norm_num) hr₀_pos
    have hpair_lo : c_low * r₀ ^ (-pMinus) * criticalA R_nat ≤ plusPair β 0 w := by
      have h1 : c_pair * criticalA L ≤ plusPair β 0 w := (hpair_β w hw_ne).1
      have h2 := (hA_ratio L R_nat hL_ge1 hL_le_R).1
      have h3 : (7 * r₀)⁻¹ ≤ R / (L : ℝ) := by
        rw [inv_eq_one_div, div_le_div_iff₀ h7r₀_pos hL_pos]
        linarith
      have hpow : (7 * r₀) ^ (-pMinus) ≤ (R / (L : ℝ)) ^ pMinus := by
        rw [Real.rpow_neg h7r₀_pos.le, ← Real.inv_rpow h7r₀_pos.le]
        exact Real.rpow_le_rpow (inv_nonneg.mpr h7r₀_pos.le) h3 hpM_pos.le
      have hpow_split : (7 * r₀) ^ (-pMinus) = (7 : ℝ) ^ (-pMinus) * r₀ ^ (-pMinus) :=
        Real.mul_rpow (by norm_num) hr₀_pos.le
      have hAL : c_A * ((7 : ℝ) ^ (-pMinus) * r₀ ^ (-pMinus)) * criticalA R_nat ≤ criticalA L := by
        have hm := (le_div_iff₀ hAR_pos).mp
          ((mul_le_mul_of_nonneg_left hpow hc_A.le).trans h2)
        rwa [hpow_split] at hm
      calc c_low * r₀ ^ (-pMinus) * criticalA R_nat
          = c_pair * (c_A * ((7 : ℝ) ^ (-pMinus) * r₀ ^ (-pMinus)) * criticalA R_nat) := by
            dsimp [c_low]; ring
        _ ≤ c_pair * criticalA L := mul_le_mul_of_nonneg_left hAL hc_pair.le
        _ ≤ plusPair β 0 w := h1
    unfold truncPair
    dsimp [δ_pos]
    linarith
  -- Sum over `B_minus ×ˢ B_plus` and conclude `c₀ ≤ ∑' p, ...`.
  have hsum_ge_box := hprod_sum.sum_le_tsum (B_minus ×ˢ B_plus) fun p _ => hterm_nn p
  refine le_trans ?_ hsum_ge_box
  rw [Finset.sum_product]
  have hbox_term : ∀ x ∈ B_minus, ∀ y ∈ B_plus,
      s⁻¹ ^ 2 * (δ_pos * criticalA R_nat) ≤ d_refl x * d_orig y * truncPair β x y := by
    intro x hx y hy
    dsimp [d_refl, d_orig]
    rw [hBminus_f1 x hx, hBplus_f1 y hy, mul_one, ← sq]
    exact mul_le_mul_of_nonneg_left (htrunc_box_ge x hx y hy) (sq_nonneg _)
  have hbox_sum :
      ((B_minus.card : ℝ) * (B_plus.card : ℝ)) * (s⁻¹ ^ 2 * (δ_pos * criticalA R_nat)) ≤
        ∑ x ∈ B_minus, ∑ y ∈ B_plus, d_refl x * d_orig y * truncPair β x y := by
    calc ((B_minus.card : ℝ) * (B_plus.card : ℝ)) * (s⁻¹ ^ 2 * (δ_pos * criticalA R_nat))
        = ∑ _x ∈ B_minus, ∑ _y ∈ B_plus, (s⁻¹ ^ 2 * (δ_pos * criticalA R_nat)) := by
          simp only [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ x ∈ B_minus, ∑ y ∈ B_plus, d_refl x * d_orig y * truncPair β x y :=
          Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => hbox_term x hx y hy
  have hcard_eq : B_minus.card = B_plus.card := Finset.card_map _
  have hcard_prod_ge :
      ((1 / 8 : ℝ) * r₀ ^ 3 * R ^ 3) ^ 2 ≤ (B_minus.card : ℝ) * (B_plus.card : ℝ) := by
    rw [hcard_eq, sq]
    exact mul_le_mul hBplus_card hBplus_card (by positivity) (Nat.cast_nonneg _)
  have hb_lo := (hb_asymp R_nat hR1).1
  calc c₀
      = (1 / 64 : ℝ) * r₀ ^ 6 * δ_pos * c_b ^ 2 := rfl
    _ ≤ (1 / 64 : ℝ) * r₀ ^ 6 * δ_pos * (spinNorm R ^ 2 * criticalA R_nat) :=
        mul_le_mul_of_nonneg_left hb_lo (by positivity)
    _ = ((1 / 8 : ℝ) * r₀ ^ 3 * R ^ 3) ^ 2 * (s⁻¹ ^ 2 * (δ_pos * criticalA R_nat)) := by
        dsimp [s]; unfold spinNorm; ring
    _ ≤ ((B_minus.card : ℝ) * (B_plus.card : ℝ)) * (s⁻¹ ^ 2 * (δ_pos * criticalA R_nat)) :=
        mul_le_mul_of_nonneg_right hcard_prod_ge (by positivity)
    _ ≤ ∑ x ∈ B_minus, ∑ y ∈ B_plus, d_refl x * d_orig y * truncPair β x y := hbox_sum

/-! ### 8. Complete Section 3 Lattice-to-Continuum Bridge Assembly -/

/-- Complete assembly feeding our proved Section 3 lattice-to-continuum theorems directly into
`isOrderedScalingLimit_of_tight_moments_and_decay`. -/
theorem isOrderedScalingLimit_of_moments_and_lattice_decay {Δ E δ M c_dec C_dec : ℝ}
    (h : Stage1PublishedInputs Δ E δ)
    (hM_pos : 0 < M) (hc_dec : 0 < c_dec) (hC_dec : 0 < C_dec)
    (hmag_lim : Tendsto (fun β : ℝ => spontMag β * spinNorm (lengthScale β : ℝ))
      (𝓝[>] criticalCoupling) (𝓝 M))
    (hdecay : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, ∀ x y : Site,
      0 ≤ truncPair β x y ∧
      (supDist x y ≤ lengthScale β →
        truncPair β x y ≤ C_dec * criticalA (max (supDist x y) 1)) ∧
      (lengthScale β ≤ supDist x y →
        truncPair β x y ≤
          C_dec * criticalA (lengthScale β) *
            Real.exp (-(c_dec * (supDist x y : ℝ) / (lengthScale β : ℝ)))))
    (hmom : ∀ (f : 𝓢(Space, ℝ)) (k : ℕ), ∃ m : ℝ,
      Tendsto (fun β : ℝ =>
          ∫ T : TemperedField, (T f) ^ k ∂(orderedLaw β : Measure TemperedField))
        (𝓝[>] criticalCoupling) (𝓝 m))
    (heuclid_mom : ∀ (g : Space ≃ᵃⁱ[ℝ] Space) (f : 𝓢(Space, ℝ)) (k : ℕ),
      Tendsto (fun β : ℝ =>
          (∫ T : TemperedField, (T (pullTest g f)) ^ k ∂(orderedLaw β : Measure TemperedField)) -
          (∫ T : TemperedField, (T f) ^ k ∂(orderedLaw β : Measure TemperedField)))
        (𝓝[>] criticalCoupling) (𝓝 0)) :
    ∃ X : ProbabilityMeasure TemperedField, IsOrderedScalingLimit X M := by
  obtain ⟨c_gap, hc_gap, hlip⟩ := lipschitz_decay_orderedLaw h hc_dec hC_dec hdecay
  exact isOrderedScalingLimit_of_tight_moments_and_decay
    hM_pos hc_gap
    h.upstream.plus_state_exists
    h.upstream.minus_state_exists
    (tendsto_lengthScale_atTop h)
    (tight_orderedLaw_of_decay h hc_dec hC_dec hmag_lim hdecay)
    (exp_moment_orderedLaw_of_decay h hc_dec hC_dec hmag_lim hdecay)
    hmom
    heuclid_mom
    (tendsto_mean_orderedLaw h hmag_lim)
    (reflection_positive_orderedLaw h)
    hlip
    (nonvac_cov_orderedLaw h hM_pos hmag_lim)

end IsingOrderedGap
