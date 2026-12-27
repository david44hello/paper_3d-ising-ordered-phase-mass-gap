-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Earlier material and modification notices are listed in NOTICE.
module

public import IsingOrderedGap.Defs.Core
public import IsingOrderedGap.Proofs.Ising.FieldLaw
public import IsingOrderedGap.Proofs.Ising.SchwartzSeparable
public import IsingOrderedGap.Proofs.Ising.FieldMoments
public import IsingOrderedGap.Proofs.Ising.CylinderDecay
public import IsingOrderedGap.Proofs.Ising.FieldHilbert
public import IsingOrderedGap.Proofs.FieldConstruction
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Section 3 Tightness, Characteristic Functional Limit, and Constructive QFT Mass-Gap Bridge

Formalization of **Theorem 3.1 Step 5** (the paper, public v3, Stage 1),
bridging the lattice / rescaled-field estimates on `orderedLaw β` (`β ↓ β_c`) to the continuum
Osterwalder–Schrader Euclidean QFT predicates `IsOrderedScalingLimit` and `HasNontrivialMassGap`:

1. `tendsto_charFun_of_moments_and_exp_bound`:
   Convergence of the characteristic functional `β ↦ ∫ T, exp(i T(f)) ∂(μ β)` as `β ↓ β_c`
   from convergence of 1D moments `∫ T, (T f)^k ∂(μ β)` and uniform exponential moment bounds
   `∫ T, exp(a T(f)) ∂(μ β) ≤ exp(C_f (|a| + a^2))`.
2. `exists_limit_law_of_tight_and_charFun`:
   Existence and uniqueness of a weak limit law `X : ProbabilityMeasure TemperedField` along
   `𝓝[>] β_c` from uniform tightness on compact polar sets (`polarSet (K • p)`) and pointwise
   convergence of characteristic functionals, via Mathlib's Prokhorov theorem
   (`isCompact_closure_of_isTightMeasureSet`), `FieldLaw.law_ext`, and
   `SchwartzSeparable.secondCountable_schwartz`.
3. `isOrderedScalingLimit_of_tight_moments_and_decay`:
   Full assembly of `∃ X : ProbabilityMeasure TemperedField, IsOrderedScalingLimit X M` combining
   (1), (2), `FieldMoments.integrable_and_tendsto_of_sq_le` (joint Schwartz moments & mean
   `M * ∫ f`), Euclidean invariance from `FieldLaw.law_ext`, reflection positivity via
   `FieldMoments.tendsto_integral_of_bounded`, non-vacuum cylinder truncation from
   `Cov(X(θ f₀), X(f₀)) > 0`, and `CylinderDecay.mem_closure_centred` +
   `FieldHilbert.exists_nontrivial_mass_gap_of_cylinder_decay` from Lipschitz cylinder
   exponential decay.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap ComplexConjugate InnerProductSpace BigOperators ENNReal NNReal

namespace IsingOrderedGap

/-! ### 1. Characteristic functional convergence from moments and exponential bounds -/

/-- Continuity of `T ↦ exp(T(f) * i)` on `TemperedField`. -/
theorem continuous_exp_mul_I (f : 𝓢(Space, ℝ)) :
    Continuous fun T : TemperedField => Complex.exp ((T f : ℝ) * Complex.I) := by
  have := continuous_eval f
  fun_prop

/-- Characteristic functional `Q ↦ ∫ T, exp(T(f) * i) ∂Q` of a probability law on `TemperedField`. -/
noncomputable def fieldChar (f : 𝓢(Space, ℝ)) (Q : ProbabilityMeasure TemperedField) : ℂ :=
  ∫ T : TemperedField, Complex.exp ((T f : ℝ) * Complex.I) ∂(Q : Measure TemperedField)

/-- `fieldChar f` is continuous with respect to weak convergence of probability measures. -/
theorem continuous_fieldChar (f : 𝓢(Space, ℝ)) : Continuous (fieldChar f) := by
  refine continuous_iff_continuousAt.mpr fun Q => ?_
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp
    (tendsto_id (x := 𝓝 Q))
    (BoundedContinuousFunction.ofNormedAddCommGroup _
      (continuous_exp_mul_I f) 1 fun T => (Complex.norm_exp_ofReal_mul_I _).le)

/-- Two probability laws on `TemperedField` with the same characteristic functional are equal. -/
theorem law_eq_of_fieldChar {P Q : ProbabilityMeasure TemperedField}
    (h : ∀ f : 𝓢(Space, ℝ), fieldChar f P = fieldChar f Q) : P = Q := by
  have := secondCountable_schwartz
  exact Subtype.ext (law_ext (P : Measure TemperedField) (Q : Measure TemperedField) h)

/-- Uniform pointwise Taylor/power-series domination:
`‖(i x)^k / k!‖ = |x|^k / k! = (1/2)^k * (2 |x|)^k / k! ≤ (1/2)^k * (exp(2 x) + exp(-2 x))`. -/
theorem norm_pow_mul_I_div_factorial_le (x : ℝ) (k : ℕ) :
    ‖(((x : ℝ) : ℂ) * Complex.I) ^ k / (k.factorial : ℂ)‖ ≤
      (1 / 2 : ℝ) ^ k * (Real.exp (2 * x) + Real.exp ((-2) * x)) := by
  have hnorm : ‖(((x : ℝ) : ℂ) * Complex.I) ^ k / (k.factorial : ℂ)‖ =
      |x| ^ k / (k.factorial : ℝ) := by
    rw [norm_div, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_I, mul_one, Complex.norm_natCast]
  rw [hnorm]
  have hsplit : |x| ^ k / (k.factorial : ℝ) =
      (1 / 2 : ℝ) ^ k * ((2 * |x|) ^ k / (k.factorial : ℝ)) := by
    rw [← mul_div_assoc, ← mul_pow]
    congr 2
    ring
  rw [hsplit]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hexp1 : (2 * |x|) ^ k / (k.factorial : ℝ) ≤ Real.exp (2 * |x|) :=
    Real.pow_div_factorial_le_exp (x := 2 * |x|) (by positivity) k
  have hexp2 : Real.exp (2 * |x|) ≤ Real.exp (2 * x) + Real.exp ((-2) * x) := by
    have habs : 2 * |x| = |2 * x| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [habs, show (-2 : ℝ) * x = -(2 * x) by ring]
    exact Real.exp_abs_le (2 * x)
  exact hexp1.trans hexp2

/-- Also controls truncated Taylor remainders `‖exp(i x) - ∑_{k < N} (i x)^k / k!‖` via the tail
sum `∑'_{k ≥ N} |x|^k / k! ≤ (1/2)^N * 2 * (exp(2 x) + exp(-2 x))`, and expands the characteristic
functional directly into its convergent moment power series whenever `exp(±2 T(f))` are integrable. -/
theorem charFun_eq_moment_tsum (ρ : Measure TemperedField) [IsProbabilityMeasure ρ]
    (f : 𝓢(Space, ℝ))
    (hpos : Integrable (fun T : TemperedField => Real.exp (2 * T f)) ρ)
    (hneg : Integrable (fun T : TemperedField => Real.exp ((-2) * T f)) ρ) :
    ∫ T : TemperedField, Complex.exp ((T f : ℝ) * Complex.I) ∂ρ =
      ∑' k : ℕ, (Complex.I ^ k / (k.factorial : ℂ)) *
        ((∫ T : TemperedField, (T f) ^ k ∂ρ : ℝ) : ℂ) := by
  let term : ℕ → TemperedField → ℂ := fun k T =>
    (((T f : ℝ) : ℂ) * Complex.I) ^ k / (k.factorial : ℂ)
  have hterm_cont : ∀ k : ℕ, Continuous (term k) := fun k => by
    have := continuous_eval f
    dsimp [term]
    fun_prop
  have hdom : Integrable (fun T : TemperedField =>
      Real.exp (2 * T f) + Real.exp ((-2) * T f)) ρ := hpos.add hneg
  have hterm_int : ∀ k : ℕ, Integrable (term k) ρ := fun k =>
    (hdom.const_mul ((1 / 2 : ℝ) ^ k)).mono' (hterm_cont k).aestronglyMeasurable
      (Eventually.of_forall fun T => norm_pow_mul_I_div_factorial_le (T f) k)
  have hsum_norm : Summable fun k : ℕ => ∫ T : TemperedField, ‖term k T‖ ∂ρ := by
    refine Summable.of_nonneg_of_le
      (fun k => integral_nonneg fun T => norm_nonneg _)
      (fun k => ?_)
      (summable_geometric_two.mul_right
        (∫ T : TemperedField, (Real.exp (2 * T f) + Real.exp ((-2) * T f)) ∂ρ))
    rw [← integral_const_mul]
    exact integral_mono (hterm_int k).norm (hdom.const_mul _)
      (fun T => norm_pow_mul_I_div_factorial_le (T f) k)
  have hhasSum := hasSum_integral_of_summable_integral_norm hterm_int hsum_norm
  have hexp_pt : ∀ T : TemperedField,
      ∑' k : ℕ, term k T = Complex.exp ((T f : ℝ) * Complex.I) := fun T => by
    have h1 := NormedSpace.expSeries_div_hasSum_exp (((T f : ℝ) : ℂ) * Complex.I)
    rw [← Complex.exp_eq_exp_ℂ] at h1
    exact h1.tsum_eq
  simp only [hexp_pt] at hhasSum
  rw [← hhasSum.tsum_eq]
  refine tsum_congr fun k => ?_
  have hfactor : ∀ T : TemperedField,
      term k T = (Complex.I ^ k / (k.factorial : ℂ)) * (((T f) ^ k : ℝ) : ℂ) := fun T => by
    dsimp [term]
    push_cast
    ring
  simp_rw [hfactor]
  rw [integral_const_mul, integral_complex_ofReal]

/-- Single-test-function characteristic functional convergence with explicit moment-series limit. -/
theorem tendsto_charFun_apply_of_moments_and_exp_bound
    {β_c : ℝ} (μ : ℝ → ProbabilityMeasure TemperedField) (f : 𝓢(Space, ℝ))
    {C_f : ℝ} (_hC_f : 0 ≤ C_f)
    (hexp : ∀ a : ℝ, ∀ᶠ β in 𝓝[>] β_c,
      Integrable (fun T : TemperedField => Real.exp (a * T f)) (μ β : Measure TemperedField) ∧
      ∫ T : TemperedField, Real.exp (a * T f) ∂(μ β : Measure TemperedField) ≤
        Real.exp (C_f * (|a| + a ^ 2)))
    {m : ℕ → ℝ}
    (hmom : ∀ k : ℕ,
      Tendsto (fun β : ℝ => ∫ T : TemperedField, (T f) ^ k ∂(μ β : Measure TemperedField))
        (𝓝[>] β_c) (𝓝 (m k))) :
    Tendsto (fun β : ℝ =>
        ∫ T : TemperedField, Complex.exp ((T f : ℝ) * Complex.I) ∂(μ β : Measure TemperedField))
      (𝓝[>] β_c)
      (𝓝 (∑' k : ℕ, (Complex.I ^ k / (k.factorial : ℂ)) * ((m k : ℝ) : ℂ))) := by
  let B : ℝ := 2 * Real.exp (6 * C_f)
  have h2 := hexp 2
  have hm2 := hexp (-2)
  have hdom_sum : Summable fun k : ℕ => (1 / 2 : ℝ) ^ k * B :=
    summable_geometric_two.mul_right B
  have hterm_lim : ∀ k : ℕ,
      Tendsto (fun β : ℝ => (Complex.I ^ k / (k.factorial : ℂ)) *
          ((∫ T : TemperedField, (T f) ^ k ∂(μ β : Measure TemperedField) : ℝ) : ℂ))
        (𝓝[>] β_c)
        (𝓝 ((Complex.I ^ k / (k.factorial : ℂ)) * ((m k : ℝ) : ℂ))) := fun k =>
    ((Complex.continuous_ofReal.tendsto (m k)).comp (hmom k)).const_mul _
  have hterm_bdd : ∀ᶠ β in 𝓝[>] β_c, ∀ k : ℕ,
      ‖(Complex.I ^ k / (k.factorial : ℂ)) *
        ((∫ T : TemperedField, (T f) ^ k ∂(μ β : Measure TemperedField) : ℝ) : ℂ)‖ ≤
        (1 / 2 : ℝ) ^ k * B := by
    filter_upwards [h2, hm2] with β hβ2 hβm2 k
    have hrew : (Complex.I ^ k / (k.factorial : ℂ)) *
        ((∫ T : TemperedField, (T f) ^ k ∂(μ β : Measure TemperedField) : ℝ) : ℂ) =
        ∫ T : TemperedField,
          (((T f : ℝ) : ℂ) * Complex.I) ^ k / (k.factorial : ℂ)
          ∂(μ β : Measure TemperedField) := by
      rw [← integral_complex_ofReal, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun T => ?_)
      push_cast
      ring
    rw [hrew]
    have hdom_β : Integrable (fun T : TemperedField =>
        Real.exp (2 * T f) + Real.exp ((-2) * T f)) (μ β : Measure TemperedField) :=
      hβ2.1.add hβm2.1
    refine (norm_integral_le_of_norm_le (hdom_β.const_mul ((1 / 2 : ℝ) ^ k))
      (Eventually.of_forall fun T => norm_pow_mul_I_div_factorial_le (T f) k)).trans ?_
    rw [integral_const_mul, integral_add hβ2.1 hβm2.1]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h6_pos : C_f * (|(2 : ℝ)| + (2 : ℝ) ^ 2) = 6 * C_f := by norm_num; ring
    have h6_neg : C_f * (|(-2 : ℝ)| + (-2 : ℝ) ^ 2) = 6 * C_f := by norm_num; ring
    have hb1 : ∫ T : TemperedField, Real.exp (2 * T f) ∂(μ β : Measure TemperedField) ≤
        Real.exp (6 * C_f) := hβ2.2.trans_eq (congrArg Real.exp h6_pos)
    have hb2 : ∫ T : TemperedField, Real.exp ((-2) * T f) ∂(μ β : Measure TemperedField) ≤
        Real.exp (6 * C_f) := hβm2.2.trans_eq (congrArg Real.exp h6_neg)
    dsimp [B]
    linarith
  have htsum := tendsto_tsum_of_dominated_convergence hdom_sum hterm_lim hterm_bdd
  refine htsum.congr' ?_
  filter_upwards [h2, hm2] with β hβ2 hβm2
  exact (charFun_eq_moment_tsum (μ β : Measure TemperedField) f hβ2.1 hβm2.1).symm

/-- **Theorem 1 (`tendsto_charFun_of_moments_and_exp_bound`):**
Given a family of probability measures `μ : ℝ → ProbabilityMeasure TemperedField` along `𝓝[>] β_c`,
if for every `f : 𝓢(Space, ℝ)` the exponential moments `∫ exp(a T(f)) ∂(μ β)` are uniformly
bounded by `exp(C_f (|a| + a^2))` eventually as `β ↓ β_c` and every moment `∫ (T f)^k ∂(μ β)`
converges as `β ↓ β_c`, then the characteristic functional `β ↦ ∫ T, exp(T(f) * i) ∂(μ β)`
converges to a limit `χ(f) : ℂ` for every `f : 𝓢(Space, ℝ)`. -/
theorem tendsto_charFun_of_moments_and_exp_bound
    {β_c : ℝ} (μ : ℝ → ProbabilityMeasure TemperedField)
    (hexp : ∀ f : 𝓢(Space, ℝ), ∃ C_f : ℝ, 0 ≤ C_f ∧
      ∀ a : ℝ, ∀ᶠ β in 𝓝[>] β_c,
        Integrable (fun T : TemperedField => Real.exp (a * T f)) (μ β : Measure TemperedField) ∧
        ∫ T : TemperedField, Real.exp (a * T f) ∂(μ β : Measure TemperedField) ≤
          Real.exp (C_f * (|a| + a ^ 2)))
    (hmom : ∀ (f : 𝓢(Space, ℝ)) (k : ℕ), ∃ m : ℝ,
      Tendsto (fun β : ℝ => ∫ T : TemperedField, (T f) ^ k ∂(μ β : Measure TemperedField))
        (𝓝[>] β_c) (𝓝 m)) :
    ∃ χ : 𝓢(Space, ℝ) → ℂ, ∀ f : 𝓢(Space, ℝ),
      Tendsto (fun β : ℝ =>
          ∫ T : TemperedField, Complex.exp ((T f : ℝ) * Complex.I) ∂(μ β : Measure TemperedField))
        (𝓝[>] β_c) (𝓝 (χ f)) := by
  choose C_f hC_f hexp_f using hexp
  choose m hm using hmom
  refine ⟨fun f => ∑' k : ℕ, (Complex.I ^ k / (k.factorial : ℂ)) * ((m f k : ℝ) : ℂ), fun f => ?_⟩
  exact tendsto_charFun_apply_of_moments_and_exp_bound μ f (hC_f f) (hexp_f f) (hm f)

/-! ### 2. Unique weak limit law from polar tightness and characteristic functional convergence -/

/-- Every single probability measure on `TemperedField` is tight on finite unions of compact
polar sets (from `FieldLaw.exists_countable_polar_cover`). -/
private theorem exists_isCompact_compl_le_single (Q : ProbabilityMeasure TemperedField)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ C : Set TemperedField, IsCompact C ∧ (Q : Measure TemperedField) Cᶜ ≤ ε := by
  obtain ⟨q, hq_cont, hq_cover⟩ := exists_countable_polar_cover
  let A : ℕ → Set TemperedField := fun N => ⋃ n ∈ Iic N, polarSet (q n)
  have hA_comp : ∀ N : ℕ, IsCompact (A N) := fun N =>
    (finite_Iic N).isCompact_biUnion fun n _ => isCompact_polarSet (q n) (hq_cont n)
  have hA_closed : ∀ N : ℕ, IsClosed (A N) := fun N => (hA_comp N).isClosed
  have hA_mono : Monotone A := fun M N hMN =>
    biUnion_mono (fun n hn => le_trans hn hMN) (fun _ _ => Subset.rfl)
  have hAc_anti : Antitone (fun N : ℕ => (A N)ᶜ) := fun M N hMN =>
    compl_subset_compl.mpr (hA_mono hMN)
  have hAc_inter : (⋂ N : ℕ, (A N)ᶜ) = ∅ := by
    rw [← compl_iUnion, compl_empty_iff]
    ext T
    refine ⟨fun _ => mem_univ T, fun _ => ?_⟩
    have hT : T ∈ ⋃ n : ℕ, polarSet (q n) := by rw [hq_cover]; exact mem_univ T
    obtain ⟨n, hn⟩ := mem_iUnion.mp hT
    exact mem_iUnion.mpr ⟨n, mem_biUnion (mem_Iic.mpr le_rfl) hn⟩
  have hlim : Tendsto (fun N : ℕ => (Q : Measure TemperedField) (A N)ᶜ) atTop (𝓝 0) := by
    have h1 := tendsto_measure_iInter_atTop (μ := (Q : Measure TemperedField))
      (s := fun N : ℕ => (A N)ᶜ)
      (fun N => (hA_closed N).measurableSet.compl.nullMeasurableSet)
      hAc_anti
      ⟨0, measure_ne_top (Q : Measure TemperedField) _⟩
    simpa only [Function.comp_def, hAc_inter, measure_empty] using h1
  obtain ⟨N, hN⟩ := (hlim.eventually (Iio_mem_nhds hε)).exists
  exact ⟨A N, hA_comp N, le_of_lt hN⟩

/-- Any sequence `β : ℕ → ℝ` converging to `𝓝[>] β_c` maps under a polar-tight family `μ` to a
tight set of probability measures on `TemperedField`. -/
private theorem isTightMeasureSet_range_of_tendsto
    {β_c : ℝ} {μ : ℝ → ProbabilityMeasure TemperedField}
    {p : Seminorm ℝ 𝓢(Space, ℝ)} (hp : Continuous p)
    (htight : ∀ ε > 0, ∃ K : NNReal, ∀ᶠ b in 𝓝[>] β_c,
      (μ b : Measure TemperedField) (polarSet (K • p))ᶜ ≤ ENNReal.ofReal ε)
    {β : ℕ → ℝ} (hβ : Tendsto β atTop (𝓝[>] β_c)) :
    IsTightMeasureSet {((Q : ProbabilityMeasure TemperedField) : Measure TemperedField) |
      Q ∈ Set.range (fun n : ℕ => μ (β n))} := by
  refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun ε hε => ?_
  rcases eq_or_ne ε ∞ with rfl | hε_top
  · exact ⟨∅, isCompact_empty, fun _ _ => le_top⟩
  have hε_real : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
  obtain ⟨K, hK⟩ := htight ε.toReal hε_real
  have hK_seq : ∀ᶠ n : ℕ in atTop,
      (μ (β n) : Measure TemperedField) (polarSet (K • p))ᶜ ≤ ε := by
    filter_upwards [hβ.eventually hK] with n hn
    simpa only [ENNReal.ofReal_toReal hε_top] using hn
  obtain ⟨M, hM⟩ := eventually_atTop.mp hK_seq
  choose C hC_comp hC_le using fun i : Fin M => exists_isCompact_compl_le_single (μ (β i)) hε
  let K_tot : Set TemperedField := polarSet (K • p) ∪ ⋃ i : Fin M, C i
  have hKp_cont : Continuous (K • p) := continuous_const.mul hp
  have hKtot_comp : IsCompact K_tot :=
    (isCompact_polarSet (K • p) hKp_cont).union (isCompact_iUnion hC_comp)
  refine ⟨K_tot, hKtot_comp, ?_⟩
  rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
  by_cases hn : n < M
  · let i : Fin M := ⟨n, hn⟩
    have hsub : K_totᶜ ⊆ (C i)ᶜ :=
      compl_subset_compl.mpr ((subset_iUnion C i).trans subset_union_right)
    exact (measure_mono hsub).trans (hC_le i)
  · have hsub : K_totᶜ ⊆ (polarSet (K • p))ᶜ :=
      compl_subset_compl.mpr subset_union_left
    exact (measure_mono hsub).trans (hM n (le_of_not_gt hn))

/-- **Theorem 2 (`exists_limit_law_of_tight_and_charFun`):**
If `μ : ℝ → ProbabilityMeasure TemperedField` is uniformly tight on compact polar sets along
`𝓝[>] β_c` and its characteristic functional converges pointwise to `χ : 𝓢(Space, ℝ) → ℂ`,
then there exists a unique `X : ProbabilityMeasure TemperedField` such that
`Tendsto μ (𝓝[>] β_c) (𝓝 X)`. -/
theorem exists_limit_law_of_tight_and_charFun
    {β_c : ℝ} (μ : ℝ → ProbabilityMeasure TemperedField)
    (htight : ∃ p : Seminorm ℝ 𝓢(Space, ℝ), Continuous p ∧ ∀ ε > 0, ∃ K : NNReal,
      ∀ᶠ β in 𝓝[>] β_c,
        (μ β : Measure TemperedField) (polarSet (K • p))ᶜ ≤ ENNReal.ofReal ε)
    {χ : 𝓢(Space, ℝ) → ℂ}
    (hchar : ∀ f : 𝓢(Space, ℝ),
      Tendsto (fun β : ℝ =>
          ∫ T : TemperedField, Complex.exp ((T f : ℝ) * Complex.I) ∂(μ β : Measure TemperedField))
        (𝓝[>] β_c) (𝓝 (χ f))) :
    ∃! X : ProbabilityMeasure TemperedField, Tendsto μ (𝓝[>] β_c) (𝓝 X) := by
  obtain ⟨p, hp, htight_p⟩ := htight
  -- Step 1: Extract a candidate limit `X` along `β₀ n = β_c + 1 / (n + 1)`.
  let β₀ : ℕ → ℝ := fun n => β_c + 1 / ((n : ℝ) + 1)
  have hβ₀_gt : ∀ n : ℕ, β_c < β₀ n := fun n => by
    dsimp [β₀]
    have : 0 < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have hβ₀_nhds : Tendsto β₀ atTop (𝓝 β_c) := by
    have hinv : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [β₀, add_zero] using tendsto_const_nhds.add hinv
  have hβ₀ : Tendsto β₀ atTop (𝓝[>] β_c) :=
    tendsto_nhdsWithin_iff.mpr ⟨hβ₀_nhds, Eventually.of_forall hβ₀_gt⟩
  have hcomp₀ : IsCompact (closure (Set.range (fun n : ℕ => μ (β₀ n)))) :=
    isCompact_closure_of_isTightMeasureSet (isTightMeasureSet_range_of_tendsto hp htight_p hβ₀)
  have hmem₀ : ∀ᶠ n : ℕ in atTop, μ (β₀ n) ∈ closure (Set.range (fun m : ℕ => μ (β₀ m))) :=
    Eventually.of_forall fun n => subset_closure ⟨n, rfl⟩
  -- Every sequential cluster point along any sequence `β → β_c⁺` has characteristic functional `χ`.
  have hcluster_char : ∀ {β : ℕ → ℝ}, Tendsto β atTop (𝓝[>] β_c) →
      ∀ Q : ProbabilityMeasure TemperedField,
        MapClusterPt Q atTop (fun n : ℕ => μ (β n)) →
        ∀ f : 𝓢(Space, ℝ), fieldChar f Q = χ f := by
    intro β hβ Q hQ f
    have h1 := hQ.continuousAt_comp (continuous_fieldChar f).continuousAt
    exact eq_of_nhds_neBot (ClusterPt.mono h1 ((hchar f).comp hβ))
  obtain ⟨X, -, hX_cl⟩ := hcomp₀.exists_mapClusterPt_of_frequently hmem₀.frequently
  have hX_char : ∀ f : 𝓢(Space, ℝ), fieldChar f X = χ f := hcluster_char hβ₀ X hX_cl
  -- Step 2: Prove `Tendsto μ (𝓝[>] β_c) (𝓝 X)` by sequential compactness + unique cluster point.
  have hX_tendsto : Tendsto μ (𝓝[>] β_c) (𝓝 X) := by
    rw [tendsto_nhds]
    intro U hU_open hXU
    by_contra hnot
    have hex : ∀ n : ℕ, ∃ b : ℝ, β_c < b ∧ b < β_c + 1 / ((n : ℝ) + 1) ∧ μ b ∉ U := by
      intro n
      by_contra h_all
      push Not at h_all
      apply hnot
      have hIoo : Ioo β_c (β_c + 1 / ((n : ℝ) + 1)) ∈ 𝓝[>] β_c := by
        have hlt : β_c < β_c + 1 / ((n : ℝ) + 1) := hβ₀_gt n
        exact Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hlt))
      filter_upwards [hIoo] with b hb
      exact h_all b hb.1 hb.2
    choose β hβ_lo hβ_hi hβ_notU using hex
    have hβ_lim : Tendsto β atTop (𝓝 β_c) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hβ₀_nhds
        (fun n => (hβ_lo n).le) (fun n => (hβ_hi n).le)
    have hβ_within : Tendsto β atTop (𝓝[>] β_c) :=
      tendsto_nhdsWithin_iff.mpr ⟨hβ_lim, Eventually.of_forall hβ_lo⟩
    have hcomp : IsCompact (closure (Set.range (fun n : ℕ => μ (β n)))) :=
      isCompact_closure_of_isTightMeasureSet
        (isTightMeasureSet_range_of_tendsto hp htight_p hβ_within)
    have hmem : ∀ᶠ n : ℕ in atTop, μ (β n) ∈ closure (Set.range (fun m : ℕ => μ (β m))) :=
      Eventually.of_forall fun n => subset_closure ⟨n, rfl⟩
    have hseq_tendsto : Tendsto (fun n : ℕ => μ (β n)) atTop (𝓝 X) :=
      hcomp.tendsto_nhds_of_unique_mapClusterPt hmem fun Q' _ hQ' =>
        law_eq_of_fieldChar fun f =>
          (hcluster_char hβ_within Q' hQ' f).trans (hX_char f).symm
    obtain ⟨n, hn⟩ := (hseq_tendsto.eventually (hU_open.mem_nhds hXU)).exists
    exact hβ_notU n hn
  -- Step 3: Uniqueness via `law_eq_of_fieldChar`.
  refine ⟨X, hX_tendsto, fun X' hX' => ?_⟩
  refine law_eq_of_fieldChar fun f => ?_
  have h1 : Tendsto (fun β : ℝ => fieldChar f (μ β)) (𝓝[>] β_c) (𝓝 (fieldChar f X')) :=
    ((continuous_fieldChar f).tendsto X').comp hX'
  exact (tendsto_nhds_unique h1 (hchar f)).trans (hX_char f).symm

/-- The characteristic functional of the weak limit `X` equals the pointwise limit `χ`. -/
theorem fieldChar_eq_of_tendsto {β_c : ℝ} {μ : ℝ → ProbabilityMeasure TemperedField}
    {X : ProbabilityMeasure TemperedField} (hμ : Tendsto μ (𝓝[>] β_c) (𝓝 X))
    {χ : 𝓢(Space, ℝ) → ℂ}
    (hchar : ∀ f : 𝓢(Space, ℝ),
      Tendsto (fun β : ℝ =>
          ∫ T : TemperedField, Complex.exp ((T f : ℝ) * Complex.I) ∂(μ β : Measure TemperedField))
        (𝓝[>] β_c) (𝓝 (χ f)))
    (f : 𝓢(Space, ℝ)) :
    fieldChar f X = χ f :=
  tendsto_nhds_unique (((continuous_fieldChar f).tendsto X).comp hμ) (hchar f)

/-! ### 3. Joint moments, symmetries, non-vacuum truncation, and mass-gap assembly -/

/-- Elementary domination of `(∏_{i=1}^k x_i)^2` by `(2 k)! * ∑_{i=1}^k (exp(x_i) + exp(-x_i))`
for `k ≥ 1`. -/
private theorem prod_sq_le_factorial_sum_exp {k : ℕ} (hk : 0 < k) (x : Fin k → ℝ) :
    (∏ i : Fin k, x i) ^ 2 ≤
      ((2 * k).factorial : ℝ) * ∑ i : Fin k, (Real.exp (1 * x i) + Real.exp ((-1) * x i)) := by
  let i0 : Fin k := ⟨0, hk⟩
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨i0, Finset.mem_univ i0⟩
  obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image Finset.univ (fun i : Fin k => |x i|) hne
  have hprod_abs : |∏ i : Fin k, x i| ≤ |x m| ^ k := by
    rw [Finset.abs_prod]
    calc ∏ i : Fin k, |x i|
        ≤ ∏ _i : Fin k, |x m| :=
          Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i hi => hm_max i hi)
      _ = |x m| ^ k := by simp
  have hsq : (∏ i : Fin k, x i) ^ 2 ≤ |x m| ^ (2 * k) := by
    calc (∏ i : Fin k, x i) ^ 2
        = |∏ i : Fin k, x i| ^ 2 := (sq_abs _).symm
      _ ≤ (|x m| ^ k) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hprod_abs 2
      _ = |x m| ^ (2 * k) := by rw [← pow_mul, mul_comm]
  have hfac : |x m| ^ (2 * k) ≤
      ((2 * k).factorial : ℝ) * (Real.exp (1 * x m) + Real.exp ((-1) * x m)) := by
    have h1 := Real.pow_div_factorial_le_exp (x := |x m|) (abs_nonneg (x m)) (2 * k)
    have hpos : (0 : ℝ) < ((2 * k).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have h2 : |x m| ^ (2 * k) ≤ ((2 * k).factorial : ℝ) * Real.exp |x m| := by
      rw [div_le_iff₀ hpos] at h1
      linarith
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ hpos.le)
    simpa only [one_mul, neg_one_mul] using Real.exp_abs_le (x m)
  refine hsq.trans (hfac.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
  exact Finset.single_le_sum
    (f := fun i : Fin k => Real.exp (1 * x i) + Real.exp ((-1) * x i))
    (fun i _ => by positivity) hm_mem

/-- Uniform `L²` moment bound for products `∏ i : Fin k, T (f i)` from single-smear exponential
moment bounds. -/
theorem exists_prod_sq_moment_bound_of_exp_bound
    {β_c : ℝ} (μ : ℝ → ProbabilityMeasure TemperedField)
    (hexp : ∀ f : 𝓢(Space, ℝ), ∃ C_f : ℝ, 0 ≤ C_f ∧
      ∀ a : ℝ, ∀ᶠ β in 𝓝[>] β_c,
        Integrable (fun T : TemperedField => Real.exp (a * T f)) (μ β : Measure TemperedField) ∧
        ∫ T : TemperedField, Real.exp (a * T f) ∂(μ β : Measure TemperedField) ≤
          Real.exp (C_f * (|a| + a ^ 2)))
    (k : ℕ) (f : Fin k → 𝓢(Space, ℝ)) :
    ∃ C : ℝ, ∀ᶠ β in 𝓝[>] β_c,
      Integrable (fun T : TemperedField => (∏ i : Fin k, T (f i)) ^ 2)
        (μ β : Measure TemperedField) ∧
      Integrable (fun T : TemperedField => ∏ i : Fin k, T (f i))
        (μ β : Measure TemperedField) ∧
      ∫ T : TemperedField, (∏ i : Fin k, T (f i)) ^ 2 ∂(μ β : Measure TemperedField) ≤ C := by
  have hcont_prod : Continuous fun T : TemperedField => ∏ i : Fin k, T (f i) :=
    continuous_finsetProd _ fun i _ => continuous_eval (f i)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨1, Eventually.of_forall fun β => ?_⟩
    have h1 : (fun T : TemperedField => (∏ i : Fin 0, T (f i)) ^ 2) = fun _ => (1 : ℝ) := by
      funext T; simp
    have h2 : (fun T : TemperedField => ∏ i : Fin 0, T (f i)) = fun _ => (1 : ℝ) := by
      funext T; simp
    rw [h1, h2]
    refine ⟨integrable_const 1, integrable_const 1, ?_⟩
    simp
  · choose C_f _ hexp_f using hexp
    let B : Fin k → ℝ := fun i => 2 * Real.exp (2 * C_f (f i))
    refine ⟨((2 * k).factorial : ℝ) * ∑ i : Fin k, B i, ?_⟩
    have hall : ∀ᶠ β in 𝓝[>] β_c, ∀ i : Fin k,
        (Integrable (fun T : TemperedField => Real.exp (1 * T (f i)))
          (μ β : Measure TemperedField) ∧
         ∫ T : TemperedField, Real.exp (1 * T (f i)) ∂(μ β : Measure TemperedField) ≤
          Real.exp (C_f (f i) * (|(1 : ℝ)| + (1 : ℝ) ^ 2))) ∧
        (Integrable (fun T : TemperedField => Real.exp ((-1) * T (f i)))
          (μ β : Measure TemperedField) ∧
         ∫ T : TemperedField, Real.exp ((-1) * T (f i)) ∂(μ β : Measure TemperedField) ≤
          Real.exp (C_f (f i) * (|(-1 : ℝ)| + (-1 : ℝ) ^ 2))) :=
      eventually_all.mpr fun i => (hexp_f (f i) 1).and (hexp_f (f i) (-1))
    filter_upwards [hall] with β hβ
    let term : Fin k → TemperedField → ℝ := fun i T =>
      Real.exp (1 * T (f i)) + Real.exp ((-1) * T (f i))
    let dom : TemperedField → ℝ := fun T =>
      ((2 * k).factorial : ℝ) * ∑ i : Fin k, term i T
    have hdom_int : Integrable dom (μ β : Measure TemperedField) :=
      (integrable_finsetSum Finset.univ (f := term) fun i _ =>
        (hβ i).1.1.add (hβ i).2.1).const_mul _
    have hsq_int : Integrable (fun T : TemperedField => (∏ i : Fin k, T (f i)) ^ 2)
        (μ β : Measure TemperedField) := by
      refine hdom_int.mono' (hcont_prod.pow 2).aestronglyMeasurable
        (Eventually.of_forall fun T => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact prod_sq_le_factorial_sum_exp hk (fun i => T (f i))
    have hprod_int : Integrable (fun T : TemperedField => ∏ i : Fin k, T (f i))
        (μ β : Measure TemperedField) := by
      refine ((integrable_const (1 : ℝ)).add hsq_int).mono' hcont_prod.aestronglyMeasurable
        (Eventually.of_forall fun T => ?_)
      simp only [Pi.add_apply, Real.norm_eq_abs]
      nlinarith [sq_nonneg (|∏ i : Fin k, T (f i)| - 1),
        sq_abs (∏ i : Fin k, T (f i)), abs_nonneg (∏ i : Fin k, T (f i))]
    refine ⟨hsq_int, hprod_int, ?_⟩
    refine (integral_mono hsq_int hdom_int
      (fun T => prod_sq_le_factorial_sum_exp hk (fun i => T (f i)))).trans ?_
    dsimp [dom]
    rw [integral_const_mul,
      integral_finsetSum Finset.univ (f := term) (fun i _ => (hβ i).1.1.add (hβ i).2.1)]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (Nat.cast_nonneg _)
    dsimp [term]
    rw [integral_add (hβ i).1.1 (hβ i).2.1]
    have h2_pos : C_f (f i) * (|(1 : ℝ)| + (1 : ℝ) ^ 2) = 2 * C_f (f i) := by norm_num; ring
    have h2_neg : C_f (f i) * (|(-1 : ℝ)| + (-1 : ℝ) ^ 2) = 2 * C_f (f i) := by norm_num; ring
    have hb1 : ∫ T : TemperedField, Real.exp (1 * T (f i)) ∂(μ β : Measure TemperedField) ≤
        Real.exp (2 * C_f (f i)) := (hβ i).1.2.trans_eq (congrArg Real.exp h2_pos)
    have hb2 : ∫ T : TemperedField, Real.exp ((-1) * T (f i)) ∂(μ β : Measure TemperedField) ≤
        Real.exp (2 * C_f (f i)) := (hβ i).2.2.trans_eq (congrArg Real.exp h2_neg)
    dsimp [B]
    linarith

/-- Joint Schwartz moment integrability and convergence from weak convergence + exponential
moment bounds (`FieldMoments.integrable_and_tendsto_of_sq_le`). -/
theorem moments_of_tendsto_and_exp_bound
    {β_c : ℝ} {μ : ℝ → ProbabilityMeasure TemperedField} {X : ProbabilityMeasure TemperedField}
    (hμ : Tendsto μ (𝓝[>] β_c) (𝓝 X))
    (hexp : ∀ f : 𝓢(Space, ℝ), ∃ C_f : ℝ, 0 ≤ C_f ∧
      ∀ a : ℝ, ∀ᶠ β in 𝓝[>] β_c,
        Integrable (fun T : TemperedField => Real.exp (a * T f)) (μ β : Measure TemperedField) ∧
        ∫ T : TemperedField, Real.exp (a * T f) ∂(μ β : Measure TemperedField) ≤
          Real.exp (C_f * (|a| + a ^ 2)))
    (k : ℕ) (f : Fin k → 𝓢(Space, ℝ)) :
    Integrable (fun T : TemperedField => ∏ i : Fin k, T (f i)) (X : Measure TemperedField) ∧
    (∀ᶠ β in 𝓝[>] β_c,
      Integrable (fun T : TemperedField => ∏ i : Fin k, T (f i))
        (μ β : Measure TemperedField)) ∧
    Tendsto (fun β : ℝ => ∫ T : TemperedField, ∏ i : Fin k, T (f i)
        ∂(μ β : Measure TemperedField))
      (𝓝[>] β_c)
      (𝓝 (∫ T : TemperedField, ∏ i : Fin k, T (f i) ∂(X : Measure TemperedField))) := by
  obtain ⟨C, hC⟩ := exists_prod_sq_moment_bound_of_exp_bound μ hexp k f
  have hcont : Continuous fun T : TemperedField => ∏ i : Fin k, T (f i) :=
    continuous_finsetProd _ fun i _ => continuous_eval (f i)
  obtain ⟨hX_int, htend⟩ := integrable_and_tendsto_of_sq_le hμ hcont
    (hC.mono fun β hβ => ⟨hβ.1, hβ.2.2⟩)
  exact ⟨hX_int, hC.mono fun β hβ => hβ.2.1, htend⟩

/-- Euclidean invariance of `X` from `FieldLaw.law_ext` when `fieldChar` is invariant under
`pullTest g`. -/
theorem euclidean_of_fieldChar_pullTest (X : ProbabilityMeasure TemperedField)
    (hinv : ∀ (g : Space ≃ᵃⁱ[ℝ] Space) (f : 𝓢(Space, ℝ)),
      fieldChar (pullTest g f) X = fieldChar f X)
    (g : Space ≃ᵃⁱ[ℝ] Space) :
    (X : Measure TemperedField).map (pullField g) = (X : Measure TemperedField) := by
  have := secondCountable_schwartz
  have hmeas : Measurable (pullField g) := (continuous_pullField g).measurable
  refine law_ext _ _ fun f => ?_
  rw [integral_map hmeas.aemeasurable (continuous_exp_mul_I f).aestronglyMeasurable]
  exact hinv g f

/-- Complex version of `FieldMoments.tendsto_integral_of_bounded` for bounded continuous `ℂ`-valued
functions on `TemperedField`. -/
theorem tendsto_integral_complex_of_bounded
    {ι : Type*} {l : Filter ι} {μ : ι → ProbabilityMeasure TemperedField}
    {ν : ProbabilityMeasure TemperedField} (hμ : Tendsto μ l (𝓝 ν))
    {G : TemperedField → ℂ} (hG : Continuous G) {B : ℝ} (hB : ∀ ω, ‖G ω‖ ≤ B) :
    Tendsto (fun i => ∫ ω : TemperedField, G ω ∂(μ i : Measure TemperedField))
      l (𝓝 (∫ ω : TemperedField, G ω ∂(ν : Measure TemperedField))) := by
  have hre := tendsto_integral_of_bounded hμ (Complex.continuous_re.comp hG)
    (fun ω => (Complex.abs_re_le_norm _).trans (hB ω))
  have him := tendsto_integral_of_bounded hμ (Complex.continuous_im.comp hG)
    (fun ω => (Complex.abs_im_le_norm _).trans (hB ω))
  have hcomb : Tendsto (fun i =>
      ((∫ ω : TemperedField, (G ω).re ∂(μ i : Measure TemperedField) : ℝ) : ℂ) +
      ((∫ ω : TemperedField, (G ω).im ∂(μ i : Measure TemperedField) : ℝ) : ℂ) * Complex.I)
      l
      (𝓝 (((∫ ω : TemperedField, (G ω).re ∂(ν : Measure TemperedField) : ℝ) : ℂ) +
          ((∫ ω : TemperedField, (G ω).im ∂(ν : Measure TemperedField) : ℝ) : ℂ) * Complex.I)) :=
    ((Complex.continuous_ofReal.tendsto _).comp hre).add
      (((Complex.continuous_ofReal.tendsto _).comp him).mul_const Complex.I)
  have heq : ∀ ρ : ProbabilityMeasure TemperedField,
      ((∫ ω : TemperedField, (G ω).re ∂(ρ : Measure TemperedField) : ℝ) : ℂ) +
      ((∫ ω : TemperedField, (G ω).im ∂(ρ : Measure TemperedField) : ℝ) : ℂ) * Complex.I =
        ∫ ω : TemperedField, G ω ∂(ρ : Measure TemperedField) := fun ρ => by
    have hint : Integrable G (ρ : Measure TemperedField) := integrable_field hG hB _
    have h1 : ∫ ω : TemperedField, (G ω).re ∂(ρ : Measure TemperedField) =
        (∫ ω : TemperedField, G ω ∂(ρ : Measure TemperedField)).re :=
      Complex.reCLM.integral_comp_comm hint
    have h2 : ∫ ω : TemperedField, (G ω).im ∂(ρ : Measure TemperedField) =
        (∫ ω : TemperedField, G ω ∂(ρ : Measure TemperedField)).im :=
      Complex.imCLM.integral_comp_comm hint
    rw [h1, h2, Complex.re_add_im]
  simpa only [heq] using hcomb

/-- Reflection positivity passes to the weak limit `X` via `tendsto_integral_of_bounded`, and
time-reflection invariance of `X` forces the imaginary part of the reflection inner product to
vanish. -/
theorem reflection_positive_of_tendsto
    {β_c : ℝ} {μ : ℝ → ProbabilityMeasure TemperedField} {X : ProbabilityMeasure TemperedField}
    (hμ : Tendsto μ (𝓝[>] β_c) (𝓝 X))
    (hrefl_inv : (X : Measure TemperedField).map (pullField timeReflection) =
      (X : Measure TemperedField))
    (hrefl_pos : ∀ F : TemperedField → ℂ, IsHalfSpaceCylinder F →
      ∀ᶠ β in 𝓝[>] β_c,
        0 ≤ (∫ ω : TemperedField, conj (F (pullField timeReflection ω)) * F ω
          ∂(μ β : Measure TemperedField)).re)
    (F : TemperedField → ℂ) (hF : IsHalfSpaceCylinder F) :
    0 ≤ (∫ ω : TemperedField, conj (F (pullField timeReflection ω)) * F ω
      ∂(X : Measure TemperedField)).re ∧
    (∫ ω : TemperedField, conj (F (pullField timeReflection ω)) * F ω
      ∂(X : Measure TemperedField)).im = 0 := by
  let Fcyl : halfSpaceCylinders := ⟨F, hF⟩
  obtain ⟨B, hB⟩ := exists_form_bound Fcyl Fcyl
  have hcont : Continuous fun ω : TemperedField =>
      conj (F (pullField timeReflection ω)) * F ω := continuous_form Fcyl Fcyl
  have hlim := tendsto_integral_complex_of_bounded hμ hcont (fun ω => hB _ _)
  have hre_lim : Tendsto (fun β : ℝ =>
      (∫ ω : TemperedField, conj (F (pullField timeReflection ω)) * F ω
        ∂(μ β : Measure TemperedField)).re)
      (𝓝[>] β_c)
      (𝓝 ((∫ ω : TemperedField, conj (F (pullField timeReflection ω)) * F ω
        ∂(X : Measure TemperedField)).re)) :=
    (Complex.continuous_re.tendsto _).comp hlim
  refine ⟨ge_of_tendsto hre_lim (hrefl_pos F hF), ?_⟩
  -- Imaginary part vanishes by `conj z = z` under time-reflection invariance of `X`.
  have hconj : conj (∫ ω : TemperedField, conj (F (pullField timeReflection ω)) * F ω
      ∂(X : Measure TemperedField)) =
      ∫ ω : TemperedField, conj (F (pullField timeReflection ω)) * F ω
      ∂(X : Measure TemperedField) := by
    rw [← integral_conj,
      ← integral_map_field (continuous_pullField timeReflection) hrefl_inv hcont]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [pullField_reflection_reflection, map_mul, Complex.conj_conj, mul_comm]
  have him_neg := congrArg Complex.im hconj
  rw [Complex.conj_im] at him_neg
  linarith

/-- Pointwise bound `|clip M x| ≤ |x|` for `0 ≤ M`. -/
private theorem abs_clip_le_abs {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : |clip M x| ≤ |x| := by
  unfold clip
  refine abs_le.mpr ⟨?_, ?_⟩
  · rcases le_total M x with h | h
    · rw [min_eq_left h]
      exact (show -|x| ≤ M by linarith [abs_nonneg x]).trans (le_max_right _ _)
    · rw [min_eq_right h]
      exact (neg_abs_le x).trans (le_max_right _ _)
  · exact max_le (by linarith [abs_nonneg x]) ((min_le_right M x).trans (le_abs_self x))

/-- Pointwise convergence `clip n x → x` as `n → ∞`. -/
private theorem tendsto_clip_nat (x : ℝ) :
    Tendsto (fun n : ℕ => clip (n : ℝ) x) atTop (𝓝 x) := by
  obtain ⟨N, hN⟩ := exists_nat_ge |x|
  refine tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun n hn => ?_)
  have hx : |x| ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
  obtain ⟨hlo, hhi⟩ := abs_le.mp hx
  change x = max (-(n : ℝ)) (min (n : ℝ) x)
  rw [min_eq_right hhi, max_eq_right hlo]

/-- From a strictly positive smear covariance `Cov_X(X(θ f₀), X(f₀)) > 0` for a compactly supported
positive-time test function `f₀` under a time-reflection-invariant probability law `μ`, truncation
by `clip n` yields a bounded half-space cylinder `F₀ : halfSpaceCylinders` correlated with its
time reflection. -/
theorem exists_correlated_halfSpaceCylinder_of_cov_pos
    {μ : Measure TemperedField} [IsProbabilityMeasure μ]
    (hrefl : μ.map (pullField timeReflection) = μ)
    {f₀ : 𝓢(Space, ℝ)} (hf_supp : HasCompactSupport f₀)
    (hf_pos : tsupport f₀ ⊆ {x : Space | 0 < x 0})
    (hint_f : Integrable (fun T : TemperedField => (T f₀) ^ 2) μ)
    (hint_θf : Integrable (fun T : TemperedField => (T (pullTest timeReflection f₀)) ^ 2) μ)
    (hcov : 0 < (∫ T : TemperedField, T (pullTest timeReflection f₀) * T f₀ ∂μ) -
      (∫ T : TemperedField, T (pullTest timeReflection f₀) ∂μ) *
      (∫ T : TemperedField, T f₀ ∂μ)) :
    ∃ F₀ : halfSpaceCylinders,
      ∫ ω : TemperedField, conj (F₀.1 (pullField timeReflection ω)) * F₀.1 ω ∂μ ≠
        conj (∫ ω : TemperedField, F₀.1 ω ∂μ) * ∫ ω : TemperedField, F₀.1 ω ∂μ := by
  let F : ℕ → halfSpaceCylinders := fun n =>
    ⟨fun T => ((clip (n : ℝ) (T f₀) : ℝ) : ℂ),
     1, fun _ => f₀, fun y => ((clip (n : ℝ) (y 0) : ℝ) : ℂ),
     fun _ => hf_supp, fun _ => hf_pos,
     Complex.continuous_ofReal.comp ((continuous_clip (n : ℝ)).comp (continuous_apply 0)),
     ⟨(n : ℝ), fun y => by
       simpa only [Complex.norm_real, Real.norm_eq_abs] using abs_clip_le (Nat.cast_nonneg n) (y 0)⟩,
     rfl⟩
  have hint1_f : Integrable (fun T : TemperedField => |T f₀|) μ := by
    refine ((integrable_const (1 : ℝ)).add hint_f).mono'
      (continuous_eval f₀).abs.aestronglyMeasurable (Eventually.of_forall fun T => ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_abs]
    nlinarith [sq_nonneg (|T f₀| - 1), sq_abs (T f₀), abs_nonneg (T f₀)]
  have hint_prod : Integrable (fun T : TemperedField =>
      |T (pullTest timeReflection f₀)| * |T f₀|) μ := by
    refine (hint_θf.add hint_f).mono'
      ((continuous_eval (pullTest timeReflection f₀)).abs.mul
        (continuous_eval f₀).abs).aestronglyMeasurable
      (Eventually.of_forall fun T => ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs]
    rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
    nlinarith [sq_nonneg (|T (pullTest timeReflection f₀)| - |T f₀|),
      sq_abs (T (pullTest timeReflection f₀)), sq_abs (T f₀)]
  have hlim_f : Tendsto (fun n : ℕ => ∫ T : TemperedField, clip (n : ℝ) (T f₀) ∂μ)
      atTop (𝓝 (∫ T : TemperedField, T f₀ ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun T => |T f₀|)
      (fun n => ((continuous_clip (n : ℝ)).comp (continuous_eval f₀)).aestronglyMeasurable)
      hint1_f
      (fun n => Eventually.of_forall fun T => ?_)
      (Eventually.of_forall fun T => tendsto_clip_nat (T f₀))
    rw [Real.norm_eq_abs]
    exact abs_clip_le_abs (Nat.cast_nonneg n) (T f₀)
  have hlim_prod : Tendsto (fun n : ℕ => ∫ T : TemperedField,
      clip (n : ℝ) (T (pullTest timeReflection f₀)) * clip (n : ℝ) (T f₀) ∂μ)
      atTop (𝓝 (∫ T : TemperedField, T (pullTest timeReflection f₀) * T f₀ ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun T => |T (pullTest timeReflection f₀)| * |T f₀|)
      (fun n => (((continuous_clip (n : ℝ)).comp
        (continuous_eval (pullTest timeReflection f₀))).mul
        ((continuous_clip (n : ℝ)).comp (continuous_eval f₀))).aestronglyMeasurable)
      hint_prod
      (fun n => Eventually.of_forall fun T => ?_)
      (Eventually.of_forall fun T =>
        (tendsto_clip_nat (T (pullTest timeReflection f₀))).mul (tendsto_clip_nat (T f₀)))
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (abs_clip_le_abs (Nat.cast_nonneg n) _)
      (abs_clip_le_abs (Nat.cast_nonneg n) _) (abs_nonneg _) (abs_nonneg _)
  have hmean_refl : ∫ T : TemperedField, T (pullTest timeReflection f₀) ∂μ =
      ∫ T : TemperedField, T f₀ ∂μ :=
    integral_map_field (continuous_pullField timeReflection) hrefl (continuous_eval f₀)
  have hcov' : 0 < (∫ T : TemperedField, T (pullTest timeReflection f₀) * T f₀ ∂μ) -
      (∫ T : TemperedField, T f₀ ∂μ) * (∫ T : TemperedField, T f₀ ∂μ) := by
    simpa only [hmean_refl] using hcov
  have hlim_diff : Tendsto (fun n : ℕ =>
      (∫ T : TemperedField,
        clip (n : ℝ) (T (pullTest timeReflection f₀)) * clip (n : ℝ) (T f₀) ∂μ) -
      (∫ T : TemperedField, clip (n : ℝ) (T f₀) ∂μ) *
      (∫ T : TemperedField, clip (n : ℝ) (T f₀) ∂μ))
      atTop
      (𝓝 ((∫ T : TemperedField, T (pullTest timeReflection f₀) * T f₀ ∂μ) -
          (∫ T : TemperedField, T f₀ ∂μ) * (∫ T : TemperedField, T f₀ ∂μ))) :=
    hlim_prod.sub (hlim_f.mul hlim_f)
  obtain ⟨n, hn⟩ := (hlim_diff.eventually (Ioi_mem_nhds hcov')).exists
  refine ⟨F n, ?_⟩
  intro heq
  have h1 : ∫ ω : TemperedField, conj ((F n).1 (pullField timeReflection ω)) * (F n).1 ω ∂μ =
      ((∫ T : TemperedField,
        clip (n : ℝ) (T (pullTest timeReflection f₀)) * clip (n : ℝ) (T f₀) ∂μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    change conj (((clip (n : ℝ) (ω (pullTest timeReflection f₀)) : ℝ) : ℂ)) *
        ((clip (n : ℝ) (ω f₀) : ℝ) : ℂ) = _
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul]
  have h2 : ∫ ω : TemperedField, (F n).1 ω ∂μ =
      ((∫ T : TemperedField, clip (n : ℝ) (T f₀) ∂μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
  rw [h1, h2, Complex.conj_ofReal, ← Complex.ofReal_mul] at heq
  have hre_eq := Complex.ofReal_injective heq
  change 0 < (∫ T : TemperedField,
      clip (n : ℝ) (T (pullTest timeReflection f₀)) * clip (n : ℝ) (T f₀) ∂μ) -
    (∫ T : TemperedField, clip (n : ℝ) (T f₀) ∂μ) *
    (∫ T : TemperedField, clip (n : ℝ) (T f₀) ∂μ) at hn
  linarith

/-- Every `IsLipschitzCylinder` is an `IsHalfSpaceCylinder`. -/
theorem IsLipschitzCylinder.isHalfSpaceCylinder {F : TemperedField → ℂ}
    (hF : IsLipschitzCylinder F) : IsHalfSpaceCylinder F := by
  obtain ⟨n, f, φ, K, hf, hf', hφ, hC, rfl⟩ := hF
  exact ⟨n, f, φ, hf, hf', hφ.continuous, hC, rfl⟩

/-- **Lipschitz-to-General Mass-Gap Bridge:**
Using `CylinderDecay.mem_closure_centred` (density of centred Lipschitz cylinders in `Ω⊥`) and
`Semigroup.norm_apply_le_of_decay`, exponential decay on `IsLipschitzCylinder` upgrades to
exponential decay on all `halfSpaceCylinders`, yielding `HasNontrivialMassGap μ m` via
`FieldHilbert.exists_nontrivial_mass_gap_of_cylinder_decay`. -/
theorem exists_nontrivial_mass_gap_of_lipschitz_decay
    {μ : Measure TemperedField} (h : IsReflectionLaw μ)
    (hnonvac : ∃ F₀ : halfSpaceCylinders,
      ∫ ω : TemperedField, conj (F₀.1 (pullField timeReflection ω)) * F₀.1 ω ∂μ ≠
        conj (∫ ω : TemperedField, F₀.1 ω ∂μ) * ∫ ω : TemperedField, F₀.1 ω ∂μ)
    {c : ℝ} (hc : 0 < c)
    (hlip_decay : ∀ F : TemperedField → ℂ, IsLipschitzCylinder F →
      ∃ C : ℝ, ∀ u : ℝ, 1 ≤ u →
        ‖(∫ ω : TemperedField,
            conj (F (pullField timeReflection ω)) * F (pullField (timeShift u) ω) ∂μ) -
          conj (∫ ω : TemperedField, F ω ∂μ) * ∫ ω : TemperedField, F ω ∂μ‖ ≤
          C * Real.exp (-(c * u))) :
    ∃ m : ℝ, HasNontrivialMassGap μ m := by
  have := h.prob
  obtain ⟨H, i1, i2, i3, vec, T, ht⟩ := exists_time_evolution h
  have hsym := isSymmetricSemigroup ht
  -- Step 1: On `centredVectors μ vec`, matrix elements decay at rate `c`, so `T u` contracts by `e^{-c u}`.
  have hcentred_contract : ∀ {u : ℝ}, 0 < u → ∀ v ∈ centredVectors μ vec,
      ‖T u v‖ ≤ Real.exp (-(c * u)) * ‖v‖ := by
    intro u hu v hv
    obtain ⟨G, hGlip, hG0, rfl⟩ := hv
    obtain ⟨C, hC⟩ := hlip_decay G.1 hGlip
    refine Semigroup.norm_apply_le_of_decay hsym (c := c) (C := C) (fun s hs => ?_) hu
    have hs0 : 0 ≤ s := by linarith
    have hTs : T s (vec G) = vec (shiftCylinder s G) :=
      ht.shift s hs0 G (shiftCylinder s G) (fun ω => shiftCylinder_apply hs0 G ω)
    rw [hTs, ht.inner_vec]
    have hzero : conj (∫ ω : TemperedField, G.1 ω ∂μ) * ∫ ω : TemperedField, G.1 ω ∂μ = 0 := by
      rw [hG0, mul_zero]
    have hC_s := hC s hs
    rw [hzero, sub_zero] at hC_s
    simpa only [shiftCylinder_apply hs0] using hC_s
  -- Step 2: By `CylinderDecay.mem_closure_centred`, `‖T u w‖ ≤ e^{-c u} ‖w‖` extends to all `w ⊥ Ω`.
  have horth_contract : ∀ {u : ℝ}, 0 < u → ∀ w : H, ⟪vec oneCylinder, w⟫_ℂ = 0 →
      ‖T u w‖ ≤ Real.exp (-(c * u)) * ‖w‖ := by
    intro u hu w hw
    have hclosed : IsClosed {z : H | ‖T u z‖ ≤ Real.exp (-(c * u)) * ‖z‖} :=
      isClosed_le (T u).continuous.norm (continuous_const.mul continuous_norm)
    exact (closure_minimal (fun v hv => hcentred_contract hu v hv) hclosed)
      (mem_closure_centred h ht hw)
  -- Step 3: Deduce exponential decay for every `F : halfSpaceCylinders` and apply `FieldHilbert`.
  refine exists_nontrivial_mass_gap_of_cylinder_decay h hnonvac hc fun F => ?_
  let w : H := vec F - (∫ ω : TemperedField, F.1 ω ∂μ) • vec oneCylinder
  have hone : ⟪vec oneCylinder, vec oneCylinder⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hsym.norm_vacuum]; simp
  have hw_orth : ⟪vec oneCylinder, w⟫_ℂ = 0 := by
    dsimp [w]
    rw [inner_sub_right, inner_smul_right, hone, inner_vacuum ht, mul_one, sub_self]
  refine ⟨‖w‖ ^ 2, fun u hu => ?_⟩
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have hu0 : 0 ≤ u := hu_pos.le
  have hTu_one : T u (vec oneCylinder) = vec oneCylinder := hsym.invariant u hu0
  have hTu_F : T u (vec F) = vec (shiftCylinder u F) :=
    ht.shift u hu0 F (shiftCylinder u F) (fun ω => shiftCylinder_apply hu0 F ω)
  have hinner_eq : ⟪w, T u w⟫_ℂ =
      (∫ ω : TemperedField,
        conj (F.1 (pullField timeReflection ω)) * F.1 (pullField (timeShift u) ω) ∂μ) -
      conj (∫ ω : TemperedField, F.1 ω ∂μ) * ∫ ω : TemperedField, F.1 ω ∂μ := by
    dsimp [w]
    rw [map_sub, map_smul, hTu_one, hTu_F, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      hone, inner_vacuum ht]
    have hshift_int : ∫ ω : TemperedField, (shiftCylinder u F).1 ω ∂μ =
        ∫ ω : TemperedField, F.1 ω ∂μ := by
      have h1 := integral_map_field (continuous_pullField (timeShift u)) (h.shift u)
        (cylinder_mem F).continuous
      simpa only [shiftCylinder_apply hu0] using h1
    have hF_one : ⟪vec F, vec oneCylinder⟫_ℂ = conj (∫ ω : TemperedField, F.1 ω ∂μ) := by
      rw [← inner_conj_symm, inner_vacuum ht]
    rw [hshift_int, hF_one, ht.inner_vec]
    simp only [shiftCylinder_apply hu0, starRingEnd_apply, mul_one]
    ring
  rw [← hinner_eq]
  calc ‖⟪w, T u w⟫_ℂ‖
      ≤ ‖w‖ * ‖T u w‖ := norm_inner_le_norm _ _
    _ ≤ ‖w‖ * (Real.exp (-(c * u)) * ‖w‖) :=
        mul_le_mul_of_nonneg_left (horth_contract hu_pos w hw_orth) (norm_nonneg _)
    _ = ‖w‖ ^ 2 * Real.exp (-(c * u)) := by ring

/-- **Theorem 3 (`isOrderedScalingLimit_of_tight_moments_and_decay`):**
Complete Theorem 3.1 Step 5 constructive QFT bridge for the paper (public v3, Stage 1).
Given along `𝓝[>] criticalCoupling`:
- existence of `plusState β` and divergence `lengthScale β → ∞`,
- positive magnetization scale limit `M > 0` with `∫ ω(f) ∂(orderedLaw β) → M * ∫ f`,
- tightness of `orderedLaw β` on compact polar sets,
- uniform exponential moment bounds `∫ exp(a T(f)) ∂(orderedLaw β) ≤ exp(C_f (|a| + a^2))`,
- convergence and asymptotic Euclidean invariance of 1D Schwartz moments `∫ (T f)^k ∂(orderedLaw β)`,
- reflection positivity on half-space cylinders along `orderedLaw β`,
- uniform exponential covariance decay of Lipschitz half-space cylinders at rate `c > 0`, and
- uniform positive reflection-covariance lower bound `Cov(T(θ f₀), T(f₀)) ≥ c₀ > 0` for one
  compactly supported positive-time Schwartz test `f₀`,
there exists a probability law `X : ProbabilityMeasure TemperedField` satisfying
`IsOrderedScalingLimit X M`. -/
theorem isOrderedScalingLimit_of_tight_moments_and_decay
    {M c : ℝ} (hM_pos : 0 < M) (hc : 0 < c)
    (hplus_exists : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
      Tendsto (fun n : ℕ => plusBoxLaw β (cube n) 0) atTop (𝓝 (plusState β)))
    (hminus_exists : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
      Tendsto (fun n : ℕ => minusBoxLaw β (cube n) 0) atTop (𝓝 (minusState β)))
    (hlength_atTop : Tendsto (fun β : ℝ => (lengthScale β : ℝ)) (𝓝[>] criticalCoupling) atTop)
    (htight : ∃ p : Seminorm ℝ 𝓢(Space, ℝ), Continuous p ∧ ∀ ε > 0, ∃ K : NNReal,
      ∀ᶠ β in 𝓝[>] criticalCoupling,
        (orderedLaw β : Measure TemperedField) (polarSet (K • p))ᶜ ≤ ENNReal.ofReal ε)
    (hexp : ∀ f : 𝓢(Space, ℝ), ∃ C_f : ℝ, 0 ≤ C_f ∧
      ∀ a : ℝ, ∀ᶠ β in 𝓝[>] criticalCoupling,
        Integrable (fun T : TemperedField => Real.exp (a * T f))
          (orderedLaw β : Measure TemperedField) ∧
        ∫ T : TemperedField, Real.exp (a * T f) ∂(orderedLaw β : Measure TemperedField) ≤
          Real.exp (C_f * (|a| + a ^ 2)))
    (hmom : ∀ (f : 𝓢(Space, ℝ)) (k : ℕ), ∃ m : ℝ,
      Tendsto (fun β : ℝ =>
          ∫ T : TemperedField, (T f) ^ k ∂(orderedLaw β : Measure TemperedField))
        (𝓝[>] criticalCoupling) (𝓝 m))
    (heuclid_mom : ∀ (g : Space ≃ᵃⁱ[ℝ] Space) (f : 𝓢(Space, ℝ)) (k : ℕ),
      Tendsto (fun β : ℝ =>
          (∫ T : TemperedField, (T (pullTest g f)) ^ k ∂(orderedLaw β : Measure TemperedField)) -
          (∫ T : TemperedField, (T f) ^ k ∂(orderedLaw β : Measure TemperedField)))
        (𝓝[>] criticalCoupling) (𝓝 0))
    (hmean : ∀ f : 𝓢(Space, ℝ),
      Tendsto (fun β : ℝ =>
          ∫ ω : TemperedField, ω f ∂(orderedLaw β : Measure TemperedField))
        (𝓝[>] criticalCoupling) (𝓝 (M * ∫ x : Space, f x)))
    (hrefl_pos : ∀ F : TemperedField → ℂ, IsHalfSpaceCylinder F →
      ∀ᶠ β in 𝓝[>] criticalCoupling,
        0 ≤ (∫ ω : TemperedField, conj (F (pullField timeReflection ω)) * F ω
          ∂(orderedLaw β : Measure TemperedField)).re)
    (hlip_decay : ∀ F : TemperedField → ℂ, IsLipschitzCylinder F →
      ∃ C : ℝ, ∀ u : ℝ, 1 ≤ u →
        ∀ᶠ β in 𝓝[>] criticalCoupling,
          ‖(∫ ω : TemperedField,
              conj (F (pullField timeReflection ω)) * F (pullField (timeShift u) ω)
              ∂(orderedLaw β : Measure TemperedField)) -
            conj (∫ ω : TemperedField, F ω ∂(orderedLaw β : Measure TemperedField)) *
              ∫ ω : TemperedField, F ω ∂(orderedLaw β : Measure TemperedField)‖ ≤
            C * Real.exp (-(c * u)))
    (hnonvac : ∃ (f₀ : 𝓢(Space, ℝ)) (c₀ : ℝ),
      HasCompactSupport f₀ ∧
      tsupport f₀ ⊆ {x : Space | 0 < x 0} ∧
      0 < c₀ ∧
      ∀ᶠ β in 𝓝[>] criticalCoupling,
        c₀ ≤ (∫ T : TemperedField, T (pullTest timeReflection f₀) * T f₀
            ∂(orderedLaw β : Measure TemperedField)) -
          (∫ T : TemperedField, T (pullTest timeReflection f₀)
            ∂(orderedLaw β : Measure TemperedField)) *
          (∫ T : TemperedField, T f₀ ∂(orderedLaw β : Measure TemperedField))) :
    ∃ X : ProbabilityMeasure TemperedField, IsOrderedScalingLimit X M := by
  -- 1. Characteristic functional convergence from 1D moments + exponential moment bounds.
  obtain ⟨χ, hχ⟩ := tendsto_charFun_of_moments_and_exp_bound orderedLaw hexp hmom
  -- 2. Unique weak limit law `X` from polar tightness + Prokhorov + `law_ext`.
  obtain ⟨X, hX_law, _⟩ := exists_limit_law_of_tight_and_charFun orderedLaw htight hχ
  -- 3. Joint Schwartz moments convergence and integrability from `integrable_and_tendsto_of_sq_le`.
  have hX_moments := moments_of_tendsto_and_exp_bound hX_law hexp
  -- 4. Mean equation `∫ ω(f) ∂X = M * ∫ f`.
  have hX_mean : ∀ f : 𝓢(Space, ℝ),
      ∫ ω : TemperedField, ω f ∂(X : Measure TemperedField) = M * ∫ x : Space, f x := by
    intro f
    have hm1 := (hX_moments 1 (fun _ => f)).2.2
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton] at hm1
    exact tendsto_nhds_unique hm1 (hmean f)
  -- 5. Euclidean invariance of `X`: 1D moments of `X` are invariant under `pullTest g`,
  --    so `fieldChar (pullTest g f) X = fieldChar f X` via `charFun_eq_moment_tsum`, hence `law_ext`.
  have hX_1d_lim : ∀ (f : 𝓢(Space, ℝ)) (k : ℕ),
      Tendsto (fun β : ℝ => ∫ T : TemperedField, (T f) ^ k ∂(orderedLaw β : Measure TemperedField))
        (𝓝[>] criticalCoupling)
        (𝓝 (∫ T : TemperedField, (T f) ^ k ∂(X : Measure TemperedField))) := by
    intro f k
    have hmk := (hX_moments k (fun _ => f)).2.2
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hmk
  have hX_1d_euclid : ∀ (g : Space ≃ᵃⁱ[ℝ] Space) (f : 𝓢(Space, ℝ)) (k : ℕ),
      ∫ T : TemperedField, (T (pullTest g f)) ^ k ∂(X : Measure TemperedField) =
      ∫ T : TemperedField, (T f) ^ k ∂(X : Measure TemperedField) := by
    intro g f k
    have hdiff := (hX_1d_lim (pullTest g f) k).sub (hX_1d_lim f k)
    exact sub_eq_zero.mp (tendsto_nhds_unique hdiff (heuclid_mom g f k))
  have hX_char_euclid : ∀ (g : Space ≃ᵃⁱ[ℝ] Space) (f : 𝓢(Space, ℝ)),
      fieldChar (pullTest g f) X = fieldChar f X := by
    intro g f
    obtain ⟨C_gf, hC_gf, hexp_gf⟩ := hexp (pullTest g f)
    obtain ⟨C_f, hC_f, hexp_f⟩ := hexp f
    have hlim_gf := tendsto_charFun_apply_of_moments_and_exp_bound orderedLaw (pullTest g f)
      hC_gf hexp_gf (hX_1d_lim (pullTest g f))
    have hlim_f := tendsto_charFun_apply_of_moments_and_exp_bound orderedLaw f
      hC_f hexp_f (hX_1d_lim f)
    have hchar_gf := fieldChar_eq_of_tendsto hX_law hχ (pullTest g f)
    have hchar_f := fieldChar_eq_of_tendsto hX_law hχ f
    have hχ_gf : χ (pullTest g f) =
        ∑' k : ℕ, (Complex.I ^ k / (k.factorial : ℂ)) *
          ((∫ T : TemperedField, (T (pullTest g f)) ^ k ∂(X : Measure TemperedField) : ℝ) : ℂ) :=
      tendsto_nhds_unique (hχ (pullTest g f)) hlim_gf
    have hχ_f : χ f =
        ∑' k : ℕ, (Complex.I ^ k / (k.factorial : ℂ)) *
          ((∫ T : TemperedField, (T f) ^ k ∂(X : Measure TemperedField) : ℝ) : ℂ) :=
      tendsto_nhds_unique (hχ f) hlim_f
    rw [hchar_gf, hchar_f, hχ_gf, hχ_f]
    exact tsum_congr fun k => by rw [hX_1d_euclid g f k]
  have hX_euclid : ∀ g : Space ≃ᵃⁱ[ℝ] Space,
      (X : Measure TemperedField).map (pullField g) = (X : Measure TemperedField) :=
    euclidean_of_fieldChar_pullTest X hX_char_euclid
  -- 6. Reflection positivity of `X`.
  have hX_refl_pos : ∀ F : TemperedField → ℂ, IsHalfSpaceCylinder F →
      0 ≤ (∫ ω : TemperedField, conj (F (pullField timeReflection ω)) * F ω
        ∂(X : Measure TemperedField)).re ∧
      (∫ ω : TemperedField, conj (F (pullField timeReflection ω)) * F ω
        ∂(X : Measure TemperedField)).im = 0 :=
    reflection_positive_of_tendsto hX_law (hX_euclid timeReflection) hrefl_pos
  -- 7. Construct `IsReflectionLaw (X : Measure TemperedField)`.
  have hX_refl_law : IsReflectionLaw (X : Measure TemperedField) :=
    { prob := inferInstance
      reflection := hX_euclid timeReflection
      shift := fun u => hX_euclid (timeShift u)
      positive := fun F hF => (hX_refl_pos F hF).1 }
  -- 8. Pass Lipschitz cylinder exponential decay from `orderedLaw β` to `X`.
  have hX_lip_decay : ∀ F : TemperedField → ℂ, IsLipschitzCylinder F →
      ∃ C : ℝ, ∀ u : ℝ, 1 ≤ u →
        ‖(∫ ω : TemperedField,
            conj (F (pullField timeReflection ω)) * F (pullField (timeShift u) ω)
            ∂(X : Measure TemperedField)) -
          conj (∫ ω : TemperedField, F ω ∂(X : Measure TemperedField)) *
            ∫ ω : TemperedField, F ω ∂(X : Measure TemperedField)‖ ≤
          C * Real.exp (-(c * u)) := by
    intro F hFlip
    obtain ⟨C, hC⟩ := hlip_decay F hFlip
    refine ⟨C, fun u hu => ?_⟩
    have hF_cyl : IsHalfSpaceCylinder F := hFlip.isHalfSpaceCylinder
    have hu0 : 0 ≤ u := by linarith
    let Fcyl : halfSpaceCylinders := ⟨F, hF_cyl⟩
    let Gcyl : halfSpaceCylinders := shiftCylinder u Fcyl
    obtain ⟨B₁, hB₁⟩ := exists_form_bound Fcyl Gcyl
    obtain ⟨B₂, hB₂⟩ := hF_cyl.exists_bound
    have hcont₁ : Continuous fun ω : TemperedField =>
        conj (F (pullField timeReflection ω)) * F (pullField (timeShift u) ω) := by
      simpa only [Fcyl, Gcyl, shiftCylinder_apply hu0] using continuous_form Fcyl Gcyl
    have hbdd₁ : ∀ ω : TemperedField,
        ‖conj (F (pullField timeReflection ω)) * F (pullField (timeShift u) ω)‖ ≤ B₁ := by
      intro ω
      simpa only [Fcyl, Gcyl, shiftCylinder_apply hu0] using
        hB₁ (pullField timeReflection ω) ω
    have hlim₁ := tendsto_integral_complex_of_bounded hX_law hcont₁ hbdd₁
    have hlim₂ := tendsto_integral_complex_of_bounded hX_law hF_cyl.continuous hB₂
    have hlim_norm :=
      (hlim₁.sub (((Complex.continuous_conj.tendsto _).comp hlim₂).mul hlim₂)).norm
    exact le_of_tendsto hlim_norm (hC u hu)
  -- 9. Pass non-vacuum covariance lower bound `Cov(T(θ f₀), T(f₀)) ≥ c₀ > 0` to `X` and truncate.
  obtain ⟨f₀, c₀, hf₀_supp, hf₀_pos, hc₀_pos, hcov_β⟩ := hnonvac
  have hX_cov_pos : 0 <
      (∫ T : TemperedField, T (pullTest timeReflection f₀) * T f₀
        ∂(X : Measure TemperedField)) -
      (∫ T : TemperedField, T (pullTest timeReflection f₀) ∂(X : Measure TemperedField)) *
      (∫ T : TemperedField, T f₀ ∂(X : Measure TemperedField)) := by
    have hm_pair := (hX_moments 2 ![pullTest timeReflection f₀, f₀]).2.2
    have hpair_eq : ∀ ρ : Measure TemperedField,
        (∫ T : TemperedField, ∏ i : Fin 2, T (![pullTest timeReflection f₀, f₀] i) ∂ρ) =
        (∫ T : TemperedField, T (pullTest timeReflection f₀) * T f₀ ∂ρ) := fun ρ => by
      refine integral_congr_ae (Eventually.of_forall fun T => ?_)
      simp [Fin.prod_univ_two]
    simp only [hpair_eq] at hm_pair
    have hm_θf := hX_1d_lim (pullTest timeReflection f₀) 1
    have hm_f := hX_1d_lim f₀ 1
    simp only [pow_one] at hm_θf hm_f
    have hcov_lim := hm_pair.sub (hm_θf.mul hm_f)
    exact lt_of_lt_of_le hc₀_pos (ge_of_tendsto hcov_lim hcov_β)
  have hint_f₀ : Integrable (fun T : TemperedField => (T f₀) ^ 2)
      (X : Measure TemperedField) := by
    simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, sq] using
      (hX_moments 2 ![f₀, f₀]).1
  have hint_θf₀ : Integrable (fun T : TemperedField => (T (pullTest timeReflection f₀)) ^ 2)
      (X : Measure TemperedField) := by
    simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, sq] using
      (hX_moments 2 ![pullTest timeReflection f₀, pullTest timeReflection f₀]).1
  have hX_nonvac := exists_correlated_halfSpaceCylinder_of_cov_pos
    (hX_euclid timeReflection) hf₀_supp hf₀_pos hint_f₀ hint_θf₀ hX_cov_pos
  -- 10. Obtain `∃ m : ℝ, HasNontrivialMassGap (X : Measure TemperedField) m`.
  have hX_gap := exists_nontrivial_mass_gap_of_lipschitz_decay
    hX_refl_law hX_nonvac hc hX_lip_decay
  exact ⟨X,
    { plus_state_exists := hplus_exists
      length_atTop := hlength_atTop
      law := hX_law
      moments := hX_moments
      euclidean := hX_euclid
      reflection_positive := hX_refl_pos
      mass_gap := hX_gap
      mean_pos := hM_pos
      mean_eq := hX_mean
      minus_state_exists := hminus_exists
      minus_law := tendsto_minusOrderedLaw hlength_atTop hplus_exists hminus_exists hX_law }⟩

end IsingOrderedGap

