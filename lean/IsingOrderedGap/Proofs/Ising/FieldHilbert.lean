-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Earlier material and modification notices are listed in NOTICE.
module

public import IsingOrderedGap.Defs.Core
public import IsingOrderedGap.Proofs.Ising.HilbertEvolution
public import IsingOrderedGap.Proofs.Ising.SemigroupGap

/-!
# Osterwalder–Schrader Hilbert Space, Time Evolution, and Nontrivial Mass Gap

Adapted from our signed Lean 4.35.0 library (`paper_3d-ising-massive-continuum-limit` v2.02,
`FieldMaps.lean` & `FieldHilbert.lean`) onto `IsingOrderedGap.Defs.Core`, plus
`exists_nontrivial_mass_gap_of_cylinder_decay` proving `HasNontrivialMassGap μ m` directly from
reflection positivity, Euclidean invariance, exponential covariance decay on half-space cylinders,
and one positively correlated reflection test (`Cov(F ∘ Θ, F) ≠ 0`).
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap ComplexConjugate InnerProductSpace

namespace IsingOrderedGap

/-! ### Motions -/

theorem pullTest_apply (g : Space ≃ᵃⁱ[ℝ] Space) (f : 𝓢(Space, ℝ)) (x : Space) :
    pullTest g f x = f (g x) := rfl

theorem pullField_apply (g : Space ≃ᵃⁱ[ℝ] Space) (T : TemperedField) (f : 𝓢(Space, ℝ)) :
    pullField g T f = T (pullTest g f) := rfl

theorem field_ext {T T' : TemperedField} (h : ∀ f, T f = T' f) : T = T' :=
  ContinuousLinearMap.ext h

theorem continuous_eval (f : 𝓢(Space, ℝ)) : Continuous fun T : TemperedField => T f :=
  continuous_eval_const f

theorem continuous_pullField (g : Space ≃ᵃⁱ[ℝ] Space) : Continuous (pullField g) :=
  PointwiseConvergenceCLM.continuous_of_continuous_eval fun f => continuous_eval (pullTest g f)

theorem timeShift_apply (u : ℝ) (x : Space) : timeShift u x = x - EuclideanSpace.single 0 u := by
  change -(EuclideanSpace.single 0 u) + x = _
  abel

theorem timeShift_coord (u : ℝ) (x : Space) (i : Fin 3) :
    timeShift u x i = x i - if i = 0 then u else 0 := by
  rw [timeShift_apply]
  simp [PiLp.single_apply]

theorem timeReflection_coord (x : Space) (i : Fin 3) :
    timeReflection x i = if i = 0 then -x i else x i := by
  by_cases h : i = 0
  · simp [timeReflection, h]
  · simp [timeReflection, h]

theorem timeReflection_involutive (x : Space) : timeReflection (timeReflection x) = x := by
  ext i
  simp only [timeReflection_coord]
  split_ifs <;> simp

theorem reflection_shift (u : ℝ) (x : Space) :
    timeReflection (timeShift u x) = timeShift (-u) (timeReflection x) := by
  ext i
  simp only [timeReflection_coord, timeShift_coord]
  split_ifs <;> ring

theorem shift_shift (u v : ℝ) (x : Space) : timeShift u (timeShift v x) = timeShift (u + v) x := by
  ext i
  simp only [timeShift_coord]
  split_ifs <;> ring

theorem shift_zero (x : Space) : timeShift 0 x = x := by
  ext i
  simp [timeShift_coord]

theorem pullField_reflection_reflection (T : TemperedField) :
    pullField timeReflection (pullField timeReflection T) = T := by
  refine field_ext fun f => ?_
  simp only [pullField_apply]
  congr 1
  ext x
  simp only [pullTest_apply, timeReflection_involutive]

theorem pullField_shift_shift (u v : ℝ) (T : TemperedField) :
    pullField (timeShift u) (pullField (timeShift v) T) = pullField (timeShift (u + v)) T := by
  refine field_ext fun f => ?_
  simp only [pullField_apply]
  congr 1
  ext x
  simp only [pullTest_apply, shift_shift]

theorem pullField_shift_zero (T : TemperedField) : pullField (timeShift 0) T = T := by
  refine field_ext fun f => ?_
  simp only [pullField_apply]
  congr 1
  ext x
  simp only [pullTest_apply, shift_zero]

theorem pullField_shift_reflection (u : ℝ) (T : TemperedField) :
    pullField (timeShift u) (pullField timeReflection T)
      = pullField timeReflection (pullField (timeShift (-u)) T) := by
  refine field_ext fun f => ?_
  simp only [pullField_apply]
  congr 1
  ext x
  have h := reflection_shift (-u) x
  rw [neg_neg] at h
  simp only [pullTest_apply, h]

/-! ### Supports -/

theorem hasCompactSupport_pullTest (g : Space ≃ᵃⁱ[ℝ] Space) {f : 𝓢(Space, ℝ)}
    (hf : HasCompactSupport f) : HasCompactSupport (pullTest g f) :=
  hf.comp_homeomorph g.toHomeomorph

theorem tsupport_pullTest (g : Space ≃ᵃⁱ[ℝ] Space) (f : 𝓢(Space, ℝ)) :
    tsupport (pullTest g f) = g ⁻¹' tsupport f :=
  tsupport_comp_eq_preimage f g.toHomeomorph

theorem tsupport_shift_subset {u : ℝ} (hu : 0 ≤ u) {f : 𝓢(Space, ℝ)}
    (hf : tsupport f ⊆ {x | 0 < x 0}) : tsupport (pullTest (timeShift u) f) ⊆ {x | 0 < x 0} := by
  rw [tsupport_pullTest]
  intro x hx
  have h : 0 < timeShift u x 0 := hf hx
  rw [timeShift_coord, if_pos rfl] at h
  change 0 < x 0
  linarith

/-- The derivatives of the translate of a test. -/
theorem iteratedFDeriv_shift (f : 𝓢(Space, ℝ)) (n : ℕ) (u : ℝ) (x : Space) :
    iteratedFDeriv ℝ n (pullTest (timeShift u) f) x
      = iteratedFDeriv ℝ n f (x - EuclideanSpace.single 0 u) := by
  have h : ⇑(pullTest (timeShift u) f) = fun x => f (x - EuclideanSpace.single 0 u) := by
    funext y
    rw [pullTest_apply, timeShift_apply]
  rw [h, iteratedFDeriv_comp_sub]

theorem norm_time (u : ℝ) : ‖(EuclideanSpace.single 0 u : Space)‖ = |u| := by
  simp

/-- The translates of a compactly supported test depend continuously on the translation. -/
theorem continuous_shift {f : 𝓢(Space, ℝ)} (hf : HasCompactSupport f) :
    Continuous fun u : ℝ => pullTest (timeShift u) f := by
  rw [continuous_iff_continuousAt]
  intro u₀
  refine ((schwartz_withSeminorms ℝ Space ℝ).tendsto_nhds _ _).mpr ?_
  rintro ⟨k, n⟩ ε hε
  set D := iteratedFDeriv ℝ n f with hD
  have hDcont : Continuous D := (f.smooth n).continuous_iteratedFDeriv le_rfl
  have hDsupp : HasCompactSupport D := hf.iteratedFDeriv n
  obtain ⟨ρ, hρ⟩ := hDsupp.isCompact.isBounded.exists_norm_le
  have hzero : ∀ y : Space, ρ < ‖y‖ → D y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport fun h => absurd (hρ y h) (not_le.mpr hy)
  have hunif := hDsupp.uniformContinuous_of_continuous hDcont
  set M : ℝ := (|ρ| + |u₀| + 1) ^ k with hM
  have hM0 : 0 < M := by positivity
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuous_iff.mp hunif (ε / (2 * M)) (by positivity)
  filter_upwards [Metric.ball_mem_nhds u₀ (lt_min hδ one_pos)] with u hu
  rw [Metric.mem_ball, Real.dist_eq, lt_min_iff] at hu
  refine lt_of_le_of_lt (SchwartzMap.seminorm_le_bound ℝ k n _ (M := ε / 2) (by positivity)
    fun x => ?_) (by linarith)
  have hsub : iteratedFDeriv ℝ n (pullTest (timeShift u) f - pullTest (timeShift u₀) f) x
      = D (x - EuclideanSpace.single 0 u) - D (x - EuclideanSpace.single 0 u₀) := by
    have h1 : ⇑(pullTest (timeShift u) f - pullTest (timeShift u₀) f)
        = ⇑(pullTest (timeShift u) f) - ⇑(pullTest (timeShift u₀) f) := rfl
    rw [h1, iteratedFDeriv_sub_apply ((SchwartzMap.smooth _ n).contDiffAt)
      ((SchwartzMap.smooth _ n).contDiffAt), iteratedFDeriv_shift, iteratedFDeriv_shift]
  rw [hsub]
  by_cases hx : ‖x‖ ≤ |ρ| + |u₀| + 1
  · have hd : dist (x - EuclideanSpace.single 0 u : Space)
        (x - EuclideanSpace.single 0 u₀) < δ := by
      rw [dist_eq_norm, sub_sub_sub_cancel_left, ← PiLp.single_sub, norm_time, abs_sub_comm]
      exact hu.1
    have h1 := (hclose hd).le
    rw [dist_eq_norm] at h1
    calc ‖x‖ ^ k * ‖D (x - EuclideanSpace.single 0 u) - D (x - EuclideanSpace.single 0 u₀)‖
        ≤ M * (ε / (2 * M)) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx k) h1 (norm_nonneg _) hM0.le
      _ = ε / 2 := by field_simp
  · rw [not_le] at hx
    have hfar : ∀ v : ℝ, |v| ≤ |u₀| + 1 → D (x - EuclideanSpace.single 0 v) = 0 := fun v hv => by
      refine hzero _ ?_
      have h1 := norm_sub_norm_le x (EuclideanSpace.single 0 v)
      rw [norm_time] at h1
      linarith [le_abs_self ρ]
    have hu' : |u| ≤ |u₀| + 1 := by
      have := abs_sub_abs_le_abs_sub u u₀
      linarith [hu.2]
    rw [hfar u hu', hfar u₀ (by linarith), sub_zero, norm_zero, mul_zero]
    positivity

/-! ### Cylinders -/

theorem IsHalfSpaceCylinder.continuous {F : TemperedField → ℂ} (hF : IsHalfSpaceCylinder F) :
    Continuous F := by
  obtain ⟨n, f, φ, -, -, hφ, -, rfl⟩ := hF
  exact hφ.comp (continuous_pi fun i => continuous_eval (f i))

theorem IsHalfSpaceCylinder.exists_bound {F : TemperedField → ℂ} (hF : IsHalfSpaceCylinder F) :
    ∃ C : ℝ, ∀ T, ‖F T‖ ≤ C := by
  obtain ⟨n, f, φ, -, -, -, ⟨C, hC⟩, rfl⟩ := hF
  exact ⟨C, fun T => hC _⟩

/-- A cylinder composed with a map of distributions that acts on the tests. -/
theorem IsHalfSpaceCylinder.comp_map {F : TemperedField → ℂ} (hF : IsHalfSpaceCylinder F)
    {Φ : TemperedField → TemperedField} {A : 𝓢(Space, ℝ) → 𝓢(Space, ℝ)} {a : ℝ}
    (hΦ : ∀ T f, Φ T f = a * T (A f))
    (hA : ∀ f : 𝓢(Space, ℝ), HasCompactSupport f → tsupport f ⊆ {x | 0 < x 0} →
      HasCompactSupport (A f) ∧ tsupport (A f) ⊆ {x | 0 < x 0}) :
    IsHalfSpaceCylinder fun T => F (Φ T) := by
  obtain ⟨n, f, φ, hf, hf', hφ, ⟨C, hC⟩, rfl⟩ := hF
  refine ⟨n, fun i => A (f i), fun y => φ fun i => a * y i, fun i => (hA _ (hf i) (hf' i)).1,
    fun i => (hA _ (hf i) (hf' i)).2, by fun_prop, ⟨C, fun y => hC _⟩, ?_⟩
  funext T
  simp only [hΦ]

theorem IsHalfSpaceCylinder.comp_shift {F : TemperedField → ℂ} (hF : IsHalfSpaceCylinder F) {u : ℝ}
    (hu : 0 ≤ u) : IsHalfSpaceCylinder fun T => F (pullField (timeShift u) T) :=
  hF.comp_map (a := 1) (A := pullTest (timeShift u))
    (fun T f => by rw [one_mul, pullField_apply])
    fun f hf hf' => ⟨hasCompactSupport_pullTest _ hf, tsupport_shift_subset hu hf'⟩

/-- Bounded continuous functions of the field are integrable. -/
theorem integrable_field {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E]
    {G : TemperedField → E} (hG : Continuous G) {C : ℝ}
    (hC : ∀ T, ‖G T‖ ≤ C) (μ : Measure TemperedField) [IsFiniteMeasure μ] : Integrable G μ :=
  Integrable.of_bound hG.aestronglyMeasurable C (Eventually.of_forall hC)

/-- Change of variables for a law that is an image. -/
theorem integral_map_field {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] {μ ν : Measure TemperedField}
    {Φ : TemperedField → TemperedField} (hΦ : Continuous Φ) (hν : μ.map Φ = ν)
    {G : TemperedField → E} (hG : Continuous G) : ∫ T, G (Φ T) ∂μ = ∫ T, G T ∂ν := by
  rw [← hν, integral_map hΦ.measurable.aemeasurable hG.aestronglyMeasurable]


/-- A law that is invariant under the reflection and the translations of the time coordinate, and
reflection positive. -/
structure IsReflectionLaw (μ : Measure TemperedField) : Prop where
  prob : IsProbabilityMeasure μ
  reflection : μ.map (pullField timeReflection) = μ
  shift : ∀ u : ℝ, μ.map (pullField (timeShift u)) = μ
  positive : ∀ F : TemperedField → ℂ, IsHalfSpaceCylinder F →
    0 ≤ (∫ ω, conj (F (pullField timeReflection ω)) * F ω ∂μ).re

theorem cylinder_mem (F : halfSpaceCylinders) : IsHalfSpaceCylinder F.1 := F.2

/-- The form `(F, G) ↦ E[(Θ F) G]`. -/
noncomputable def fieldForm (μ : Measure TemperedField) (F G : halfSpaceCylinders) : ℂ :=
  ∫ ω, conj (F.1 (pullField timeReflection ω)) * G.1 ω ∂μ

/-- The translation of supports by `u e₁` for `u ≥ 0`. -/
noncomputable def shiftCylinder (u : ℝ) : halfSpaceCylinders →ₗ[ℂ] halfSpaceCylinders :=
  if hu : 0 ≤ u then
    { toFun := fun F => ⟨fun ω => F.1 (pullField (timeShift u) ω), (cylinder_mem F).comp_shift hu⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  else 0

theorem shiftCylinder_apply {u : ℝ} (hu : 0 ≤ u) (F : halfSpaceCylinders) (ω : TemperedField) :
    (shiftCylinder u F).1 ω = F.1 (pullField (timeShift u) ω) := by
  rw [shiftCylinder, dif_pos hu]
  rfl

theorem IsHalfSpaceCylinder.continuous_time {F : TemperedField → ℂ} (hF : IsHalfSpaceCylinder F)
    (ω : TemperedField) : Continuous fun u : ℝ => F (pullField (timeShift u) ω) := by
  obtain ⟨n, f, φ, hf, -, hφ, -, rfl⟩ := hF
  refine hφ.comp (continuous_pi fun i => ?_)
  exact (ContinuousLinearMap.continuous ω).comp (continuous_shift (hf i))

theorem continuous_form (F G : halfSpaceCylinders) :
    Continuous fun ω => conj (F.1 (pullField timeReflection ω)) * G.1 ω :=
  (Complex.continuous_conj.comp ((cylinder_mem F).continuous.comp (continuous_pullField _))).mul
    (cylinder_mem G).continuous

theorem exists_form_bound (F G : halfSpaceCylinders) :
    ∃ C : ℝ, ∀ ω ω', ‖conj (F.1 ω) * G.1 ω'‖ ≤ C := by
  obtain ⟨C, hC⟩ := (cylinder_mem F).exists_bound
  obtain ⟨D, hD⟩ := (cylinder_mem G).exists_bound
  refine ⟨C * D, fun ω ω' => ?_⟩
  rw [norm_mul, RCLike.norm_conj]
  exact mul_le_mul (hC _) (hD _) (norm_nonneg _) ((norm_nonneg _).trans (hC ω))

variable {μ : Measure TemperedField}

theorem integrable_form [IsFiniteMeasure μ] (F G : halfSpaceCylinders) :
    Integrable (fun ω => conj (F.1 (pullField timeReflection ω)) * G.1 ω) μ := by
  obtain ⟨C, hC⟩ := exists_form_bound F G
  exact integrable_field (continuous_form F G) (fun ω => hC _ _) μ

theorem fieldForm_conj (h : IsReflectionLaw μ) (F G : halfSpaceCylinders) :
    conj (fieldForm μ F G) = fieldForm μ G F := by
  rw [fieldForm, ← integral_conj, fieldForm,
    ← integral_map_field (continuous_pullField timeReflection) h.reflection (continuous_form G F)]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [pullField_reflection_reflection, map_mul, Complex.conj_conj]
  exact mul_comm _ _

theorem fieldForm_shift (h : IsReflectionLaw μ) {u : ℝ} (hu : 0 ≤ u) (F G : halfSpaceCylinders) :
    fieldForm μ (shiftCylinder u F) G = fieldForm μ F (shiftCylinder u G) := by
  rw [fieldForm, ← integral_map_field (continuous_pullField (timeShift u)) (h.shift u)
    (continuous_form (shiftCylinder u F) G), fieldForm]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [shiftCylinder_apply hu, pullField_shift_reflection, pullField_shift_shift,
    neg_add_cancel, pullField_shift_zero]

/-- The form and the translations satisfy the hypotheses of the reconstruction. -/
theorem isPositiveEvolution (h : IsReflectionLaw μ) :
    IsPositiveEvolution (fieldForm μ) shiftCylinder := by
  have := h.prob
  refine ⟨fun F G K => ?_, fun c F G => ?_, fieldForm_conj h, fun F => h.positive _ F.2,
    fun u v hu hv => ?_, fun u hu F G => fieldForm_shift h hu F G, fun F => ?_, fun F G => ?_⟩
  · rw [fieldForm, fieldForm, fieldForm, ← integral_add (integrable_form F G) (integrable_form F K)]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    change conj (F.1 _) * (G.1 ω + K.1 ω) = _
    exact mul_add _ _ _
  · rw [fieldForm, fieldForm, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    change conj (F.1 _) * (c * G.1 ω) = c * (conj (F.1 _) * G.1 ω)
    ring
  · refine LinearMap.ext fun F => Subtype.ext (funext fun ω => ?_)
    change (shiftCylinder (u + v) F).1 ω = (shiftCylinder u (shiftCylinder v F)).1 ω
    rw [shiftCylinder_apply (add_nonneg hu hv), shiftCylinder_apply hu, shiftCylinder_apply hv,
      pullField_shift_shift, add_comm]
  · obtain ⟨C, hC⟩ := exists_form_bound F F
    refine ⟨C, fun u hu => (Complex.re_le_norm _).trans ?_⟩
    have h1 := norm_integral_le_of_norm_le_const (μ := μ) (f := fun ω =>
      conj ((shiftCylinder u F).1 (pullField timeReflection ω)) * (shiftCylinder u F).1 ω) (C := C)
      (Eventually.of_forall fun ω => by
        simp only [shiftCylinder_apply hu]
        exact hC _ _)
    rw [probReal_univ, mul_one] at h1
    exact h1
  · have hcont : Continuous fun u : ℝ =>
        ∫ ω, conj (F.1 (pullField timeReflection ω)) * G.1 (pullField (timeShift u) ω) ∂μ := by
      obtain ⟨C, hC⟩ := exists_form_bound F G
      refine continuous_of_dominated (bound := fun _ => C) (fun u => ?_)
        (fun u => Eventually.of_forall fun ω => hC _ _) (integrable_const C)
        (Eventually.of_forall fun ω => continuous_const.mul ((cylinder_mem G).continuous_time ω))
      exact ((Complex.continuous_conj.comp ((cylinder_mem F).continuous.comp
        (continuous_pullField _))).mul ((cylinder_mem G).continuous.comp
          (continuous_pullField _))).aestronglyMeasurable
    refine hcont.continuousOn.congr fun u hu => ?_
    simp only [fieldForm, shiftCylinder_apply (Set.mem_Ici.mp hu)]

/-- The Hilbert space and the time evolution of a reflection positive law. -/
theorem exists_time_evolution (h : IsReflectionLaw μ) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (vec : halfSpaceCylinders →ₗ[ℂ] H) (T : ℝ → H →L[ℂ] H), IsTimeEvolution μ vec T := by
  obtain ⟨H, i₁, i₂, i₃, vec, T, h1, h2, h3, h4, h5, h6, h7⟩ :=
    exists_hilbert_evolution (isPositiveEvolution h)
  refine ⟨H, i₁, i₂, i₃, vec, T, h1, h2, fun u hu F G hG => ?_, h4, h5, h6, h7⟩
  rw [h3 u hu F]
  congr 1
  refine Subtype.ext (funext fun ω => ?_)
  rw [shiftCylinder_apply hu, hG]

/-! ### The vacuum and the norm -/

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {vec : halfSpaceCylinders →ₗ[ℂ] H} {T : ℝ → H →L[ℂ] H}

theorem inner_vacuum (ht : IsTimeEvolution μ vec T) (F : halfSpaceCylinders) :
    ⟪vec oneCylinder, vec F⟫_ℂ = ∫ ω, F.1 ω ∂μ := by
  rw [ht.inner_vec]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  change conj (1 : ℂ) * F.1 ω = F.1 ω
  rw [map_one, one_mul]

theorem isSymmetricSemigroup [IsProbabilityMeasure μ] (ht : IsTimeEvolution μ vec T) :
    Semigroup.IsSymmetricSemigroup T (vec oneCylinder) where
  semigroup := ht.semigroup
  symmetric := ht.symmetric
  contraction := ht.contraction
  norm_vacuum := by
    have h1 : ⟪vec oneCylinder, vec oneCylinder⟫_ℂ = 1 := by
      rw [inner_vacuum ht]
      change ∫ _, (1 : ℂ) ∂μ = 1
      simp
    have h2 : ‖vec oneCylinder‖ * ‖vec oneCylinder‖ = 1 := by
      rw [← inner_self_eq_norm_mul_norm (𝕜 := ℂ), h1]
      simp
    nlinarith [norm_nonneg (vec oneCylinder)]
  invariant u hu := ht.shift u hu _ _ fun _ => rfl

/-- The norm of a vector is at most the norm in `L²`. -/
theorem norm_vec_sq_le (h : IsReflectionLaw μ) (ht : IsTimeEvolution μ vec T)
    (F : halfSpaceCylinders) : ‖vec F‖ ^ 2 ≤ ∫ ω, ‖F.1 ω‖ ^ 2 ∂μ := by
  have := h.prob
  obtain ⟨C, hC⟩ := (cylinder_mem F).exists_bound
  have hsq : Continuous fun ω => ‖F.1 ω‖ ^ 2 := (cylinder_mem F).continuous.norm.pow 2
  have hbound : ∀ ω, ‖(‖F.1 ω‖ ^ 2 : ℝ)‖ ≤ C ^ 2 := fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hC ω) 2
  have hint := integrable_field hsq hbound μ
  have hint' := integrable_field (hsq.comp (continuous_pullField timeReflection))
    (fun ω => hbound (pullField timeReflection ω)) μ
  have h1 : ‖vec F‖ ^ 2 = ‖⟪vec F, vec F⟫_ℂ‖ := by
    rw [inner_self_eq_norm_sq_to_K]
    simp
  have h2 := integral_map_field (continuous_pullField timeReflection) h.reflection hsq
  rw [h1, ht.inner_vec]
  calc ‖∫ ω, conj (F.1 (pullField timeReflection ω)) * F.1 ω ∂μ‖
      ≤ ∫ ω, (‖F.1 (pullField timeReflection ω)‖ ^ 2 + ‖F.1 ω‖ ^ 2) / 2 ∂μ := by
        refine norm_integral_le_of_norm_le ((hint'.add hint).div_const 2)
          (Eventually.of_forall fun ω => ?_)
        rw [norm_mul, RCLike.norm_conj]
        change _ ≤ (‖F.1 (pullField timeReflection ω)‖ ^ 2 + ‖F.1 ω‖ ^ 2) / 2
        nlinarith [sq_nonneg (‖F.1 (pullField timeReflection ω)‖ - ‖F.1 ω‖)]
    _ = ((∫ ω, ‖F.1 (pullField timeReflection ω)‖ ^ 2 ∂μ) + ∫ ω, ‖F.1 ω‖ ^ 2 ∂μ) / 2 := by
        rw [integral_div]
        congr 1
        exact integral_add hint' hint
    _ = ∫ ω, ‖F.1 ω‖ ^ 2 ∂μ := by rw [h2]; ring

/-- `T 0` is the identity. -/
theorem evolution_zero (ht : IsTimeEvolution μ vec T) (v : H) : T 0 v = v := by
  refine ht.dense.induction_on (p := fun v => T 0 v = v) v
    (isClosed_eq (T 0).continuous continuous_id) fun F => ?_
  exact ht.shift 0 le_rfl F F fun ω => by rw [pullField_shift_zero]

/-- If the orthogonal complement of the vacuum is not zero, then `T 1` does not vanish on it. -/
theorem exists_apply_ne_zero (ht : IsTimeEvolution μ vec T)
    (hne : ∃ v, ⟪vec oneCylinder, v⟫_ℂ = 0 ∧ v ≠ 0) :
    ∃ v, ⟪vec oneCylinder, v⟫_ℂ = 0 ∧ T 1 v ≠ 0 := by
  by_contra hall
  push Not at hall
  obtain ⟨v, hv, hv0⟩ := hne
  have hdyadic : ∀ n : ℕ, T ((1 / 2) ^ n) v = 0 := fun n => by
    induction n with
    | zero => rw [pow_zero]; exact hall v hv
    | succ n ih =>
      have hs : (0 : ℝ) ≤ (1 / 2) ^ (n + 1) := by positivity
      have h1 : T ((1 / 2) ^ n) v = T ((1 / 2) ^ (n + 1)) (T ((1 / 2) ^ (n + 1)) v) := by
        rw [← ContinuousLinearMap.comp_apply, ← ht.semigroup _ _ hs hs]
        congr 2
        ring
      have h2 : ⟪T ((1 / 2) ^ (n + 1)) v, T ((1 / 2) ^ (n + 1)) v⟫_ℂ = 0 := by
        rw [ht.symmetric _ hs, ← h1, ih, inner_zero_right]
      exact inner_self_eq_zero.mp h2
  have hlim : Tendsto (fun n : ℕ => T ((1 / 2) ^ n) v) atTop (𝓝 (T 0 v)) := by
    have h1 := ht.strongly_continuous v 0 (Set.mem_Ici.mpr le_rfl)
    refine h1.tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
        Eventually.of_forall fun n => ?_⟩)
    exact Set.mem_Ici.mpr (by positivity)
  simp only [hdyadic] at hlim
  rw [evolution_zero ht] at hlim
  exact hv0 (tendsto_nhds_unique hlim tendsto_const_nhds)

/-- A cylinder that is correlated with its reflection gives a vector outside the span of the
vacuum. -/
theorem exists_orthogonal_ne_zero [IsProbabilityMeasure μ] (ht : IsTimeEvolution μ vec T)
    {F : halfSpaceCylinders}
    (hF : ∫ ω, conj (F.1 (pullField timeReflection ω)) * F.1 ω ∂μ
      ≠ conj (∫ ω, F.1 ω ∂μ) * ∫ ω, F.1 ω ∂μ) :
    ∃ v, ⟪vec oneCylinder, v⟫_ℂ = 0 ∧ v ≠ 0 := by
  have hone : ⟪vec oneCylinder, vec oneCylinder⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, (isSymmetricSemigroup ht).norm_vacuum]
    simp
  refine ⟨vec F - (∫ ω, F.1 ω ∂μ) • vec oneCylinder, ?_, fun h0 => hF ?_⟩
  · rw [inner_sub_right, inner_smul_right, hone, inner_vacuum ht, mul_one, sub_self]
  · rw [← ht.inner_vec, sub_eq_zero.mp h0, inner_smul_left, inner_smul_right, hone, mul_one]


/-- **Complete OS Mass-Gap Assembly (Theorem 3.1 Step 5):**
if `μ` is a reflection-positive, time-translation- and time-reflection-invariant probability law
on `TemperedField` (`IsReflectionLaw μ`), there is a half-space cylinder `F₀` with
`∫ conj (F₀ (Θ ω)) * F₀ ω ∂μ ≠ conj (∫ F₀ ∂μ) * ∫ F₀ ∂μ` (so the QFT has non-vacuum states),
and every centered half-space cylinder `F - ∫ F` has exponentially decaying reflection-shifted
expectation at rate `c > 0`, then `∃ m > 0, HasNontrivialMassGap μ m`! -/
theorem exists_nontrivial_mass_gap_of_cylinder_decay
    {μ : Measure TemperedField} (h : IsReflectionLaw μ)
    (hnonvac : ∃ F₀ : halfSpaceCylinders,
      ∫ ω, conj (F₀.1 (pullField timeReflection ω)) * F₀.1 ω ∂μ ≠
        conj (∫ ω, F₀.1 ω ∂μ) * ∫ ω, F₀.1 ω ∂μ)
    {c : ℝ} (hc : 0 < c)
    (hdecay : ∀ F : halfSpaceCylinders, ∃ C : ℝ, ∀ u : ℝ, 1 ≤ u →
      ‖(∫ ω, conj (F.1 (pullField timeReflection ω)) * F.1 (pullField (timeShift u) ω) ∂μ) -
        conj (∫ ω, F.1 ω ∂μ) * ∫ ω, F.1 ω ∂μ‖ ≤ C * Real.exp (-(c * u))) :
    ∃ m : ℝ, HasNontrivialMassGap μ m := by
  haveI := h.prob
  obtain ⟨H, i1, i2, i3, vec, T, ht⟩ := exists_time_evolution h
  have hsym := isSymmetricSemigroup ht
  obtain ⟨F₀, hF₀⟩ := hnonvac
  have hne : ∃ v : H, ⟪vec oneCylinder, v⟫_ℂ = 0 ∧ v ≠ 0 :=
    exists_orthogonal_ne_zero ht hF₀
  have hlow : ∃ v : H, ⟪vec oneCylinder, v⟫_ℂ = 0 ∧ T 1 v ≠ 0 :=
    exists_apply_ne_zero ht hne
  let D : Set H := {v : H | ∃ F : halfSpaceCylinders,
    v = vec F - (∫ ω, F.1 ω ∂μ) • vec oneCylinder}
  have hD : ∀ v ∈ D, ⟪vec oneCylinder, v⟫_ℂ = 0 := by
    rintro v ⟨F, rfl⟩
    have hone : ⟪vec oneCylinder, vec oneCylinder⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hsym.norm_vacuum]; simp
    rw [inner_sub_right, inner_smul_right, hone, inner_vacuum ht, mul_one, sub_self]
  have hdense : ∀ v : H, ⟪vec oneCylinder, v⟫_ℂ = 0 → v ∈ closure D := by
    intro v hv
    -- Orthogonal projection `P(w) = w - ⟪Ω, w⟫ Ω` is continuous, maps `range vec` into `D`,
    -- and fixes `v` (since `⟪Ω, v⟫ = 0`). Since `range vec` is dense in `H`, `v ∈ closure D`!
    let P : H → H := fun w => w - ⟪vec oneCylinder, w⟫_ℂ • vec oneCylinder
    have hPcont : Continuous P :=
      continuous_id.sub ((continuous_const.inner continuous_id).smul continuous_const)
    have hPv : P v = v := by dsimp [P]; rw [hv, zero_smul, sub_zero]
    have hPimg : P '' Set.range vec ⊆ D := by
      rintro w ⟨x, ⟨F, rfl⟩, rfl⟩
      exact ⟨F, by dsimp [P]; rw [inner_vacuum ht]⟩
    have hv_cl : v ∈ closure (Set.range vec) := ht.dense v
    rw [← hPv]
    exact closure_mono hPimg (image_closure_subset_closure_image hPcont (Set.mem_image_of_mem P hv_cl))
  have hD_decay : ∀ v ∈ D, ∃ C : ℝ, ∀ u : ℝ, 1 ≤ u → ‖⟪v, T u v⟫_ℂ‖ ≤ C * Real.exp (-(c * u)) := by
    rintro v ⟨F, rfl⟩
    obtain ⟨C, hC⟩ := hdecay F
    refine ⟨C, fun u hu => ?_⟩
    have hu0 : 0 ≤ u := by linarith
    have hone : ⟪vec oneCylinder, vec oneCylinder⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hsym.norm_vacuum]; simp
    have hTu_one : T u (vec oneCylinder) = vec oneCylinder := hsym.invariant u hu0
    have hTu_F : T u (vec F) = vec (shiftCylinder u F) :=
      ht.shift u hu0 F (shiftCylinder u F) (fun ω => (shiftCylinder_apply hu0 F ω))
    have hinner_eq : ⟪vec F - (∫ ω, F.1 ω ∂μ) • vec oneCylinder,
        T u (vec F - (∫ ω, F.1 ω ∂μ) • vec oneCylinder)⟫_ℂ =
        (∫ ω, conj (F.1 (pullField timeReflection ω)) * F.1 (pullField (timeShift u) ω) ∂μ) -
        conj (∫ ω, F.1 ω ∂μ) * ∫ ω, F.1 ω ∂μ := by
      rw [map_sub, map_smul, hTu_one, hTu_F, inner_sub_left, inner_sub_right, inner_sub_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        hone, inner_vacuum ht]
      have hshift_int : ∫ ω, (shiftCylinder u F).1 ω ∂μ = ∫ ω, F.1 ω ∂μ := by
        have h1 := integral_map_field (continuous_pullField (timeShift u)) (h.shift u) (cylinder_mem F).continuous
        simpa only [shiftCylinder_apply hu0] using h1
      have hF_one : ⟪vec F, vec oneCylinder⟫_ℂ = conj (∫ ω, F.1 ω ∂μ) := by
        rw [← inner_conj_symm, inner_vacuum ht]
      rw [hshift_int, hF_one, ht.inner_vec]
      simp only [shiftCylinder_apply hu0, starRingEnd_apply, mul_one]
      ring
    rw [hinner_eq]
    exact hC u hu
  obtain ⟨m, hcm, hvac, hlub⟩ := Semigroup.exists_gap hsym hlow D hD hdense hc hD_decay
  exact ⟨m, lt_of_lt_of_le hc hcm, H, i1, i2, i3, vec, T, ht, hvac, hne, hlub⟩

end IsingOrderedGap
