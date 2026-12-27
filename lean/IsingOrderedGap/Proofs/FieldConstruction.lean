-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Earlier material and modification notices are listed in NOTICE.
module

public import IsingOrderedGap.Defs.Core
public import IsingOrderedGap.Proofs.Ising.Finite
public import IsingOrderedGap.Proofs.Sec3_MinusAndNonVac
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.UniformOn

/-!
# Construction, Continuity, and Spin-Flip Symmetry of the Rescaled Field `X_R`

The following proofs establish convergence, continuity and the spin flip.
1. `summable_smear`, `exists_smear`, `strongField_apply`, `blockField_apply`: for every `R ≥ 1`
   and spin configuration `σ : Site → Bool`, `f ↦ s⁻¹ ∑_z f(z/R) σ_z` converges absolutely and
   defines a genuine continuous linear functional (`StrongField`), so `strongField` and `blockField`
   NEVER fall back to `0`.
2. `continuous_blockField`, `measurable_blockField`: `σ ↦ blockField s R σ` is continuous (and
   hence Borel measurable) from `Site → Bool` to `TemperedField`.
3. `blockField_flip`, `minusState_eq_flip`, `minusOrderedLaw_eq_map_negField`,
   `minusTruncPair_eq_truncPair`: full minus-phase spin-flip symmetry derived directly from the
   finite-volume spin-flip theorem (`Sec3_MinusAndNonVac.gibbsMean_neg_field_flip`) and weak
   convergence of `plusBoxLaw`/`minusBoxLaw` — ZERO extra published assumptions needed!
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped SchwartzMap

namespace IsingOrderedGap

/-! ### 1. Decay, absolute summability, and `strongField_apply` / `blockField_apply` -/

/-- Decay weight `(1 + ‖x‖)^{-4}` on `ℝ³`. -/
noncomputable def decayWeight (x : Space) : ℝ := (1 + ‖x‖) ^ (-(4 : ℝ))

theorem decayWeight_pos (x : Space) : 0 < decayWeight x :=
  Real.rpow_pos_of_pos (by positivity) _

/-- `decayWeight (z / R)` is summable over `ℤ³` for every `R ≥ 1` (by cubic-shell counting:
the shell `|z| = m` has `(2m+1)³ - (2m-1)³ = 24 m² + 2` sites, each with weight `≤ R⁴ / m⁴`). -/
theorem summable_decayWeight {R : ℝ} (hR : 1 ≤ R) :
    Summable fun z : Site => decayWeight (scaled R z) := by
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hshell_card : ∀ m : ℕ, 1 ≤ m →
      (((cube m \ cube (m - 1)).card : ℝ)) ≤ 26 * (m : ℝ) ^ 2 := by
    intro m hm
    have hsub : cube (m - 1) ⊆ cube m := by
      intro x hx
      rw [cube, Fintype.mem_piFinset] at hx ⊢
      intro i
      have hi := hx i
      simp only [Finset.mem_Icc] at hi ⊢
      omega
    have hcard_cube : ∀ k : ℕ, (cube k).card = (2 * k + 1) ^ 3 := fun k => by
      unfold cube
      rw [Fintype.card_piFinset]
      simp [Int.card_Icc]
      omega
    rw [Finset.card_sdiff_of_subset hsub, hcard_cube m, hcard_cube (m - 1)]
    have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hsub_nat : (2 * (m - 1) + 1) ^ 3 ≤ (2 * m + 1) ^ 3 :=
      Nat.pow_le_pow_left (by omega) 3
    rw [Nat.cast_sub hsub_nat]
    push_cast
    have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hm
    rw [hm1]
    nlinarith
  have hbound : ∀ m : ℕ, 1 ≤ m → ∀ z ∈ cube m \ cube (m - 1),
      decayWeight (scaled R z) ≤ R ^ 4 / (m : ℝ) ^ 4 := by
    intro m hm z hz
    have hnot : z ∉ cube (m - 1) := (Finset.mem_sdiff.mp hz).2
    have hex : ∃ i : Fin 3, (m : ℝ) ≤ |(z i : ℝ)| := by
      by_contra hall
      push Not at hall
      apply hnot
      rw [cube, Fintype.mem_piFinset]
      intro i
      simp only [Finset.mem_Icc]
      have hi := hall i
      have hi' : |z i| < (m : ℤ) := by exact_mod_cast hi
      have := abs_lt.mp hi'
      omega
    obtain ⟨i, hi⟩ := hex
    have hnorm : (m : ℝ) / R ≤ ‖scaled R z‖ := by
      have h1 := PiLp.norm_apply_le (scaled R z) i
      have h2 : ‖(scaled R z) i‖ = |(z i : ℝ)| / R := by
        change ‖(z i : ℝ) / R‖ = _
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hR_pos]
      calc (m : ℝ) / R ≤ |(z i : ℝ)| / R := div_le_div_of_nonneg_right hi hR_pos.le
        _ = ‖(scaled R z) i‖ := h2.symm
        _ ≤ ‖scaled R z‖ := h1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have h1 : (m : ℝ) / R ≤ 1 + ‖scaled R z‖ := by linarith
    unfold decayWeight
    have hpow_eq : (1 + ‖scaled R z‖) ^ (-(4 : ℝ)) = ((1 + ‖scaled R z‖) ^ 4)⁻¹ := by
      rw [Real.rpow_neg (by positivity)]; norm_cast
    rw [hpow_eq]
    calc ((1 + ‖scaled R z‖) ^ 4)⁻¹
        ≤ (((m : ℝ) / R) ^ 4)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) h1 4)
      _ = R ^ 4 / (m : ℝ) ^ 4 := by field_simp
  have hp2 : Summable fun m : ℕ => 26 * R ^ 4 * ((m : ℝ) ^ 2)⁻¹ :=
    (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).mul_left (26 * R ^ 4)
  refine summable_of_sum_le (c := 1 + ∑' m : ℕ, 26 * R ^ 4 * ((m : ℝ) ^ 2)⁻¹)
    (fun z => (decayWeight_pos _).le) (fun s => ?_)
  let M : ℕ := s.sup supNorm
  have hs_sub : s ⊆ cube M := by
    intro z hz
    rw [cube, Fintype.mem_piFinset]
    intro i
    simp only [Finset.mem_Icc]
    have h1 : supNorm z ≤ M := Finset.le_sup hz
    have h2 : (z i).natAbs ≤ supNorm z :=
      Finset.le_sup (f := fun j : Fin 3 => (z j).natAbs) (Finset.mem_univ i)
    omega
  have hsum_s : ∑ z ∈ s, decayWeight (scaled R z) ≤ ∑ z ∈ cube M, decayWeight (scaled R z) :=
    Finset.sum_le_sum_of_subset_of_nonneg hs_sub fun _ _ _ => (decayWeight_pos _).le
  -- Induct on `M` to bound `∑ z ∈ cube M, decayWeight (scaled R z)`.
  have hcube_bd : ∀ k : ℕ,
      ∑ z ∈ cube k, decayWeight (scaled R z) ≤
        1 + ∑ m ∈ Finset.Icc 1 k, 26 * R ^ 4 * ((m : ℝ) ^ 2)⁻¹ := by
    intro k
    induction k with
    | zero =>
      have h0 : cube 0 = {0} := by
        ext z
        simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc, Nat.cast_zero, neg_zero,
          Finset.mem_singleton]
        constructor
        · intro hz; funext i; have := hz i; simp only [Pi.zero_apply]; omega
        · rintro rfl i; simp
      rw [h0, Finset.sum_singleton]
      have hle1 : decayWeight (scaled R 0) ≤ 1 := by
        unfold decayWeight
        exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg (scaled R 0)]) (by norm_num)
      simp only [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty, add_zero]
      exact hle1
    | succ k ih =>
      have hsub_k : cube k ⊆ cube (k + 1) := by
        intro z hz
        rw [cube, Fintype.mem_piFinset] at hz ⊢
        intro i; have := hz i; simp only [Finset.mem_Icc] at this ⊢; omega
      rw [← Finset.sum_sdiff hsub_k]
      have hshell_sum : ∑ z ∈ cube (k + 1) \ cube k, decayWeight (scaled R z) ≤
          26 * R ^ 4 * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
        have h1 : ∑ z ∈ cube (k + 1) \ cube k, decayWeight (scaled R z) ≤
            ∑ _z ∈ cube (k + 1) \ cube k, R ^ 4 / ((k + 1 : ℕ) : ℝ) ^ 4 :=
          Finset.sum_le_sum fun z hz => hbound (k + 1) (by omega) z (by simpa using hz)
        rw [Finset.sum_const, nsmul_eq_mul] at h1
        have hc := hshell_card (k + 1) (by omega)
        simp only [Nat.add_sub_cancel] at hc
        have hpos_k : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        calc ∑ z ∈ cube (k + 1) \ cube k, decayWeight (scaled R z)
            ≤ ((cube (k + 1) \ cube k).card : ℝ) * (R ^ 4 / ((k + 1 : ℕ) : ℝ) ^ 4) := h1
          _ ≤ (26 * ((k + 1 : ℕ) : ℝ) ^ 2) * (R ^ 4 / ((k + 1 : ℕ) : ℝ) ^ 4) :=
              mul_le_mul_of_nonneg_right hc (by positivity)
          _ = 26 * R ^ 4 * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by field_simp
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      linarith
  have htsum_ge : ∑ m ∈ Finset.Icc 1 M, 26 * R ^ 4 * ((m : ℝ) ^ 2)⁻¹ ≤
      ∑' m : ℕ, 26 * R ^ 4 * ((m : ℝ) ^ 2)⁻¹ :=
    hp2.sum_le_tsum (Finset.Icc 1 M) fun m _ => by positivity
  linarith [hcube_bd M]

/-- A Schwartz function times a spin is bounded by a fixed seminorm times `decayWeight`. -/
theorem norm_schwartz_mul_spin_le (f : 𝓢(Space, ℝ)) (x : Space) (b : Bool) :
    ‖f x * spin b‖ ≤ 2 ^ 4 * (Finset.Iic (4, 0)).sup (schwartzSeminormFamily ℝ Space ℝ) f
      * decayWeight x := by
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (4, 0)) (k := 4) (n := 0)
    le_rfl le_rfl f x
  have hspin : ‖f x * spin b‖ = |f x| := by cases b <;> simp [spin]
  have hdecay : decayWeight x = ((1 + ‖x‖) ^ 4)⁻¹ := by
    rw [decayWeight, Real.rpow_neg (by positivity)]
    norm_cast
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
  rwa [hspin, hdecay, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]

/-- Absolute summability of `z ↦ f(z / R) σ_z` for every `R ≥ 1` and Schwartz `f`. -/
theorem summable_smear {R : ℝ} (hR : 1 ≤ R) (σ : Site → Bool) (f : 𝓢(Space, ℝ)) :
    Summable fun z : Site => f (scaled R z) * spin (σ z) :=
  .of_norm_bounded ((summable_decayWeight hR).mul_left _) fun z =>
    norm_schwartz_mul_spin_le f _ (σ z)

theorem smear_add {R : ℝ} (hR : 1 ≤ R) (s : ℝ) (σ : Site → Bool) (f g : 𝓢(Space, ℝ)) :
    s⁻¹ * ∑' z : Site, (f + g) (scaled R z) * spin (σ z)
      = s⁻¹ * ∑' z : Site, f (scaled R z) * spin (σ z)
        + s⁻¹ * ∑' z : Site, g (scaled R z) * spin (σ z) := by
  rw [← mul_add, ← (summable_smear hR σ f).tsum_add (summable_smear hR σ g)]
  simp only [SchwartzMap.add_apply, add_mul]

theorem smear_smul (s R : ℝ) (σ : Site → Bool) (a : ℝ) (f : 𝓢(Space, ℝ)) :
    s⁻¹ * ∑' z : Site, (a • f) (scaled R z) * spin (σ z)
      = (RingHom.id ℝ) a • (s⁻¹ * ∑' z : Site, f (scaled R z) * spin (σ z)) := by
  simp only [SchwartzMap.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left, RingHom.id_apply]
  ring

theorem smear_bound {R : ℝ} (hR : 1 ≤ R) (s : ℝ) (σ : Site → Bool) :
    ∃ (S : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧ ∀ f : 𝓢(Space, ℝ),
      ‖s⁻¹ * ∑' z : Site, f (scaled R z) * spin (σ z)‖
        ≤ C * S.sup (schwartzSeminormFamily ℝ Space ℝ) f := by
  refine ⟨Finset.Iic (4, 0), |s⁻¹| * (2 ^ 4 * ∑' z : Site, decayWeight (scaled R z)),
    mul_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) (tsum_nonneg fun z => (decayWeight_pos _).le)),
    fun f => ?_⟩
  have h := tsum_of_norm_bounded ((summable_decayWeight hR).mul_left _).hasSum fun z =>
    norm_schwartz_mul_spin_le f (scaled R z) (σ z)
  rw [tsum_mul_left] at h
  rw [norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.trans (mul_right_comm _ _ _).le) (norm_nonneg _)

/-- Existence of the continuous linear functional `f ↦ s⁻¹ ∑_z f(z/R) σ_z` for every `R ≥ 1`. -/
theorem exists_smear (s : ℝ) {R : ℝ} (hR : 1 ≤ R) (σ : Site → Bool) :
    ∃ T : StrongField, ∀ f, T f = s⁻¹ * ∑' z : Site, f (scaled R z) * spin (σ z) :=
  ⟨SchwartzMap.mkCLMtoNormedSpace (fun f => s⁻¹ * ∑' z : Site, f (scaled R z) * spin (σ z))
    (smear_add hR s σ) (smear_smul s R σ) (smear_bound hR s σ), fun _ => rfl⟩

/-- Exact evaluation formula for `strongField` for every `R ≥ 1`. -/
theorem strongField_apply (s : ℝ) {R : ℝ} (hR : 1 ≤ R) (σ : Site → Bool) (f : 𝓢(Space, ℝ)) :
    strongField s R σ f = s⁻¹ * ∑' z : Site, f (scaled R z) * spin (σ z) := by
  have h : 1 ≤ R ∧ ∃ T : StrongField, ∀ f, T f = s⁻¹ * ∑' z : Site, f (scaled R z) * spin (σ z) :=
    ⟨hR, exists_smear s hR σ⟩
  rw [strongField, dif_pos h]
  exact h.2.choose_spec f

/-- Exact evaluation formula for `blockField` for every `R ≥ 1`. -/
theorem blockField_apply (s : ℝ) {R : ℝ} (hR : 1 ≤ R) (σ : Site → Bool) (f : 𝓢(Space, ℝ)) :
    blockField s R σ f = s⁻¹ * ∑' z : Site, f (scaled R z) * spin (σ z) :=
  strongField_apply s hR σ f

/-- Continuity of `σ ↦ ∑' z, f(z/R) σ_z` by Weierstrass M-test on the compact product `Site → Bool`. -/
theorem continuous_smear_eval {R : ℝ} (hR : 1 ≤ R) (f : 𝓢(Space, ℝ)) :
    Continuous fun σ : Site → Bool => ∑' z : Site, f (scaled R z) * spin (σ z) := by
  let C : ℝ := 2 ^ 4 * (Finset.Iic (4, 0)).sup (schwartzSeminormFamily ℝ Space ℝ) f
  refine continuous_tsum (u := fun z => C * decayWeight (scaled R z)) (fun z => ?_)
    ((summable_decayWeight hR).mul_left C) (fun z σ => ?_)
  · exact continuous_const.mul ((continuous_of_discreteTopology (f := spin)).comp (continuous_apply z))
  · exact norm_schwartz_mul_spin_le f (scaled R z) (σ z)

/-- Continuity of `σ ↦ blockField s R σ` into `TemperedField` for every `R ≥ 1`. -/
theorem continuous_blockField (s : ℝ) {R : ℝ} (hR : 1 ≤ R) :
    Continuous (blockField s R) := by
  refine (PointwiseConvergenceCLM.isEmbedding_coeFn (RingHom.id ℝ)
    𝓢(Space, ℝ) ℝ).isInducing.continuous_iff.mpr (continuous_pi fun f => ?_)
  change Continuous fun σ : Site → Bool => blockField s R σ f
  have h : (fun σ => blockField s R σ f) =
      fun σ => s⁻¹ * ∑' z : Site, f (scaled R z) * spin (σ z) :=
    funext fun σ => blockField_apply s hR σ f
  rw [h]
  exact continuous_const.mul (continuous_smear_eval hR f)

theorem measurable_blockField (s : ℝ) {R : ℝ} (hR : 1 ≤ R) :
    Measurable (blockField s R) :=
  (continuous_blockField s hR).measurable

theorem continuous_negField : Continuous negField := by
  unfold negField
  exact continuous_neg

/-! ### 2. Spin-flip symmetry for `blockField`, `minusState`, `minusOrderedLaw`, `minusTruncPair` -/

/-- Global spin flip `σ ↦ (x ↦ !σ x)`. -/
def flipConfig (σ : Site → Bool) : Site → Bool := fun x => !σ x

theorem continuous_flipConfig : Continuous flipConfig :=
  continuous_pi fun x => continuous_of_discreteTopology.comp (continuous_apply x)

theorem measurable_flipConfig : Measurable flipConfig :=
  continuous_flipConfig.measurable

theorem blockField_flip (s : ℝ) {R : ℝ} (hR : 1 ≤ R) (σ : Site → Bool) :
    blockField s R (flipConfig σ) = negField (blockField s R σ) := by
  ext f
  rw [blockField_apply s hR, negField, ContinuousLinearMap.neg_apply, blockField_apply s hR]
  have hterm : ∀ z : Site, f (scaled R z) * spin (flipConfig σ z) =
      -(f (scaled R z) * spin (σ z)) := fun z => by
    unfold flipConfig
    cases σ z <;> simp [spin]
  simp_rw [hterm, tsum_neg, mul_neg]

/-- `minusBoxLaw` expectation equals `plusBoxLaw` expectation of flipped configuration for any
observable supported inside `Λ`. -/
theorem integral_minusBoxLaw_eq_plusBoxLaw_flip (β : ℝ) (Λ : Finset Site)
    {F : (Site → Bool) → ℝ} (hF : DependsOn F (Λ : Set Site)) :
    (∫ σ, F σ ∂(minusBoxLaw β Λ 0 : Measure (Site → Bool))) =
      ∫ σ, F (flipConfig σ) ∂(plusBoxLaw β Λ 0 : Measure (Site → Bool)) := by
  have hint_law : ∀ (g : Site → ℝ) (G : (Site → Bool) → ℝ),
      (∫ σ, G σ ∂(boxLaw β Λ g : Measure (Site → Bool))) = boxExpect β Λ g G := by
    intro g G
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
  unfold minusBoxLaw plusBoxLaw
  rw [hint_law, hint_law]
  unfold boxExpect
  have hneg_bdry : (fun u : Λ => (0 : Site → ℝ) u + boundaryField β Λ (fun _ => -1) u) =
      (fun u : Λ => -((0 : Site → ℝ) u + boundaryField β Λ (fun _ => 1) u)) := by
    funext u
    simp [boundaryField, Finset.sum_neg_distrib]
  rw [hneg_bdry, Sec3MinusAndNonVac.gibbsMean_neg_field_flip]
  refine congrArg _ (funext fun σ => hF fun x hx => ?_)
  have hx' : x ∈ Λ := hx
  simp [extend, flipConfig, hx']

/-- Weak convergence of `plusBoxLaw` and `minusBoxLaw` implies
`minusState β = (plusState β).map flipConfig` (zero extra assumptions!). -/
theorem minusState_eq_map_flipConfig {β : ℝ}
    (hplus : Tendsto (fun n : ℕ => plusBoxLaw β (cube n) 0) atTop (𝓝 (plusState β)))
    (hminus : Tendsto (fun n : ℕ => minusBoxLaw β (cube n) 0) atTop (𝓝 (minusState β))) :
    minusState β = (plusState β).map flipConfig := by
  -- First show `∫ F d(minusState) = ∫ (F ∘ flipConfig) d(plusState)` for any local `F`.
  have hlocal : ∀ (m : ℕ) (F : (Site → Bool) → ℝ), DependsOn F (cube m : Set Site) →
      Continuous F → (∃ C, ∀ σ, |F σ| ≤ C) →
      (∫ σ, F σ ∂(minusState β : Measure (Site → Bool))) =
        ∫ σ, F (flipConfig σ) ∂(plusState β : Measure (Site → Bool)) := by
    intro m F hdep hcont ⟨C, hC⟩
    let bcf : BoundedContinuousFunction (Site → Bool) ℝ :=
      BoundedContinuousFunction.ofNormedAddCommGroup F hcont C hC
    let bcf_flip : BoundedContinuousFunction (Site → Bool) ℝ :=
      BoundedContinuousFunction.ofNormedAddCommGroup (fun σ => F (flipConfig σ))
        (hcont.comp continuous_flipConfig) C (fun σ => hC (flipConfig σ))
    have h1 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hminus bcf
    have h2 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hplus bcf_flip
    refine tendsto_nhds_unique h1 (h2.congr' ?_)
    filter_upwards [eventually_ge_atTop m] with n hn
    have hsub : cube m ⊆ cube n := by
      intro x hx
      rw [cube, Fintype.mem_piFinset] at hx ⊢
      intro i
      have hi := hx i
      simp only [Finset.mem_Icc] at hi ⊢
      omega
    have hdep_n : DependsOn F (cube n : Set Site) :=
      fun σ τ h => hdep fun x hx => h x (hsub hx)
    exact (integral_minusBoxLaw_eq_plusBoxLaw_flip β (cube n) hdep_n).symm
  -- Apply to every finite cylinder rectangle `Set.pi s t` (`s : Finset Site`).
  apply Subtype.ext
  change (minusState β : Measure (Site → Bool)) =
    ((plusState β : Measure (Site → Bool)).map flipConfig)
  -- Generate `MeasurableSpace.pi` by finite cylinder rectangles `Set.pi s t`.
  let C_rect : Set (Set (Site → Bool)) :=
    {E | ∃ (s : Finset Site) (t : Site → Set Bool), E = Set.pi (s : Set Site) t}
  have hpi_C : IsPiSystem C_rect := by
    rintro _ ⟨s₁, t₁, rfl⟩ _ ⟨s₂, t₂, rfl⟩ _
    classical
    refine ⟨s₁ ∪ s₂, fun x => (if x ∈ s₁ then t₁ x else Set.univ) ∩ (if x ∈ s₂ then t₂ x else Set.univ), ?_⟩
    ext σ
    simp only [Set.mem_inter_iff, Set.mem_pi, Finset.mem_coe, Finset.mem_union]
    constructor
    · rintro ⟨h1, h2⟩ x hx
      rcases hx with hx1 | hx2
      · refine ⟨by simp [hx1, h1 x hx1], ?_⟩
        by_cases hx2 : x ∈ s₂ <;> simp [hx2, h2]
      · refine ⟨?_, by simp [hx2, h2 x hx2]⟩
        by_cases hx1 : x ∈ s₁ <;> simp [hx1, h1]
    · intro h
      refine ⟨fun x hx1 => ?_, fun x hx2 => ?_⟩
      · have := (h x (Or.inl hx1)).1; simpa [hx1] using this
      · have := (h x (Or.inr hx2)).2; simpa [hx2] using this
  have hgen : (inferInstance : MeasurableSpace (Site → Bool)) = MeasurableSpace.generateFrom C_rect := by
    have hbor : (inferInstance : MeasurableSpace (Site → Bool)) = MeasurableSpace.pi :=
      rfl
    rw [hbor]
    refine le_antisymm ?_ ?_
    · refine iSup_le fun x => MeasurableSpace.comap_le_iff_le_map.mpr fun A _ => ?_
      apply MeasurableSpace.measurableSet_generateFrom
      refine ⟨{x}, fun y => if y = x then A else Set.univ, ?_⟩
      ext σ; simp
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨s, t, rfl⟩
      exact MeasurableSet.pi (Finset.countable_toSet s) fun x _ => MeasurableSet.of_discrete
  refine MeasureTheory.ext_of_generate_finite C_rect hgen hpi_C (fun E hE => ?_) (by simp)
  rcases hE with ⟨s, t, rfl⟩
  let m : ℕ := s.sup supNorm
  have hs_sub : s ⊆ cube m := by
    intro x hx
    rw [cube, Fintype.mem_piFinset]
    intro i
    simp only [Finset.mem_Icc]
    have hle : supNorm x ≤ m := Finset.le_sup hx
    have hi : (x i).natAbs ≤ supNorm x := Finset.le_sup (f := fun j : Fin 3 => (x j).natAbs) (Finset.mem_univ i)
    omega
  have hclopen : IsClopen (Set.pi (s : Set Site) t) :=
    ⟨isClosed_set_pi fun x _ => isClosed_discrete _,
     isOpen_set_pi (Finset.finite_toSet s) fun x _ => isOpen_discrete _⟩
  let F : (Site → Bool) → ℝ := Set.indicator (Set.pi (s : Set Site) t) (fun _ => (1 : ℝ))
  have hdep : DependsOn F (cube m : Set Site) := by
    intro σ τ h
    have hiff : σ ∈ Set.pi (s : Set Site) t ↔ τ ∈ Set.pi (s : Set Site) t := by
      simp only [Set.mem_pi, Finset.mem_coe]
      exact forall₂_congr fun x hx => by rw [h x (hs_sub hx)]
    by_cases hmem : σ ∈ Set.pi (s : Set Site) t
    · simp [F, hmem, hiff.mp hmem]
    · simp [F, hmem, mt hiff.mpr hmem]
  have hcont : Continuous F :=
    continuous_indicator (fun a ha => by rw [hclopen.frontier_eq] at ha; exact ha.elim)
      continuous_const.continuousOn
  have hbd : ∃ C, ∀ σ, |F σ| ≤ C := ⟨1, fun σ => by
    by_cases hmem : σ ∈ Set.pi (s : Set Site) t <;> simp [F, hmem]⟩
  have heq_int := hlocal m F hdep hcont hbd
  have hmeas_E : MeasurableSet (Set.pi (s : Set Site) t) := hclopen.isOpen.measurableSet
  have h1 : (∫ σ, F σ ∂(minusState β : Measure (Site → Bool))) =
      ((minusState β : Measure (Site → Bool)) (Set.pi (s : Set Site) t)).toReal := by
    change ∫ σ, (Set.pi (s : Set Site) t).indicator (fun _ => (1 : ℝ)) σ ∂_ = _
    rw [integral_indicator_const (1 : ℝ) hmeas_E, smul_eq_mul, mul_one, Measure.real]
  have h2 : (∫ σ, F (flipConfig σ) ∂(plusState β : Measure (Site → Bool))) =
      (((plusState β : Measure (Site → Bool)).map flipConfig) (Set.pi (s : Set Site) t)).toReal := by
    rw [← integral_map measurable_flipConfig.aemeasurable hcont.aestronglyMeasurable]
    change ∫ σ, (Set.pi (s : Set Site) t).indicator (fun _ => (1 : ℝ)) σ ∂_ = _
    rw [integral_indicator_const (1 : ℝ) hmeas_E, smul_eq_mul, mul_one, Measure.real]
  rw [h1, h2] at heq_int
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp heq_int

/-- For `1 ≤ lengthScale β`, `minusOrderedLaw β = (orderedLaw β).map negField`. -/
theorem minusOrderedLaw_eq_map_negField {β : ℝ} (hR : 1 ≤ (lengthScale β : ℝ))
    (hplus : Tendsto (fun n : ℕ => plusBoxLaw β (cube n) 0) atTop (𝓝 (plusState β)))
    (hminus : Tendsto (fun n : ℕ => minusBoxLaw β (cube n) 0) atTop (𝓝 (minusState β))) :
    minusOrderedLaw β = (orderedLaw β).map negField := by
  apply Subtype.ext
  unfold minusOrderedLaw orderedLaw
  rw [minusState_eq_map_flipConfig hplus hminus]
  change (((plusState β : Measure (Site → Bool)).map flipConfig).map
      (blockField (criticalScale (lengthScale β : ℝ)) (lengthScale β : ℝ))) =
    (((plusState β : Measure (Site → Bool)).map
      (blockField (criticalScale (lengthScale β : ℝ)) (lengthScale β : ℝ))).map negField)
  rw [Measure.map_map (measurable_blockField _ hR) measurable_flipConfig,
    Measure.map_map continuous_negField.measurable (measurable_blockField _ hR)]
  congr 1
  funext σ
  exact blockField_flip _ hR σ

/-- Minus-phase truncated pair correlation equals plus-phase truncated pair correlation! -/
theorem minusTruncPair_eq_truncPair {β : ℝ}
    (hplus : Tendsto (fun n : ℕ => plusBoxLaw β (cube n) 0) atTop (𝓝 (plusState β)))
    (hminus : Tendsto (fun n : ℕ => minusBoxLaw β (cube n) 0) atTop (𝓝 (minusState β)))
    (x y : Site) :
    minusTruncPair β x y = truncPair β x y := by
  unfold minusTruncPair truncPair plusPair spontMag plusExpect
  rw [minusState_eq_map_flipConfig hplus hminus, ProbabilityMeasure.toMeasure_map]
  have hc2 : Continuous fun σ : Site → Bool => spin (σ x) * spin (σ y) := by
    have h1 : Continuous fun σ : Site → Bool => spin (σ x) :=
      (continuous_of_discreteTopology (f := spin)).comp (continuous_apply x)
    have h2 : Continuous fun σ : Site → Bool => spin (σ y) :=
      (continuous_of_discreteTopology (f := spin)).comp (continuous_apply y)
    exact h1.mul h2
  have hc1 : Continuous fun σ : Site → Bool => spin (σ 0) :=
    (continuous_of_discreteTopology (f := spin)).comp (continuous_apply 0)
  rw [integral_map measurable_flipConfig.aemeasurable hc2.aestronglyMeasurable,
    integral_map measurable_flipConfig.aemeasurable hc1.aestronglyMeasurable]
  have h2 : (fun σ : Site → Bool => spin (flipConfig σ x) * spin (flipConfig σ y)) =
      fun σ => spin (σ x) * spin (σ y) := by
    funext σ; unfold flipConfig; cases σ x <;> cases σ y <;> simp [spin]
  have h1 : (fun σ : Site → Bool => spin (flipConfig σ 0)) =
      fun σ => -(spin (σ 0)) := by
    funext σ; unfold flipConfig; cases σ 0 <;> simp [spin]
  rw [h2, h1, integral_neg, neg_sq]

/-- Continuous mapping: if `orderedLaw β → X`, then `minusOrderedLaw β → X.map negField`! -/
theorem tendsto_minusOrderedLaw {X : ProbabilityMeasure TemperedField}
    (hR_top : Tendsto (fun β : ℝ => (lengthScale β : ℝ)) (𝓝[>] criticalCoupling) atTop)
    (hplus : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
      Tendsto (fun n : ℕ => plusBoxLaw β (cube n) 0) atTop (𝓝 (plusState β)))
    (hminus : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
      Tendsto (fun n : ℕ => minusBoxLaw β (cube n) 0) atTop (𝓝 (minusState β)))
    (hlaw : Tendsto orderedLaw (𝓝[>] criticalCoupling) (𝓝 X)) :
    Tendsto minusOrderedLaw (𝓝[>] criticalCoupling) (𝓝 (X.map negField)) := by
  have hmap : Tendsto (fun β => (orderedLaw β).map negField)
      (𝓝[>] criticalCoupling) (𝓝 (X.map negField)) :=
    (ProbabilityMeasure.continuous_map continuous_negField).continuousAt.tendsto.comp hlaw
  refine hmap.congr' ?_
  filter_upwards [hR_top.eventually (eventually_ge_atTop (1 : ℝ)), hplus, hminus] with β hR hp hm
  exact (minusOrderedLaw_eq_map_negField hR hp hm).symm

end IsingOrderedGap
