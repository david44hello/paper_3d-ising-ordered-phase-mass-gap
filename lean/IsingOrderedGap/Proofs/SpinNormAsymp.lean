-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Earlier material and modification notices are listed in NOTICE.
module

public import IsingOrderedGap.Defs.Core
public import IsingOrderedGap.Defs.Inputs
public import IsingOrderedGap.Proofs.Ising.Griffiths
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Proof of the critical spin normalization comparison `b_r ≍ A_r^{-1/2}`

Version 3 Section 2.2 deduces `b_R ≍ A_R^{-1/2}` directly from the definition
`b_R = R^3 / S_R`, `S_R = √(∑_{z, z'} exp(-‖z/R‖²) exp(-‖z'/R‖²) G_c(z, z'))`
and the published critical two-point estimates (`G_c(0, x) ≍ A_{|x|}` and power bounds on `A_r`).
This module proves `spinNorm_asymp_of_critical` cleanly without assuming `spinNorm_asymp` or
`spinNorm_pos`.
-/

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators ENNReal NNReal

namespace IsingOrderedGap

/-! ### 1. Translation invariance and elementary bounds on `criticalPair` -/

private lemma criticalCoupling_nn : 0 ≤ criticalCoupling :=
  Real.sInf_nonneg fun _ h => h.1

private lemma abs_spin_mul_spin (a b : Bool) : |spin a * spin b| ≤ 1 := by
  cases a <;> cases b <;> norm_num [spin]

private lemma integral_boxLaw_eq_boxExpect_local (β : ℝ) (Λ : Finset Site) (g : Site → ℝ)
    (F : (Site → Bool) → ℝ) (hcont : Continuous F) :
    ∫ σ, F σ ∂(boxLaw β Λ g : Measure (Site → Bool)) = boxExpect β Λ g F := by
  have hZ := partitionFn_pos (fun u v : Λ => coupling β u v) (fun u : Λ => g u)
  change ∫ σ, F σ ∂(∑ τ : Λ → Bool,
    ENNReal.ofReal (weight (fun u v : Λ => coupling β u v) (fun u : Λ => g u) τ /
      partitionFn (fun u v : Λ => coupling β u v) (fun u : Λ => g u)) •
    Measure.dirac (extend Λ τ)) = _
  have hint : ∀ τ : Λ → Bool,
      Integrable F
        (ENNReal.ofReal (weight (fun u v : Λ => coupling β u v) (fun u : Λ => g u) τ /
          partitionFn (fun u v : Λ => coupling β u v) (fun u : Λ => g u)) •
          Measure.dirac (extend Λ τ)) := by
    intro τ
    refine (Integrable.smul_measure ?_ ENNReal.ofReal_ne_top)
    exact integrable_dirac (by simp)
  rw [integral_finsetSum_measure (fun τ _ => hint τ)]
  have hterm : ∀ τ : Λ → Bool,
      ∫ σ, F σ ∂(ENNReal.ofReal (weight (fun u v : Λ => coupling β u v) (fun u : Λ => g u) τ /
          partitionFn (fun u v : Λ => coupling β u v) (fun u : Λ => g u)) •
          Measure.dirac (extend Λ τ)) =
      (weight (fun u v : Λ => coupling β u v) (fun u : Λ => g u) τ /
        partitionFn (fun u v : Λ => coupling β u v) (fun u : Λ => g u)) * F (extend Λ τ) := by
    intro τ
    rw [integral_smul_measure, ENNReal.toReal_ofReal (div_nonneg (weight_pos _ _ τ).le hZ.le),
      integral_dirac' F (extend Λ τ) hcont.measurable.stronglyMeasurable, smul_eq_mul]
  rw [Finset.sum_congr rfl fun τ _ => hterm τ]
  unfold boxExpect gibbsMean
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun τ _ => by ring

private lemma tendsto_integral_of_weak {μs : ℕ → ProbabilityMeasure (Site → Bool)}
    {μ : ProbabilityMeasure (Site → Bool)} (hconv : Tendsto μs atTop (𝓝 μ))
    {F : (Site → Bool) → ℝ} (hcont : Continuous F) (hbdd : ∀ σ, |F σ| ≤ 1) :
    Tendsto (fun n => ∫ σ, F σ ∂(μs n : Measure (Site → Bool))) atTop
      (𝓝 (∫ σ, F σ ∂(μ : Measure (Site → Bool)))) := by
  let f' : BoundedContinuousFunction (Site → Bool) ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup F hcont 1 fun σ => by
      simpa [Real.norm_eq_abs] using hbdd σ
  have ht := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hconv) f'
  simpa [f'] using ht

private lemma freeBox_pair_mono_local {β : ℝ} (hβ : 0 ≤ β) {Λ₁ Λ₂ : Finset Site}
    (hsub : Λ₁ ⊆ Λ₂) {x y : Site} (hx : x ∈ Λ₁) (hy : y ∈ Λ₁) :
    boxExpect β Λ₁ 0 (fun σ => spin (σ x) * spin (σ y)) ≤
      boxExpect β Λ₂ 0 (fun σ => spin (σ x) * spin (σ y)) := by
  let J₁ : Λ₂ → Λ₂ → ℝ := fun u v =>
    if u.1 ∈ Λ₁ ∧ v.1 ∈ Λ₁ then coupling β u.1 v.1 else 0
  let J₂ : Λ₂ → Λ₂ → ℝ := fun u v => coupling β u.1 v.1
  have hJ₁_nn : ∀ u v : Λ₂, 0 ≤ J₁ u v := by
    intro u v; dsimp [J₁]; split_ifs
    · unfold coupling; split_ifs; exact hβ; exact le_rfl
    · exact le_rfl
  have hJ_le : ∀ u v : Λ₂, J₁ u v ≤ J₂ u v := by
    intro u v; dsimp [J₁, J₂]; split_ifs
    · exact le_rfl
    · unfold coupling; split_ifs; exact hβ; exact le_rfl
  have hx₂ : x ∈ Λ₂ := hsub hx
  have hy₂ : y ∈ Λ₂ := hsub hy
  let e : Λ₂ → ℕ := Pi.single ⟨x, hx₂⟩ 1 + Pi.single ⟨y, hy₂⟩ 1
  have hmono := gibbsMean_spinProd_mono J₁ J₂ hJ₁_nn hJ_le (fun _ => 0) (fun _ => 0)
    (fun _ => le_rfl) (fun _ => le_rfl) e
  -- Show `gibbsMean J₁ 0 (spinProd e) = boxExpect β Λ₁ 0 (spin_x * spin_y)` by splitting `Λ₂ = Λ₁ ∪ (Λ₂ \ Λ₁)`.
  let rest : Finset Site := Λ₂ \ Λ₁
  let equiv : (Λ₂ → Bool) ≃ (Λ₁ → Bool) × (rest → Bool) :=
    { toFun := fun σ => (fun u => σ ⟨u.1, hsub u.2⟩, fun u => σ ⟨u.1, (Finset.mem_sdiff.mp u.2).1⟩)
      invFun := fun p u =>
        if h : u.1 ∈ Λ₁ then p.1 ⟨u.1, h⟩ else p.2 ⟨u.1, Finset.mem_sdiff.mpr ⟨u.2, h⟩⟩
      left_inv := fun σ => by
        funext u; by_cases h : u.1 ∈ Λ₁ <;> simp [h]
      right_inv := fun ⟨σ₁, σ₂⟩ => by
        ext u
        · simp [u.2]
        · have hu : u.1 ∉ Λ₁ := (Finset.mem_sdiff.mp u.2).2
          simp [hu] }
  have hweight_eq : ∀ σ : Λ₂ → Bool,
      weight J₁ (fun _ => 0) σ = weight (fun u v : Λ₁ => coupling β u.1 v.1) (fun _ => 0) (equiv σ).1 := by
    intro σ
    unfold weight interaction
    congr 1
    simp only [zero_mul, Finset.sum_const_zero, add_zero]
    congr 1
    have hsum_inner : ∀ u : Λ₂,
        (∑ v : Λ₂, J₁ u v * (spin (σ u) * spin (σ v))) =
        if u.1 ∈ Λ₁ then
          ∑ v : Λ₁, coupling β u.1 v.1 * (spin (σ u) * spin (σ ⟨v.1, hsub v.2⟩))
        else 0 := by
      intro u
      by_cases hu : u.1 ∈ Λ₁
      · rw [if_pos hu]
        have hfilt : (∑ v : Λ₂, J₁ u v * (spin (σ u) * spin (σ v))) =
            ∑ v ∈ Finset.univ.filter (fun v : Λ₂ => v.1 ∈ Λ₁),
              J₁ u v * (spin (σ u) * spin (σ v)) := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun v _ hv => ?_
          have hv' : v.1 ∉ Λ₁ := by simpa using hv
          simp [J₁, hu, hv']
        rw [hfilt]
        refine Finset.sum_bij (fun (v : Λ₂) (hv : v ∈ Finset.univ.filter (fun v : Λ₂ => v.1 ∈ Λ₁)) =>
            (⟨v.1, (Finset.mem_filter.mp hv).2⟩ : Λ₁)) ?_ ?_ ?_ ?_
        · intro v _; exact Finset.mem_univ _
        · intro v₁ _ v₂ _ heq; exact Subtype.ext (Subtype.mk.inj heq)
        · intro v _; exact ⟨⟨v.1, hsub v.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩, rfl⟩
        · intro v hv
          have hv1 : v.1 ∈ Λ₁ := (Finset.mem_filter.mp hv).2
          simp [J₁, hu, hv1]
      · rw [if_neg hu]
        exact Finset.sum_eq_zero fun v _ => by simp [J₁, hu]
    simp_rw [hsum_inner]
    rw [← Finset.sum_filter (p := fun u : Λ₂ => u.1 ∈ Λ₁)]
    refine Finset.sum_bij (fun (u : Λ₂) (hu : u ∈ Finset.univ.filter (fun u : Λ₂ => u.1 ∈ Λ₁)) =>
        (⟨u.1, (Finset.mem_filter.mp hu).2⟩ : Λ₁)) ?_ ?_ ?_ ?_
    · intro u _; exact Finset.mem_univ _
    · intro u₁ _ u₂ _ heq; exact Subtype.ext (Subtype.mk.inj heq)
    · intro u _; exact ⟨⟨u.1, hsub u.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩, rfl⟩
    · intro u hu
      have hu1 : u.1 ∈ Λ₁ := (Finset.mem_filter.mp hu).2
      simp [equiv, hu1]
  have hspin_eq : ∀ σ : Λ₂ → Bool,
      spinProd e σ = spin ((equiv σ).1 ⟨x, hx⟩) * spin ((equiv σ).1 ⟨y, hy⟩) := by
    intro σ
    simp [e, spinProd_add, spinProd_single, equiv]
  have hcard_pos : (0 : ℝ) < (Fintype.card (rest → Bool) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := rest → Bool)
  have hZ1 : partitionFn J₁ (fun _ => 0) =
      (Fintype.card (rest → Bool) : ℝ) * partitionFn (fun u v : Λ₁ => coupling β u.1 v.1) (fun _ => 0) := by
    unfold partitionFn
    rw [← Equiv.sum_comp equiv.symm, Fintype.sum_prod_type]
    have hrew : ∀ p₁ : Λ₁ → Bool, ∀ p₂ : rest → Bool,
        weight J₁ (fun _ => 0) (equiv.symm (p₁, p₂)) =
        weight (fun u v : Λ₁ => coupling β u.1 v.1) (fun _ => 0) p₁ := by
      intro p₁ p₂; simpa using hweight_eq (equiv.symm (p₁, p₂))
    simp_rw [hrew, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  have hN1 : (∑ σ : Λ₂ → Bool, weight J₁ (fun _ => 0) σ * spinProd e σ) =
      (Fintype.card (rest → Bool) : ℝ) *
        (∑ σ₁ : Λ₁ → Bool, weight (fun u v : Λ₁ => coupling β u.1 v.1) (fun _ => 0) σ₁ *
          (spin (σ₁ ⟨x, hx⟩) * spin (σ₁ ⟨y, hy⟩))) := by
    rw [← Equiv.sum_comp equiv.symm, Fintype.sum_prod_type]
    have hrew : ∀ p₁ : Λ₁ → Bool, ∀ p₂ : rest → Bool,
        weight J₁ (fun _ => 0) (equiv.symm (p₁, p₂)) * spinProd e (equiv.symm (p₁, p₂)) =
        weight (fun u v : Λ₁ => coupling β u.1 v.1) (fun _ => 0) p₁ *
          (spin (p₁ ⟨x, hx⟩) * spin (p₁ ⟨y, hy⟩)) := by
      intro p₁ p₂
      rw [hweight_eq, hspin_eq]
      simp
    simp_rw [hrew, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  have hlhs : gibbsMean J₁ (fun _ => 0) (spinProd e) =
      boxExpect β Λ₁ 0 (fun σ => spin (σ x) * spin (σ y)) := by
    unfold gibbsMean boxExpect
    change (∑ σ : Λ₂ → Bool, weight J₁ (fun _ => 0) σ * spinProd e σ) / partitionFn J₁ (fun _ => 0) =
      (∑ σ₁ : Λ₁ → Bool, weight (fun u v : Λ₁ => coupling β u.1 v.1) (fun _ => 0) σ₁ *
        (spin (extend Λ₁ σ₁ x) * spin (extend Λ₁ σ₁ y))) /
        partitionFn (fun u v : Λ₁ => coupling β u.1 v.1) (fun _ => 0)
    rw [hN1, hZ1, mul_div_mul_left _ _ hcard_pos.ne']
    congr 1
    refine Finset.sum_congr rfl fun σ₁ _ => by simp [extend, hx, hy]
  have hrhs : gibbsMean J₂ (fun _ => 0) (spinProd e) =
      boxExpect β Λ₂ 0 (fun σ => spin (σ x) * spin (σ y)) := by
    unfold gibbsMean boxExpect
    change (∑ σ₂ : Λ₂ → Bool, weight J₂ (fun _ => 0) σ₂ * spinProd e σ₂) / partitionFn J₂ (fun _ => 0) =
      (∑ σ₂ : Λ₂ → Bool, weight J₂ (fun _ => 0) σ₂ *
        (spin (extend Λ₂ σ₂ x) * spin (extend Λ₂ σ₂ y))) / partitionFn J₂ (fun _ => 0)
    congr 1
    refine Finset.sum_congr rfl fun σ₂ _ => by
      simp [e, spinProd_add, spinProd_single, extend, hx₂, hy₂]
  linarith

private lemma gibbsMean_iso_local {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (eV : V₁ ≃ V₂)
    (J₁ : V₁ → V₁ → ℝ) (J₂ : V₂ → V₂ → ℝ)
    (hJ : ∀ u v : V₁, J₂ (eV u) (eV v) = J₁ u v) (a b : V₁) :
    gibbsMean J₂ (fun _ => 0) (fun σ => spin (σ (eV a)) * spin (σ (eV b))) =
      gibbsMean J₁ (fun _ => 0) (fun τ => spin (τ a) * spin (τ b)) := by
  let eCfg : (V₁ → Bool) ≃ (V₂ → Bool) := Equiv.arrowCongr eV (Equiv.refl Bool)
  have hw : ∀ τ : V₁ → Bool, weight J₂ (fun _ => 0) (eCfg τ) = weight J₁ (fun _ => 0) τ := by
    intro τ
    unfold weight interaction
    congr 1
    simp only [zero_mul, Finset.sum_const_zero, add_zero]
    congr 1
    rw [← Equiv.sum_comp eV]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Equiv.sum_comp eV]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hsu : eCfg τ (eV u) = τ u := by simp [eCfg]
    have hsv : eCfg τ (eV v) = τ v := by simp [eCfg]
    rw [hJ u v, hsu, hsv]
  have hZ : partitionFn J₂ (fun _ => 0) = partitionFn J₁ (fun _ => 0) := by
    unfold partitionFn
    rw [← Equiv.sum_comp eCfg]
    exact Finset.sum_congr rfl fun τ _ => hw τ
  unfold gibbsMean
  rw [hZ]
  congr 1
  rw [← Equiv.sum_comp eCfg]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [hw τ]
  simp [eCfg]

private lemma freeBox_pair_translate_local (β : ℝ) (x y : Site) (n : ℕ) (hyx : y - x ∈ cube n) :
    boxExpect β (closedCube x n) 0 (fun σ => spin (σ x) * spin (σ y)) =
      boxExpect β (cube n) 0 (fun σ => spin (σ 0) * spin (σ (y - x))) := by
  have hmem_iff : ∀ u : Site, u ∈ cube n ↔ u + x ∈ closedCube x n := by
    intro u
    simp only [cube, closedCube, Fintype.mem_piFinset, Finset.mem_Icc, Pi.add_apply]
    refine forall_congr' fun i => ?_
    omega
  let eSite : cube n ≃ closedCube x n :=
    { toFun := fun u => ⟨u.1 + x, (hmem_iff u.1).mp u.2⟩
      invFun := fun v => ⟨v.1 - x, (hmem_iff (v.1 - x)).mpr (by simp [v.2])⟩
      left_inv := fun u => by ext; simp
      right_inv := fun v => by ext; simp }
  have hJ : ∀ u v : cube n, coupling β (eSite u).1 (eSite v).1 = coupling β u.1 v.1 := by
    intro u v
    have hadj : Adjacent (eSite u).1 (eSite v).1 ↔ Adjacent u.1 v.1 := by
      change (∑ i : Fin 3, |(u.1 + x) i - (v.1 + x) i| = 1) ↔ (∑ i : Fin 3, |u.1 i - v.1 i| = 1)
      simp [add_sub_add_right_eq_sub]
    simp only [coupling, hadj]
  have h0_in : (0 : Site) ∈ cube n := by simp [cube]
  have hx_in : x ∈ closedCube x n := by simpa using (hmem_iff 0).mp h0_in
  have hy_in : y ∈ closedCube x n := by simpa using (hmem_iff (y - x)).mp hyx
  have he0 : eSite ⟨0, h0_in⟩ = ⟨x, hx_in⟩ := by ext; simp [eSite]
  have hey : eSite ⟨y - x, hyx⟩ = ⟨y, hy_in⟩ := by ext; simp [eSite]
  have hiso := gibbsMean_iso_local eSite
    (fun u v : cube n => coupling β u.1 v.1)
    (fun u v : closedCube x n => coupling β u.1 v.1) hJ ⟨0, h0_in⟩ ⟨y - x, hyx⟩
  rw [he0, hey] at hiso
  have hlhs : boxExpect β (closedCube x n) 0 (fun σ => spin (σ x) * spin (σ y)) =
      gibbsMean (fun u v : closedCube x n => coupling β u.1 v.1) (fun _ => 0)
        (fun σ => spin (σ ⟨x, hx_in⟩) * spin (σ ⟨y, hy_in⟩)) := by
    unfold boxExpect
    congr 1; funext σ; simp [extend, hx_in, hy_in]
  have hrhs : boxExpect β (cube n) 0 (fun σ => spin (σ 0) * spin (σ (y - x))) =
      gibbsMean (fun u v : cube n => coupling β u.1 v.1) (fun _ => 0)
        (fun τ => spin (τ ⟨0, h0_in⟩) * spin (τ ⟨y - x, hyx⟩)) := by
    unfold boxExpect
    congr 1; funext τ; simp [extend, h0_in, hyx]
  rw [hlhs, hrhs, hiso]

private lemma mem_cube_iff_supNorm_local {z : Site} {k : ℕ} : z ∈ cube k ↔ supNorm z ≤ k := by
  simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc, supNorm, Finset.sup_le_iff,
    Finset.mem_univ, forall_true_left]
  refine forall_congr' fun _ => ?_
  omega

private lemma mem_closedCube_iff_supDist_local {z u : Site} {k : ℕ} :
    u ∈ closedCube z k ↔ supDist u z ≤ k := by
  simp only [closedCube, Fintype.mem_piFinset, Finset.mem_Icc, supDist, supNorm,
    Finset.sup_le_iff, Finset.mem_univ, forall_true_left, Pi.sub_apply]
  refine forall_congr' fun _ => ?_
  omega

theorem criticalPair_zero_zero_eq_one : criticalPair 0 0 = 1 := by
  unfold criticalPair criticalCorr stateCorr
  have hconst : (fun n : ℕ => boxExpect criticalCoupling (cube n) 0
      (fun σ => ∏ i : Fin 2, spin (σ (![0, 0] i)))) = fun _ => (1 : ℝ) := by
    funext n
    unfold boxExpect gibbsMean
    have h1 : ∀ σ : cube n → Bool,
        (∏ i : Fin 2, spin (extend (cube n) σ (![0, 0] i))) = 1 := fun σ => by
      simp [Fin.prod_univ_two, spin_mul_self]
    simp_rw [h1, mul_one]
    exact div_self (partitionFn_pos _ _).ne'
  rw [hconst]
  exact tendsto_const_nhds.limUnder_eq

theorem criticalPair_trans_inv_and_bounds
    (hcrit_exists : Tendsto (fun n : ℕ => boxLaw criticalCoupling (cube n) 0) atTop
      (𝓝 (fieldState criticalCoupling 0)))
    (x y : Site) :
    0 ≤ criticalPair x y ∧ criticalPair x y ≤ 1 ∧ criticalPair x y = criticalPair 0 (y - x) := by
  have hβc_nn : 0 ≤ criticalCoupling := criticalCoupling_nn
  have htend : ∀ a b : Site,
      Tendsto (fun n : ℕ => boxExpect criticalCoupling (cube n) 0
        (fun σ => spin (σ a) * spin (σ b))) atTop (𝓝 (criticalPair a b)) := by
    intro a b
    let obs : (Site → Bool) → ℝ := fun σ => spin (σ a) * spin (σ b)
    have hs : Continuous spin := continuous_of_discreteTopology
    have hcont : Continuous obs :=
      (hs.comp (continuous_apply a)).mul (hs.comp (continuous_apply b))
    have hbdd : ∀ σ : Site → Bool, |obs σ| ≤ 1 := fun σ => abs_spin_mul_spin (σ a) (σ b)
    have ht := tendsto_integral_of_weak hcrit_exists hcont hbdd
    have hseq_eq : (fun n : ℕ => ∫ τ, obs τ ∂(boxLaw criticalCoupling (cube n) 0 : Measure (Site → Bool))) =
        (fun n : ℕ => boxExpect criticalCoupling (cube n) 0 obs) :=
      funext fun n => integral_boxLaw_eq_boxExpect_local criticalCoupling (cube n) 0 obs hcont
    rw [hseq_eq] at ht
    have hprod : (fun σ : Site → Bool => ∏ i : Fin 2, spin (σ (![a, b] i))) = obs := by
      funext σ; simp [obs, Fin.prod_univ_two]
    have hlim : criticalPair a b =
        limUnder atTop (fun n : ℕ => boxExpect criticalCoupling (cube n) 0 obs) := by
      unfold criticalPair criticalCorr stateCorr
      simp_rw [hprod]
    rwa [hlim, ht.limUnder_eq]
  have hnn : 0 ≤ criticalPair x y := by
    refine ge_of_tendsto (htend x y) ?_
    refine Filter.eventually_atTop.mpr ⟨max (supNorm x) (supNorm y), fun n hn => ?_⟩
    have hx : x ∈ cube n := mem_cube_iff_supNorm_local.mpr ((le_max_left _ _).trans hn)
    have hy : y ∈ cube n := mem_cube_iff_supNorm_local.mpr ((le_max_right _ _).trans hn)
    unfold boxExpect
    have hsp : (spinProd (Pi.single ⟨x, hx⟩ 1 + Pi.single ⟨y, hy⟩ 1) : (cube n → Bool) → ℝ) =
        (fun σ => spin (extend (cube n) σ x) * spin (extend (cube n) σ y)) := by
      funext σ; rw [spinProd_add, spinProd_single, spinProd_single]; simp [extend, hx, hy]
    rw [← hsp]
    exact gibbsMean_spinProd_nonneg
      (fun u v : cube n => coupling criticalCoupling u.1 v.1)
      (fun u v => by unfold coupling; split_ifs; exact hβc_nn; exact le_rfl)
      (fun _ => 0) (fun _ => le_rfl) _
  have hle_one : criticalPair x y ≤ 1 := by
    refine le_of_tendsto (htend x y) ?_
    refine Filter.Eventually.of_forall fun n => ?_
    have habs := abs_gibbsMean_le (fun u v : cube n => coupling criticalCoupling u.1 v.1)
      (fun _ => 0) (fun σ => spin (extend (cube n) σ x) * spin (extend (cube n) σ y)) 1
      (fun σ => abs_spin_mul_spin _ _)
    exact (abs_le.mp habs).2
  refine ⟨hnn, hle_one, ?_⟩
  let k : ℕ := supNorm x
  let N₁ : ℕ := max (supNorm (y - x)) (max (supNorm x) (supNorm y))
  have hsub1 : ∀ n : ℕ, cube n ⊆ closedCube x (n + k) := fun n u hu => by
    have hu0 : supNorm u ≤ n := mem_cube_iff_supNorm_local.mp hu
    refine mem_closedCube_iff_supDist_local.mpr ?_
    unfold supDist supNorm
    refine Finset.sup_le fun i _ => ?_
    have h1 : (u i).natAbs ≤ n :=
      (Finset.le_sup (f := fun j : Fin 3 => (u j).natAbs) (Finset.mem_univ i)).trans hu0
    have h2 : (x i).natAbs ≤ k :=
      Finset.le_sup (f := fun j : Fin 3 => (x j).natAbs) (Finset.mem_univ i)
    have htri : ((u - x) i).natAbs ≤ (u i).natAbs + (x i).natAbs := by
      have : (u - x) i = u i + (-x i) := sub_eq_add_neg _ _
      rw [this]
      exact (Int.natAbs_add_le _ _).trans (by simp)
    omega
  have hsub2 : ∀ m : ℕ, closedCube x m ⊆ cube (m + k) := fun m u hu => by
    have hux : supDist u x ≤ m := mem_closedCube_iff_supDist_local.mp hu
    refine mem_cube_iff_supNorm_local.mpr ?_
    unfold supNorm
    refine Finset.sup_le fun i _ => ?_
    have h1 : ((u - x) i).natAbs ≤ m :=
      (Finset.le_sup (f := fun j : Fin 3 => ((u - x) j).natAbs) (Finset.mem_univ i)).trans hux
    have h2 : (x i).natAbs ≤ k :=
      Finset.le_sup (f := fun j : Fin 3 => (x j).natAbs) (Finset.mem_univ i)
    have htri : (u i).natAbs ≤ ((u - x) i).natAbs + (x i).natAbs := by
      have : u i = (u - x) i + x i := by simp
      rw [this]
      exact Int.natAbs_add_le _ _
    omega
  have ht_xy_shift1 : Tendsto (fun n : ℕ => boxExpect criticalCoupling (cube (n + 2 * k)) 0
      (fun σ => spin (σ x) * spin (σ y))) atTop (𝓝 (criticalPair x y)) :=
    (htend x y).comp (tendsto_add_atTop_nat (2 * k))
  have ht_0_shift1 : Tendsto (fun n : ℕ => boxExpect criticalCoupling (cube (n + k)) 0
      (fun σ => spin (σ 0) * spin (σ (y - x)))) atTop (𝓝 (criticalPair 0 (y - x))) :=
    (htend 0 (y - x)).comp (tendsto_add_atTop_nat k)
  have ht_0_shift2 : Tendsto (fun n : ℕ => boxExpect criticalCoupling (cube (n + 2 * k)) 0
      (fun σ => spin (σ 0) * spin (σ (y - x)))) atTop (𝓝 (criticalPair 0 (y - x))) :=
    (htend 0 (y - x)).comp (tendsto_add_atTop_nat (2 * k))
  have hle1 : criticalPair 0 (y - x) ≤ criticalPair x y := by
    refine le_of_tendsto_of_tendsto ht_0_shift1 ht_xy_shift1 ?_
    refine Filter.eventually_atTop.mpr ⟨N₁, fun n hn => ?_⟩
    dsimp only
    have hyx_in : y - x ∈ cube (n + k) :=
      mem_cube_iff_supNorm_local.mpr (((le_max_left _ _).trans hn).trans (Nat.le_add_right n k))
    have hx_in : x ∈ closedCube x (n + k) :=
      mem_closedCube_iff_supDist_local.mpr (by simp [supDist, supNorm])
    have hy_in : y ∈ closedCube x (n + k) :=
      mem_closedCube_iff_supDist_local.mpr
        (by change supNorm (y - x) ≤ n + k; exact ((le_max_left _ _).trans hn).trans (Nat.le_add_right n k))
    rw [← freeBox_pair_translate_local criticalCoupling x y (n + k) hyx_in]
    have hsub := hsub2 (n + k)
    rw [show n + k + k = n + 2 * k by omega] at hsub
    exact freeBox_pair_mono_local hβc_nn hsub hx_in hy_in
  have hle2 : criticalPair x y ≤ criticalPair 0 (y - x) := by
    refine le_of_tendsto_of_tendsto (htend x y) ht_0_shift2 ?_
    refine Filter.eventually_atTop.mpr ⟨N₁, fun n hn => ?_⟩
    dsimp only
    have hx_in : x ∈ cube n :=
      mem_cube_iff_supNorm_local.mpr ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
    have hy_in : y ∈ cube n :=
      mem_cube_iff_supNorm_local.mpr ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
    have hyx_in : y - x ∈ cube (n + k) :=
      mem_cube_iff_supNorm_local.mpr (((le_max_left _ _).trans hn).trans (Nat.le_add_right n k))
    have h0_in : (0 : Site) ∈ cube (n + k) := mem_cube_iff_supNorm_local.mpr (by simp [supNorm])
    calc boxExpect criticalCoupling (cube n) 0 (fun σ => spin (σ x) * spin (σ y))
        ≤ boxExpect criticalCoupling (closedCube x (n + k)) 0 (fun σ => spin (σ x) * spin (σ y)) :=
          freeBox_pair_mono_local hβc_nn (hsub1 n) hx_in hy_in
      _ = boxExpect criticalCoupling (cube (n + k)) 0 (fun σ => spin (σ 0) * spin (σ (y - x))) :=
          freeBox_pair_translate_local criticalCoupling x y (n + k) hyx_in
      _ ≤ boxExpect criticalCoupling (cube (n + 2 * k)) 0 (fun σ => spin (σ 0) * spin (σ (y - x))) := by
          have hcm : cube (n + k) ⊆ cube (n + 2 * k) := fun u hu =>
            mem_cube_iff_supNorm_local.mpr ((mem_cube_iff_supNorm_local.mp hu).trans (by omega))
          exact freeBox_pair_mono_local hβc_nn hcm h0_in hyx_in
  exact le_antisymm hle2 hle1

/-! ### 2. Elementary Euclidean-norm and geometric-series Gaussian bounds -/

private lemma natAbs_cast_eq_abs (k : ℤ) : (k.natAbs : ℝ) = |(k : ℝ)| := by
  rcases Int.natAbs_eq k with h | h
  · conv_rhs => rw [h]
    simp [abs_of_nonneg]
  · conv_rhs => rw [h]
    simp [abs_of_nonneg]

private lemma supNorm_zero_local : supNorm (0 : Site) = 0 := by
  decide

private lemma norm_sq_scaled (R : ℝ) (x : Site) :
    ‖scaled R x‖ ^ 2 = ∑ i : Fin 3, ((x i : ℝ) / R) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [scaled, Real.norm_eq_abs, div_pow, sq_abs]

private lemma supNorm_sq_le_norm_sq_scaled {r : ℕ} (hr : 1 ≤ r) (x : Site) :
    ((supNorm x : ℝ) / (r : ℝ)) ^ 2 ≤ ‖scaled (r : ℝ) x‖ ^ 2 := by
  rw [norm_sq_scaled]
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  rcases Nat.eq_zero_or_pos (supNorm x) with h0 | hpos
  · rw [h0]; simp [Finset.sum_nonneg, sq_nonneg]
  · have hex : ∃ i : Fin 3, (x i).natAbs = supNorm x := by
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 3))
        Finset.univ_nonempty (fun j : Fin 3 => (x j).natAbs)
      exact ⟨i, hi.symm⟩
    obtain ⟨i₀, hi₀⟩ := hex
    have hxi : ((supNorm x : ℝ) / (r : ℝ)) ^ 2 = ((x i₀ : ℝ) / (r : ℝ)) ^ 2 := by
      have habs : |(x i₀ : ℝ)| = (supNorm x : ℝ) := by
        rw [← hi₀]; exact (natAbs_cast_eq_abs (x i₀)).symm
      rw [← habs, div_pow, sq_abs, div_pow]
    rw [hxi]
    exact Finset.single_le_sum (f := fun i : Fin 3 => ((x i : ℝ) / (r : ℝ)) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i₀)

private lemma norm_sq_scaled_le_three_of_mem_cube {r : ℕ} (hr : 1 ≤ r) {x : Site}
    (hx : x ∈ cube r) : ‖scaled (r : ℝ) x‖ ^ 2 ≤ 3 := by
  rw [norm_sq_scaled]
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hle : ∀ i : Fin 3, ((x i : ℝ) / (r : ℝ)) ^ 2 ≤ 1 := by
    intro i
    have hi : (x i).natAbs ≤ r :=
      (Finset.le_sup (f := fun j : Fin 3 => (x j).natAbs) (Finset.mem_univ i)).trans
        (mem_cube_iff_supNorm_local.mp hx)
    have habs : |(x i : ℝ)| ≤ (r : ℝ) := by
      have hcast : ((x i).natAbs : ℝ) ≤ (r : ℝ) := by exact_mod_cast hi
      rwa [natAbs_cast_eq_abs (x i)] at hcast
    have hdiv : |(x i : ℝ) / (r : ℝ)| ≤ 1 := by
      rw [abs_div, abs_of_pos hr_pos, div_le_one hr_pos]
      exact habs
    have hsq : ((x i : ℝ) / (r : ℝ)) ^ 2 ≤ 1 ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hdiv 2
    linarith
  calc ∑ i : Fin 3, ((x i : ℝ) / (r : ℝ)) ^ 2
      ≤ ∑ _i : Fin 3, (1 : ℝ) := Finset.sum_le_sum fun i _ => hle i
    _ = 3 := by norm_num

private lemma gauss_mul_gauss_le_factor (R : ℝ) (x y : Site) :
    gauss (scaled R x) * gauss (scaled R y) ≤
      Real.exp (-(1 / 2 : ℝ) * ‖scaled R x‖ ^ 2) *
        Real.exp (-(1 / 4 : ℝ) * ‖scaled R (y - x)‖ ^ 2) := by
  unfold gauss
  rw [← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h1 : (1 / 2 : ℝ) * ‖scaled R x‖ ^ 2 + (1 / 4 : ℝ) * ‖scaled R (y - x)‖ ^ 2 ≤
      ‖scaled R x‖ ^ 2 + ‖scaled R y‖ ^ 2 := by
    rw [norm_sq_scaled, norm_sq_scaled, norm_sq_scaled,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hsub : (((y - x) i : ℝ) / R) = (y i : ℝ) / R - (x i : ℝ) / R := by
      simp [Pi.sub_apply, sub_div]
    rw [hsub]
    nlinarith
  linarith

private lemma geometric_exp_bound {c : ℝ} (hc : 0 < c) {r : ℕ} (hr : 1 ≤ r) :
    Summable (fun n : ℕ => (Real.exp (-c / (r : ℝ))) ^ n) ∧
    (∑' n : ℕ, (Real.exp (-c / (r : ℝ))) ^ n) ≤ (Real.exp c / c) * (r : ℝ) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hcr_pos : 0 < c / (r : ℝ) := div_pos hc hr_pos
  have hlt : Real.exp (-c / (r : ℝ)) < 1 := by
    rw [neg_div, Real.exp_lt_one_iff]
    linarith
  have hnn : 0 ≤ Real.exp (-c / (r : ℝ)) := (Real.exp_pos _).le
  refine ⟨summable_geometric_of_lt_one hnn hlt, ?_⟩
  rw [tsum_geometric_of_lt_one hnn hlt]
  -- `1 - exp(-x) = (exp x - 1) / exp x ≥ x / exp x ≥ x / exp c` for `0 < x = c / r ≤ c`.
  have hx_le : c / (r : ℝ) ≤ c := div_le_self hc.le (by exact_mod_cast hr)
  have hexp_ge : 1 + c / (r : ℝ) ≤ Real.exp (c / (r : ℝ)) := by
    linarith [Real.add_one_le_exp (c / (r : ℝ))]
  have hexp_le : Real.exp (c / (r : ℝ)) ≤ Real.exp c := Real.exp_le_exp.mpr hx_le
  have hdenom : (c / (r : ℝ)) / Real.exp c ≤ 1 - Real.exp (-c / (r : ℝ)) := by
    have h1 : 1 - Real.exp (-c / (r : ℝ)) =
        (Real.exp (c / (r : ℝ)) - 1) / Real.exp (c / (r : ℝ)) := by
      rw [neg_div, Real.exp_neg]
      field_simp [(Real.exp_pos _).ne']
    rw [h1]
    calc (c / (r : ℝ)) / Real.exp c
        ≤ (c / (r : ℝ)) / Real.exp (c / (r : ℝ)) :=
          div_le_div_of_nonneg_left hcr_pos.le (Real.exp_pos _) hexp_le
      _ ≤ (Real.exp (c / (r : ℝ)) - 1) / Real.exp (c / (r : ℝ)) :=
          div_le_div_of_nonneg_right (by linarith) (Real.exp_pos _).le
  have hdenom_pos : 0 < (c / (r : ℝ)) / Real.exp c := div_pos hcr_pos (Real.exp_pos c)
  calc (1 - Real.exp (-c / (r : ℝ)))⁻¹
      ≤ ((c / (r : ℝ)) / Real.exp c)⁻¹ := inv_anti₀ hdenom_pos hdenom
    _ = (Real.exp c / c) * (r : ℝ) := by field_simp [hc.ne', hr_pos.ne']

private lemma int_gaussian_sum_bound {r : ℕ} (hr : 1 ≤ r) :
    Summable (fun k : ℤ => Real.exp (-(1 / 2 : ℝ) * ((k : ℝ) / (r : ℝ)) ^ 2)) ∧
    (∑' k : ℤ, Real.exp (-(1 / 2 : ℝ) * ((k : ℝ) / (r : ℝ)) ^ 2)) ≤
      (4 * Real.exp 1) * (r : ℝ) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hdom : ∀ k : ℤ,
      Real.exp (-(1 / 2 : ℝ) * ((k : ℝ) / (r : ℝ)) ^ 2) ≤
        Real.exp (1 / 2 : ℝ) * (Real.exp (-(1 / 2 : ℝ) / (r : ℝ))) ^ k.natAbs := by
    intro k
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have habs : (k.natAbs : ℝ) = |(k : ℝ)| := natAbs_cast_eq_abs k
    have ht_sq : ((k : ℝ) / (r : ℝ)) ^ 2 = ((k.natAbs : ℝ) / (r : ℝ)) ^ 2 := by
      rw [habs, div_pow, div_pow, sq_abs]
    rw [ht_sq]
    have hquad : ∀ t : ℝ, t - 1 ≤ t ^ 2 := fun t => by nlinarith
    have hq := hquad ((k.natAbs : ℝ) / (r : ℝ))
    have hmul : (k.natAbs : ℝ) * (-(1 / 2 : ℝ) / (r : ℝ)) =
        -(1 / 2 : ℝ) * ((k.natAbs : ℝ) / (r : ℝ)) := by ring
    rw [hmul]
    linarith
  obtain ⟨hgeom_sum, hgeom_le⟩ := geometric_exp_bound (c := (1 / 2 : ℝ)) (by norm_num) hr
  have hnat_sum : Summable (fun n : ℕ =>
      Real.exp (1 / 2 : ℝ) * (Real.exp (-(1 / 2 : ℝ) / (r : ℝ))) ^ n) :=
    hgeom_sum.mul_left _
  have hneg_sum : Summable (fun n : ℕ =>
      Real.exp (1 / 2 : ℝ) * (Real.exp (-(1 / 2 : ℝ) / (r : ℝ))) ^ (n + 1)) := by
    have h := hgeom_sum.mul_left (Real.exp (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) / (r : ℝ)))
    refine h.congr fun n => ?_
    rw [pow_succ]; ring
  let domZ : ℤ → ℝ := fun k => Real.exp (1 / 2 : ℝ) * (Real.exp (-(1 / 2 : ℝ) / (r : ℝ))) ^ k.natAbs
  have hdom_nat : Summable (fun n : ℕ => domZ (n : ℤ)) :=
    hnat_sum.congr fun n => by simp [domZ]
  have hdom_neg : Summable (fun n : ℕ => domZ (-(n : ℤ))) :=
    hnat_sum.congr fun n => by simp [domZ]
  have hint_dom_sum : Summable domZ :=
    summable_int_iff_summable_nat_and_neg.mpr ⟨hdom_nat, hdom_neg⟩
  have hsum : Summable (fun k : ℤ => Real.exp (-(1 / 2 : ℝ) * ((k : ℝ) / (r : ℝ)) ^ 2)) :=
    Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) hdom hint_dom_sum
  refine ⟨hsum, ?_⟩
  have hle_dom : (∑' k : ℤ, Real.exp (-(1 / 2 : ℝ) * ((k : ℝ) / (r : ℝ)) ^ 2)) ≤ ∑' k : ℤ, domZ k :=
    hsum.tsum_le_tsum hdom hint_dom_sum
  have hint_split : (∑' k : ℤ, domZ k) ≤
      2 * (∑' n : ℕ, Real.exp (1 / 2 : ℝ) * (Real.exp (-(1 / 2 : ℝ) / (r : ℝ))) ^ n) := by
    have hdom_neg1 : Summable (fun n : ℕ => domZ (-((n + 1 : ℕ) : ℤ))) :=
      hneg_sum.congr fun n => by
        dsimp [domZ]
        congr 2
    have htsum_z : (∑' k : ℤ, domZ k) =
        (∑' n : ℕ, domZ (n : ℤ)) + (∑' n : ℕ, domZ (-((n + 1 : ℕ) : ℤ))) := by
      have hhas := (hdom_nat.hasSum).int_rec (hdom_neg1.hasSum)
      have hrec : (Int.rec (fun n : ℕ => domZ (n : ℤ)) (fun n : ℕ => domZ (-((n + 1 : ℕ) : ℤ))) : ℤ → ℝ) = domZ := by
        funext k
        cases k with
        | ofNat n => rfl
        | negSucc n => rfl
      rw [hrec] at hhas
      exact hhas.tsum_eq
    rw [htsum_z]
    have h1 : (∑' n : ℕ, domZ (n : ℤ)) =
        ∑' n : ℕ, Real.exp (1 / 2 : ℝ) * (Real.exp (-(1 / 2 : ℝ) / (r : ℝ))) ^ n := by
      congr 1
    have h2_eq : (∑' n : ℕ, domZ (-((n + 1 : ℕ) : ℤ))) =
        ∑' n : ℕ, Real.exp (1 / 2 : ℝ) * (Real.exp (-(1 / 2 : ℝ) / (r : ℝ))) ^ (n + 1) := by
      congr 1
    have h2 : (∑' n : ℕ, Real.exp (1 / 2 : ℝ) * (Real.exp (-(1 / 2 : ℝ) / (r : ℝ))) ^ (n + 1)) ≤
        ∑' n : ℕ, Real.exp (1 / 2 : ℝ) * (Real.exp (-(1 / 2 : ℝ) / (r : ℝ))) ^ n := by
      refine hneg_sum.tsum_le_tsum (fun n => ?_) hnat_sum
      have hlt : Real.exp (-(1 / 2 : ℝ) / (r : ℝ)) ≤ 1 := by
        rw [Real.exp_le_one_iff, neg_div]
        exact neg_nonpos.mpr (by positivity)
      rw [pow_succ]
      have hpow_nn : 0 ≤ (Real.exp (-(1 / 2 : ℝ) / (r : ℝ))) ^ n := pow_nonneg (Real.exp_pos _).le n
      have hmul_le : (Real.exp (-(1 / 2 : ℝ) / (r : ℝ))) ^ n * Real.exp (-(1 / 2 : ℝ) / (r : ℝ)) ≤
          (Real.exp (-(1 / 2 : ℝ) / (r : ℝ))) ^ n * 1 :=
        mul_le_mul_of_nonneg_left hlt hpow_nn
      rw [mul_one] at hmul_le
      exact mul_le_mul_of_nonneg_left hmul_le (Real.exp_pos (1 / 2 : ℝ)).le
    linarith
  have hmul_eq : (∑' n : ℕ, Real.exp (1 / 2 : ℝ) * (Real.exp (-(1 / 2 : ℝ) / (r : ℝ))) ^ n) =
      Real.exp (1 / 2 : ℝ) * (∑' n : ℕ, (Real.exp (-(1 / 2 : ℝ) / (r : ℝ))) ^ n) := tsum_mul_left
  have hexp_sq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  calc (∑' k : ℤ, Real.exp (-(1 / 2 : ℝ) * ((k : ℝ) / (r : ℝ)) ^ 2))
      ≤ 2 * (Real.exp (1 / 2 : ℝ) * (∑' n : ℕ, (Real.exp (-(1 / 2 : ℝ) / (r : ℝ))) ^ n)) := by
        linarith
    _ ≤ 2 * (Real.exp (1 / 2 : ℝ) * ((Real.exp (1 / 2 : ℝ) / (1 / 2 : ℝ)) * (r : ℝ))) := by
        gcongr
    _ = (4 * (Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ))) * (r : ℝ) := by ring
    _ = (4 * Real.exp 1) * (r : ℝ) := by rw [hexp_sq]

private lemma site_gaussian_sum_bound {r : ℕ} (hr : 1 ≤ r) :
    Summable (fun x : Site => Real.exp (-(1 / 2 : ℝ) * ‖scaled (r : ℝ) x‖ ^ 2)) ∧
    (∑' x : Site, Real.exp (-(1 / 2 : ℝ) * ‖scaled (r : ℝ) x‖ ^ 2)) ≤
      (4 * Real.exp 1) ^ 3 * (r : ℝ) ^ 3 := by
  let g : ℤ → ℝ := fun k => Real.exp (-(1 / 2 : ℝ) * ((k : ℝ) / (r : ℝ)) ^ 2)
  have hprod_eq : ∀ x : Site,
      Real.exp (-(1 / 2 : ℝ) * ‖scaled (r : ℝ) x‖ ^ 2) = g (x 0) * g (x 1) * g (x 2) := by
    intro x
    rw [norm_sq_scaled, Fin.sum_univ_three]
    dsimp [g]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  let e3 : Site ≃ (ℤ × ℤ) × ℤ :=
    { toFun := fun x => ((x 0, x 1), x 2)
      invFun := fun p => ![p.1.1, p.1.2, p.2]
      left_inv := fun x => by
        funext i; fin_cases i <;> rfl
      right_inv := fun ⟨⟨a, b⟩, c⟩ => rfl }
  obtain ⟨hg_sum, hg_le⟩ := int_gaussian_sum_bound hr
  have hg_nn : ∀ k : ℤ, 0 ≤ g k := fun k => (Real.exp_pos _).le
  have h2_sum : Summable (fun p : ℤ × ℤ => g p.1 * g p.2) :=
    hg_sum.mul_of_nonneg hg_sum hg_nn hg_nn
  have h3_sum : Summable (fun p : (ℤ × ℤ) × ℤ => (g p.1.1 * g p.1.2) * g p.2) :=
    h2_sum.mul_of_nonneg hg_sum (fun p => mul_nonneg (hg_nn _) (hg_nn _)) hg_nn
  have hsite_sum : Summable (fun x : Site => Real.exp (-(1 / 2 : ℝ) * ‖scaled (r : ℝ) x‖ ^ 2)) := by
    have hcomp := h3_sum.comp_injective e3.injective
    refine hcomp.congr fun x => (hprod_eq x).symm
  refine ⟨hsite_sum, ?_⟩
  have htsum_eq : (∑' x : Site, Real.exp (-(1 / 2 : ℝ) * ‖scaled (r : ℝ) x‖ ^ 2)) =
      (∑' k : ℤ, g k) ^ 3 := by
    calc (∑' x : Site, Real.exp (-(1 / 2 : ℝ) * ‖scaled (r : ℝ) x‖ ^ 2))
        = ∑' x : Site, (g (e3 x).1.1 * g (e3 x).1.2) * g (e3 x).2 := by
            congr 1; funext x; exact hprod_eq x
      _ = ∑' p : (ℤ × ℤ) × ℤ, (g p.1.1 * g p.1.2) * g p.2 :=
            e3.tsum_eq (fun p : (ℤ × ℤ) × ℤ => (g p.1.1 * g p.1.2) * g p.2)
      _ = (∑' p : ℤ × ℤ, g p.1 * g p.2) * (∑' k : ℤ, g k) :=
            tsum_mul_tsum_of_summable_norm (h2_sum.norm) (hg_sum.norm) |>.symm
      _ = ((∑' k : ℤ, g k) * (∑' k : ℤ, g k)) * (∑' k : ℤ, g k) := by
            rw [tsum_mul_tsum_of_summable_norm (hg_sum.norm) (hg_sum.norm)]
      _ = (∑' k : ℤ, g k) ^ 3 := by ring
  rw [htsum_eq]
  have htsum_nn : 0 ≤ ∑' k : ℤ, g k := tsum_nonneg hg_nn
  calc (∑' k : ℤ, g k) ^ 3
      ≤ ((4 * Real.exp 1) * (r : ℝ)) ^ 3 := pow_le_pow_left₀ htsum_nn hg_le 3
    _ = (4 * Real.exp 1) ^ 3 * (r : ℝ) ^ 3 := by ring

private lemma card_cube_local (k : ℕ) : (cube k).card = (2 * k + 1) ^ 3 := by
  unfold cube
  rw [Fintype.card_piFinset]
  simp [Int.card_Icc]
  omega

private lemma card_shell_le {m : ℕ} (hm : 1 ≤ m) :
    (((cube m \ cube (m - 1)).card : ℝ)) ≤ 26 * (m : ℝ) ^ 2 := by
  have hsub : cube (m - 1) ⊆ cube m := fun z hz =>
    mem_cube_iff_supNorm_local.mpr ((mem_cube_iff_supNorm_local.mp hz).trans (by omega))
  rw [Finset.card_sdiff_of_subset hsub, card_cube_local m, card_cube_local (m - 1)]
  have hsub_nat : (2 * (m - 1) + 1) ^ 3 ≤ (2 * m + 1) ^ 3 :=
    Nat.pow_le_pow_left (by omega) 3
  rw [Nat.cast_sub hsub_nat]
  push_cast
  have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hm
  rw [hm1]
  have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  nlinarith

private lemma sq_mul_exp_neg_le (x : ℝ) (hx : 0 ≤ x) :
    x ^ 2 * Real.exp (-x) ≤ 2 := by
  have hexp : x ^ 2 / 2 ≤ Real.exp x := by
    have h := Real.sum_le_exp_of_nonneg hx 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at h
    linarith
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos x)]
  linarith

/-! ### 3. Main Theorem: `b_r ≍ A_r^{-1/2}` -/

/-- **version 3 Section 2.2 (`spinNorm_asymp`):**
`c A_r^{-1/2} ≤ spinNorm r ≤ C A_r^{-1/2}` for all `r ≥ 1`, proved directly from the definition
of `spinNorm`, `critical_state_exists`, `criticalA_pos`, and `critical_pair_bounds` (with no
assumption of `spinNorm_asymp` or `spinNorm_pos`). -/
theorem spinNorm_asymp_of_critical {Δ : ℝ}
    (hdelta_gt : (1 / 2 : ℝ) < Δ)
    (hdelta_lt : Δ < (3 / 4 : ℝ))
    (hcrit_exists : Tendsto (fun n : ℕ => boxLaw criticalCoupling (cube n) 0) atTop
      (𝓝 (fieldState criticalCoupling 0)))
    (hA_pos : ∀ r : ℕ, 0 < criticalA r)
    (hpair_bounds :
      ∀ pMinus pPlus : ℝ, 1 < pMinus → pMinus < 2 * Δ → 2 * Δ < pPlus → pPlus < 3 / 2 →
        ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
          (∀ x : Site, x ≠ 0 →
            c * criticalA (supNorm x) ≤ criticalPair 0 x ∧
            criticalPair 0 x ≤ C * criticalA (supNorm x)) ∧
          (∀ r r' : ℕ, 1 ≤ r → r ≤ r' →
            c * ((r' : ℝ) / (r : ℝ)) ^ pMinus ≤ criticalA r / criticalA r' ∧
            criticalA r / criticalA r' ≤ C * ((r' : ℝ) / (r : ℝ)) ^ pPlus)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ r : ℕ, 1 ≤ r →
        c * (criticalA r) ^ (-(1 / 2 : ℝ)) ≤ spinNorm (r : ℝ) ∧
        spinNorm (r : ℝ) ≤ C * (criticalA r) ^ (-(1 / 2 : ℝ)) := by
  let pMinus : ℝ := (1 + 2 * Δ) / 2
  let pPlus : ℝ := (2 * Δ + 3 / 2) / 2
  have hpM_gt : 1 < pMinus := by dsimp [pMinus]; linarith
  have hpM_lt : pMinus < 2 * Δ := by dsimp [pMinus]; linarith
  have hpP_gt : 2 * Δ < pPlus := by dsimp [pPlus]; linarith
  have hpP_lt : pPlus < 3 / 2 := by dsimp [pPlus]; linarith
  obtain ⟨cA, CA, hcA, hCA, hpair_0, hA_pow⟩ :=
    hpair_bounds pMinus pPlus hpM_gt hpM_lt hpP_gt hpP_lt
  have hcp_prop := criticalPair_trans_inv_and_bounds hcrit_exists
  -- Step 1: `criticalA r ≤ 1` for all `r ≥ 1` (since `criticalPair 0 x ≤ 1`).
  have hA_le_one : ∀ r : ℕ, criticalA r ≤ 1 := by
    intro r
    unfold criticalA
    set r' := max r 1
    have hcard_pos : (0 : ℝ) < ((cube r').card : ℝ) := by
      rw [card_cube_local]; positivity
    rw [div_le_one hcard_pos]
    calc ∑ x ∈ cube r', criticalPair 0 x
        ≤ ∑ _x ∈ cube r', (1 : ℝ) := Finset.sum_le_sum fun x _ => (hcp_prop 0 x).2.1
      _ = ((cube r').card : ℝ) := by simp
  -- Constants for lower and upper bounds on `S_r² = ∑' (x, y), gauss(x/r) gauss(y/r) G_c(x, y)`.
  let c_lo : ℝ := min 1 (cA ^ 2 / (CA * (2 : ℝ) ^ pPlus))
  have hc_lo_pos : 0 < c_lo := lt_min zero_lt_one (by positivity)
  let c_S2 : ℝ := Real.exp (-6) * c_lo
  have hc_S2_pos : 0 < c_S2 := by positivity
  let C_w0 : ℝ := CA / criticalA 1
  let C_win : ℝ := 26 * CA ^ 2
  let C_wtail : ℝ := 26 * (CA / cA) * Real.exp (1 / 4 : ℝ) * 128 * (8 * Real.exp (1 / 8 : ℝ))
  let C_w : ℝ := C_w0 + C_win + C_wtail
  have hC_w_pos : 0 < C_w := by
    have h1 : 0 < C_w0 := div_pos hCA (hA_pos 1)
    have h2 : 0 < C_win := by positivity
    have h3 : 0 < C_wtail := by positivity
    linarith
  let C_S2 : ℝ := (4 * Real.exp 1) ^ 3 * C_w
  have hC_S2_pos : 0 < C_S2 := by positivity
  refine ⟨1 / √C_S2, 1 / √c_S2, by positivity, by positivity, fun r hr => ?_⟩
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hAr_pos : 0 < criticalA r := hA_pos r
  -- Step 2: Summability and upper bound for the offset factor
  -- `∑' w : Site, exp(-(1/4) ‖w/r‖²) * criticalPair 0 w ≤ C_w * r³ * A_r`.
  let f_w : Site → ℝ := fun w =>
    Real.exp (-(1 / 4 : ℝ) * ‖scaled (r : ℝ) w‖ ^ 2) * criticalPair 0 w
  have hf_w_nn : ∀ w : Site, 0 ≤ f_w w := fun w =>
    mul_nonneg (Real.exp_pos _).le (hcp_prop 0 w).1
  -- Group `Site` by `k = supNorm w : ℕ`, with `shell k = {w | supNorm w = k}`.
  let shell (k : ℕ) : Finset Site :=
    if k = 0 then {0} else cube k \ cube (k - 1)
  have hmem_shell : ∀ (k : ℕ) (w : Site), w ∈ shell k ↔ supNorm w = k := by
    intro k w
    dsimp [shell]
    split_ifs with hk
    · subst hk
      simp only [Finset.mem_singleton]
      constructor
      · intro h; rw [h]; simp [supNorm]
      · intro h
        funext i
        have hi : (w i).natAbs ≤ 0 :=
          (Finset.le_sup (f := fun j : Fin 3 => (w j).natAbs) (Finset.mem_univ i)).trans h.le
        exact Int.natAbs_eq_zero.mp (Nat.le_zero.mp hi)
    · rw [Finset.mem_sdiff, mem_cube_iff_supNorm_local, mem_cube_iff_supNorm_local]
      omega
  -- Bound each shell sum `∑ w ∈ shell k, f_w w`.
  have hshell_le_tail : ∀ k : ℕ, r < k →
      (∑ w ∈ shell k, f_w w) ≤
        (26 * (CA / cA) * Real.exp (1 / 4 : ℝ) * 128) * (r : ℝ) ^ 2 * criticalA r *
          (Real.exp (-(1 / 8 : ℝ) / (r : ℝ))) ^ k := by
    intro k hk
    have hk1 : 1 ≤ k := by omega
    have hshell_eq : shell k = cube k \ cube (k - 1) := if_neg (by omega)
    have hcard : ((shell k).card : ℝ) ≤ 26 * (k : ℝ) ^ 2 := by
      rw [hshell_eq]; exact card_shell_le hk1
    have hterm : ∀ w ∈ shell k,
        f_w w ≤ (CA / cA) * criticalA r * Real.exp (1 / 4 : ℝ) *
          (128 * (r : ℝ) ^ 2 / (k : ℝ) ^ 2) * (Real.exp (-(1 / 8 : ℝ) / (r : ℝ))) ^ k := by
      intro w hw
      have hwk : supNorm w = k := (hmem_shell k w).mp hw
      have hw_ne : w ≠ 0 := by
        intro h0; rw [h0, supNorm_zero_local] at hwk; omega
      have hcp_le : criticalPair 0 w ≤ (CA / cA) * criticalA r := by
        have h1 : criticalPair 0 w ≤ CA * criticalA k := by
          rw [← hwk]; exact (hpair_0 w hw_ne).2
        have hratio_ge : (1 : ℝ) ≤ (k : ℝ) / (r : ℝ) := by
          rw [one_le_div hr_pos]; exact_mod_cast hk.le
        have hpow_ge : (1 : ℝ) ≤ ((k : ℝ) / (r : ℝ)) ^ pMinus :=
          Real.one_le_rpow hratio_ge (by linarith)
        have hA_lo : cA ≤ criticalA r / criticalA k := by
          have := (hA_pow r k hr hk.le).1
          nlinarith
        have hAk_le : criticalA k ≤ criticalA r / cA := by
          rw [le_div_iff₀ hcA]
          have := (le_div_iff₀ (hA_pos k)).mp hA_lo
          linarith
        calc criticalPair 0 w ≤ CA * criticalA k := h1
          _ ≤ CA * (criticalA r / cA) := mul_le_mul_of_nonneg_left hAk_le hCA.le
          _ = (CA / cA) * criticalA r := by ring
      have hexp_le : Real.exp (-(1 / 4 : ℝ) * ‖scaled (r : ℝ) w‖ ^ 2) ≤
          Real.exp (1 / 4 : ℝ) * (128 * (r : ℝ) ^ 2 / (k : ℝ) ^ 2) *
            (Real.exp (-(1 / 8 : ℝ) / (r : ℝ))) ^ k := by
        have hnorm := supNorm_sq_le_norm_sq_scaled hr w
        rw [hwk] at hnorm
        have hquad : ((k : ℝ) / (r : ℝ)) - 1 ≤ ((k : ℝ) / (r : ℝ)) ^ 2 := by nlinarith
        have hexp1 : Real.exp (-(1 / 4 : ℝ) * ‖scaled (r : ℝ) w‖ ^ 2) ≤
            Real.exp (1 / 4 : ℝ) * Real.exp (-(1 / 8 : ℝ) * ((k : ℝ) / (r : ℝ))) *
              (Real.exp (-(1 / 8 : ℝ) / (r : ℝ))) ^ k := by
          rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have hmul : (k : ℝ) * (-(1 / 8 : ℝ) / (r : ℝ)) = -(1 / 8 : ℝ) * ((k : ℝ) / (r : ℝ)) := by ring
          rw [hmul]
          linarith
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hx_nn : 0 ≤ (1 / 8 : ℝ) * ((k : ℝ) / (r : ℝ)) := by positivity
        have hsq := sq_mul_exp_neg_le ((1 / 8 : ℝ) * ((k : ℝ) / (r : ℝ))) hx_nn
        have hexp_mid : Real.exp (-(1 / 8 : ℝ) * ((k : ℝ) / (r : ℝ))) ≤
            128 * (r : ℝ) ^ 2 / (k : ℝ) ^ 2 := by
          have hpos_sq : 0 < ((1 / 8 : ℝ) * ((k : ℝ) / (r : ℝ))) ^ 2 := by positivity
          have h1 : Real.exp (-((1 / 8 : ℝ) * ((k : ℝ) / (r : ℝ)))) ≤
              2 / ((1 / 8 : ℝ) * ((k : ℝ) / (r : ℝ))) ^ 2 := by
            rw [le_div_iff₀ hpos_sq]
            linarith
          have hEq : 2 / ((1 / 8 : ℝ) * ((k : ℝ) / (r : ℝ))) ^ 2 =
              128 * (r : ℝ) ^ 2 / (k : ℝ) ^ 2 := by
            field_simp [hk_pos.ne', hr_pos.ne']
            ring
          rw [← hEq]
          simpa [neg_mul] using h1
        calc Real.exp (-(1 / 4 : ℝ) * ‖scaled (r : ℝ) w‖ ^ 2)
            ≤ Real.exp (1 / 4 : ℝ) * Real.exp (-(1 / 8 : ℝ) * ((k : ℝ) / (r : ℝ))) *
                (Real.exp (-(1 / 8 : ℝ) / (r : ℝ))) ^ k := hexp1
          _ ≤ Real.exp (1 / 4 : ℝ) * (128 * (r : ℝ) ^ 2 / (k : ℝ) ^ 2) *
                (Real.exp (-(1 / 8 : ℝ) / (r : ℝ))) ^ k := by
              gcongr
      calc f_w w
          ≤ (Real.exp (1 / 4 : ℝ) * (128 * (r : ℝ) ^ 2 / (k : ℝ) ^ 2) *
              (Real.exp (-(1 / 8 : ℝ) / (r : ℝ))) ^ k) * ((CA / cA) * criticalA r) :=
            mul_le_mul hexp_le hcp_le (hcp_prop 0 w).1 (by positivity)
        _ = (CA / cA) * criticalA r * Real.exp (1 / 4 : ℝ) *
              (128 * (r : ℝ) ^ 2 / (k : ℝ) ^ 2) * (Real.exp (-(1 / 8 : ℝ) / (r : ℝ))) ^ k := by ring
    have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    calc ∑ w ∈ shell k, f_w w
        ≤ ∑ _w ∈ shell k, ((CA / cA) * criticalA r * Real.exp (1 / 4 : ℝ) *
            (128 * (r : ℝ) ^ 2 / (k : ℝ) ^ 2) * (Real.exp (-(1 / 8 : ℝ) / (r : ℝ))) ^ k) :=
          Finset.sum_le_sum hterm
      _ = ((shell k).card : ℝ) * ((CA / cA) * criticalA r * Real.exp (1 / 4 : ℝ) *
            (128 * (r : ℝ) ^ 2 / (k : ℝ) ^ 2) * (Real.exp (-(1 / 8 : ℝ) / (r : ℝ))) ^ k) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (26 * (k : ℝ) ^ 2) * ((CA / cA) * criticalA r * Real.exp (1 / 4 : ℝ) *
            (128 * (r : ℝ) ^ 2 / (k : ℝ) ^ 2) * (Real.exp (-(1 / 8 : ℝ) / (r : ℝ))) ^ k) := by
          gcongr
      _ = (26 * (CA / cA) * Real.exp (1 / 4 : ℝ) * 128) * (r : ℝ) ^ 2 * criticalA r *
            (Real.exp (-(1 / 8 : ℝ) / (r : ℝ))) ^ k := by
          field_simp [hk_ne]
  -- Bound the inner cube `w ∈ cube r` (`∑ w ∈ cube r, f_w w ≤ (C_w0 + C_win) * r³ * A_r`).
  have hinner_le : (∑ w ∈ cube r, f_w w) ≤ (C_w0 + C_win) * (r : ℝ) ^ 3 * criticalA r := by
    have hdisj : (cube r : Finset Site) = (Finset.range (r + 1)).biUnion shell := by
      ext w
      simp only [Finset.mem_biUnion, Finset.mem_range, hmem_shell, mem_cube_iff_supNorm_local]
      constructor
      · intro h; exact ⟨supNorm w, Nat.lt_succ_of_le h, rfl⟩
      · rintro ⟨k, hk, rfl⟩; omega
    rw [hdisj, Finset.sum_biUnion]
    · rw [Finset.sum_range_succ']
      -- `k = 0` term: `f_w 0 = 1 ≤ C_w0 * r³ * A_r`.
      have h0_le : (∑ w ∈ shell 0, f_w w) ≤ C_w0 * (r : ℝ) ^ 3 * criticalA r := by
        have hsh0 : shell 0 = {0} := by simp [shell]
        rw [hsh0, Finset.sum_singleton]
        have hf0 : f_w 0 ≤ 1 := by
          dsimp [f_w]
          have hex : Real.exp (-(1 / 4 : ℝ) * ‖scaled (r : ℝ) 0‖ ^ 2) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖scaled (r : ℝ) 0‖])
          have hcp0 : criticalPair 0 0 = 1 := criticalPair_zero_zero_eq_one
          rw [hcp0, mul_one]
          exact hex
        have hA1_le : criticalA 1 ≤ CA * (r : ℝ) ^ pPlus * criticalA r := by
          have h := (hA_pow 1 r le_rfl hr).2
          rw [Nat.cast_one, div_one, div_le_iff₀ hAr_pos] at h
          exact h
        have hr_pow : (r : ℝ) ^ pPlus ≤ (r : ℝ) ^ (3 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hr) (by linarith)
        have h1_le : (1 : ℝ) ≤ (CA / criticalA 1) * (r : ℝ) ^ 3 * criticalA r := by
          have hA1_pos := hA_pos 1
          rw [show (CA / criticalA 1) * (r : ℝ) ^ 3 * criticalA r =
              (CA * (r : ℝ) ^ 3 * criticalA r) / criticalA 1 by ring,
            one_le_div hA1_pos]
          have hr3 : (r : ℝ) ^ (3 : ℝ) = (r : ℝ) ^ 3 := by norm_cast
          calc criticalA 1 ≤ CA * (r : ℝ) ^ pPlus * criticalA r := hA1_le
            _ ≤ CA * (r : ℝ) ^ (3 : ℝ) * criticalA r := by gcongr
            _ = CA * (r : ℝ) ^ 3 * criticalA r := by rw [hr3]
        exact hf0.trans h1_le
      -- `1 ≤ k ≤ r` shells: each shell contributes `≤ 26 * CA² * r² * A_r`.
      have hmid_le : (∑ k ∈ Finset.range r, ∑ w ∈ shell (k + 1), f_w w) ≤
          C_win * (r : ℝ) ^ 3 * criticalA r := by
        have heach : ∀ k ∈ Finset.range r,
            (∑ w ∈ shell (k + 1), f_w w) ≤ 26 * CA ^ 2 * (r : ℝ) ^ 2 * criticalA r := by
          intro k hk
          have hk_le : k + 1 ≤ r := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
          have hcard : ((shell (k + 1)).card : ℝ) ≤ 26 * ((k + 1 : ℕ) : ℝ) ^ 2 := by
            have hsh : shell (k + 1) = cube (k + 1) \ cube k := by simp [shell]
            rw [hsh]; exact card_shell_le (by omega)
          have hterm : ∀ w ∈ shell (k + 1),
              f_w w ≤ CA ^ 2 * ((r : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ pPlus * criticalA r := by
            intro w hw
            have hwk : supNorm w = k + 1 := (hmem_shell (k + 1) w).mp hw
            have hw_ne : w ≠ 0 := by
              intro h0; rw [h0, supNorm_zero_local] at hwk; omega
            have hex : Real.exp (-(1 / 4 : ℝ) * ‖scaled (r : ℝ) w‖ ^ 2) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖scaled (r : ℝ) w‖])
            have hcp1 : criticalPair 0 w ≤ CA * criticalA (k + 1) := by
              rw [← hwk]; exact (hpair_0 w hw_ne).2
            have hAk : criticalA (k + 1) ≤
                CA * ((r : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ pPlus * criticalA r := by
              have h := (hA_pow (k + 1) r (by omega) hk_le).2
              exact (div_le_iff₀ hAr_pos).mp h
            calc f_w w ≤ 1 * criticalPair 0 w :=
                  mul_le_mul_of_nonneg_right hex (hcp_prop 0 w).1
              _ = criticalPair 0 w := one_mul _
              _ ≤ CA * criticalA (k + 1) := hcp1
              _ ≤ CA * (CA * ((r : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ pPlus * criticalA r) :=
                  mul_le_mul_of_nonneg_left hAk hCA.le
              _ = CA ^ 2 * ((r : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ pPlus * criticalA r := by ring
          have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
          have hk_le_r : ((k + 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast hk_le
          have hpow_combine : ((k + 1 : ℕ) : ℝ) ^ 2 * ((r : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ pPlus ≤
              (r : ℝ) ^ 2 := by
            rw [Real.div_rpow hr_pos.le hk_pos.le]
            have h1 : ((k + 1 : ℕ) : ℝ) ^ 2 * ((r : ℝ) ^ pPlus / ((k + 1 : ℕ) : ℝ) ^ pPlus) =
                (r : ℝ) ^ pPlus * ((k + 1 : ℕ) : ℝ) ^ (2 - pPlus) := by
              rw [Real.rpow_sub hk_pos, show ((k + 1 : ℕ) : ℝ) ^ (2 : ℝ) = ((k + 1 : ℕ) : ℝ) ^ 2 by norm_cast]
              ring
            rw [h1]
            have h2 : ((k + 1 : ℕ) : ℝ) ^ (2 - pPlus) ≤ (r : ℝ) ^ (2 - pPlus) :=
              Real.rpow_le_rpow hk_pos.le hk_le_r (by linarith)
            calc (r : ℝ) ^ pPlus * ((k + 1 : ℕ) : ℝ) ^ (2 - pPlus)
                ≤ (r : ℝ) ^ pPlus * (r : ℝ) ^ (2 - pPlus) :=
                  mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hr_pos.le _)
              _ = (r : ℝ) ^ (pPlus + (2 - pPlus)) := (Real.rpow_add hr_pos _ _).symm
              _ = (r : ℝ) ^ (2 : ℝ) := by congr 1; ring
              _ = (r : ℝ) ^ 2 := by norm_cast
          calc ∑ w ∈ shell (k + 1), f_w w
              ≤ ((shell (k + 1)).card : ℝ) *
                  (CA ^ 2 * ((r : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ pPlus * criticalA r) := by
                calc ∑ w ∈ shell (k + 1), f_w w
                    ≤ ∑ _w ∈ shell (k + 1), (CA ^ 2 * ((r : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ pPlus * criticalA r) :=
                      Finset.sum_le_sum hterm
                  _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (26 * ((k + 1 : ℕ) : ℝ) ^ 2) *
                  (CA ^ 2 * ((r : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ pPlus * criticalA r) := by gcongr
            _ = 26 * CA ^ 2 * (((k + 1 : ℕ) : ℝ) ^ 2 * ((r : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ pPlus) *
                  criticalA r := by ring
            _ ≤ 26 * CA ^ 2 * (r : ℝ) ^ 2 * criticalA r := by gcongr
        calc ∑ k ∈ Finset.range r, ∑ w ∈ shell (k + 1), f_w w
            ≤ ∑ _k ∈ Finset.range r, (26 * CA ^ 2 * (r : ℝ) ^ 2 * criticalA r) :=
              Finset.sum_le_sum heach
          _ = (r : ℝ) * (26 * CA ^ 2 * (r : ℝ) ^ 2 * criticalA r) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ = C_win * (r : ℝ) ^ 3 * criticalA r := by dsimp [C_win]; ring
      linarith
    · intro k₁ _ k₂ _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      exact hne (((hmem_shell k₁ w).mp hw₁).symm.trans ((hmem_shell k₂ w).mp hw₂))
  -- Combine inner cube + tail shells to get `Summable f_w` and `∑' w, f_w w ≤ C_w * r³ * A_r`.
  obtain ⟨hgeom8_sum, hgeom8_le⟩ := geometric_exp_bound (c := (1 / 8 : ℝ)) (by norm_num) hr
  have hf_w_finite_bound : ∀ S : Finset Site, (∑ w ∈ S, f_w w) ≤ C_w * (r : ℝ) ^ 3 * criticalA r := by
    intro S
    let M : ℕ := max r (S.sup supNorm)
    have hS_sub : S ⊆ cube M := fun w hw =>
      mem_cube_iff_supNorm_local.mpr ((Finset.le_sup hw).trans (le_max_right _ _))
    have h1 : (∑ w ∈ S, f_w w) ≤ ∑ w ∈ cube M, f_w w :=
      Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun w _ _ => hf_w_nn w
    have hdisjM : cube M \ cube r = (Finset.Ioc r M).biUnion shell := by
      ext w
      simp only [Finset.mem_sdiff, mem_cube_iff_supNorm_local, Finset.mem_biUnion,
        Finset.mem_Ioc, hmem_shell]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨supNorm w, ⟨by omega, h1⟩, rfl⟩
      · rintro ⟨k, ⟨h1, h2⟩, rfl⟩; omega
    have hsplit : (∑ w ∈ cube M, f_w w) =
        (∑ w ∈ cube r, f_w w) + ∑ w ∈ cube M \ cube r, f_w w := by
      have hsub : cube r ⊆ cube M := fun w hw =>
        mem_cube_iff_supNorm_local.mpr ((mem_cube_iff_supNorm_local.mp hw).trans (le_max_left _ _))
      rw [← Finset.sum_sdiff hsub, add_comm]
    have htail_le : (∑ w ∈ cube M \ cube r, f_w w) ≤ C_wtail * (r : ℝ) ^ 3 * criticalA r := by
      rw [hdisjM, Finset.sum_biUnion]
      · calc ∑ k ∈ Finset.Ioc r M, ∑ w ∈ shell k, f_w w
            ≤ ∑ k ∈ Finset.Ioc r M,
                (26 * (CA / cA) * Real.exp (1 / 4 : ℝ) * 128) * (r : ℝ) ^ 2 * criticalA r *
                  (Real.exp (-(1 / 8 : ℝ) / (r : ℝ))) ^ k :=
              Finset.sum_le_sum fun k hk => hshell_le_tail k (Finset.mem_Ioc.mp hk).1
          _ = (26 * (CA / cA) * Real.exp (1 / 4 : ℝ) * 128) * (r : ℝ) ^ 2 * criticalA r *
                ∑ k ∈ Finset.Ioc r M, (Real.exp (-(1 / 8 : ℝ) / (r : ℝ))) ^ k := by
              rw [Finset.mul_sum]
          _ ≤ (26 * (CA / cA) * Real.exp (1 / 4 : ℝ) * 128) * (r : ℝ) ^ 2 * criticalA r *
                ∑' k : ℕ, (Real.exp (-(1 / 8 : ℝ) / (r : ℝ))) ^ k := by
              gcongr
              exact hgeom8_sum.sum_le_tsum _ fun _ _ => pow_nonneg (Real.exp_pos _).le _
          _ ≤ (26 * (CA / cA) * Real.exp (1 / 4 : ℝ) * 128) * (r : ℝ) ^ 2 * criticalA r *
                ((Real.exp (1 / 8 : ℝ) / (1 / 8 : ℝ)) * (r : ℝ)) := by
              gcongr
          _ = C_wtail * (r : ℝ) ^ 3 * criticalA r := by dsimp [C_wtail]; ring
      · intro k₁ _ k₂ _ hne
        dsimp [Function.onFun]
        rw [Finset.disjoint_left]
        intro w hw₁ hw₂
        exact hne (((hmem_shell k₁ w).mp hw₁).symm.trans ((hmem_shell k₂ w).mp hw₂))
    calc ∑ w ∈ S, f_w w
        ≤ (∑ w ∈ cube r, f_w w) + ∑ w ∈ cube M \ cube r, f_w w := by linarith
      _ ≤ (C_w0 + C_win) * (r : ℝ) ^ 3 * criticalA r + C_wtail * (r : ℝ) ^ 3 * criticalA r :=
          add_le_add hinner_le htail_le
      _ = C_w * (r : ℝ) ^ 3 * criticalA r := by dsimp [C_w]; ring
  have hf_w_sum : Summable f_w :=
    summable_of_sum_le hf_w_nn hf_w_finite_bound
  have hf_w_tsum_le : (∑' w : Site, f_w w) ≤ C_w * (r : ℝ) ^ 3 * criticalA r :=
    hf_w_sum.tsum_le_of_sum_le hf_w_finite_bound
  -- Step 3: Combine with `site_gaussian_sum_bound` to bound `S_r²` from above and below.
  let F_pair : Site × Site → ℝ := fun z =>
    gauss (scaled (r : ℝ) z.1) * gauss (scaled (r : ℝ) z.2) * criticalCorr 2 ![z.1, z.2]
  have hF_nn : ∀ z : Site × Site, 0 ≤ F_pair z := fun z =>
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (hcp_prop z.1 z.2).1
  obtain ⟨hx_sum, hx_le⟩ := site_gaussian_sum_bound hr
  let eShift : Site × Site ≃ Site × Site :=
    { toFun := fun z => (z.1, z.2 - z.1)
      invFun := fun p => (p.1, p.1 + p.2)
      left_inv := fun ⟨x, y⟩ => by ext <;> simp
      right_inv := fun ⟨x, w⟩ => by ext <;> simp }
  have hprod_sum : Summable (fun p : Site × Site =>
      Real.exp (-(1 / 2 : ℝ) * ‖scaled (r : ℝ) p.1‖ ^ 2) * f_w p.2) :=
    hx_sum.mul_of_nonneg hf_w_sum (fun _ => (Real.exp_pos _).le) hf_w_nn
  have hdom_pair : ∀ z : Site × Site,
      F_pair z ≤ Real.exp (-(1 / 2 : ℝ) * ‖scaled (r : ℝ) (eShift z).1‖ ^ 2) * f_w (eShift z).2 := by
    intro z
    dsimp [F_pair, eShift, f_w]
    have htr : criticalCorr 2 ![z.1, z.2] = criticalPair 0 (z.2 - z.1) := (hcp_prop z.1 z.2).2.2
    rw [htr]
    have hgm := gauss_mul_gauss_le_factor (r : ℝ) z.1 z.2
    have hnn := (hcp_prop 0 (z.2 - z.1)).1
    calc gauss (scaled (r : ℝ) z.1) * gauss (scaled (r : ℝ) z.2) * criticalPair 0 (z.2 - z.1)
        ≤ (Real.exp (-(1 / 2 : ℝ) * ‖scaled (r : ℝ) z.1‖ ^ 2) *
            Real.exp (-(1 / 4 : ℝ) * ‖scaled (r : ℝ) (z.2 - z.1)‖ ^ 2)) *
              criticalPair 0 (z.2 - z.1) :=
          mul_le_mul_of_nonneg_right hgm hnn
      _ = Real.exp (-(1 / 2 : ℝ) * ‖scaled (r : ℝ) z.1‖ ^ 2) *
            (Real.exp (-(1 / 4 : ℝ) * ‖scaled (r : ℝ) (z.2 - z.1)‖ ^ 2) *
              criticalPair 0 (z.2 - z.1)) := by ring
  have hdom_sum : Summable (fun z : Site × Site =>
      Real.exp (-(1 / 2 : ℝ) * ‖scaled (r : ℝ) (eShift z).1‖ ^ 2) * f_w (eShift z).2) :=
    hprod_sum.comp_injective eShift.injective
  have hF_sum : Summable F_pair :=
    Summable.of_nonneg_of_le hF_nn hdom_pair hdom_sum
  have hS2_le : (∑' z : Site × Site, F_pair z) ≤ C_S2 * (r : ℝ) ^ 6 * criticalA r := by
    calc (∑' z : Site × Site, F_pair z)
        ≤ ∑' z : Site × Site,
            Real.exp (-(1 / 2 : ℝ) * ‖scaled (r : ℝ) (eShift z).1‖ ^ 2) * f_w (eShift z).2 :=
          hF_sum.tsum_le_tsum hdom_pair hdom_sum
      _ = ∑' p : Site × Site,
            Real.exp (-(1 / 2 : ℝ) * ‖scaled (r : ℝ) p.1‖ ^ 2) * f_w p.2 :=
          eShift.tsum_eq (fun p : Site × Site =>
            Real.exp (-(1 / 2 : ℝ) * ‖scaled (r : ℝ) p.1‖ ^ 2) * f_w p.2)
      _ = (∑' x : Site, Real.exp (-(1 / 2 : ℝ) * ‖scaled (r : ℝ) x‖ ^ 2)) * (∑' w : Site, f_w w) :=
          (tsum_mul_tsum_of_summable_norm hx_sum.norm hf_w_sum.norm).symm
      _ ≤ ((4 * Real.exp 1) ^ 3 * (r : ℝ) ^ 3) * (C_w * (r : ℝ) ^ 3 * criticalA r) :=
          mul_le_mul hx_le hf_w_tsum_le (tsum_nonneg hf_w_nn) (by positivity)
      _ = C_S2 * (r : ℝ) ^ 6 * criticalA r := by dsimp [C_S2]; ring
  -- Lower bound on `S_r²` from `(cube r) ×ˢ (cube r)`.
  have hS2_ge : c_S2 * (r : ℝ) ^ 6 * criticalA r ≤ ∑' z : Site × Site, F_pair z := by
    have hsub := hF_sum.sum_le_tsum ((cube r) ×ˢ (cube r)) (fun z _ => hF_nn z)
    have hterm_ge : ∀ z ∈ (cube r) ×ˢ (cube r), c_S2 * criticalA r ≤ F_pair z := by
      intro z hz
      rw [Finset.mem_product] at hz
      have hgx : Real.exp (-3) ≤ gauss (scaled (r : ℝ) z.1) := by
        unfold gauss; refine Real.exp_le_exp.mpr ?_
        linarith [norm_sq_scaled_le_three_of_mem_cube hr hz.1]
      have hgy : Real.exp (-3) ≤ gauss (scaled (r : ℝ) z.2) := by
        unfold gauss; refine Real.exp_le_exp.mpr ?_
        linarith [norm_sq_scaled_le_three_of_mem_cube hr hz.2]
      have hgg : Real.exp (-6) ≤ gauss (scaled (r : ℝ) z.1) * gauss (scaled (r : ℝ) z.2) := by
        calc Real.exp (-6) = Real.exp (-3) * Real.exp (-3) := by rw [← Real.exp_add]; norm_num
          _ ≤ gauss (scaled (r : ℝ) z.1) * gauss (scaled (r : ℝ) z.2) :=
              mul_le_mul hgx hgy (Real.exp_pos _).le (Real.exp_pos _).le
      have hcp_ge : c_lo * criticalA r ≤ criticalCorr 2 ![z.1, z.2] := by
        change c_lo * criticalA r ≤ criticalPair z.1 z.2
        rw [(hcp_prop z.1 z.2).2.2]
        by_cases heq : z.2 - z.1 = 0
        · rw [heq, criticalPair_zero_zero_eq_one]
          calc c_lo * criticalA r ≤ 1 * criticalA r :=
                mul_le_mul_of_nonneg_right (min_le_left _ _) hAr_pos.le
            _ = criticalA r := one_mul _
            _ ≤ 1 := hA_le_one r
        · have hdist_le : supNorm (z.2 - z.1) ≤ 2 * r := by
            unfold supNorm
            refine Finset.sup_le fun i _ => ?_
            have h1 : (z.1 i).natAbs ≤ r :=
              (Finset.le_sup (f := fun j : Fin 3 => (z.1 j).natAbs) (Finset.mem_univ i)).trans
                (mem_cube_iff_supNorm_local.mp hz.1)
            have h2 : (z.2 i).natAbs ≤ r :=
              (Finset.le_sup (f := fun j : Fin 3 => (z.2 j).natAbs) (Finset.mem_univ i)).trans
                (mem_cube_iff_supNorm_local.mp hz.2)
            have htri : ((z.2 - z.1) i).natAbs ≤ (z.2 i).natAbs + (z.1 i).natAbs := by
              have : (z.2 - z.1) i = z.2 i + (-z.1 i) := sub_eq_add_neg _ _
              rw [this]; exact (Int.natAbs_add_le _ _).trans (by simp)
            omega
          have hdist_ge : 1 ≤ supNorm (z.2 - z.1) := by
            by_contra hlt
            have h0 : supNorm (z.2 - z.1) = 0 := by omega
            apply heq
            funext i
            have hi : ((z.2 - z.1) i).natAbs ≤ 0 :=
              (Finset.le_sup (f := fun j : Fin 3 => ((z.2 - z.1) j).natAbs) (Finset.mem_univ i)).trans h0.le
            exact Int.natAbs_eq_zero.mp (Nat.le_zero.mp hi)
          have h1 : cA * criticalA (supNorm (z.2 - z.1)) ≤ criticalPair 0 (z.2 - z.1) :=
            (hpair_0 (z.2 - z.1) heq).1
          have h2 : cA * criticalA (2 * r) ≤ criticalA (supNorm (z.2 - z.1)) := by
            have hlo := (hA_pow (supNorm (z.2 - z.1)) (2 * r) hdist_ge hdist_le).1
            have hd_pos : (0 : ℝ) < (supNorm (z.2 - z.1) : ℝ) := by exact_mod_cast hdist_ge
            have hratio : (1 : ℝ) ≤ ((2 * r : ℕ) : ℝ) / (supNorm (z.2 - z.1) : ℝ) := by
              rw [one_le_div hd_pos]; exact_mod_cast hdist_le
            have hpow : (1 : ℝ) ≤ (((2 * r : ℕ) : ℝ) / (supNorm (z.2 - z.1) : ℝ)) ^ pMinus :=
              Real.one_le_rpow hratio (by linarith)
            have hcA_le : cA ≤ criticalA (supNorm (z.2 - z.1)) / criticalA (2 * r) :=
              (by nlinarith : cA ≤ cA * (((2 * r : ℕ) : ℝ) / (supNorm (z.2 - z.1) : ℝ)) ^ pMinus).trans hlo
            exact (le_div_iff₀ (hA_pos (2 * r))).mp hcA_le
          have h3 : criticalA r / (CA * (2 : ℝ) ^ pPlus) ≤ criticalA (2 * r) := by
            have hhi := (hA_pow r (2 * r) hr (by omega)).2
            have hratio : ((2 * r : ℕ) : ℝ) / (r : ℝ) = 2 := by
              push_cast; field_simp [hr_pos.ne']
            rw [hratio] at hhi
            rw [div_le_iff₀ (hA_pos (2 * r))] at hhi
            rw [div_le_iff₀ (by positivity)]
            linarith
          calc c_lo * criticalA r
              ≤ (cA ^ 2 / (CA * (2 : ℝ) ^ pPlus)) * criticalA r :=
                mul_le_mul_of_nonneg_right (min_le_right _ _) hAr_pos.le
            _ = cA * (cA * (criticalA r / (CA * (2 : ℝ) ^ pPlus))) := by ring
            _ ≤ cA * (cA * criticalA (2 * r)) := by gcongr
            _ ≤ cA * criticalA (supNorm (z.2 - z.1)) := by gcongr
            _ ≤ criticalPair 0 (z.2 - z.1) := h1
      calc c_S2 * criticalA r
          = Real.exp (-6) * (c_lo * criticalA r) := by dsimp [c_S2]; ring
        _ ≤ (gauss (scaled (r : ℝ) z.1) * gauss (scaled (r : ℝ) z.2)) * criticalCorr 2 ![z.1, z.2] :=
            mul_le_mul hgg hcp_ge (by positivity) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    have hcard_ge : (r : ℝ) ^ 6 ≤ ((((cube r) ×ˢ (cube r)).card : ℕ) : ℝ) := by
      rw [Finset.card_product, card_cube_local]
      push_cast
      have h2r : (r : ℝ) ≤ 2 * (r : ℝ) + 1 := by linarith
      have h3 : (r : ℝ) ^ 3 ≤ (2 * (r : ℝ) + 1) ^ 3 := pow_le_pow_left₀ hr_pos.le h2r 3
      calc (r : ℝ) ^ 6 = (r : ℝ) ^ 3 * (r : ℝ) ^ 3 := by ring
        _ ≤ (2 * (r : ℝ) + 1) ^ 3 * (2 * (r : ℝ) + 1) ^ 3 :=
            mul_le_mul h3 h3 (by positivity) (by positivity)
    calc c_S2 * (r : ℝ) ^ 6 * criticalA r
        = (r : ℝ) ^ 6 * (c_S2 * criticalA r) := by ring
      _ ≤ ((((cube r) ×ˢ (cube r)).card : ℕ) : ℝ) * (c_S2 * criticalA r) :=
          mul_le_mul_of_nonneg_right hcard_ge (by positivity)
      _ = ∑ _z ∈ (cube r) ×ˢ (cube r), (c_S2 * criticalA r) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ z ∈ (cube r) ×ˢ (cube r), F_pair z := Finset.sum_le_sum hterm_ge
      _ ≤ ∑' z : Site × Site, F_pair z := hsub
  -- Step 4: Take square roots and divide `r³` to get `spinNorm r = r³ / √(∑' F_pair)`.
  have hS_eq : criticalScale (r : ℝ) = √(∑' z : Site × Site, F_pair z) := rfl
  have hS_ge : √c_S2 * (r : ℝ) ^ 3 * √(criticalA r) ≤ criticalScale (r : ℝ) := by
    rw [hS_eq]
    have h1 : √(c_S2 * (r : ℝ) ^ 6 * criticalA r) ≤ √(∑' z : Site × Site, F_pair z) :=
      Real.sqrt_le_sqrt hS2_ge
    have h2 : √(c_S2 * (r : ℝ) ^ 6 * criticalA r) = √c_S2 * (r : ℝ) ^ 3 * √(criticalA r) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hc_S2_pos.le,
        show (r : ℝ) ^ 6 = ((r : ℝ) ^ 3) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    linarith
  have hS_le : criticalScale (r : ℝ) ≤ √C_S2 * (r : ℝ) ^ 3 * √(criticalA r) := by
    rw [hS_eq]
    have h1 : √(∑' z : Site × Site, F_pair z) ≤ √(C_S2 * (r : ℝ) ^ 6 * criticalA r) :=
      Real.sqrt_le_sqrt hS2_le
    have h2 : √(C_S2 * (r : ℝ) ^ 6 * criticalA r) = √C_S2 * (r : ℝ) ^ 3 * √(criticalA r) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hC_S2_pos.le,
        show (r : ℝ) ^ 6 = ((r : ℝ) ^ 3) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    linarith
  have hS_pos : 0 < criticalScale (r : ℝ) := lt_of_lt_of_le (by positivity) hS_ge
  have hrpow_eq : (criticalA r) ^ (-(1 / 2 : ℝ)) = (√(criticalA r))⁻¹ := by
    rw [Real.rpow_neg hAr_pos.le, ← Real.sqrt_eq_rpow]
  rw [hrpow_eq]
  unfold spinNorm
  constructor
  · rw [le_div_iff₀ hS_pos]
    calc (1 / √C_S2) * (√(criticalA r))⁻¹ * criticalScale (r : ℝ)
        ≤ (1 / √C_S2) * (√(criticalA r))⁻¹ * (√C_S2 * (r : ℝ) ^ 3 * √(criticalA r)) := by gcongr
      _ = (r : ℝ) ^ 3 := by
          field_simp [(Real.sqrt_pos.mpr hC_S2_pos).ne', (Real.sqrt_pos.mpr hAr_pos).ne']
  · rw [div_le_iff₀ hS_pos]
    calc (r : ℝ) ^ 3
        = (1 / √c_S2) * (√(criticalA r))⁻¹ * (√c_S2 * (r : ℝ) ^ 3 * √(criticalA r)) := by
          field_simp [(Real.sqrt_pos.mpr hc_S2_pos).ne', (Real.sqrt_pos.mpr hAr_pos).ne']
      _ ≤ (1 / √c_S2) * (√(criticalA r))⁻¹ * criticalScale (r : ℝ) := by gcongr

/-- Convenience dot-projection deriving `b_r ≍ A_r^{-1/2}` directly from `CriticalTheoryInputs`. -/
theorem CriticalTheoryInputs.spinNorm_asymp {Δ E : ℝ} (hcrit : CriticalTheoryInputs Δ E) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ r : ℕ, 1 ≤ r →
        c * (criticalA r) ^ (-(1 / 2 : ℝ)) ≤ spinNorm (r : ℝ) ∧
        spinNorm (r : ℝ) ≤ C * (criticalA r) ^ (-(1 / 2 : ℝ)) :=
  spinNorm_asymp_of_critical hcrit.delta_gt hcrit.delta_lt
    hcrit.critical_state_exists hcrit.criticalA_pos hcrit.critical_pair_bounds

end IsingOrderedGap
