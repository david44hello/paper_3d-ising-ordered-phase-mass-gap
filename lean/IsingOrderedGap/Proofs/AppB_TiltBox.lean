-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Earlier material and modification notices are listed in NOTICE.
module

public import IsingOrderedGap.Defs.Core
public import IsingOrderedGap.Defs.Inputs
public import IsingOrderedGap.Proofs.AppA2_OrderPropA14
public import IsingOrderedGap.Proofs.AppA1_Local261GProof
public import IsingOrderedGap.Proofs.AppB_TiltShellAndRays
public import IsingOrderedGap.Proofs.AppB_TiltCore
public import IsingOrderedGap.Proofs.TiltGapAssembly
public import IsingOrderedGap.Proofs.AppB_PropB6_Bridge
public import IsingOrderedGap.Proofs.LebowitzPfister
public import IsingOrderedGap.Proofs.Ising.Finite
public import IsingOrderedGap.Proofs.Ising.FieldMoments
public import IsingOrderedGap.Proofs.Ising.Griffiths
public import IsingOrderedGap.Proofs.Ising.GHS
public import IsingOrderedGap.Proofs.Ising.DingSongSun
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.Fintype.Sum
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Finite-box and martingale estimates for the tilt argument

Adapted from AppB_TiltPropB7. The shell comparison is proved separately.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped BigOperators ENNReal

namespace IsingOrderedGap

/-! Use the same two-ghost joining statement as the order proof. -/

/-! ### 2. Finite-Gibbs Correlation Helpers, Scale Comparability, and Homogeneous-Cube `(J2)`–`(J3)` -/

namespace AppBTiltPropB7

section FiniteCorrelationHelpers

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Coordinatewise increasing observable on `V → Bool`. -/
def IsIncreasing' (f : (V → Bool) → ℝ) : Prop :=
  ∀ σ τ : V → Bool, (∀ v, σ v ≤ τ v) → f σ ≤ f τ

theorem gibbsMean_add' (J : V → V → ℝ) (h : V → ℝ) (f g : (V → Bool) → ℝ) :
    gibbsMean J h (fun σ => f σ + g σ) = gibbsMean J h f + gibbsMean J h g := by
  unfold gibbsMean
  simp_rw [mul_add, Finset.sum_add_distrib, add_div]

theorem gibbsMean_sub' (J : V → V → ℝ) (h : V → ℝ) (f g : (V → Bool) → ℝ) :
    gibbsMean J h (fun σ => f σ - g σ) = gibbsMean J h f - gibbsMean J h g := by
  unfold gibbsMean
  simp_rw [mul_sub, Finset.sum_sub_distrib, sub_div]

theorem gibbsCov_add_left' (J : V → V → ℝ) (h : V → ℝ) (f₁ f₂ g : (V → Bool) → ℝ) :
    gibbsCov J h (fun σ => f₁ σ + f₂ σ) g = gibbsCov J h f₁ g + gibbsCov J h f₂ g := by
  unfold gibbsCov
  have hmul : (fun σ => (f₁ σ + f₂ σ) * g σ) = (fun σ => f₁ σ * g σ + f₂ σ * g σ) := by
    funext σ; ring
  rw [hmul, gibbsMean_add', gibbsMean_add']
  ring

theorem gibbsCov_sub_left' (J : V → V → ℝ) (h : V → ℝ) (f₁ f₂ g : (V → Bool) → ℝ) :
    gibbsCov J h (fun σ => f₁ σ - f₂ σ) g = gibbsCov J h f₁ g - gibbsCov J h f₂ g := by
  unfold gibbsCov
  have hmul : (fun σ => (f₁ σ - f₂ σ) * g σ) = (fun σ => f₁ σ * g σ - f₂ σ * g σ) := by
    funext σ; ring
  rw [hmul, gibbsMean_sub', gibbsMean_sub']
  ring

theorem gibbsCov_add_right' (J : V → V → ℝ) (h : V → ℝ) (f g₁ g₂ : (V → Bool) → ℝ) :
    gibbsCov J h f (fun σ => g₁ σ + g₂ σ) = gibbsCov J h f g₁ + gibbsCov J h f g₂ := by
  unfold gibbsCov
  have hmul : (fun σ => f σ * (g₁ σ + g₂ σ)) = (fun σ => f σ * g₁ σ + f σ * g₂ σ) := by
    funext σ; ring
  rw [hmul, gibbsMean_add', gibbsMean_add']
  ring

theorem gibbsCov_sub_right' (J : V → V → ℝ) (h : V → ℝ) (f g₁ g₂ : (V → Bool) → ℝ) :
    gibbsCov J h f (fun σ => g₁ σ - g₂ σ) = gibbsCov J h f g₁ - gibbsCov J h f g₂ := by
  unfold gibbsCov
  have hmul : (fun σ => f σ * (g₁ σ - g₂ σ)) = (fun σ => f σ * g₁ σ - f σ * g₂ σ) := by
    funext σ; ring
  rw [hmul, gibbsMean_sub', gibbsMean_sub']
  ring

theorem gibbsCov_const_mul_left' (J : V → V → ℝ) (h : V → ℝ) (c : ℝ) (f g : (V → Bool) → ℝ) :
    gibbsCov J h (fun σ => c * f σ) g = c * gibbsCov J h f g := by
  unfold gibbsCov
  have hmul : (fun σ => c * f σ * g σ) = (fun σ => c * (f σ * g σ)) := by
    funext σ; ring
  rw [hmul, gibbsMean_const_mul, gibbsMean_const_mul]
  ring

theorem gibbsCov_const_mul_right' (J : V → V → ℝ) (h : V → ℝ) (c : ℝ) (f g : (V → Bool) → ℝ) :
    gibbsCov J h f (fun σ => c * g σ) = c * gibbsCov J h f g := by
  unfold gibbsCov
  have hmul : (fun σ => f σ * (c * g σ)) = (fun σ => c * (f σ * g σ)) := by
    funext σ; ring
  rw [hmul, gibbsMean_const_mul, gibbsMean_const_mul]
  ring

theorem gibbsCov_sub_const' (J : V → V → ℝ) (h : V → ℝ) (f g : (V → Bool) → ℝ) (cf cg : ℝ) :
    gibbsCov J h (fun σ => f σ - cf) (fun σ => g σ - cg) = gibbsCov J h f g := by
  rw [gibbsCov_sub_left', gibbsCov_sub_right', gibbsCov_sub_right']
  have hc1 : gibbsCov J h f (fun _ => cg) = 0 := by
    unfold gibbsCov
    have hmul : (fun σ => f σ * cg) = (fun σ => cg * f σ) := by funext σ; ring
    rw [hmul, gibbsMean_const_mul, gibbsMean_const]; ring
  have hc2 : gibbsCov J h (fun _ => cf) g = 0 := by
    unfold gibbsCov; rw [gibbsMean_const_mul, gibbsMean_const]; ring
  have hc3 : gibbsCov J h (fun _ => cf) (fun _ => cg) = 0 := by
    unfold gibbsCov; rw [gibbsMean_const, gibbsMean_const, gibbsMean_const, sub_self]
  rw [hc1, hc2, hc3]; ring

theorem gibbsCov_sum_left' {ι : Type*} (s : Finset ι) (J : V → V → ℝ) (h : V → ℝ)
    (f : ι → (V → Bool) → ℝ) (g : (V → Bool) → ℝ) :
    gibbsCov J h (fun σ => ∑ i ∈ s, f i σ) g = ∑ i ∈ s, gibbsCov J h (f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gibbsCov, gibbsMean_const]
  | insert i t hit ih =>
    simp_rw [Finset.sum_insert hit]
    rw [gibbsCov_add_left', ih]

theorem gibbsCov_sum_right' {ι : Type*} (s : Finset ι) (J : V → V → ℝ) (h : V → ℝ)
    (f : (V → Bool) → ℝ) (g : ι → (V → Bool) → ℝ) :
    gibbsCov J h f (fun σ => ∑ i ∈ s, g i σ) = ∑ i ∈ s, gibbsCov J h f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gibbsCov, gibbsMean_const]
  | insert i t hit ih =>
    simp_rw [Finset.sum_insert hit]
    rw [gibbsCov_add_right', ih]

theorem fkg_gibbsCov_nonneg' (J : V → V → ℝ) (hJ : ∀ u v, 0 ≤ J u v) (h : V → ℝ)
    {f g : (V → Bool) → ℝ} (hf : IsIncreasing' f) (hg : IsIncreasing' g) :
    0 ≤ gibbsCov J h f g := by
  let bot : V → Bool := fun _ => false
  let f₀ : (V → Bool) → ℝ := fun σ => f σ - f bot
  let g₀ : (V → Bool) → ℝ := fun σ => g σ - g bot
  have hf₀_nn : 0 ≤ f₀ := fun σ => sub_nonneg.mpr (hf bot σ fun _ => Bool.false_le _)
  have hg₀_nn : 0 ≤ g₀ := fun σ => sub_nonneg.mpr (hg bot σ fun _ => Bool.false_le _)
  have hf₀_mono : Monotone f₀ := fun σ τ hστ => sub_le_sub_right (hf σ τ hστ) _
  have hg₀_mono : Monotone g₀ := fun σ τ hστ => sub_le_sub_right (hg σ τ hστ) _
  have hfkg := fkg (μ := weight J h) (f := f₀) (g := g₀)
    (fun σ => (weight_pos J h σ).le) hf₀_nn hg₀_nn hf₀_mono hg₀_mono
    (fun a b => by
      rw [weight, weight, weight, weight, ← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (interaction_add_le J hJ h a b))
  have hZ : 0 < partitionFn J h := partitionFn_pos J h
  have hcov₀ : 0 ≤ gibbsCov J h f₀ g₀ := by
    unfold gibbsCov gibbsMean
    have hZ_sum : ∑ σ : V → Bool, weight J h σ = partitionFn J h := rfl
    rw [hZ_sum] at hfkg
    rw [div_mul_div_comm, sub_nonneg, le_div_iff₀ hZ]
    calc ((∑ σ, weight J h σ * f₀ σ) * ∑ σ, weight J h σ * g₀ σ) / (partitionFn J h * partitionFn J h) *
            partitionFn J h
        = ((∑ σ, weight J h σ * f₀ σ) * ∑ σ, weight J h σ * g₀ σ) / partitionFn J h := by
          field_simp [hZ.ne']
      _ ≤ (partitionFn J h * ∑ σ, weight J h σ * (f₀ σ * g₀ σ)) / partitionFn J h :=
          div_le_div_of_nonneg_right hfkg hZ.le
      _ = ∑ σ, weight J h σ * (f₀ σ * g₀ σ) :=
          mul_div_cancel_left₀ _ hZ.ne'
  rwa [gibbsCov_sub_const'] at hcov₀

theorem gibbsMean_mono_of_field_le' (J : V → V → ℝ) (hJ : ∀ u v, 0 ≤ J u v)
    {h h' : V → ℝ} (hh : ∀ v, h v ≤ h' v)
    {f : (V → Bool) → ℝ} (hf : IsIncreasing' f) :
    gibbsMean J h f ≤ gibbsMean J h' f := by
  let tilt : (V → Bool) → ℝ := fun σ => Real.exp (∑ v : V, (h' v - h v) * spin (σ v))
  have htilt_inc : IsIncreasing' tilt := by
    intro σ τ hστ
    exact Real.exp_le_exp.mpr (Finset.sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_left (spin_mono (hστ v)) (sub_nonneg.mpr (hh v)))
  have hweight : ∀ σ : V → Bool, weight J h' σ = weight J h σ * tilt σ := by
    intro σ
    rw [weight, weight, ← Real.exp_add]
    congr 1
    simp only [interaction, sub_mul, Finset.sum_sub_distrib]
    ring
  have hcov : 0 ≤ gibbsCov J h f tilt := fkg_gibbsCov_nonneg' J hJ h hf htilt_inc
  have hZ : 0 < partitionFn J h := partitionFn_pos J h
  have hZ' : 0 < partitionFn J h' := partitionFn_pos J h'
  have hmean_tilt : gibbsMean J h tilt = partitionFn J h' / partitionFn J h := by
    unfold gibbsMean partitionFn
    congr 1
    exact Finset.sum_congr rfl fun σ _ => (hweight σ).symm
  have hmean_prod : gibbsMean J h (fun σ => f σ * tilt σ) =
      (∑ σ : V → Bool, weight J h' σ * f σ) / partitionFn J h := by
    unfold gibbsMean
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [hweight σ]; ring
  unfold gibbsCov at hcov
  rw [hmean_prod, hmean_tilt] at hcov
  unfold gibbsMean at hcov ⊢
  rw [div_le_div_iff₀ hZ hZ']
  have hmul := mul_le_mul_of_nonneg_right hcov (mul_nonneg hZ.le hZ.le)
  have hsimp :
      ((∑ σ, weight J h' σ * f σ) / partitionFn J h -
        (∑ σ, weight J h σ * f σ) / partitionFn J h * (partitionFn J h' / partitionFn J h)) *
      (partitionFn J h * partitionFn J h) =
      (∑ σ, weight J h' σ * f σ) * partitionFn J h -
        (∑ σ, weight J h σ * f σ) * partitionFn J h' := by
    field_simp [hZ.ne']
  rw [zero_mul, hsimp] at hmul
  linarith

theorem isIncreasing_of_update_le' {Φ : (V → Bool) → ℝ}
    (hupd : ∀ (v : V) (η : V → Bool), Φ (Function.update η v false) ≤ Φ (Function.update η v true)) :
    IsIncreasing' Φ := by
  have haux : ∀ (S : Finset V) (σ τ : V → Bool),
      (∀ v, σ v ≤ τ v) → (∀ v, σ v ≠ τ v → v ∈ S) → Φ σ ≤ Φ τ := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro σ τ _ hdiff
      have heq : σ = τ := funext fun v => by
        by_contra hne
        exact Finset.notMem_empty v (hdiff v hne)
      rw [heq]
    | insert w T hw ih =>
      intro σ τ hle hdiff
      by_cases hw_eq : σ w = τ w
      · refine ih σ τ hle fun v hne => ?_
        rcases Finset.mem_insert.mp (hdiff v hne) with rfl | hvT
        · exact absurd hw_eq hne
        · exact hvT
      · have hσw : σ w = false := by
          cases h1 : σ w <;> cases h2 : τ w
          · rfl
          · rfl
          · have := hle w; rw [h1, h2] at this; exact absurd this (by decide)
          · exact absurd (h1.trans h2.symm) hw_eq
        have hτw : τ w = true := by
          cases h2 : τ w
          · exact absurd (hσw.trans h2.symm) hw_eq
          · rfl
        let σ' : V → Bool := Function.update σ w true
        have hσσ' : Φ σ ≤ Φ σ' := by
          have hσ_upd : Function.update σ w false = σ := by
            funext v
            by_cases hv : v = w
            · subst hv; simp [hσw]
            · simp [hv]
          simpa [σ', hσ_upd] using hupd w σ
        have hσ'τ_le : ∀ v, σ' v ≤ τ v := by
          intro v
          by_cases hv : v = w
          · subst hv; simp [σ', hτw]
          · simpa [σ', hv] using hle v
        have hσ'τ_diff : ∀ v, σ' v ≠ τ v → v ∈ T := by
          intro v hne
          by_cases hv : v = w
          · subst hv; simp [σ', hτw] at hne
          · have hne₀ : σ v ≠ τ v := by simpa [σ', hv] using hne
            rcases Finset.mem_insert.mp (hdiff v hne₀) with rfl | hvT
            · exact absurd rfl hv
            · exact hvT
        exact hσσ'.trans (ih σ' τ hσ'τ_le hσ'τ_diff)
  intro σ τ hle
  exact haux Finset.univ σ τ hle fun v _ => Finset.mem_univ v

theorem gibbsCov_abs_le_sum_var_spin' (J : V → V → ℝ) (hJ : ∀ u v, 0 ≤ J u v) (h : V → ℝ)
    (f g : (V → Bool) → ℝ) (a b : V → ℝ)
    (hf : ∀ v σ, |f (Function.update σ v true) - f (Function.update σ v false)| ≤ 2 * a v)
    (hg : ∀ v σ, |g (Function.update σ v true) - g (Function.update σ v false)| ≤ 2 * b v) :
    |gibbsCov J h f g| ≤
      ∑ u : V, ∑ v : V, a u * b v * gibbsCov J h (fun σ => spin (σ u)) (fun σ => spin (σ v)) := by
  let A : (V → Bool) → ℝ := fun σ => ∑ u : V, a u * spin (σ u)
  let B : (V → Bool) → ℝ := fun σ => ∑ v : V, b v * spin (σ v)
  have hinc_add : ∀ (Φ : (V → Bool) → ℝ) (c : V → ℝ),
      (∀ v σ, |Φ (Function.update σ v true) - Φ (Function.update σ v false)| ≤ 2 * c v) →
      IsIncreasing' (fun σ => (∑ v : V, c v * spin (σ v)) + Φ σ) := by
    intro Φ c hΦ
    refine isIncreasing_of_update_le' fun v η => ?_
    have hsum_diff :
        (∑ u : V, c u * spin (Function.update η v true u)) -
        (∑ u : V, c u * spin (Function.update η v false u)) = 2 * c v := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single v]
      · simp [spin]; ring
      · intro u _ huv; simp [huv]
      · intro hv; exact absurd (Finset.mem_univ v) hv
    linarith [(abs_le.mp (hΦ v η)).1]
  have hinc_sub : ∀ (Φ : (V → Bool) → ℝ) (c : V → ℝ),
      (∀ v σ, |Φ (Function.update σ v true) - Φ (Function.update σ v false)| ≤ 2 * c v) →
      IsIncreasing' (fun σ => (∑ v : V, c v * spin (σ v)) - Φ σ) := by
    intro Φ c hΦ
    have hneg : ∀ v σ,
        |(-Φ) (Function.update σ v true) - (-Φ) (Function.update σ v false)| ≤ 2 * c v := by
      intro v σ
      have heq : (-Φ) (Function.update σ v true) - (-Φ) (Function.update σ v false) =
          -(Φ (Function.update σ v true) - Φ (Function.update σ v false)) := by
        simp [Pi.neg_apply]; ring
      rw [heq, abs_neg]; exact hΦ v σ
    simpa [sub_eq_add_neg] using hinc_add (-Φ) c hneg
  have h1 := fkg_gibbsCov_nonneg' J hJ h (hinc_add f a hf) (hinc_sub g b hg)
  have h2 := fkg_gibbsCov_nonneg' J hJ h (hinc_sub f a hf) (hinc_add g b hg)
  have h3 := fkg_gibbsCov_nonneg' J hJ h (hinc_add f a hf) (hinc_add g b hg)
  have h4 := fkg_gibbsCov_nonneg' J hJ h (hinc_sub f a hf) (hinc_sub g b hg)
  rw [gibbsCov_add_left', gibbsCov_sub_right', gibbsCov_sub_right'] at h1
  rw [gibbsCov_sub_left', gibbsCov_add_right', gibbsCov_add_right'] at h2
  rw [gibbsCov_add_left', gibbsCov_add_right', gibbsCov_add_right'] at h3
  rw [gibbsCov_sub_left', gibbsCov_sub_right', gibbsCov_sub_right'] at h4
  have habs : |gibbsCov J h f g| ≤ gibbsCov J h A B := by
    rw [abs_le]; constructor <;> linarith
  have hAB : gibbsCov J h A B =
      ∑ u : V, ∑ v : V, a u * b v * gibbsCov J h (fun σ => spin (σ u)) (fun σ => spin (σ v)) := by
    dsimp [A, B]
    rw [gibbsCov_sum_left']
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [gibbsCov_sum_right']
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [gibbsCov_const_mul_left', gibbsCov_const_mul_right']
    ring
  rwa [hAB] at habs

/-- Derivative of `gibbsMean J (g₀ + t • h) F` with respect to field parameter `t`. -/
theorem hasDerivAt_gibbsMean_field (J : V → V → ℝ) (g₀ h : V → ℝ)
    (F : (V → Bool) → ℝ) (t₀ : ℝ) :
    HasDerivAt (fun t => gibbsMean J (fun v => g₀ v + t * h v) F)
      (gibbsCov J (fun v => g₀ v + t₀ * h v) F (linearSpin h)) t₀ := by
  let gt : ℝ → V → ℝ := fun t v => g₀ v + t * h v
  have hinter : ∀ (t : ℝ) (σ : V → Bool),
      interaction J (gt t) σ = interaction J g₀ σ + t * linearSpin h σ := by
    intro t σ
    unfold interaction linearSpin
    dsimp only [gt]
    simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    ring
  have hw_deriv : ∀ σ : V → Bool,
      HasDerivAt (fun t => weight J (gt t) σ)
        (weight J (gt t₀) σ * linearSpin h σ) t₀ := by
    intro σ
    have hlin : HasDerivAt (fun t => interaction J g₀ σ + t * linearSpin h σ)
        (linearSpin h σ) t₀ := by
      simpa using ((hasDerivAt_id t₀).mul_const (linearSpin h σ)).const_add (interaction J g₀ σ)
    simpa only [weight, hinter] using hlin.exp
  have hnum : HasDerivAt (fun t => ∑ σ : V → Bool, weight J (gt t) σ * F σ)
      (∑ σ : V → Bool, weight J (gt t₀) σ * (F σ * linearSpin h σ)) t₀ := by
    have h1 := HasDerivAt.sum fun (σ : V → Bool) (_ : σ ∈ Finset.univ) =>
      (hw_deriv σ).mul_const (F σ)
    simpa only [Finset.sum_fn, mul_right_comm _ _ (F _), mul_assoc] using h1
  have hden : HasDerivAt (fun t => partitionFn J (gt t))
      (∑ σ : V → Bool, weight J (gt t₀) σ * linearSpin h σ) t₀ := by
    have h1 := HasDerivAt.sum fun (σ : V → Bool) (_ : σ ∈ Finset.univ) => hw_deriv σ
    simpa only [partitionFn, Finset.sum_fn] using h1
  have hZ_pos : 0 < partitionFn J (gt t₀) := partitionFn_pos J (gt t₀)
  refine (hnum.div hden hZ_pos.ne').congr_deriv ?_
  unfold gibbsCov gibbsMean
  dsimp only [gt] at hZ_pos ⊢
  field_simp [hZ_pos.ne']

/-- **GHS covariance monotonicity (`GHS.third_cumulant_nonpos` integrated):**
For nonnegative couplings `J` and nonnegative magnetic fields `0 ≤ g₀ ≤ g₁`, raising the magnetic
field from `g₀` to `g₁` does not increase any two-spin covariance `Cov(σ_x, σ_y)`. -/
theorem ghs_cov_anti_of_nonneg_field (J : V → V → ℝ) (hJ : ∀ u v, 0 ≤ J u v)
    {g₀ g₁ : V → ℝ} (hg₀ : ∀ v, 0 ≤ g₀ v) (hle : ∀ v, g₀ v ≤ g₁ v) (x y : V) :
    gibbsCov J g₁ (fun σ => spin (σ x)) (fun σ => spin (σ y)) ≤
      gibbsCov J g₀ (fun σ => spin (σ x)) (fun σ => spin (σ y)) := by
  let h : V → ℝ := fun v => g₁ v - g₀ v
  have hh_nn : ∀ v, 0 ≤ h v := fun v => sub_nonneg.mpr (hle v)
  let gt : ℝ → V → ℝ := fun t v => g₀ v + t * h v
  let Φ : ℝ → ℝ := fun t => gibbsCov J (gt t) (fun σ => spin (σ x)) (fun σ => spin (σ y))
  have hderiv : ∀ t : ℝ, HasDerivAt Φ
      (∑ z : V, h z *
        (gibbsMean J (gt t) (fun σ => spin (σ x) * spin (σ y) * spin (σ z))
          - gibbsMean J (gt t) (fun σ => spin (σ x) * spin (σ y)) * spinMean J (gt t) z
          - gibbsMean J (gt t) (fun σ => spin (σ x) * spin (σ z)) * spinMean J (gt t) y
          - gibbsMean J (gt t) (fun σ => spin (σ y) * spin (σ z)) * spinMean J (gt t) x
          + 2 * spinMean J (gt t) x * spinMean J (gt t) y * spinMean J (gt t) z)) t := by
    intro t
    have hd_xy := hasDerivAt_gibbsMean_field J g₀ h (fun σ => spin (σ x) * spin (σ y)) t
    have hd_x := hasDerivAt_gibbsMean_field J g₀ h (fun σ => spin (σ x)) t
    have hd_y := hasDerivAt_gibbsMean_field J g₀ h (fun σ => spin (σ y)) t
    refine (hd_xy.sub (hd_x.mul hd_y)).congr_deriv ?_
    change gibbsCov J (gt t) (fun σ => spin (σ x) * spin (σ y)) (linearSpin h) -
        (gibbsCov J (gt t) (fun σ => spin (σ x)) (linearSpin h) * spinMean J (gt t) y +
         spinMean J (gt t) x * gibbsCov J (gt t) (fun σ => spin (σ y)) (linearSpin h)) = _
    unfold linearSpin
    rw [gibbsCov_sum_right', gibbsCov_sum_right', gibbsCov_sum_right',
      Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [gibbsCov_const_mul_right', gibbsCov_const_mul_right', gibbsCov_const_mul_right']
    unfold gibbsCov spinMean
    ring
  have hanti : AntitoneOn Φ (Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    have ht_mem : t ∈ Icc 0 1 := interior_subset ht
    rw [(hderiv t).deriv]
    refine Finset.sum_nonpos fun z _ =>
      mul_nonpos_of_nonneg_of_nonpos (hh_nn z) ?_
    exact GHS.third_cumulant_nonpos J hJ (gt t)
      (fun v => add_nonneg (hg₀ v) (mul_nonneg ht_mem.1 (hh_nn v))) x y z
  have h01 : Φ 1 ≤ Φ 0 := hanti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hg1 : gt 1 = g₁ := by funext v; dsimp [gt, h]; ring
  have hg0 : gt 0 = g₀ := by funext v; dsimp [gt]; ring
  dsimp only [Φ] at h01
  rwa [hg1, hg0] at h01

/-- Raising a nonnegative field `g₀` by `h ≥ 0` increases `spinMean J · o` by at most
`∑_y h_y Cov_{J, g₀}(σ_o, σ_y)` (by `ghs_cov_anti_of_nonneg_field`). -/
theorem spinMean_add_le_of_nonneg_field (J : V → V → ℝ) (hJ : ∀ u v, 0 ≤ J u v)
    {g₀ h : V → ℝ} (hg₀ : ∀ v, 0 ≤ g₀ v) (hh : ∀ v, 0 ≤ h v) (o : V) :
    spinMean J (fun v => g₀ v + h v) o ≤
      spinMean J g₀ o +
        ∑ y : V, h y * gibbsCov J g₀ (fun σ => spin (σ o)) (fun σ => spin (σ y)) := by
  let C₀ : ℝ := ∑ y : V, h y * gibbsCov J g₀ (fun σ => spin (σ o)) (fun σ => spin (σ y))
  let Φ : ℝ → ℝ := fun t => spinMean J (fun v => g₀ v + t * h v) o - t * C₀
  have hderiv : ∀ t : ℝ, HasDerivAt Φ
      (gibbsCov J (fun v => g₀ v + t * h v) (fun σ => spin (σ o)) (linearSpin h) - C₀) t := by
    intro t
    exact (hasDerivAt_gibbsMean_field J g₀ h (fun σ => spin (σ o)) t).sub
      (by simpa using (hasDerivAt_id t).mul_const C₀)
  have hanti : AntitoneOn Φ (Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    have ht_mem : t ∈ Icc 0 1 := interior_subset ht
    rw [(hderiv t).deriv]
    have hcov_le : gibbsCov J (fun v => g₀ v + t * h v) (fun σ => spin (σ o)) (linearSpin h) ≤ C₀ := by
      unfold linearSpin
      rw [gibbsCov_sum_right']
      refine Finset.sum_le_sum fun y _ => ?_
      rw [gibbsCov_const_mul_right']
      exact mul_le_mul_of_nonneg_left
        (ghs_cov_anti_of_nonneg_field J hJ hg₀
          (fun v => le_add_of_nonneg_right (mul_nonneg ht_mem.1 (hh v))) o y)
        (hh y)
    linarith
  have h01 : Φ 1 ≤ Φ 0 := hanti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  dsimp only [Φ] at h01
  simp only [one_mul, zero_mul, add_zero, sub_zero] at h01
  linarith

/-- **Ding–Song–Sun Corollary 1.3** (`dingSongSunComparison` + `ghs_cov_anti_of_nonneg_field`):
for ANY arbitrary field `g : W → ℝ` and any `h ≥ 0` on a finite ferromagnetic model `(W, J)`,
adding `h` increases `spinMean J · o` by at least `0` and at most `∑_y h_y E_{J, 0}[σ_o σ_y]`. -/
theorem dss_cor_1_3_spinMean_diff {W : Type} [Fintype W] [DecidableEq W] (J : W → W → ℝ)
    (hJ_symm : ∀ u v, J u v = J v u) (hJ_diag : ∀ u, J u u = 0) (hJ0 : ∀ u v, 0 ≤ J u v)
    (g h : W → ℝ) (hh : ∀ v, 0 ≤ h v) (o : W) :
    0 ≤ spinMean J (fun v => g v + h v) o - spinMean J g o ∧
    spinMean J (fun v => g v + h v) o - spinMean J g o ≤
      ∑ y : W, h y * gibbsMean J (fun _ => 0) (fun σ => spin (σ o) * spin (σ y)) := by
  refine ⟨sub_nonneg.mpr (spinMean_mono J hJ0 (fun v => le_add_of_nonneg_right (hh v)) o), ?_⟩
  have hdss := dingSongSunComparison W J hJ_symm hJ_diag hJ0
    (fun v => g v + h v / 2) (fun v => h v / 2) (fun v => div_nonneg (hh v) zero_le_two) o
  have hplus : (fun v => (g v + h v / 2) + h v / 2) = fun v => g v + h v := by funext v; ring
  have hminus : (fun v => (g v + h v / 2) - h v / 2) = g := by funext v; ring
  rw [hplus, hminus, spinMean_neg] at hdss
  have hghs := spinMean_add_le_of_nonneg_field J hJ0 (g₀ := fun _ => 0)
    (h := fun v => h v / 2) (fun _ => le_rfl) (fun v => div_nonneg (hh v) zero_le_two) o
  have h0add : (fun v => (0 : ℝ) + h v / 2) = fun v => h v / 2 := by funext v; ring
  rw [h0add, spinMean_zero_field, zero_add] at hghs
  have hcov0 : ∀ y : W,
      gibbsCov J (fun _ => 0) (fun σ => spin (σ o)) (fun σ => spin (σ y)) =
      gibbsMean J (fun _ => 0) (fun σ => spin (σ o) * spin (σ y)) := by
    intro y
    unfold gibbsCov
    change _ - spinMean J (fun _ => 0) o * spinMean J (fun _ => 0) y = _
    rw [spinMean_zero_field, zero_mul, sub_zero]
  simp_rw [hcov0] at hghs
  calc spinMean J (fun v => g v + h v) o - spinMean J g o
      ≤ 2 * spinMean J (fun v => h v / 2) o := by linarith
    _ ≤ 2 * ∑ y : W, (h y / 2) * gibbsMean J (fun _ => 0) (fun σ => spin (σ o) * spin (σ y)) :=
        mul_le_mul_of_nonneg_left hghs zero_le_two
    _ = ∑ y : W, h y * gibbsMean J (fun _ => 0) (fun σ => spin (σ o) * spin (σ y)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring

/-- **Positive-tilt cumulant bound (version 3 eq. `(B.11)` finite-volume core):**
for `J ≥ 0`, `g₀ ≥ 0`, `φ ≥ 0`, and `u ≥ 0`,
`log E_{J, g₀}[exp (u * linearSpin φ)] ≤ u * E_{J, g₀}[linearSpin φ] + (1 / 2) * u^2 * Var_{J, g₀}(linearSpin φ)`. -/
theorem log_gibbsMean_exp_le_of_nonneg_field (J : V → V → ℝ) (hJ : ∀ u v, 0 ≤ J u v)
    {g₀ φ : V → ℝ} (hg₀ : ∀ v, 0 ≤ g₀ v) (hφ : ∀ v, 0 ≤ φ v) {u : ℝ} (hu : 0 ≤ u) :
    Real.log (gibbsMean J g₀ (fun σ => Real.exp (u * linearSpin φ σ))) ≤
      u * gibbsMean J g₀ (linearSpin φ) +
        (1 / 2 : ℝ) * u ^ 2 * gibbsCov J g₀ (linearSpin φ) (linearSpin φ) := by
  let M : ℝ → ℝ := fun b => gibbsMean J g₀ (fun σ => Real.exp (b * linearSpin φ σ))
  have hM_pos : ∀ b : ℝ, 0 < M b := fun b =>
    div_pos (Finset.sum_pos (fun σ _ => mul_pos (weight_pos J g₀ σ) (Real.exp_pos _))
      Finset.univ_nonempty) (partitionFn_pos J g₀)
  let m : ℝ → ℝ := fun b => gibbsMean J (fun v => g₀ v + b * φ v) (linearSpin φ)
  have hweight_b : ∀ (b : ℝ) (σ : V → Bool),
      weight J (fun v => g₀ v + b * φ v) σ =
        weight J g₀ σ * Real.exp (b * linearSpin φ σ) := by
    intro b σ
    rw [weight, weight, ← Real.exp_add]
    congr 1
    simp only [interaction, linearSpin, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    ring
  have hM_deriv : ∀ b : ℝ, HasDerivAt M (M b * m b) b := by
    intro b
    have hsum : HasDerivAt
        (fun x => ∑ σ : V → Bool, weight J g₀ σ * Real.exp (x * linearSpin φ σ))
        (∑ σ : V → Bool, weight J g₀ σ * (Real.exp (b * linearSpin φ σ) * linearSpin φ σ)) b := by
      refine HasDerivAt.fun_sum fun (σ : V → Bool) (_ : σ ∈ Finset.univ) => ?_
      have h1 : HasDerivAt (fun x : ℝ => Real.exp (x * linearSpin φ σ))
          (Real.exp (b * linearSpin φ σ) * (1 * linearSpin φ σ)) b :=
        ((hasDerivAt_id b).mul_const (linearSpin φ σ)).exp
      convert h1.const_mul (weight J g₀ σ) using 1
      ring
    refine (hsum.div_const (partitionFn J g₀)).congr_deriv ?_
    have hZ_b : partitionFn J (fun v => g₀ v + b * φ v) =
        ∑ σ : V → Bool, weight J g₀ σ * Real.exp (b * linearSpin φ σ) := by
      unfold partitionFn
      exact Finset.sum_congr rfl fun σ _ => hweight_b b σ
    have hZ0_ne : partitionFn J g₀ ≠ 0 := (partitionFn_pos J g₀).ne'
    have hZb_ne : partitionFn J (fun v => g₀ v + b * φ v) ≠ 0 :=
      (partitionFn_pos J (fun v => g₀ v + b * φ v)).ne'
    dsimp only [M, m]
    unfold gibbsMean
    simp_rw [hweight_b b, mul_assoc]
    rw [← hZ_b]
    field_simp [hZ0_ne, hZb_ne]
  let V₀ : ℝ := gibbsCov J g₀ (linearSpin φ) (linearSpin φ)
  have hm_le : ∀ b : ℝ, 0 ≤ b → m b ≤ m 0 + b * V₀ := by
    intro b hb
    let ψ : ℝ → ℝ := fun t => m t - t * V₀
    have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ
        (gibbsCov J (fun v => g₀ v + t * φ v) (linearSpin φ) (linearSpin φ) - V₀) t := by
      intro t
      exact (hasDerivAt_gibbsMean_field J g₀ φ (linearSpin φ) t).sub
        (by simpa using (hasDerivAt_id t).mul_const V₀)
    have hanti : AntitoneOn ψ (Icc 0 b) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 b)
        (fun t _ => (hψ_deriv t).continuousAt.continuousWithinAt)
        (fun t _ => (hψ_deriv t).differentiableAt.differentiableWithinAt) fun t ht => ?_
      have ht_mem : t ∈ Icc 0 b := interior_subset ht
      rw [(hψ_deriv t).deriv]
      have hvar_le : gibbsCov J (fun v => g₀ v + t * φ v) (linearSpin φ) (linearSpin φ) ≤ V₀ := by
        dsimp only [V₀]
        unfold linearSpin
        rw [gibbsCov_sum_left', gibbsCov_sum_left']
        refine Finset.sum_le_sum fun x _ => ?_
        rw [gibbsCov_sum_right', gibbsCov_sum_right']
        refine Finset.sum_le_sum fun y _ => ?_
        rw [gibbsCov_const_mul_left', gibbsCov_const_mul_right',
          gibbsCov_const_mul_left', gibbsCov_const_mul_right']
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (ghs_cov_anti_of_nonneg_field J hJ hg₀
              (fun v => le_add_of_nonneg_right (mul_nonneg ht_mem.1 (hφ v))) x y)
            (hφ y))
          (hφ x)
      linarith
    have h0b : ψ b ≤ ψ 0 := hanti ⟨le_rfl, hb⟩ ⟨hb, le_rfl⟩ hb
    dsimp only [ψ] at h0b
    linarith
  let Ψ : ℝ → ℝ := fun b => Real.log (M b) - (b * m 0 + (1 / 2 : ℝ) * b ^ 2 * V₀)
  have hΨ_deriv : ∀ b : ℝ, HasDerivAt Ψ (m b - (m 0 + b * V₀)) b := by
    intro b
    have hlog : HasDerivAt (fun x => Real.log (M x)) (m b) b := by
      refine ((hM_deriv b).log (hM_pos b).ne').congr_deriv ?_
      exact mul_div_cancel_left₀ (m b) (hM_pos b).ne'
    have hpoly : HasDerivAt (fun x => x * m 0 + (1 / 2 : ℝ) * x ^ 2 * V₀) (m 0 + b * V₀) b := by
      have h1 : HasDerivAt (fun x : ℝ => x * m 0) (m 0) b := by
        simpa using (hasDerivAt_id b).mul_const (m 0)
      have h2 : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * x ^ 2 * V₀) (b * V₀) b := by
        have hsq : HasDerivAt (fun x : ℝ => x * x) (1 * b + b * 1) b :=
          (hasDerivAt_id b).mul (hasDerivAt_id b)
        convert (hsq.const_mul (1 / 2 : ℝ)).mul_const V₀ using 1
        · funext x; ring
        · ring
      exact h1.add h2
    exact hlog.sub hpoly
  have hΨ_anti : AntitoneOn Ψ (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun b _ => (hΨ_deriv b).continuousAt.continuousWithinAt)
      (fun b _ => (hΨ_deriv b).differentiableAt.differentiableWithinAt) fun b hb => ?_
    rw [interior_Ici] at hb
    rw [(hΨ_deriv b).deriv]
    linarith [hm_le b hb.le]
  have h0u : Ψ u ≤ Ψ 0 := hΨ_anti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hu) hu
  have hM0 : M 0 = 1 := by simp [M, gibbsMean_const]
  have hm0 : m 0 = gibbsMean J g₀ (linearSpin φ) := by
    dsimp [m]; congr 1; funext v; simp
  dsimp only [Ψ] at h0u
  rw [hM0, Real.log_one, hm0] at h0u
  norm_num at h0u
  linarith

end FiniteCorrelationHelpers

/-! ### 2.2. Near-Critical Interval Transfer and Scale Comparability -/

theorem criticalCoupling_nonneg' : 0 ≤ criticalCoupling :=
  Real.sInf_nonneg fun _ h => h.1

theorem coupling_nonneg' {β : ℝ} (hβ : 0 ≤ β) (u v : Site) : 0 ≤ coupling β u v := by
  unfold coupling; split_ifs <;> linarith

theorem coupling_symm' (β : ℝ) (u v : Site) : coupling β u v = coupling β v u := by
  have hadj : Adjacent u v ↔ Adjacent v u := by simp only [Adjacent, abs_sub_comm]
  simp only [coupling, hadj]

theorem coupling_self' (β : ℝ) (u : Site) : coupling β u u = 0 := by
  rw [coupling, ite_eq_right_iff]
  intro h; change ∑ i : Fin 3, |u i - u i| = 1 at h; simp at h

theorem boundaryField_one_nonneg' {β : ℝ} (hβ : 0 ≤ β) (Λ : Finset Site) (v : Site) :
    0 ≤ boundaryField β Λ (fun _ => 1) v := by
  unfold boundaryField
  exact mul_nonneg hβ (Finset.sum_nonneg fun _ _ => zero_le_one)

/-- Any property `P` holding eventually in `𝓝[>] criticalCoupling` holds simultaneously at `β`
and at EVERY `β' ∈ [β - δ' * (β - criticalCoupling), β]` whenever `δ' ≤ 1 / 2`. -/
theorem eventually_interval_of_nhdsWithin {P : ℝ → Prop}
    (hP : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, P β) :
    ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
      P β ∧
      ∀ (δ' : ℝ), δ' ≤ 1 / 2 →
        ∀ β' ∈ Icc (β - δ' * (β - criticalCoupling)) β,
          criticalCoupling < β' ∧ P β' := by
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hP ⊢
  obtain ⟨ε₀, hε₀, hball⟩ := hP
  refine ⟨ε₀, hε₀, fun β hdist hβ_gt => ?_⟩
  have hβ_gt' : criticalCoupling < β := hβ_gt
  refine ⟨hball hdist hβ_gt, fun δ' hδ' β' hβ'_mem => ?_⟩
  have ht : 0 < β - criticalCoupling := sub_pos.mpr hβ_gt'
  have hβ'_gt : criticalCoupling < β' := by nlinarith [hβ'_mem.1]
  have hdist' : dist β' criticalCoupling < ε₀ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hβ'_gt)]
    rw [Real.dist_eq, abs_of_pos ht] at hdist
    linarith [hβ'_mem.2]
  exact ⟨hβ'_gt, hball hdist' hβ'_gt⟩

theorem continuous_spin_at (x : Site) :
    Continuous (fun σ : Site → Bool => spin (σ x)) :=
  (continuous_of_discreteTopology (f := spin)).comp (continuous_apply x)

theorem continuous_spin_pair (x y : Site) :
    Continuous (fun σ : Site → Bool => spin (σ x) * spin (σ y)) :=
  (continuous_spin_at x).mul (continuous_spin_at y)

theorem integral_boxLaw_eq_boxExpect' (β : ℝ) (Λ : Finset Site) (g : Site → ℝ)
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

theorem integral_plusBoxLaw_eq_plusBoxExpect' (β : ℝ) (Λ : Finset Site)
    (G : (Site → Bool) → ℝ) :
    (∫ σ, G σ ∂(plusBoxLaw β Λ 0 : Measure (Site → Bool))) = plusBoxExpect β Λ G := by
  unfold plusBoxLaw plusBoxExpect
  have hg : (fun v : Site => (0 : Site → ℝ) v + boundaryField β Λ (fun _ => 1) v) =
      boundaryField β Λ (fun _ => 1) := by
    funext v; simp
  rw [hg]
  exact integral_boxLaw_eq_boxExpect' β Λ (boundaryField β Λ (fun _ => 1)) G

theorem boxExpect_zero_pair_mono_subset {β : ℝ} (hβ : 0 ≤ β) {Λ₁ Λ₂ : Finset Site}
    (hsub : Λ₁ ⊆ Λ₂) {x y : Site} (hx : x ∈ Λ₁) (hy : y ∈ Λ₁) :
    boxExpect β Λ₁ 0 (fun σ => spin (σ x) * spin (σ y)) ≤
      boxExpect β Λ₂ 0 (fun σ => spin (σ x) * spin (σ y)) := by
  let p : Λ₂ → Prop := fun u => u.1 ∈ Λ₁
  let J₀ : Λ₂ → Λ₂ → ℝ := fun u v => if p u ∧ p v then coupling β u.1 v.1 else 0
  have hJ₀_symm : ∀ u v : Λ₂, J₀ u v = J₀ v u := by
    intro u v
    by_cases hp : p u ∧ p v
    · simp [J₀, hp.1, hp.2, coupling_symm']
    · have hp' : ¬ (p v ∧ p u) := fun h => hp h.symm
      simp [J₀, hp, hp']
  have hJ₀_nn : ∀ u v : Λ₂, 0 ≤ J₀ u v := by
    intro u v; dsimp [J₀]; split_ifs
    · exact coupling_nonneg' hβ u.1 v.1
    · exact le_rfl
  have hJ₀_le : ∀ u v : Λ₂, J₀ u v ≤ coupling β u.1 v.1 := by
    intro u v; dsimp [J₀]; split_ifs
    · exact le_rfl
    · exact coupling_nonneg' hβ u.1 v.1
  let e_sub : Λ₁ ≃ {u : Λ₂ // p u} :=
    { toFun := fun u => ⟨⟨u.1, hsub u.2⟩, u.2⟩
      invFun := fun u => ⟨u.1.1, u.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hind0 : ∀ η : {u : Λ₂ // ¬ p u} → Bool,
      inducedField p J₀ (fun _ => 0) η = fun _ => 0 := by
    intro η; funext u
    unfold inducedField
    rw [zero_add]
    refine Finset.sum_eq_zero fun w _ => ?_
    have hnw : ¬ p w.1 := w.2
    simp [J₀, hnw]
  have heq : boxExpect β Λ₁ 0 (fun σ => spin (σ x) * spin (σ y)) =
      gibbsMean J₀ (fun _ => 0)
        (spinProd (Pi.single (⟨x, hsub hx⟩ : Λ₂) 1 + Pi.single (⟨y, hsub hy⟩ : Λ₂) 1)) := by
    let F_in : ({u : Λ₂ // p u} → Bool) → ℝ :=
      fun ξ => spin (ξ ⟨⟨x, hsub hx⟩, hx⟩) * spin (ξ ⟨⟨y, hsub hy⟩, hy⟩)
    let c₀ := gibbsMean (fun u v : {u : Λ₂ // p u} => J₀ u.1 v.1) (fun _ => 0) F_in
    have hrel := gibbsMean_relabel e_sub
      (fun u v : Λ₁ => coupling β u.1 v.1)
      (fun u v : {u : Λ₂ // p u} => J₀ u.1 v.1)
      (fun _ : Λ₁ => 0) (fun _ : {u : Λ₂ // p u} => 0)
      (fun u v => by simp [e_sub, J₀, p, u.2, v.2])
      (fun _ => rfl) F_in
    have h1 : boxExpect β Λ₁ 0 (fun σ => spin (σ x) * spin (σ y)) = c₀ := by
      dsimp [c₀]; rw [← hrel]
      unfold boxExpect
      congr 1
      funext σ; simp [F_in, e_sub, extend, hx, hy]
    have h2 : gibbsMean J₀ (fun _ => 0) (fun σ => F_in fun v => σ v.1) = c₀ := by
      apply le_antisymm
      · exact gibbsMean_le_of_conditional p J₀ hJ₀_symm (fun _ => 0) F_in c₀
          (fun η => by rw [hind0 η])
      · exact le_gibbsMean_of_conditional p J₀ hJ₀_symm (fun _ => 0) F_in c₀
          (fun η => by rw [hind0 η])
    have h3 : gibbsMean J₀ (fun _ => 0) (fun σ => F_in fun v => σ v.1) =
        gibbsMean J₀ (fun _ => 0)
          (spinProd (Pi.single (⟨x, hsub hx⟩ : Λ₂) 1 + Pi.single (⟨y, hsub hy⟩ : Λ₂) 1)) := by
      congr 1; funext σ
      simp [F_in, spinProd_add, spinProd_single]
    rw [h1, ← h2, h3]
  have hrew₂ : boxExpect β Λ₂ 0 (fun σ => spin (σ x) * spin (σ y)) =
      gibbsMean (fun u v : Λ₂ => coupling β u.1 v.1) (fun _ => 0)
        (spinProd (Pi.single (⟨x, hsub hx⟩ : Λ₂) 1 + Pi.single (⟨y, hsub hy⟩ : Λ₂) 1)) := by
    unfold boxExpect
    congr 1
    funext σ; simp [extend, hsub hx, hsub hy, spinProd_add, spinProd_single]
  rw [heq, hrew₂]
  exact gibbsMean_spinProd_mono J₀ _ hJ₀_nn hJ₀_le (fun _ => 0) (fun _ => 0)
    (fun _ => le_rfl) (fun _ => le_rfl) _

theorem boxExpect_zero_pair_le_stateCorr {β : ℝ} (hβ : 0 ≤ β)
    (hlim : Tendsto (fun n : ℕ => boxLaw β (cube n) 0) atTop (𝓝 (fieldState β 0)))
    {Λ : Finset Site} {x y : Site} (hx : x ∈ Λ) (hy : y ∈ Λ) :
    boxExpect β Λ 0 (fun σ => spin (σ x) * spin (σ y)) ≤ stateCorr β 2 ![x, y] := by
  let F : (Site → Bool) → ℝ := fun σ => ∏ i : Fin 2, spin (σ (![x, y] i))
  have hF_cont : Continuous F := by
    have heq : F = fun σ => spin (σ x) * spin (σ y) := by
      funext σ; simp [F, Fin.prod_univ_two]
    rw [heq]; exact continuous_spin_pair x y
  have hF_bnd : ∀ σ : Site → Bool, |F σ| ≤ 1 := fun σ => by
    have : |spin (σ x) * spin (σ y)| = 1 := by
      rw [abs_mul]; cases σ x <;> cases σ y <;> norm_num [spin]
    simpa [F, Fin.prod_univ_two] using this.le
  have ht : Tendsto (fun n : ℕ => boxExpect β (cube n) 0 F) atTop
      (𝓝 (∫ σ, F σ ∂(fieldState β 0 : Measure (Site → Bool)))) := by
    simpa [integral_boxLaw_eq_boxExpect'] using
      tendsto_integral_of_bounded hlim hF_cont hF_bnd
  unfold stateCorr
  rw [ht.limUnder_eq]
  refine ge_of_tendsto ht ?_
  filter_upwards [eventually_ge_atTop (Λ.sup supNorm)] with n hn
  have hsub : Λ ⊆ cube n := by
    intro z hz
    simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc]
    intro i
    have h1 : (z i).natAbs ≤ supNorm z :=
      Finset.le_sup (f := fun j : Fin 3 => (z j).natAbs) (Finset.mem_univ i)
    have h2 : supNorm z ≤ n := (Finset.le_sup (f := supNorm) hz).trans hn
    omega
  have heqF : ∀ S : Finset Site,
      boxExpect β S 0 F = boxExpect β S 0 (fun σ => spin (σ x) * spin (σ y)) := by
    intro S; congr 1; funext σ; simp [F, Fin.prod_univ_two]
  rw [heqF]
  exact boxExpect_zero_pair_mono_subset hβ hsub hx hy

theorem boxExpect_zero_pair_mono_beta {β₁ β₂ : ℝ}
    (hβ₁ : 0 ≤ β₁) (h₁₂ : β₁ ≤ β₂)
    (Λ : Finset Site) {x y : Site} (hx : x ∈ Λ) (hy : y ∈ Λ) :
    boxExpect β₁ Λ 0 (fun σ => spin (σ x) * spin (σ y)) ≤
    boxExpect β₂ Λ 0 (fun σ => spin (σ x) * spin (σ y)) := by
  have hrew : ∀ (β : ℝ),
      boxExpect β Λ 0 (fun σ => spin (σ x) * spin (σ y)) =
      gibbsMean (fun u v : Λ => coupling β u.1 v.1) (fun _ => 0)
        (spinProd (Pi.single (⟨x, hx⟩ : Λ) 1 + Pi.single (⟨y, hy⟩ : Λ) 1)) := by
    intro β
    unfold boxExpect
    congr 1; funext σ
    simp [extend, hx, hy, spinProd_add, spinProd_single]
  rw [hrew β₁, hrew β₂]
  exact gibbsMean_spinProd_mono
    (fun u v : Λ => coupling β₁ u.1 v.1)
    (fun u v : Λ => coupling β₂ u.1 v.1)
    (fun u v => coupling_nonneg' hβ₁ u.1 v.1)
    (fun u v => by unfold coupling; split_ifs <;> linarith)
    (fun _ => 0) (fun _ => 0) (fun _ => le_rfl) (fun _ => le_rfl) _

theorem stateCorr_pair_mono {β₁ β₂ : ℝ}
    (hβ₁ : 0 ≤ β₁) (h₁₂ : β₁ ≤ β₂)
    (hlim₁ : Tendsto (fun n : ℕ => boxLaw β₁ (cube n) 0) atTop (𝓝 (fieldState β₁ 0)))
    (hlim₂ : Tendsto (fun n : ℕ => boxLaw β₂ (cube n) 0) atTop (𝓝 (fieldState β₂ 0)))
    (x y : Site) :
    stateCorr β₁ 2 ![x, y] ≤ stateCorr β₂ 2 ![x, y] := by
  let F : (Site → Bool) → ℝ := fun σ => ∏ i : Fin 2, spin (σ (![x, y] i))
  have hF_cont : Continuous F := by
    have heq : F = fun σ => spin (σ x) * spin (σ y) := by
      funext σ; simp [F, Fin.prod_univ_two]
    rw [heq]; exact continuous_spin_pair x y
  have hF_bnd : ∀ σ : Site → Bool, |F σ| ≤ 1 := fun σ => by
    have : |spin (σ x) * spin (σ y)| = 1 := by
      rw [abs_mul]; cases σ x <;> cases σ y <;> norm_num [spin]
    simpa [F, Fin.prod_univ_two] using this.le
  have ht₁ : Tendsto (fun n : ℕ => boxExpect β₁ (cube n) 0 F) atTop
      (𝓝 (∫ σ, F σ ∂(fieldState β₁ 0 : Measure (Site → Bool)))) := by
    simpa [integral_boxLaw_eq_boxExpect'] using
      tendsto_integral_of_bounded hlim₁ hF_cont hF_bnd
  have ht₂ : Tendsto (fun n : ℕ => boxExpect β₂ (cube n) 0 F) atTop
      (𝓝 (∫ σ, F σ ∂(fieldState β₂ 0 : Measure (Site → Bool)))) := by
    simpa [integral_boxLaw_eq_boxExpect'] using
      tendsto_integral_of_bounded hlim₂ hF_cont hF_bnd
  unfold stateCorr
  rw [ht₁.limUnder_eq, ht₂.limUnder_eq]
  refine le_of_tendsto_of_tendsto ht₁ ht₂ ?_
  filter_upwards [eventually_ge_atTop (max (supNorm x) (supNorm y))] with n hn
  have hx : x ∈ cube n := by
    simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc]
    intro i
    have h1 : (x i).natAbs ≤ supNorm x :=
      Finset.le_sup (f := fun j : Fin 3 => (x j).natAbs) (Finset.mem_univ i)
    have h2 : supNorm x ≤ n := (le_max_left _ _).trans hn
    omega
  have hy : y ∈ cube n := by
    simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc]
    intro i
    have h1 : (y i).natAbs ≤ supNorm y :=
      Finset.le_sup (f := fun j : Fin 3 => (y j).natAbs) (Finset.mem_univ i)
    have h2 : supNorm y ≤ n := (le_max_right _ _).trans hn
    omega
  have heqF : ∀ β : ℝ,
      boxExpect β (cube n) 0 F = boxExpect β (cube n) 0 (fun σ => spin (σ x) * spin (σ y)) := by
    intro β; congr 1; funext σ; simp [F, Fin.prod_univ_two]
  rw [heqF β₁, heqF β₂]
  exact boxExpect_zero_pair_mono_beta hβ₁ h₁₂ (cube n) hx hy

theorem firstExcessScale_anti {β' β δ : ℝ}
    (hβ' : 0 ≤ β') (hle : β' ≤ β)
    (hlim' : Tendsto (fun n : ℕ => boxLaw β' (cube n) 0) atTop (𝓝 (fieldState β' 0)))
    (hlim : Tendsto (fun n : ℕ => boxLaw β (cube n) 0) atTop (𝓝 (fieldState β 0)))
    (hpos' : 1 ≤ firstExcessScale β' δ) :
    firstExcessScale β δ ≤ firstExcessScale β' δ := by
  unfold firstExcessScale at hpos' ⊢
  set S' : Set ℕ := {r : ℕ | 1 ≤ r ∧ ∃ x : Site, supNorm x = r ∧
    δ * criticalA r ≤ stateCorr β' 2 ![0, x] - criticalPair 0 x}
  set S : Set ℕ := {r : ℕ | 1 ≤ r ∧ ∃ x : Site, supNorm x = r ∧
    δ * criticalA r ≤ stateCorr β 2 ![0, x] - criticalPair 0 x}
  have hne' : S'.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hemp
    rw [hemp, Nat.sInf_empty] at hpos'
    omega
  have hsub : S' ⊆ S := by
    rintro r ⟨hr1, x, hxr, hδr⟩
    refine ⟨hr1, x, hxr, hδr.trans ?_⟩
    exact sub_le_sub_right (stateCorr_pair_mono hβ' hle hlim' hlim 0 x) _
  exact csInf_le_csInf (OrderBot.bddBelow S) hne' hsub

theorem stateCorr_pair_diag (β : ℝ) (x : Site) : stateCorr β 2 ![x, x] = 1 := by
  unfold stateCorr
  have hconst : (fun n : ℕ => boxExpect β (cube n) 0 fun σ => ∏ i : Fin 2, spin (σ (![x, x] i))) =
      fun _ : ℕ => (1 : ℝ) := by
    funext n
    unfold boxExpect
    have h1 : (fun σ : cube n → Bool => ∏ i : Fin 2, spin (extend (cube n) σ (![x, x] i))) =
        fun _ => (1 : ℝ) := by
      funext σ
      rw [Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      cases extend (cube n) σ x <;> norm_num [spin]
    rw [h1, gibbsMean_const]
  rw [hconst]
  exact tendsto_const_nhds.limUnder_eq

theorem criticalPair_diag (x : Site) : criticalPair x x = 1 :=
  stateCorr_pair_diag criticalCoupling x

theorem exists_criticalPair_le {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ) :
    ∃ C_crit : ℝ, 1 ≤ C_crit ∧ ∀ x y : Site, x ≠ y →
      criticalPair x y ≤ C_crit * criticalA (supDist x y) := by
  obtain ⟨_, C_p, _, hCp, hp_ev⟩ := h.upstream.pair_near_critical
  refine ⟨max 1 C_p, le_max_left _ _, fun x y hxy => ?_⟩
  have hev := hp_ev.and (h.upstream.free_state_exists.and
    (h.upstream.pair_eq_free.and (h.upstream.plus_trans_inv.and
      ((h.upstream.firstExcess_atTop.eventually_ge_atTop (supDist x y : ℝ)).and
        self_mem_nhdsWithin))))
  obtain ⟨β, hpair, hfree, heq_free, htrans, hN_ge, hβ_gt⟩ := hev.exists
  have hβ_lt : criticalCoupling < β := hβ_gt
  have hmono := stateCorr_pair_mono criticalCoupling_nonneg' hβ_lt.le
    h.critical.critical_state_exists hfree x y
  have h1 : criticalPair x y ≤ plusPair β x y := by
    unfold criticalPair criticalCorr
    exact hmono.trans_eq (heq_free x y).symm
  have h2 : plusPair β x y = plusPair β 0 (y - x) := by
    have ht := (htrans x y (-x)).1
    simpa [add_neg_cancel, sub_eq_add_neg] using ht.symm
  have hne0 : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
  have hsup_eq : supNorm (y - x) = supDist x y := by
    unfold supDist supNorm
    congr 1; funext i
    have hneg : (y - x) i = -((x - y) i) := by simp [Pi.sub_apply]
    rw [hneg, Int.natAbs_neg]
  have hN_nat : supDist x y ≤ firstExcessScale β δ := by exact_mod_cast hN_ge
  have hmin : min (supNorm (y - x)) (firstExcessScale β δ) = supDist x y := by
    rw [hsup_eq]; exact min_eq_left hN_nat
  have h3 := (hpair (y - x) hne0).2
  rw [hmin] at h3
  have hA_pos := (h.critical.criticalA_pos (supDist x y)).le
  calc criticalPair x y
      ≤ plusPair β 0 (y - x) := h1.trans_eq h2
    _ ≤ C_p * criticalA (supDist x y) := h3
    _ ≤ max 1 C_p * criticalA (supDist x y) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hA_pos

theorem scale_ratio_comparability {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ)
    (L : ℝ) (hL : 1 ≤ L) :
    ∃ (K_comp : ℝ), 1 ≤ K_comp ∧
      (∀ s s' : ℕ, 1 ≤ s → s ≤ s' → criticalA s' ≤ K_comp * criticalA s) ∧
      (∀ s s' : ℕ, 1 ≤ s → s ≤ s' → (s' : ℝ) ≤ L * (s : ℝ) →
        criticalA s ≤ K_comp * criticalA s' ∧
        bondNorm (s : ℝ) ≤ K_comp * bondNorm (s' : ℝ) ∧
        bondNorm (s' : ℝ) ≤ K_comp * bondNorm (s : ℝ) ∧
        energyResponse s ≤ K_comp * energyResponse s' ∧
        energyResponse s' ≤ K_comp * energyResponse s) := by
  have hΔ1 := h.critical.delta_gt
  have hΔ2 := h.critical.delta_lt
  obtain ⟨c_A, C_A, hc_A, hC_A, -, hA_pow⟩ := h.critical.critical_pair_bounds
    ((1 + 2 * Δ) / 2) ((2 * Δ + 3 / 2) / 2)
    (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨c_d, C_d, hc_d, hC_d, hd_pow⟩ := h.critical.bondNorm_ratio (1 / 2) (by norm_num)
  obtain ⟨c_W, C_W, hc_W, hC_W, hW_pow⟩ := h.critical.energyResponse_growth
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  let K : ℝ :=
    max 1 (max (1 / c_A) (max (C_A * L ^ ((2 * Δ + 3 / 2) / 2))
      (max ((1 / c_d) * L ^ (E + 1 / 2))
        (max C_d (max (1 / c_W) (C_W * L ^ (2.01 : ℝ)))))))
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK_cA : 1 / c_A ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hK_CA : C_A * L ^ ((2 * Δ + 3 / 2) / 2) ≤ K :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hK_cd : (1 / c_d) * L ^ (E + 1 / 2) ≤ K :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hK_Cd : C_d ≤ K :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))
  have hK_cW : 1 / c_W ≤ K :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))
  have hK_CW : C_W * L ^ (2.01 : ℝ) ≤ K :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))
  have hanti_A : ∀ s s' : ℕ, 1 ≤ s → s ≤ s' → criticalA s' ≤ K * criticalA s := by
    intro s s' hs hss'
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
    have hge1 : (1 : ℝ) ≤ (s' : ℝ) / (s : ℝ) := (one_le_div hs_pos).mpr (Nat.cast_le.mpr hss')
    have hp1 : (1 : ℝ) ≤ ((s' : ℝ) / (s : ℝ)) ^ ((1 + 2 * Δ) / 2) :=
      Real.one_le_rpow hge1 (by linarith)
    have h1 : c_A ≤ criticalA s / criticalA s' :=
      (le_mul_of_one_le_right hc_A.le hp1).trans (hA_pow s s' hs hss').1
    have hAs' := h.critical.criticalA_pos s'
    have hAs := h.critical.criticalA_pos s
    have h2 : criticalA s' ≤ (1 / c_A) * criticalA s := by
      have := (le_div_iff₀ hAs').mp h1
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hc_A]; linarith
    exact h2.trans (mul_le_mul_of_nonneg_right hK_cA hAs.le)
  refine ⟨K, hK1, hanti_A, fun s s' hs hss' hrat => ?_⟩
  have hs_ge1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hs_pos : (0 : ℝ) < (s : ℝ) := lt_of_lt_of_le zero_lt_one hs_ge1
  have hss'_real : (s : ℝ) ≤ (s' : ℝ) := Nat.cast_le.mpr hss'
  have hs'_ge1 : (1 : ℝ) ≤ (s' : ℝ) := hs_ge1.trans hss'_real
  have hge1 : (1 : ℝ) ≤ (s' : ℝ) / (s : ℝ) := (one_le_div hs_pos).mpr hss'_real
  have hleL : (s' : ℝ) / (s : ℝ) ≤ L := (div_le_iff₀ hs_pos).mpr hrat
  have hAs := h.critical.criticalA_pos s
  have hAs' := h.critical.criticalA_pos s'
  have hds := h.critical.bondNorm_pos (s : ℝ) hs_ge1
  have hds' := h.critical.bondNorm_pos (s' : ℝ) hs'_ge1
  have hWs : 0 < energyResponse s := by
    unfold energyResponse; exact mul_pos (pow_pos hs_pos 3) hds
  have hWs' : 0 < energyResponse s' := by
    unfold energyResponse; exact mul_pos (pow_pos (lt_of_lt_of_le zero_lt_one hs'_ge1) 3) hds'
  have hA_hi : criticalA s ≤ K * criticalA s' := by
    have hp_le : ((s' : ℝ) / (s : ℝ)) ^ ((2 * Δ + 3 / 2) / 2) ≤ L ^ ((2 * Δ + 3 / 2) / 2) :=
      Real.rpow_le_rpow (by positivity) hleL (by linarith)
    have h1 : criticalA s / criticalA s' ≤ C_A * L ^ ((2 * Δ + 3 / 2) / 2) :=
      (hA_pow s s' hs hss').2.trans (mul_le_mul_of_nonneg_left hp_le hC_A.le)
    exact ((div_le_iff₀ hAs').mp h1).trans (mul_le_mul_of_nonneg_right hK_CA hAs'.le)
  have hd_lo : bondNorm (s : ℝ) ≤ K * bondNorm (s' : ℝ) := by
    have hE_pos : 0 < E + 1 / 2 := by linarith [h.critical.energy_gt]
    have h1 := (hd_pow (s : ℝ) (s' : ℝ) hs_ge1 hss'_real).1
    have hp_ge : L ^ (-E - 1 / 2) ≤ ((s' : ℝ) / (s : ℝ)) ^ (-E - 1 / 2) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hleL (by linarith)
    have h2 : c_d * L ^ (-E - 1 / 2) ≤ bondNorm (s' : ℝ) / bondNorm (s : ℝ) :=
      (mul_le_mul_of_nonneg_left hp_ge hc_d.le).trans h1
    have h3 : (c_d * L ^ (-E - 1 / 2)) * bondNorm (s : ℝ) ≤ bondNorm (s' : ℝ) :=
      (le_div_iff₀ hds).mp h2
    have hinv_eq : 1 / (c_d * L ^ (-E - 1 / 2)) = (1 / c_d) * L ^ (E + 1 / 2) := by
      have : L ^ (-E - 1 / 2) = (L ^ (E + 1 / 2))⁻¹ := by
        rw [show -E - 1 / 2 = -(E + 1 / 2) by ring, Real.rpow_neg hL_pos.le]
      rw [this]; field_simp [hc_d.ne', (Real.rpow_pos_of_pos hL_pos (E + 1 / 2)).ne']
    have hpos_c : 0 < c_d * L ^ (-E - 1 / 2) :=
      mul_pos hc_d (Real.rpow_pos_of_pos hL_pos _)
    have h4 : bondNorm (s : ℝ) ≤ ((1 / c_d) * L ^ (E + 1 / 2)) * bondNorm (s' : ℝ) := by
      rw [← hinv_eq, one_div, inv_mul_eq_div, le_div_iff₀ hpos_c]; linarith
    exact h4.trans (mul_le_mul_of_nonneg_right hK_cd hds'.le)
  have hd_hi : bondNorm (s' : ℝ) ≤ K * bondNorm (s : ℝ) := by
    have hE_neg : -E + 1 / 2 ≤ 0 := by linarith [h.critical.energy_gt]
    have hp_le1 : ((s' : ℝ) / (s : ℝ)) ^ (-E + 1 / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hge1 hE_neg
    have h1 : bondNorm (s' : ℝ) / bondNorm (s : ℝ) ≤ C_d :=
      (hd_pow (s : ℝ) (s' : ℝ) hs_ge1 hss'_real).2.trans
        (by nlinarith [hC_d.le])
    exact ((div_le_iff₀ hds).mp h1).trans (mul_le_mul_of_nonneg_right hK_Cd hds.le)
  have hW_lo : energyResponse s ≤ K * energyResponse s' := by
    have hp1 : (1 : ℝ) ≤ ((s' : ℝ) / (s : ℝ)) ^ (0.28 : ℝ) :=
      Real.one_le_rpow hge1 (by norm_num)
    have h1 : c_W ≤ energyResponse s' / energyResponse s :=
      (le_mul_of_one_le_right hc_W.le hp1).trans (hW_pow s s' hs hss').1
    have h2 : energyResponse s ≤ (1 / c_W) * energyResponse s' := by
      have := (le_div_iff₀ hWs).mp h1
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hc_W]; linarith
    exact h2.trans (mul_le_mul_of_nonneg_right hK_cW hWs'.le)
  have hW_hi : energyResponse s' ≤ K * energyResponse s := by
    have hp_le : ((s' : ℝ) / (s : ℝ)) ^ (2.01 : ℝ) ≤ L ^ (2.01 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hleL (by norm_num)
    have h1 : energyResponse s' / energyResponse s ≤ C_W * L ^ (2.01 : ℝ) :=
      (hW_pow s s' hs hss').2.trans (mul_le_mul_of_nonneg_left hp_le hC_W.le)
    exact ((div_le_iff₀ hWs).mp h1).trans (mul_le_mul_of_nonneg_right hK_CW hWs.le)
  exact ⟨hA_hi, hd_lo, hd_hi, hW_lo, hW_hi⟩

/-! ### 2.3. Lattice Cube Geometry, Ghost Covariances, and Homogeneous-Cube `(J2)` & `(J3)` -/

section LatticeCubeHelpers

theorem supDist_self (x : Site) : supDist x x = 0 := by
  simp [supDist, supNorm]

theorem supDist_eq_zero (x y : Site) : supDist x y = 0 ↔ x = y := by
  refine ⟨fun h => ?_, fun h => by rw [h, supDist_self]⟩
  funext i
  have hi : ((x - y) i).natAbs ≤ supDist x y :=
    Finset.le_sup (f := fun j : Fin 3 => ((x - y) j).natAbs) (Finset.mem_univ i)
  rw [h] at hi
  have hz : x i - y i = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero hi)
  omega

theorem supDist_symm (x y : Site) : supDist x y = supDist y x := by
  unfold supDist supNorm
  congr 1; funext i
  have hneg : (x - y) i = -((y - x) i) := by simp [Pi.sub_apply]
  rw [hneg, Int.natAbs_neg]

theorem supDist_triangle (x y z : Site) : supDist x z ≤ supDist x y + supDist y z := by
  unfold supDist supNorm
  refine Finset.sup_le fun i _ => ?_
  have h1 : ((x - y) i).natAbs ≤ Finset.univ.sup fun j : Fin 3 => ((x - y) j).natAbs :=
    Finset.le_sup (f := fun j : Fin 3 => ((x - y) j).natAbs) (Finset.mem_univ i)
  have h2 : ((y - z) i).natAbs ≤ Finset.univ.sup fun j : Fin 3 => ((y - z) j).natAbs :=
    Finset.le_sup (f := fun j : Fin 3 => ((y - z) j).natAbs) (Finset.mem_univ i)
  simp only [Pi.sub_apply] at h1 h2 ⊢
  omega

theorem mem_closedCube_iff_supDist (z x : Site) (R : ℕ) :
    x ∈ closedCube z R ↔ supDist x z ≤ R := by
  simp only [closedCube, Fintype.mem_piFinset, Finset.mem_Icc, supDist, supNorm,
    Finset.sup_le_iff, Finset.mem_univ, forall_true_left, Pi.sub_apply]
  refine forall_congr' fun _ => by omega

theorem mem_closedCube_self (z : Site) (R : ℕ) : z ∈ closedCube z R := by
  rw [mem_closedCube_iff_supDist, supDist_self]; exact Nat.zero_le R

theorem mem_openCube_iff_supDist (z x : Site) {R : ℕ} (hR : 1 ≤ R) :
    x ∈ openCube z R ↔ supDist x z < R := by
  rw [Nat.lt_iff_le_pred hR]
  simp only [openCube, Fintype.mem_piFinset, Finset.mem_Ioo, supDist, supNorm,
    Finset.sup_le_iff, Finset.mem_univ, forall_true_left, Pi.sub_apply]
  refine forall_congr' fun _ => by omega

theorem closedCube_subset_of_supDist_add_le {z₁ z₂ : Site} {r₁ r₂ : ℕ}
    (h : supDist z₁ z₂ + r₁ ≤ r₂) :
    closedCube z₁ r₁ ⊆ closedCube z₂ r₂ := by
  intro x hx
  rw [mem_closedCube_iff_supDist] at hx ⊢
  exact (supDist_triangle x z₁ z₂).trans (by omega)

theorem card_closedCube (z : Site) (R : ℕ) :
    (closedCube z R).card = (2 * R + 1) ^ 3 := by
  unfold closedCube
  rw [Fintype.card_piFinset]
  have h1 : ∀ i : Fin 3, (Finset.Icc (z i - (R : ℤ)) (z i + (R : ℤ))).card = 2 * R + 1 := by
    intro i; rw [Int.card_Icc]; omega
  simp only [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem supDist_le_one_of_adjacent {x y : Site} (h : Adjacent x y) :
    supDist x y ≤ 1 := by
  unfold supDist supNorm
  refine Finset.sup_le fun i _ => ?_
  have hle : |x i - y i| ≤ 1 := by
    unfold Adjacent at h
    rw [← h]
    exact Finset.single_le_sum (fun j _ => abs_nonneg (x j - y j)) (Finset.mem_univ i)
  have habs := abs_le.mp hle
  simp only [Pi.sub_apply]
  omega

theorem isHomogeneousInCube_mono {V : Type*} [Fintype V] [DecidableEq V]
    {F : FiniteGraph V} {ι : Site → Option V} {β : ℝ} {z z' : Site} {R R' : ℕ}
    (hHom : IsHomogeneousInCube F ι β z R)
    (hsub : closedCube z' R' ⊆ closedCube z R) :
    IsHomogeneousInCube F ι β z' R' where
  emb_some x hx := hHom.emb_some x (hsub hx)
  emb_inj x hx y hy hxy := hHom.emb_inj x (hsub hx) y (hsub hy) hxy
  interior_bonds x hx_lt vx hιx w := by
    have hxz_lt : supDist x z < R := by
      have hcoord : ∀ i : Fin 3, (x i - z' i).natAbs ≤ R' - 1 := fun i => by
        have h1 : ((x - z') i).natAbs ≤ supDist x z' :=
          Finset.le_sup (f := fun j : Fin 3 => ((x - z') j).natAbs) (Finset.mem_univ i)
        simp only [Pi.sub_apply] at h1; omega
      have hplus : ∀ i : Fin 3, x + Pi.single i 1 ∈ closedCube z R := fun i => by
        apply hsub
        simp only [closedCube, Fintype.mem_piFinset, Finset.mem_Icc]
        intro j
        have hj := hcoord j
        by_cases hij : j = i
        · subst hij; simp only [Pi.add_apply, Pi.single_eq_same]; omega
        · simp only [Pi.add_apply, Pi.single_eq_of_ne hij, add_zero]; omega
      have hminus : ∀ i : Fin 3, x - Pi.single i 1 ∈ closedCube z R := fun i => by
        apply hsub
        simp only [closedCube, Fintype.mem_piFinset, Finset.mem_Icc]
        intro j
        have hj := hcoord j
        by_cases hij : j = i
        · subst hij; simp only [Pi.sub_apply, Pi.single_eq_same]; omega
        · simp only [Pi.sub_apply, Pi.single_eq_of_ne hij, sub_zero]; omega
      have hR1 : 1 ≤ R := by
        have hp0 := (Fintype.mem_piFinset.mp (hplus 0)) 0
        have hm0 := (Fintype.mem_piFinset.mp (hminus 0)) 0
        simp only [Finset.mem_Icc, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same] at hp0 hm0
        omega
      rw [Nat.lt_iff_le_pred hR1]
      unfold supDist supNorm
      refine Finset.sup_le fun i _ => ?_
      have hpi := (Fintype.mem_piFinset.mp (hplus i)) i
      have hmi := (Fintype.mem_piFinset.mp (hminus i)) i
      simp only [Finset.mem_Icc, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same] at hpi hmi
      simp only [Pi.sub_apply]; omega
    rw [hHom.interior_bonds x hxz_lt vx hιx w]
    have hiff : (∃ y ∈ closedCube z R, ι y = some w ∧ Adjacent x y) ↔
        (∃ y ∈ closedCube z' R', ι y = some w ∧ Adjacent x y) := by
      refine ⟨?_, fun ⟨y, hy, h1, h2⟩ => ⟨y, hsub hy, h1, h2⟩⟩
      rintro ⟨y, _, h1, hadj⟩
      refine ⟨y, ?_, h1, hadj⟩
      rw [mem_closedCube_iff_supDist]
      have hd1 : supDist y x ≤ 1 := by
        rw [supDist_symm]; exact supDist_le_one_of_adjacent hadj
      have hd2 := supDist_triangle y x z'
      omega
    by_cases h : ∃ y ∈ closedCube z' R', ι y = some w ∧ Adjacent x y
    · simp only [hiff.mpr h, h, ↓reduceIte]
    · have h' : ¬ ∃ y ∈ closedCube z R, ι y = some w ∧ Adjacent x y := fun hc => h (hiff.mp hc)
      simp only [h', h, ↓reduceIte]

theorem isSubgraph_refl {V : Type*} [Fintype V] [DecidableEq V] (F : FiniteGraph V) :
    F.IsSubgraph F := fun _ _ => le_rfl

/-- Universal 3D shell summation bound for bounded-density probability profiles on `Site`. -/
theorem siteKernel_bounded_profile_le {Δ E : ℝ} (hCrit : CriticalTheoryInputs Δ E)
    {C_p C_prof : ℝ} {K_diam : ℕ} (hCp : 0 < C_p) (hCprof : 0 < C_prof) (hKd : 1 ≤ K_diam) :
    ∃ C_out : ℝ, 0 < C_out ∧
      ∀ (G : Site → Site → ℝ) (S : Finset Site) (π : Site → ℝ) (L : ℕ),
        1 ≤ L →
        (∀ x ∈ S, G x x ≤ 1) →
        (∀ x ∈ S, ∀ y ∈ S, x ≠ y → G x y ≤ C_p * criticalA (supDist x y)) →
        (∀ x, 0 ≤ π x) → (∑ x ∈ S, π x = 1) →
        (∀ x ∈ S, π x ≤ C_prof / (L : ℝ) ^ 3) →
        (∀ x ∈ S, ∀ y ∈ S, supDist x y ≤ K_diam * L) →
        (∀ x ∈ S, (∑ y ∈ S, π y * G x y) ≤ C_out * criticalA L) ∧
        (∑ x ∈ S, ∑ y ∈ S, π x * π y * G x y) ≤ C_out * criticalA L := by
  let pMinus : ℝ := (1 + 2 * Δ) / 2
  let pPlus : ℝ := (2 * Δ + 3 / 2) / 2
  have hpM1 : 1 < pMinus := by dsimp [pMinus]; linarith [hCrit.delta_gt]
  have hpM2 : pMinus < 2 * Δ := by dsimp [pMinus]; linarith [hCrit.delta_gt]
  have hpP1 : 2 * Δ < pPlus := by dsimp [pPlus]; linarith [hCrit.delta_lt]
  have hpP2 : pPlus < 3 / 2 := by dsimp [pPlus]; linarith [hCrit.delta_lt]
  obtain ⟨c_A, C_A, hcA_pos, hCA_pos, _, hA_pow⟩ :=
    hCrit.critical_pair_bounds pMinus pPlus hpM1 hpM2 hpP1 hpP2
  have hA1_pos : 0 < criticalA 1 := hCrit.criticalA_pos 1
  let C_diag : ℝ := C_prof * C_A / criticalA 1
  let C_off : ℝ := C_prof * C_p * (26 * C_A / c_A) *
      max 1 (1 / (3 - pPlus)) * (K_diam : ℝ) ^ 3
  have hKd_pos : (0 : ℝ) < (K_diam : ℝ) := Nat.cast_pos.mpr (by omega)
  have hCoff_pos : 0 < C_off := by
    dsimp [C_off]
    have hm : 0 < max 1 (1 / (3 - pPlus)) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    positivity
  refine ⟨C_diag + C_off, by dsimp [C_diag]; positivity, ?_⟩
  intro G S π L hL1 hG_diag hG_off hπ_nn hπ_sum hπ_ub hS_diam
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
  have hAL_pos : 0 < criticalA L := hCrit.criticalA_pos L
  have hinner : ∀ x ∈ S, (∑ y ∈ S, π y * G x y) ≤ (C_diag + C_off) * criticalA L := by
    intro x hxS
    rw [← Finset.add_sum_erase S (fun y => π y * G x y) hxS]
    have hdiag_le : π x * G x x ≤ C_diag * criticalA L := by
      have h1 : π x * G x x ≤ C_prof / (L : ℝ) ^ 3 := by
        calc π x * G x x ≤ π x * 1 := mul_le_mul_of_nonneg_left (hG_diag x hxS) (hπ_nn x)
          _ = π x := mul_one _
          _ ≤ C_prof / (L : ℝ) ^ 3 := hπ_ub x hxS
      have hpow1 := (hA_pow 1 L le_rfl hL1).2
      rw [Nat.cast_one, div_one] at hpow1
      have hAL_lb : criticalA 1 / (C_A * (L : ℝ) ^ pPlus) ≤ criticalA L := by
        rw [div_le_iff₀ (by positivity)]
        have := (div_le_iff₀ hAL_pos).mp hpow1
        linarith
      have hLp_le_L3 : (L : ℝ) ^ pPlus ≤ (L : ℝ) ^ 3 := by
        rw [← Real.rpow_natCast (L : ℝ) 3]
        exact Real.rpow_le_rpow_of_exponent_le hL_ge1 (by push_cast; linarith)
      have hinvL3 : 1 / (L : ℝ) ^ 3 ≤ (C_A / criticalA 1) * criticalA L := by
        calc 1 / (L : ℝ) ^ 3 ≤ 1 / (L : ℝ) ^ pPlus :=
              one_div_le_one_div_of_le (by positivity) hLp_le_L3
          _ = (C_A / criticalA 1) * (criticalA 1 / (C_A * (L : ℝ) ^ pPlus)) := by
              field_simp [hCA_pos.ne', hA1_pos.ne']
          _ ≤ (C_A / criticalA 1) * criticalA L :=
              mul_le_mul_of_nonneg_left hAL_lb (by positivity)
      calc π x * G x x ≤ C_prof * (1 / (L : ℝ) ^ 3) := by
            rw [← div_eq_mul_one_div]; exact h1
        _ ≤ C_prof * ((C_A / criticalA 1) * criticalA L) :=
            mul_le_mul_of_nonneg_left hinvL3 hCprof.le
        _ = C_diag * criticalA L := by dsimp [C_diag]; ring
    have hoff_le : (∑ y ∈ S.erase x, π y * G x y) ≤ C_off * criticalA L := by
      have hpt : ∀ y ∈ S.erase x,
          π y * G x y ≤ (C_prof * C_p / (L : ℝ) ^ 3) * criticalA (supDist y x) := by
        intro y hy
        obtain ⟨hy_ne, hyS⟩ := Finset.mem_erase.mp hy
        have hG_xy : G x y ≤ C_p * criticalA (supDist y x) := by
          rw [supDist_symm]; exact hG_off x hxS y hyS hy_ne.symm
        have hCA_nn : 0 ≤ C_p * criticalA (supDist y x) :=
          mul_nonneg hCp.le (hCrit.criticalA_pos _).le
        calc π y * G x y ≤ π y * (C_p * criticalA (supDist y x)) :=
              mul_le_mul_of_nonneg_left hG_xy (hπ_nn y)
          _ ≤ (C_prof / (L : ℝ) ^ 3) * (C_p * criticalA (supDist y x)) :=
              mul_le_mul_of_nonneg_right (hπ_ub y hyS) hCA_nn
          _ = (C_prof * C_p / (L : ℝ) ^ 3) * criticalA (supDist y x) := by ring
      have hmaps : ∀ y ∈ S.erase x, supDist y x ∈ Finset.Icc 1 (K_diam * L) := by
        intro y hy
        obtain ⟨hy_ne, hyS⟩ := Finset.mem_erase.mp hy
        refine Finset.mem_Icc.mpr ⟨?_, hS_diam y hyS x hxS⟩
        by_contra h0
        have hd0 : supDist y x = 0 := by omega
        exact hy_ne ((supDist_eq_zero y x).mp hd0)
      have hfib := Finset.sum_fiberwise_of_maps_to hmaps
        (fun y => criticalA (supDist y x))
      calc (∑ y ∈ S.erase x, π y * G x y)
          ≤ ∑ y ∈ S.erase x, (C_prof * C_p / (L : ℝ) ^ 3) * criticalA (supDist y x) :=
            Finset.sum_le_sum hpt
        _ = (C_prof * C_p / (L : ℝ) ^ 3) * ∑ y ∈ S.erase x, criticalA (supDist y x) := by
            rw [← Finset.mul_sum]
        _ = (C_prof * C_p / (L : ℝ) ^ 3) *
              ∑ d ∈ Finset.Icc 1 (K_diam * L),
                ∑ y ∈ (S.erase x).filter (fun y => supDist y x = d), criticalA (supDist y x) := by
            rw [← hfib]
        _ ≤ (C_prof * C_p / (L : ℝ) ^ 3) *
              ∑ d ∈ Finset.Icc 1 (K_diam * L),
                26 * (d : ℝ) ^ 2 * ((C_A / c_A) * (((K_diam * L : ℕ) : ℝ) / (d : ℝ)) ^ pPlus *
                  criticalA L) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d hd => ?_) (by positivity)
            obtain ⟨hd1, hd_ub⟩ := Finset.mem_Icc.mp hd
            have hcongr : ∑ y ∈ (S.erase x).filter (fun y => supDist y x = d),
                criticalA (supDist y x) =
                (((S.erase x).filter (fun y => supDist y x = d)).card : ℝ) * criticalA d := by
              rw [Finset.sum_congr rfl (fun y hy => by rw [(Finset.mem_filter.mp hy).2]),
                Finset.sum_const, nsmul_eq_mul]
            rw [hcongr]
            have hcard_shell : (((S.erase x).filter (fun y => supDist y x = d)).card : ℝ) ≤
                26 * (d : ℝ) ^ 2 := by
              have hsub_sh : (S.erase x).filter (fun y => supDist y x = d) ⊆
                  closedCube x d \ closedCube x (d - 1) := by
                intro y hy
                have hyd : supDist y x = d := (Finset.mem_filter.mp hy).2
                refine Finset.mem_sdiff.mpr ⟨(mem_closedCube_iff_supDist x y d).mpr hyd.le, ?_⟩
                rw [mem_closedCube_iff_supDist]; omega
              have hsub_cube : closedCube x (d - 1) ⊆ closedCube x d :=
                AppA1Local261GProof.closedCube_mono x (Nat.sub_le d 1)
              have hcard_nat : ((S.erase x).filter (fun y => supDist y x = d)).card ≤
                  (2 * d + 1) ^ 3 - (2 * (d - 1) + 1) ^ 3 := by
                calc ((S.erase x).filter (fun y => supDist y x = d)).card
                    ≤ (closedCube x d \ closedCube x (d - 1)).card := Finset.card_le_card hsub_sh
                  _ = (closedCube x d).card - (closedCube x (d - 1)).card := by
                      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub_cube]
                  _ = (2 * d + 1) ^ 3 - (2 * (d - 1) + 1) ^ 3 := by
                      rw [card_closedCube, card_closedCube]
              have hd_sub : 2 * (d - 1) + 1 = 2 * d - 1 := by omega
              rw [hd_sub] at hcard_nat
              have hpoly : (2 * d + 1) ^ 3 - (2 * d - 1) ^ 3 ≤ 26 * d ^ 2 := by
                have h2d : 1 ≤ 2 * d := by omega
                zify [h2d, show (2 * d - 1) ^ 3 ≤ (2 * d + 1) ^ 3 from
                  Nat.pow_le_pow_left (by omega) 3]
                nlinarith
              exact_mod_cast hcard_nat.trans hpoly
            have hAd_le : criticalA d ≤
                (C_A / c_A) * (((K_diam * L : ℕ) : ℝ) / (d : ℝ)) ^ pPlus * criticalA L := by
              have hp1 := (hA_pow d (K_diam * L) hd1 hd_ub).2
              have hp2 := (hA_pow L (K_diam * L) hL1 (Nat.le_mul_of_pos_left L (by omega))).1
              have hAKL_pos := hCrit.criticalA_pos (K_diam * L)
              have h1 : criticalA d ≤ C_A * (((K_diam * L : ℕ) : ℝ) / (d : ℝ)) ^ pPlus *
                  criticalA (K_diam * L) := (div_le_iff₀ hAKL_pos).mp hp1
              have hquot_ge1 : 1 ≤ ((K_diam * L : ℕ) : ℝ) / (L : ℝ) := by
                rw [one_le_div hL_pos]; exact_mod_cast Nat.le_mul_of_pos_left L (by omega)
              have h2 : c_A * 1 ≤ criticalA L / criticalA (K_diam * L) :=
                (mul_le_mul_of_nonneg_left (Real.one_le_rpow hquot_ge1 (by linarith))
                  hcA_pos.le).trans hp2
              have h3 : criticalA (K_diam * L) ≤ (1 / c_A) * criticalA L := by
                rw [one_div, inv_mul_eq_div, le_div_iff₀ hcA_pos]
                have := (le_div_iff₀ hAKL_pos).mp h2
                linarith
              calc criticalA d
                  ≤ C_A * (((K_diam * L : ℕ) : ℝ) / (d : ℝ)) ^ pPlus * ((1 / c_A) * criticalA L) :=
                    h1.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
                _ = (C_A / c_A) * (((K_diam * L : ℕ) : ℝ) / (d : ℝ)) ^ pPlus * criticalA L := by
                    ring
            exact mul_le_mul hcard_shell hAd_le (hCrit.criticalA_pos d).le (by positivity)
        _ ≤ C_off * criticalA L := by
            have hKL1 : 1 ≤ K_diam * L := Nat.mul_pos (by omega) (by omega)
            have hshell := AppA1Local261GProof.local_261G_step2_shell_bond_sum
              (by linarith : pPlus < 3) (K_diam * L) hKL1
            have hpull :
                (∑ d ∈ Finset.Icc 1 (K_diam * L),
                  26 * (d : ℝ) ^ 2 *
                    ((C_A / c_A) * (((K_diam * L : ℕ) : ℝ) / (d : ℝ)) ^ pPlus * criticalA L)) =
                ((26 * C_A / c_A) * criticalA L) *
                  ∑ d ∈ Finset.Icc 1 (K_diam * L),
                    (d : ℝ) ^ 2 * (((K_diam * L : ℕ) : ℝ) / (d : ℝ)) ^ pPlus := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun d _ => by ring
            rw [hpull]
            calc (C_prof * C_p / (L : ℝ) ^ 3) *
                  (((26 * C_A / c_A) * criticalA L) *
                    ∑ d ∈ Finset.Icc 1 (K_diam * L),
                      (d : ℝ) ^ 2 * (((K_diam * L : ℕ) : ℝ) / (d : ℝ)) ^ pPlus)
                ≤ (C_prof * C_p / (L : ℝ) ^ 3) *
                    (((26 * C_A / c_A) * criticalA L) *
                      (max 1 (1 / (3 - pPlus)) * ((K_diam * L : ℕ) : ℝ) ^ 3)) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hshell (by positivity)) (by positivity)
              _ = C_off * criticalA L := by
                  dsimp [C_off]; push_cast; field_simp [hL_pos.ne']
    linarith
  refine ⟨hinner, ?_⟩
  calc (∑ x ∈ S, ∑ y ∈ S, π x * π y * G x y)
      = ∑ x ∈ S, π x * (∑ y ∈ S, π y * G x y) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring
    _ ≤ ∑ x ∈ S, π x * ((C_diag + C_off) * criticalA L) :=
        Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hinner x hx) (hπ_nn x)
    _ = (∑ x ∈ S, π x) * ((C_diag + C_off) * criticalA L) := (Finset.sum_mul _ _ _).symm
    _ = (C_diag + C_off) * criticalA L := by rw [hπ_sum, one_mul]

end LatticeCubeHelpers

section GhostAndHomogeneousHelpers

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- On any finite ferromagnetic graph `F`, if `s ≠ g`, `0 < signMatchProb F s g < 1`. -/
theorem signMatchProb_pos_lt_one (F : FiniteGraph V) {s g : V} (hsg : s ≠ g) :
    0 < signMatchProb F s g ∧ signMatchProb F s g < 1 := by
  have hZ := partitionFn_pos F.J (fun _ => 0)
  let σ_same : V → Bool := fun _ => true
  let σ_diff : V → Bool := Function.update (fun _ => true) s false
  have hsame : (σ_same s == σ_same g) = true := rfl
  have hdiff : (σ_diff s == σ_diff g) = false := by
    simp [σ_diff, Function.update_of_ne hsg.symm]
  have hnum_pos : 0 < ∑ σ : V → Bool,
      weight F.J (fun _ => 0) σ * (if (σ s == σ g) = true then (1 : ℝ) else 0) := by
    refine Finset.sum_pos' (fun σ _ => by cases (σ s == σ g) <;> simp [(weight_pos _ _ _).le])
      ⟨σ_same, Finset.mem_univ _, by simp [hsame, weight_pos]⟩
  have hnum_lt : (∑ σ : V → Bool,
      weight F.J (fun _ => 0) σ * (if (σ s == σ g) = true then (1 : ℝ) else 0)) <
      partitionFn F.J (fun _ => 0) := by
    unfold partitionFn
    refine Finset.sum_lt_sum
      (fun σ _ => by cases (σ s == σ g) <;> simp [(weight_pos F.J (fun _ => 0) σ).le])
      ⟨σ_diff, Finset.mem_univ _, by simp [hdiff, weight_pos]⟩
  unfold signMatchProb FiniteGraph.expect gibbsMean
  exact ⟨div_pos hnum_pos hZ, (div_lt_one hZ).mpr hnum_lt⟩

/-- **Single-spin conditional covariance identity (used in Lemma B.11 `tilt:shell`):**
On any `(F.J, g_ext)` and vertex `s : V`, `q = P(σ_s = +1) ∈ (0, 1)`, `Q = 4 q (1 - q) > 0`, and
`Cov_{F, g_ext}(σ_s, f) = (1 / 2) * Q * (E[f | σ_s = +1] - E[f | σ_s = -1])`. -/
theorem cov_single_spin_eq_half_Q_delta (F : FiniteGraph V) (g_ext : V → ℝ) (s : V) :
    let q := gibbsMean F.J g_ext (fun σ => if σ s = true then 1 else 0)
    let Q := 4 * q * (1 - q)
    0 < q ∧ q < 1 ∧ 0 < Q ∧
    ∀ f : (V → Bool) → ℝ,
      gibbsCov F.J g_ext (fun σ => spin (σ s)) f =
        (1 / 2 : ℝ) * Q *
          (F.condMeanFieldOnConst g_ext {s} true f - F.condMeanFieldOnConst g_ext {s} false f) := by
  intro q Q
  set Z := partitionFn F.J g_ext
  have hZ : 0 < Z := partitionFn_pos F.J g_ext
  set Wp := ∑ σ : V → Bool, if σ s = true then weight F.J g_ext σ else 0
  set Wm := ∑ σ : V → Bool, if σ s = false then weight F.J g_ext σ else 0
  have hWp_Wm : Wp + Wm = Z := by
    dsimp [Wp, Wm, Z]; unfold partitionFn
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    cases σ s <;> simp
  have hWp_pos : 0 < Wp :=
    Finset.sum_pos' (fun σ _ => by cases σ s <;> simp [(weight_pos _ _ _).le])
      ⟨fun _ => true, Finset.mem_univ _, by simp [weight_pos]⟩
  have hWm_pos : 0 < Wm :=
    Finset.sum_pos' (fun σ _ => by cases σ s <;> simp [(weight_pos _ _ _).le])
      ⟨fun _ => false, Finset.mem_univ _, by simp [weight_pos]⟩
  have hq_eq : q = Wp / Z := by
    dsimp [q, Wp, Z]; unfold gibbsMean
    congr 1
    exact Finset.sum_congr rfl fun σ _ => by
      by_cases h : σ s = true <;> simp [h]
  have h1q_eq : 1 - q = Wm / Z := by
    rw [hq_eq]; field_simp [hZ.ne']; linarith
  have hq0 : 0 < q := by rw [hq_eq]; exact div_pos hWp_pos hZ
  have hq1 : q < 1 := by
    have : 0 < 1 - q := by rw [h1q_eq]; exact div_pos hWm_pos hZ
    linarith
  have hQ0 : 0 < Q := by dsimp [Q]; nlinarith
  refine ⟨hq0, hq1, hQ0, fun f => ?_⟩
  set Fp := ∑ σ : V → Bool, if σ s = true then weight F.J g_ext σ * f σ else 0
  set Fm := ∑ σ : V → Bool, if σ s = false then weight F.J g_ext σ * f σ else 0
  have hcond_p : F.condMeanFieldOnConst g_ext {s} true f = Fp / Wp := by
    unfold FiniteGraph.condMeanFieldOnConst
    simp only [Finset.mem_singleton, forall_eq]; rfl
  have hcond_m : F.condMeanFieldOnConst g_ext {s} false f = Fm / Wm := by
    unfold FiniteGraph.condMeanFieldOnConst
    simp only [Finset.mem_singleton, forall_eq]; rfl
  have hsum_f : (∑ σ : V → Bool, weight F.J g_ext σ * f σ) = Fp + Fm := by
    dsimp [Fp, Fm]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    cases σ s <;> simp
  have hsum_s : (∑ σ : V → Bool, weight F.J g_ext σ * spin (σ s)) = Wp - Wm := by
    dsimp [Wp, Wm]; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    cases σ s <;> simp [spin]
  have hsum_sf : (∑ σ : V → Bool, weight F.J g_ext σ * (spin (σ s) * f σ)) = Fp - Fm := by
    dsimp [Fp, Fm]; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    cases σ s <;> simp [spin]
  dsimp only [Q]
  unfold gibbsCov gibbsMean
  change (∑ σ : V → Bool, weight F.J g_ext σ * (spin (σ s) * f σ)) / Z -
      ((∑ σ : V → Bool, weight F.J g_ext σ * spin (σ s)) / Z) *
        ((∑ σ : V → Bool, weight F.J g_ext σ * f σ) / Z) = _
  rw [hsum_sf, hsum_s, hsum_f, h1q_eq, hq_eq, hcond_p, hcond_m]
  field_simp [hZ.ne', hWp_pos.ne', hWm_pos.ne']
  rw [← hWp_Wm]; ring

abbrev inSiteSet {W : Type*} (ι : Site → Option W) (U : Finset Site) : W → Prop :=
  fun v => ∃ x ∈ U, ι x = some v

abbrev subInSiteSet (Λ U : Finset Site) : Λ → Prop :=
  fun u => u.1 ∈ U

/-- **`(J2)` Part 1:** conditional spin mean bound on `closedCube x l` inside a homogeneous cube. -/
theorem homog_J2_subgraph_cond_spin_abs_le
    {F J : FiniteGraph V} (g_ext : V → ℝ) {ι : Site → Option V} {β' : ℝ}
    {z x : Site} {R l : ℕ} {vx : V}
    (_hβ' : 0 ≤ β') (hHom : IsHomogeneousInCube F ι β' z R) (hsub : J.IsSubgraph F)
    (_hl : 1 ≤ l) (hcube : closedCube x (l + 1) ⊆ closedCube z R)
    (hg0 : ∀ y ∈ closedCube x l, ∀ v : V, ι y = some v → g_ext v = 0)
    (hιx : ι x = some vx) :
    let join := (Equiv.piEquivPiSubtypeProd (inSiteSet ι (closedCube x l)) (fun _ => Bool)).symm
    ∀ η : {v : V // ¬ inSiteSet ι (closedCube x l) v} → Bool,
      |gibbsMean (fun u v : {v : V // inSiteSet ι (closedCube x l) v} => J.J u.1 v.1)
        (inducedField (inSiteSet ι (closedCube x l)) J.J g_ext η)
        (fun ξ => spin (join (ξ, η) vx))| ≤
      boxMean β' (closedCube x l) (boundaryField β' (closedCube x l) fun _ => 1) x := by
  intro join η
  have hHom_x : IsHomogeneousInCube F ι β' x (l + 1) := isHomogeneousInCube_mono hHom hcube
  have hp_vx : inSiteSet ι (closedCube x l) vx := ⟨x, mem_closedCube_self x l, hιx⟩
  let ux : {v : V // inSiteSet ι (closedCube x l) v} := ⟨vx, hp_vx⟩
  have hjoin_ux : ∀ ξ : {v : V // inSiteSet ι (closedCube x l) v} → Bool, join (ξ, η) vx = ξ ux := fun ξ => by
    change join (ξ, η) ux.1 = ξ ux
    simp [join, Equiv.piEquivPiSubtypeProd, ux.2]
  simp_rw [hjoin_ux]
  change |spinMean (fun u v : {v : V // inSiteSet ι (closedCube x l) v} => J.J u.1 v.1)
      (inducedField (inSiteSet ι (closedCube x l)) J.J g_ext η) ux| ≤ _
  let g_plus_J := inducedField (inSiteSet ι (closedCube x l)) J.J (fun _ => 0) (fun _ => true)
  let g_plus_F := inducedField (inSiteSet ι (closedCube x l)) F.J (fun _ => 0) (fun _ => true)
  have hfield_le : ∀ u : {v : V // inSiteSet ι (closedCube x l) v},
      -g_plus_J u ≤ inducedField (inSiteSet ι (closedCube x l)) J.J g_ext η u ∧
      inducedField (inSiteSet ι (closedCube x l)) J.J g_ext η u ≤ g_plus_J u := by
    intro u
    rcases u.2 with ⟨y, hy, hιy⟩
    dsimp [g_plus_J, inducedField]
    rw [hg0 y hy u.1 hιy, zero_add, zero_add, ← Finset.sum_neg_distrib]
    constructor
    · refine Finset.sum_le_sum fun w _ => ?_
      have hJnn := J.nonneg u.1 w.1
      cases η w
      · simp [spin]
      · simp [spin]; linarith
    · refine Finset.sum_le_sum fun w _ => ?_
      have hJnn := J.nonneg u.1 w.1
      cases η w
      · simp [spin]; linarith
      · simp [spin]
  have hub1 : spinMean (fun u v : {v : V // inSiteSet ι (closedCube x l) v} => J.J u.1 v.1)
      (inducedField (inSiteSet ι (closedCube x l)) J.J g_ext η) ux ≤
      spinMean (fun u v : {v : V // inSiteSet ι (closedCube x l) v} => J.J u.1 v.1) g_plus_J ux :=
    spinMean_mono (fun u v : {v : V // inSiteSet ι (closedCube x l) v} => J.J u.1 v.1)
      (fun u v => J.nonneg u.1 v.1) (fun u => (hfield_le u).2) ux
  have hlb1 : -spinMean (fun u v : {v : V // inSiteSet ι (closedCube x l) v} => J.J u.1 v.1) g_plus_J ux ≤
      spinMean (fun u v : {v : V // inSiteSet ι (closedCube x l) v} => J.J u.1 v.1)
        (inducedField (inSiteSet ι (closedCube x l)) J.J g_ext η) ux := by
    rw [← spinMean_neg]
    exact spinMean_mono (fun u v : {v : V // inSiteSet ι (closedCube x l) v} => J.J u.1 v.1)
      (fun u v => J.nonneg u.1 v.1) (g := fun u => -g_plus_J u) (fun u => (hfield_le u).1) ux
  have habs_J : |spinMean (fun u v : {v : V // inSiteSet ι (closedCube x l) v} => J.J u.1 v.1)
      (inducedField (inSiteSet ι (closedCube x l)) J.J g_ext η) ux| ≤
      spinMean (fun u v : {v : V // inSiteSet ι (closedCube x l) v} => J.J u.1 v.1) g_plus_J ux :=
    abs_le.mpr ⟨hlb1, hub1⟩
  have hJ_le_F : spinMean (fun u v : {v : V // inSiteSet ι (closedCube x l) v} => J.J u.1 v.1) g_plus_J ux ≤
      spinMean (fun u v : {v : V // inSiteSet ι (closedCube x l) v} => F.J u.1 v.1) g_plus_F ux := by
    unfold spinMean
    have hrew : (fun σ : {v : V // inSiteSet ι (closedCube x l) v} → Bool => spin (σ ux)) =
        spinProd (Pi.single ux 1) := by
      funext σ; simp [spinProd_single]
    rw [hrew]
    exact gibbsMean_spinProd_mono
      (fun u v : {v : V // inSiteSet ι (closedCube x l) v} => J.J u.1 v.1)
      (fun u v : {v : V // inSiteSet ι (closedCube x l) v} => F.J u.1 v.1)
      (fun u v => J.nonneg u.1 v.1)
      (fun u v => hsub u.1 v.1)
      g_plus_J g_plus_F
      (fun u => by
        dsimp [g_plus_J, inducedField]; rw [zero_add]
        exact Finset.sum_nonneg fun w _ => by simp [spin, J.nonneg u.1 w.1])
      (fun u => by
        dsimp [g_plus_J, g_plus_F, inducedField]; rw [zero_add, zero_add]
        exact Finset.sum_le_sum fun w _ => by simp [spin, hsub u.1 w.1])
      _
  have hF_eq : spinMean (fun u v : {v : V // inSiteSet ι (closedCube x l) v} => F.J u.1 v.1) g_plus_F ux =
      boxMean β' (closedCube x l) (boundaryField β' (closedCube x l) fun _ => 1) x := by
    have hsub_pred : closedCube x l ⊆ closedCube x ((l + 1) - 1) := by simp
    have hloc := AppA1Local261GProof.homogeneous_condMean_eq_boxExpect F ι β' x (l + 1)
      (by omega) hHom_x (closedCube x l) hsub_pred
      (fun τ => spin (τ x))
      (fun τ₁ τ₂ hEq => by rw [hEq x (mem_closedCube_self x l)])
      (fun _ => true)
    have hext1 : (fun y => spin (AppA1Local261GProof.extSiteConfig ι (inSiteSet ι (closedCube x l)) (fun _ => true) y)) =
        (fun _ => (1 : ℝ)) := by
      funext y
      unfold AppA1Local261GProof.extSiteConfig AppA1Local261GProof.pullConfig
      cases ι y with
      | none => simp [spin]
      | some vy => by_cases hpv : inSiteSet ι (closedCube x l) vy <;> simp [hpv, spin]
    rw [hext1] at hloc
    unfold boxMean
    rw [← hloc]
    unfold spinMean AppA1Local261GProof.condMeanOn
    congr 1; funext ξ
    simp [AppA1Local261GProof.pullConfig, hιx, Equiv.piEquivPiSubtypeProd, ux, hp_vx]
  exact (habs_J.trans hJ_le_F).trans_eq hF_eq

theorem couplingLaw_markov_sandwich
    {Λ U B_lat : Finset Site} (hU_sub_Λ : U ⊆ Λ) (hB_sub : B_lat ⊆ U)
    {J_lat : Site → Site → ℝ} (hJ_symm : ∀ x y, J_lat x y = J_lat y x)
    {C_sep : ℝ}
    (hsep0 : ∀ τ : Site → Bool,
      |logOdds (couplingLaw J_lat Λ (0 : Site → ℝ) : Measure _) B_lat (Λ \ U) τ| ≤ C_sep)
    (Φ_B : (B_lat → Bool) → ℝ) (hΦ_B_nn : ∀ ζ, 0 ≤ Φ_B ζ) :
    let hB_sub_Λ : B_lat ⊆ Λ := hB_sub.trans hU_sub_Λ
    ∃ E₀ : ℝ, 0 ≤ E₀ ∧
      ∀ (g_lat : Site → ℝ), (∀ x ∈ U, g_lat x = 0) →
        Real.exp (-C_sep) * E₀ ≤
          gibbsMean (fun u w : Λ => J_lat u.1 w.1) (fun x : Λ => g_lat x.1)
            (fun σ_Λ => Φ_B (fun x : B_lat => σ_Λ ⟨x.1, hB_sub_Λ x.2⟩)) ∧
        gibbsMean (fun u w : Λ => J_lat u.1 w.1) (fun x : Λ => g_lat x.1)
          (fun σ_Λ => Φ_B (fun x : B_lat => σ_Λ ⟨x.1, hB_sub_Λ x.2⟩)) ≤
          Real.exp C_sep * E₀ := by
  intro hB_sub_Λ
  let D_lat := Λ \ U
  let J_Λ : Λ → Λ → ℝ := fun u w => J_lat u.1 w.1
  have hJ_Λ_symm : ∀ u w : Λ, J_Λ u w = J_Λ w u := fun u w => hJ_symm u.1 w.1
  let g_in_U : ({u : Λ // ¬ subInSiteSet Λ U u} → Bool) → {u : Λ // subInSiteSet Λ U u} → ℝ := fun δ u =>
    ∑ w : {v : Λ // ¬ subInSiteSet Λ U v}, J_Λ u.1 w.1 * spin (δ w)
  have hind_qU : ∀ (g_lat : Site → ℝ), (∀ x ∈ U, g_lat x = 0) →
      ∀ (δ : {u : Λ // ¬ subInSiteSet Λ U u} → Bool),
        inducedField (subInSiteSet Λ U) J_Λ (fun u : Λ => g_lat u.1) δ = g_in_U δ := by
    intro g_lat hgU δ; funext u
    simp [inducedField, g_in_U, hgU u.1.1 u.2]
  let ind_B : (B_lat → Bool) → ({u : Λ // subInSiteSet Λ U u} → Bool) → ℝ := fun ζ ξ_U =>
    if ∀ x : B_lat, ξ_U ⟨⟨x.1, hB_sub_Λ x.2⟩, hB_sub x.2⟩ = ζ x then 1 else 0
  let K : (B_lat → Bool) → ({u : Λ // ¬ subInSiteSet Λ U u} → Bool) → ℝ := fun ζ δ =>
    gibbsMean (fun u w : {v : Λ // subInSiteSet Λ U v} => J_Λ u.1 w.1) (g_in_U δ) (ind_B ζ)
  have hprob_Λ : ∀ (g_lat : Site → ℝ) (S : Finset Site) (hS : S ⊆ Λ) (τ : Site → Bool),
      assignmentMass (couplingLaw J_lat Λ g_lat : Measure _) S τ =
      gibbsMean J_Λ (fun u : Λ => g_lat u.1)
        (fun σ_Λ => if ∀ x : S, σ_Λ ⟨x.1, hS x.2⟩ = τ x.1 then 1 else 0) := by
    intro g_lat S hS τ
    unfold assignmentMass
    have hmeas_eq :
        ((couplingLaw J_lat Λ g_lat : Measure (Site → Bool)).real
          {σ : Site → Bool | ∀ x ∈ S, σ x = τ x}) =
        ∫ σ, (Set.indicator {σ' : Site → Bool | ∀ x ∈ S, σ' x = τ x} (fun _ => (1 : ℝ)) σ)
          ∂(couplingLaw J_lat Λ g_lat : Measure (Site → Bool)) := by
      have hms : MeasurableSet {σ : Site → Bool | ∀ x ∈ S, σ x = τ x} := by
        have : {σ : Site → Bool | ∀ x ∈ S, σ x = τ x} =
            ⋂ x ∈ S, (fun σ : Site → Bool => σ x) ⁻¹' {τ x} := by
          ext σ; simp
        rw [this]
        exact Finset.measurableSet_biInter S fun x _ =>
          (measurable_pi_apply x) (MeasurableSet.singleton (τ x))
      rw [integral_indicator hms, MeasureTheory.integral_const, smul_eq_mul, mul_one,
        Measure.real, Measure.real, Measure.restrict_apply_univ]
    rw [hmeas_eq]
    change ∫ σ, _ ∂(∑ σ_Λ : Λ → Bool,
      ENNReal.ofReal (weight J_Λ (fun u : Λ => g_lat u.1) σ_Λ /
        partitionFn J_Λ (fun u : Λ => g_lat u.1)) •
      Measure.dirac (extend Λ σ_Λ)) = _
    have hZ := partitionFn_pos J_Λ (fun u : Λ => g_lat u.1)
    rw [integral_finsetSum_measure]
    · simp_rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal
        (div_nonneg (weight_pos _ _ _).le hZ.le), smul_eq_mul, div_mul_eq_mul_div,
        ← Finset.sum_div]
      unfold gibbsMean
      congr 1; refine Finset.sum_congr rfl fun σ_Λ _ => ?_
      congr 1
      dsimp only
      by_cases hall : ∀ x ∈ S, extend Λ σ_Λ x = τ x
      · have hall' : ∀ x : S, σ_Λ ⟨x.1, hS x.2⟩ = τ x.1 := fun x => by
          have h1 := hall x.1 x.2; simpa [extend, hS x.2] using h1
        have hmem : extend Λ σ_Λ ∈ {σ' : Site → Bool | ∀ x ∈ S, σ' x = τ x} := hall
        rw [Set.indicator_of_mem hmem]
        simp only [hall', implies_true, ↓reduceIte]
      · have hall' : ¬ ∀ x : S, σ_Λ ⟨x.1, hS x.2⟩ = τ x.1 := fun hc =>
          hall fun x hxS => by simpa [extend, hS hxS] using hc ⟨x, hxS⟩
        have hnmem : extend Λ σ_Λ ∉ {σ' : Site → Bool | ∀ x ∈ S, σ' x = τ x} := hall
        rw [Set.indicator_of_notMem hnmem]
        simp only [hall', ↓reduceIte]
    · intro σ_Λ _
      exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  let g₀ : Site → ℝ := 0
  have hg₀_U : ∀ x ∈ U, g₀ x = 0 := fun _ _ => rfl
  let P₀ : (B_lat → Bool) → ℝ := fun ζ =>
    assignmentMass (couplingLaw J_lat Λ g₀ : Measure _) B_lat (extend B_lat ζ)
  have hP₀_nn : ∀ ζ, 0 ≤ P₀ ζ := fun _ => ENNReal.toReal_nonneg
  have hK_sand : ∀ (ζ : B_lat → Bool) (δ : {u : Λ // ¬ subInSiteSet Λ U u} → Bool),
      Real.exp (-C_sep) * P₀ ζ ≤ K ζ δ ∧ K ζ δ ≤ Real.exp C_sep * P₀ ζ := by
    intro ζ δ
    let τ_ζδ : Site → Bool := fun x =>
      if hxB : x ∈ B_lat then ζ ⟨x, hxB⟩
      else if hxΛ : x ∈ Λ then
        if hxU : x ∈ U then true else δ ⟨⟨x, hxΛ⟩, hxU⟩
      else true
    have hτ_on_B : ∀ x ∈ B_lat, τ_ζδ x = extend B_lat ζ x := fun x hxB => by
      simp only [τ_ζδ, extend, hxB, ↓reduceDIte]
    have hτ_on_D : ∀ (x : Site) (hxD : x ∈ D_lat),
        τ_ζδ x = δ ⟨⟨x, (Finset.mem_sdiff.mp hxD).1⟩, (Finset.mem_sdiff.mp hxD).2⟩ := by
      intro x hxD
      obtain ⟨hxΛ, hxnU⟩ := Finset.mem_sdiff.mp hxD
      have hxnB : x ∉ B_lat := fun hxB => hxnU (hB_sub hxB)
      simp only [τ_ζδ, hxnB, hxΛ, hxnU, ↓reduceDIte]
    have hPB_eq : assignmentMass (couplingLaw J_lat Λ g₀ : Measure _) B_lat τ_ζδ = P₀ ζ := by
      rw [hprob_Λ g₀ B_lat hB_sub_Λ τ_ζδ]
      dsimp only [P₀]; rw [hprob_Λ g₀ B_lat hB_sub_Λ (extend B_lat ζ)]
      congr 1; funext σ_Λ
      have hiff : (∀ x : B_lat, σ_Λ ⟨x.1, hB_sub_Λ x.2⟩ = τ_ζδ x.1) ↔
          (∀ x : B_lat, σ_Λ ⟨x.1, hB_sub_Λ x.2⟩ = extend B_lat ζ x.1) :=
        forall_congr' fun x => by rw [hτ_on_B x.1 x.2]
      exact if_ctx_congr hiff (fun _ => rfl) (fun _ => rfl)
    have hD_sub_Λ : D_lat ⊆ Λ := Finset.sdiff_subset
    have hBD_sub_Λ : B_lat ∪ D_lat ⊆ Λ := Finset.union_subset hB_sub_Λ hD_sub_Λ
    let ind_D : ({u : Λ // ¬ subInSiteSet Λ U u} → Bool) → ℝ :=
      fun δ' => if ∀ v, δ' v = δ v then 1 else 0
    have hPD_pos : 0 < assignmentMass (couplingLaw J_lat Λ g₀ : Measure _) D_lat τ_ζδ := by
      rw [hprob_Λ g₀ D_lat hD_sub_Λ τ_ζδ]
      unfold gibbsMean
      refine div_pos ?_ (partitionFn_pos _ _)
      let σ_match : Λ → Bool := fun u => τ_ζδ u.1
      refine Finset.sum_pos'
        (fun σ_Λ _ => by
          dsimp only
          split_ifs
          · exact (mul_pos (weight_pos _ _ _) zero_lt_one).le
          · rw [mul_zero])
        ⟨σ_match, Finset.mem_univ _, ?_⟩
      have hall : ∀ x : D_lat, σ_match ⟨x.1, hD_sub_Λ x.2⟩ = τ_ζδ x.1 := fun _ => rfl
      simp only [hall, implies_true, ↓reduceIte, mul_one]
      exact weight_pos _ _ _
    have hPB_pos : 0 < P₀ ζ := by
      rw [← hPB_eq, hprob_Λ g₀ B_lat hB_sub_Λ τ_ζδ]
      unfold gibbsMean
      refine div_pos ?_ (partitionFn_pos _ _)
      let σ_match : Λ → Bool := fun u => τ_ζδ u.1
      refine Finset.sum_pos'
        (fun σ_Λ _ => by
          dsimp only
          split_ifs
          · exact (mul_pos (weight_pos _ _ _) zero_lt_one).le
          · rw [mul_zero])
        ⟨σ_match, Finset.mem_univ _, ?_⟩
      have hall : ∀ x : B_lat, σ_match ⟨x.1, hB_sub_Λ x.2⟩ = τ_ζδ x.1 := fun _ => rfl
      simp only [hall, implies_true, ↓reduceIte, mul_one]
      exact weight_pos _ _ _
    have hK_pos : 0 < K ζ δ := by
      dsimp only [K]; unfold gibbsMean
      refine div_pos ?_ (partitionFn_pos _ _)
      let ξ_match : {u : Λ // subInSiteSet Λ U u} → Bool := fun u =>
        if hxB : u.1.1 ∈ B_lat then ζ ⟨u.1.1, hxB⟩ else true
      refine Finset.sum_pos'
        (fun ξ_U _ => by
          dsimp only [ind_B]
          split_ifs
          · exact (mul_pos (weight_pos _ _ _) zero_lt_one).le
          · rw [mul_zero])
        ⟨ξ_match, Finset.mem_univ _, ?_⟩
      have hm : ind_B ζ ξ_match = 1 := by
        dsimp only [ind_B]
        have hall_x : ∀ x : B_lat, ξ_match ⟨⟨x.1, hB_sub_Λ x.2⟩, hB_sub x.2⟩ = ζ x := fun x => by
          dsimp only [ξ_match]
          simp only [x.2, ↓reduceDIte]
        simp only [hall_x, implies_true, ↓reduceIte]
      rw [hm, mul_one]; exact weight_pos _ _ _
    have hPBD_eq :
        assignmentMass (couplingLaw J_lat Λ g₀ : Measure _) (B_lat ∪ D_lat) τ_ζδ =
        assignmentMass (couplingLaw J_lat Λ g₀ : Measure _) D_lat τ_ζδ * K ζ δ := by
      rw [hprob_Λ g₀ (B_lat ∪ D_lat) hBD_sub_Λ τ_ζδ, hprob_Λ g₀ D_lat hD_sub_Λ τ_ζδ]
      unfold gibbsMean
      have hZ_Λ := partitionFn_pos J_Λ (fun u : Λ => g₀ u.1)
      have hsplit_BD := sum_weight_split (subInSiteSet Λ U) J_Λ hJ_Λ_symm (fun u : Λ => g₀ u.1)
        (ind_B ζ) ind_D
      have hsplit_D := sum_weight_split (subInSiteSet Λ U) J_Λ hJ_Λ_symm (fun u : Λ => g₀ u.1)
        (fun _ => 1) ind_D
      have hlhs_congr :
          (∑ σ_Λ : Λ → Bool, weight J_Λ (fun u : Λ => g₀ u.1) σ_Λ *
            (if ∀ x : ↥(B_lat ∪ D_lat), σ_Λ ⟨x.1, hBD_sub_Λ x.2⟩ = τ_ζδ x.1 then 1 else 0)) =
          ∑ σ_Λ : Λ → Bool, weight J_Λ (fun u : Λ => g₀ u.1) σ_Λ *
            ((ind_B ζ fun v => σ_Λ v.1) * ind_D fun v => σ_Λ v.1) := by
        refine Finset.sum_congr rfl fun σ_Λ _ => ?_
        congr 1
        dsimp only [ind_B, ind_D]
        have hiff : (∀ x : ↥(B_lat ∪ D_lat), σ_Λ ⟨x.1, hBD_sub_Λ x.2⟩ = τ_ζδ x.1) ↔
            ((∀ x : B_lat, σ_Λ ⟨x.1, hB_sub_Λ x.2⟩ = ζ x) ∧
             (∀ v : {u : Λ // ¬ subInSiteSet Λ U u}, σ_Λ v.1 = δ v)) := by
          constructor
          · intro hall
            refine ⟨fun x => ?_, fun v => ?_⟩
            · have h1 := hall ⟨x.1, Finset.mem_union_left _ x.2⟩
              have h2 : τ_ζδ x.1 = ζ x := by simp only [τ_ζδ, x.2, ↓reduceDIte]
              exact h1.trans h2
            · have hvD : v.1.1 ∈ D_lat := Finset.mem_sdiff.mpr ⟨v.1.2, v.2⟩
              have h1 := hall ⟨v.1.1, Finset.mem_union_right _ hvD⟩
              exact h1.trans (hτ_on_D v.1.1 hvD)
          · rintro ⟨hB, hD⟩ ⟨x, hxBD⟩
            rcases Finset.mem_union.mp hxBD with hxB | hxD
            · have h1 := hB ⟨x, hxB⟩
              have h2 : τ_ζδ x = ζ ⟨x, hxB⟩ := by simp only [τ_ζδ, hxB, ↓reduceDIte]
              exact h1.trans h2.symm
            · obtain ⟨hxΛ, hxnU⟩ := Finset.mem_sdiff.mp hxD
              have h1 := hD ⟨⟨x, hxΛ⟩, hxnU⟩
              exact h1.trans (hτ_on_D x hxD).symm
        by_cases h1 : ∀ x : B_lat, σ_Λ ⟨x.1, hB_sub_Λ x.2⟩ = ζ x
        · by_cases h2 : ∀ v : {u : Λ // ¬ subInSiteSet Λ U u}, σ_Λ v.1 = δ v
          · simp only [hiff.mpr ⟨h1, h2⟩, h1, h2, implies_true, ↓reduceIte, mul_one]
          · have hn : ¬ ∀ x : ↥(B_lat ∪ D_lat), σ_Λ ⟨x.1, hBD_sub_Λ x.2⟩ = τ_ζδ x.1 :=
              fun hc => h2 (hiff.mp hc).2
            simp only [hn, h1, h2, ↓reduceIte, mul_zero]
        · have hn : ¬ ∀ x : ↥(B_lat ∪ D_lat), σ_Λ ⟨x.1, hBD_sub_Λ x.2⟩ = τ_ζδ x.1 :=
            fun hc => h1 (hiff.mp hc).1
          simp only [hn, h1, ↓reduceIte, zero_mul]
      have hrhs_congr :
          (∑ σ_Λ : Λ → Bool, weight J_Λ (fun u : Λ => g₀ u.1) σ_Λ *
            (if ∀ x : D_lat, σ_Λ ⟨x.1, hD_sub_Λ x.2⟩ = τ_ζδ x.1 then 1 else 0)) =
          ∑ σ_Λ : Λ → Bool, weight J_Λ (fun u : Λ => g₀ u.1) σ_Λ *
            ((1 : ℝ) * ind_D fun v => σ_Λ v.1) := by
        refine Finset.sum_congr rfl fun σ_Λ _ => ?_
        congr 1; rw [one_mul]; dsimp only [ind_D]
        have hiff : (∀ x : D_lat, σ_Λ ⟨x.1, hD_sub_Λ x.2⟩ = τ_ζδ x.1) ↔
            (∀ v : {u : Λ // ¬ subInSiteSet Λ U u}, σ_Λ v.1 = δ v) := by
          constructor
          · intro hall v
            have hvD : v.1.1 ∈ D_lat := Finset.mem_sdiff.mpr ⟨v.1.2, v.2⟩
            exact (hall ⟨v.1.1, hvD⟩).trans (hτ_on_D v.1.1 hvD)
          · intro hD ⟨x, hxD⟩
            obtain ⟨hxΛ, hxnU⟩ := Finset.mem_sdiff.mp hxD
            exact (hD ⟨⟨x, hxΛ⟩, hxnU⟩).trans (hτ_on_D x hxD).symm
        exact if_ctx_congr hiff (fun _ => rfl) (fun _ => rfl)
      rw [hlhs_congr, hrhs_congr, hsplit_BD, hsplit_D]
      rw [Finset.sum_eq_single δ, Finset.sum_eq_single δ]
      · simp only [ind_D, eq_self, implies_true, ↓reduceIte, one_mul, mul_one, hind_qU g₀ hg₀_U δ]
        dsimp only [K]; unfold gibbsMean partitionFn
        have hZ_in := partitionFn_pos (fun u w : {v : Λ // subInSiteSet Λ U v} => J_Λ u.1 w.1) (g_in_U δ)
        unfold partitionFn at hZ_in
        field_simp [hZ_Λ.ne', hZ_in.ne']
      · intro δ' _ hne
        have hnot : ¬ ∀ v, δ' v = δ v := fun h => hne (funext h)
        simp only [ind_D, hnot, ↓reduceIte, zero_mul, mul_zero]
      · intro h; exact absurd (Finset.mem_univ δ) h
      · intro δ' _ hne
        have hnot : ¬ ∀ v, δ' v = δ v := fun h => hne (funext h)
        simp only [ind_D, hnot, ↓reduceIte, zero_mul, mul_zero]
      · intro h; exact absurd (Finset.mem_univ δ) h
    have hlo_bound := hsep0 τ_ζδ
    unfold logOdds at hlo_bound
    rw [hPBD_eq, hPB_eq] at hlo_bound
    have hcancel : (assignmentMass (couplingLaw J_lat Λ g₀ : Measure _) D_lat τ_ζδ * K ζ δ) /
        (P₀ ζ * assignmentMass (couplingLaw J_lat Λ g₀ : Measure _) D_lat τ_ζδ) =
        K ζ δ / P₀ ζ := by
      field_simp [hPD_pos.ne', hPB_pos.ne']
    rw [hcancel] at hlo_bound
    obtain ⟨hlog_lo, hlog_hi⟩ := abs_le.mp hlo_bound
    have hdiv_pos : 0 < K ζ δ / P₀ ζ := div_pos hK_pos hPB_pos
    constructor
    · have h1 := Real.exp_le_exp.mpr hlog_lo
      rw [Real.exp_log hdiv_pos, le_div_iff₀ hPB_pos] at h1
      exact h1
    · have h1 := Real.exp_le_exp.mpr hlog_hi
      rw [Real.exp_log hdiv_pos, div_le_iff₀ hPB_pos] at h1
      exact h1
  let E₀ : ℝ := ∑ ζ : B_lat → Bool, P₀ ζ * Φ_B ζ
  refine ⟨E₀, Finset.sum_nonneg fun ζ _ => mul_nonneg (hP₀_nn ζ) (hΦ_B_nn ζ), fun g_lat hgU => ?_⟩
  let F_U : ({u : Λ // subInSiteSet Λ U u} → Bool) → ℝ :=
    fun ξ_U => ∑ ζ : B_lat → Bool, ind_B ζ ξ_U * Φ_B ζ
  have hF_U_eq : ∀ σ_Λ : Λ → Bool,
      Φ_B (fun x : B_lat => σ_Λ ⟨x.1, hB_sub_Λ x.2⟩) = (F_U fun u => σ_Λ u.1) * 1 := by
    intro σ_Λ
    rw [mul_one]; dsimp only [F_U, ind_B]
    symm
    rw [Finset.sum_eq_single (fun x : B_lat => σ_Λ ⟨x.1, hB_sub_Λ x.2⟩)]
    · simp only [eq_self, implies_true, ↓reduceIte, one_mul]
    · intro ζ _ hne
      have hnot : ¬ ∀ x : B_lat, σ_Λ ⟨x.1, hB_sub_Λ x.2⟩ = ζ x := fun hall =>
        hne (funext hall).symm
      simp only [hnot, ↓reduceIte, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hZ_Λ := partitionFn_pos J_Λ (fun x : Λ => g_lat x.1)
  have hsplit1 := sum_weight_split (subInSiteSet Λ U) J_Λ hJ_Λ_symm (fun x : Λ => g_lat x.1) F_U (fun _ => 1)
  have hsplit2 := sum_weight_split (subInSiteSet Λ U) J_Λ hJ_Λ_symm (fun x : Λ => g_lat x.1) (fun _ => 1) (fun _ => 1)
  have hinner_K : ∀ δ : {u : Λ // ¬ subInSiteSet Λ U u} → Bool,
      (∑ ξ_U : {u : Λ // subInSiteSet Λ U u} → Bool,
        weight (fun u w : {v : Λ // subInSiteSet Λ U v} => J_Λ u.1 w.1)
          (inducedField (subInSiteSet Λ U) J_Λ (fun x : Λ => g_lat x.1) δ) ξ_U * F_U ξ_U) =
      (∑ ζ : B_lat → Bool, K ζ δ * Φ_B ζ) *
        (∑ ξ_U : {u : Λ // subInSiteSet Λ U u} → Bool,
          weight (fun u w : {v : Λ // subInSiteSet Λ U v} => J_Λ u.1 w.1)
            (inducedField (subInSiteSet Λ U) J_Λ (fun x : Λ => g_lat x.1) δ) ξ_U * 1) := by
    intro δ
    rw [hind_qU g_lat hgU δ]
    set Z_in := partitionFn (fun u w : {v : Λ // subInSiteSet Λ U v} => J_Λ u.1 w.1) (g_in_U δ)
    have hZ_in_pos : 0 < Z_in := partitionFn_pos _ _
    have hZ_in_eq : (∑ ξ_U, weight (fun u w : {v : Λ // subInSiteSet Λ U v} => J_Λ u.1 w.1) (g_in_U δ) ξ_U * 1) =
        Z_in := by simp [Z_in, partitionFn]
    rw [hZ_in_eq]
    dsimp only [F_U, K]
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ζ _ => ?_
    rw [← Finset.sum_mul]
    unfold gibbsMean
    change _ = ((∑ ξ_U, weight _ (g_in_U δ) ξ_U * ind_B ζ ξ_U) / Z_in * Φ_B ζ) * Z_in
    field_simp [hZ_in_pos.ne']
  unfold gibbsMean
  have hnum_eq :
      (∑ σ_Λ : Λ → Bool, weight J_Λ (fun x : Λ => g_lat x.1) σ_Λ *
        Φ_B (fun x : B_lat => σ_Λ ⟨x.1, hB_sub_Λ x.2⟩)) =
      ∑ δ, outerWeight (subInSiteSet Λ U) J_Λ (fun x : Λ => g_lat x.1) δ *
        ((∑ ζ : B_lat → Bool, K ζ δ * Φ_B ζ) *
          ∑ ξ_U, weight (fun u w : {v : Λ // subInSiteSet Λ U v} => J_Λ u.1 w.1)
            (inducedField (subInSiteSet Λ U) J_Λ (fun x : Λ => g_lat x.1) δ) ξ_U * 1) := by
    simp_rw [hF_U_eq]; rw [hsplit1]
    refine Finset.sum_congr rfl fun δ _ => ?_
    rw [one_mul, hinner_K δ]
  have hden_eq : partitionFn J_Λ (fun x : Λ => g_lat x.1) =
      ∑ δ, outerWeight (subInSiteSet Λ U) J_Λ (fun x : Λ => g_lat x.1) δ *
        (∑ ξ_U, weight (fun u w : {v : Λ // subInSiteSet Λ U v} => J_Λ u.1 w.1)
          (inducedField (subInSiteSet Λ U) J_Λ (fun x : Λ => g_lat x.1) δ) ξ_U * 1) := by
    unfold partitionFn
    have h1 : (∑ σ_Λ : Λ → Bool, weight J_Λ (fun x : Λ => g_lat x.1) σ_Λ) =
        ∑ σ_Λ : Λ → Bool, weight J_Λ (fun x : Λ => g_lat x.1) σ_Λ * (1 * 1) := by simp
    rw [h1, hsplit2]
    refine Finset.sum_congr rfl fun δ _ => by rw [one_mul]
  rw [hnum_eq]
  constructor
  · rw [le_div_iff₀ hZ_Λ, hden_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun δ _ => ?_
    have hout_nn : 0 ≤ outerWeight (subInSiteSet Λ U) J_Λ (fun x : Λ => g_lat x.1) δ := (Real.exp_pos _).le
    have hZin_nn : 0 ≤ ∑ ξ_U, weight (fun u w : {v : Λ // subInSiteSet Λ U v} => J_Λ u.1 w.1)
        (inducedField (subInSiteSet Λ U) J_Λ (fun x : Λ => g_lat x.1) δ) ξ_U * 1 :=
      Finset.sum_nonneg fun _ _ => by simp [(weight_pos _ _ _).le]
    have hsum_lo : Real.exp (-C_sep) * E₀ ≤ ∑ ζ : B_lat → Bool, K ζ δ * Φ_B ζ := by
      dsimp only [E₀]; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ζ _ => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hK_sand ζ δ).1 (hΦ_B_nn ζ)
    calc Real.exp (-C_sep) * E₀ *
          (outerWeight (subInSiteSet Λ U) J_Λ (fun x : Λ => g_lat x.1) δ *
            ∑ ξ_U, weight _ _ ξ_U * 1)
        = outerWeight (subInSiteSet Λ U) J_Λ (fun x : Λ => g_lat x.1) δ *
            ((Real.exp (-C_sep) * E₀) * ∑ ξ_U, weight _ _ ξ_U * 1) := by ring
      _ ≤ outerWeight (subInSiteSet Λ U) J_Λ (fun x : Λ => g_lat x.1) δ *
            ((∑ ζ : B_lat → Bool, K ζ δ * Φ_B ζ) * ∑ ξ_U, weight _ _ ξ_U * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsum_lo hZin_nn) hout_nn
  · rw [div_le_iff₀ hZ_Λ, hden_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun δ _ => ?_
    have hout_nn : 0 ≤ outerWeight (subInSiteSet Λ U) J_Λ (fun x : Λ => g_lat x.1) δ := (Real.exp_pos _).le
    have hZin_nn : 0 ≤ ∑ ξ_U, weight (fun u w : {v : Λ // subInSiteSet Λ U v} => J_Λ u.1 w.1)
        (inducedField (subInSiteSet Λ U) J_Λ (fun x : Λ => g_lat x.1) δ) ξ_U * 1 :=
      Finset.sum_nonneg fun _ _ => by simp [(weight_pos _ _ _).le]
    have hsum_hi : ∑ ζ : B_lat → Bool, K ζ δ * Φ_B ζ ≤ Real.exp C_sep * E₀ := by
      dsimp only [E₀]; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ζ _ => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hK_sand ζ δ).2 (hΦ_B_nn ζ)
    calc outerWeight (subInSiteSet Λ U) J_Λ (fun x : Λ => g_lat x.1) δ *
          ((∑ ζ : B_lat → Bool, K ζ δ * Φ_B ζ) * ∑ ξ_U, weight _ _ ξ_U * 1)
        ≤ outerWeight (subInSiteSet Λ U) J_Λ (fun x : Λ => g_lat x.1) δ *
            ((Real.exp C_sep * E₀) * ∑ ξ_U, weight _ _ ξ_U * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsum_hi hZin_nn) hout_nn
      _ = Real.exp C_sep * E₀ *
            (outerWeight (subInSiteSet Λ U) J_Λ (fun x : Λ => g_lat x.1) δ *
              ∑ ξ_U, weight _ _ ξ_U * 1) := by ring

theorem homog_J3_eta_sandwich
    {F G : FiniteGraph V} (g_ext : V → ℝ) {ι : Site → Option V} {β' C_sep : ℝ}
    {z : Site} {R : ℕ} {B_lat : Finset Site}
    (hβ' : 0 ≤ β') (hR : 2 ≤ R) (hHom : IsHomogeneousInCube F ι β' z R)
    (hsub : G.IsSubgraph F) (_hC_sep : 0 ≤ C_sep)
    (hB_sub : B_lat ⊆ openCube z (R - 1))
    (hg0 : ∀ x ∈ closedCube z (R - 1), ∀ v : V, ι x = some v → g_ext v = 0)
    (hsep : ∀ (J_lat : Site → Site → ℝ), IsCoupling 0 β' J_lat →
      ∀ (g_lat : Site → ℝ) (τ : Site → Bool),
        |logOdds (couplingLaw J_lat (closedCube z (R - 1)) g_lat : Measure _)
          B_lat (closedCube z (R - 1) \ openCube z (R - 1)) τ| ≤ C_sep)
    (Φ : (V → Bool) → ℝ) (hΦ_nn : ∀ σ, 0 ≤ Φ σ)
    (hΦ_dep : ∀ σ₁ σ₂ : V → Bool,
      (∀ x ∈ B_lat, ∀ v : V, ι x = some v → σ₁ v = σ₂ v) → Φ σ₁ = Φ σ₂) :
    let join := (Equiv.piEquivPiSubtypeProd (inSiteSet ι (closedCube z (R - 1))) (fun _ => Bool)).symm
    ∃ E₀ : ℝ, 0 ≤ E₀ ∧
      ∀ η : {v : V // ¬ inSiteSet ι (closedCube z (R - 1)) v} → Bool,
        Real.exp (-C_sep) * E₀ ≤
          gibbsMean (fun u w : {v : V // inSiteSet ι (closedCube z (R - 1)) v} => G.J u.1 w.1)
            (inducedField (inSiteSet ι (closedCube z (R - 1))) G.J g_ext η) (fun ξ => Φ (join (ξ, η))) ∧
        gibbsMean (fun u w : {v : V // inSiteSet ι (closedCube z (R - 1)) v} => G.J u.1 w.1)
          (inducedField (inSiteSet ι (closedCube z (R - 1))) G.J g_ext η) (fun ξ => Φ (join (ξ, η))) ≤
          Real.exp C_sep * E₀ := by
  intro join
  let Λ := closedCube z (R - 1)
  let U := openCube z (R - 1)
  have hU_sub_Λ : U ⊆ Λ := fun x hx => by
    rw [mem_openCube_iff_supDist z x (by omega)] at hx
    rw [mem_closedCube_iff_supDist]; omega
  have hB_sub_Λ : B_lat ⊆ Λ := hB_sub.trans hU_sub_Λ
  have hΛR : Λ ⊆ closedCube z R := AppA1Local261GProof.closedCube_mono z (Nat.sub_le R 1)
  let toV : Λ → {v : V // inSiteSet ι Λ v} := fun x =>
    let hs := hHom.emb_some x.1 (hΛR x.2)
    ⟨(ι x.1).get hs, ⟨x.1, x.2, (Option.some_get hs).symm⟩⟩
  have htoV_some : ∀ x : Λ, ι x.1 = some (toV x).1 := fun x =>
    (Option.some_get (hHom.emb_some x.1 (hΛR x.2))).symm
  have hbij : Function.Bijective toV := by
    refine ⟨fun x₁ x₂ heq => ?_, ?_⟩
    · have hval : (toV x₁).1 = (toV x₂).1 := congrArg Subtype.val heq
      have hι : ι x₁.1 = ι x₂.1 := by rw [htoV_some x₁, htoV_some x₂, hval]
      exact Subtype.ext (hHom.emb_inj x₁.1 (hΛR x₁.2) x₂.1 (hΛR x₂.2) hι)
    · rintro ⟨v, x, hxΛ, hιx⟩
      refine ⟨⟨x, hxΛ⟩, Subtype.ext ?_⟩
      have h1 := htoV_some ⟨x, hxΛ⟩
      rw [hιx] at h1; exact Option.some.inj h1.symm
  let embΛ : Λ ≃ {v : V // inSiteSet ι Λ v} := Equiv.ofBijective toV hbij
  let J_lat : Site → Site → ℝ := fun x y =>
    if hx : x ∈ Λ then if hy : y ∈ Λ then G.J (embΛ ⟨x, hx⟩).1 (embΛ ⟨y, hy⟩).1 else 0 else 0
  have hJ_lat_coup : IsCoupling 0 β' J_lat := by
    refine ⟨fun x y => ?_, fun x y hnadj => ?_, fun x y hadj => ?_⟩
    · by_cases hx : x ∈ Λ
      · by_cases hy : y ∈ Λ
        · simp only [J_lat, hx, hy, ↓reduceDIte]; exact G.symm _ _
        · simp only [J_lat, hx, hy, ↓reduceDIte]
      · by_cases hy : y ∈ Λ <;> simp only [J_lat, hx, hy, ↓reduceDIte]
    · by_cases hx : x ∈ Λ
      · by_cases hy : y ∈ Λ
        · simp only [J_lat, hx, hy, ↓reduceDIte]
          have hx_lt : supDist x z < R := by
            have := (mem_closedCube_iff_supDist z x (R - 1)).mp hx; omega
          have hF0 : F.J (embΛ ⟨x, hx⟩).1 (embΛ ⟨y, hy⟩).1 = 0 := by
            rw [hHom.interior_bonds x hx_lt (embΛ ⟨x, hx⟩).1 (htoV_some ⟨x, hx⟩) (embΛ ⟨y, hy⟩).1]
            have hnex : ¬ ∃ y' ∈ closedCube z R, ι y' = some (embΛ ⟨y, hy⟩).1 ∧ Adjacent x y' := by
              rintro ⟨y', hy'R, hιy', hadj⟩
              have heq := hHom.emb_inj y' hy'R y (hΛR hy) (hιy'.trans (htoV_some ⟨y, hy⟩).symm)
              exact hnadj (heq ▸ hadj)
            simp only [hnex, ↓reduceIte]
          exact le_antisymm ((hsub _ _).trans_eq hF0) (G.nonneg _ _)
        · simp only [J_lat, hx, hy, ↓reduceDIte]
      · simp only [J_lat, hx, ↓reduceDIte]
    · by_cases hx : x ∈ Λ
      · by_cases hy : y ∈ Λ
        · simp only [J_lat, hx, hy, ↓reduceDIte]
          refine ⟨G.nonneg _ _, (hsub _ _).trans ?_⟩
          have hx_lt : supDist x z < R := by
            have := (mem_closedCube_iff_supDist z x (R - 1)).mp hx; omega
          rw [hHom.interior_bonds x hx_lt (embΛ ⟨x, hx⟩).1 (htoV_some ⟨x, hx⟩) (embΛ ⟨y, hy⟩).1]
          have hex : ∃ y' ∈ closedCube z R, ι y' = some (embΛ ⟨y, hy⟩).1 ∧ Adjacent x y' :=
            ⟨y, hΛR hy, htoV_some ⟨y, hy⟩, hadj⟩
          simp only [hex, ↓reduceIte, le_rfl]
        · simp only [J_lat, hx, hy, ↓reduceDIte, le_rfl, hβ', and_self]
      · simp only [J_lat, hx, ↓reduceDIte, le_rfl, hβ', and_self]
  let Φ_B : (B_lat → Bool) → ℝ := fun ζ =>
    Φ (fun v =>
      if hp : inSiteSet ι Λ v then
        let xΛ := embΛ.symm ⟨v, hp⟩
        if hxB : xΛ.1 ∈ B_lat then ζ ⟨xΛ.1, hxB⟩ else true
      else true)
  have hΦ_B_nn : ∀ ζ, 0 ≤ Φ_B ζ := fun _ => hΦ_nn _
  have hΦ_eq_B : ∀ (ξ : {v : V // inSiteSet ι Λ v} → Bool) (η : {v : V // ¬ inSiteSet ι Λ v} → Bool),
      Φ (join (ξ, η)) = Φ_B (fun x : B_lat => ξ (embΛ ⟨x.1, hB_sub_Λ x.2⟩)) := by
    intro ξ η
    dsimp only [Φ_B]
    refine hΦ_dep _ _ fun x hxB v hιx => ?_
    have hxΛ : x ∈ Λ := hB_sub_Λ hxB
    have hemb : (embΛ ⟨x, hxΛ⟩).1 = v := by
      have h1 := htoV_some ⟨x, hxΛ⟩
      rw [hιx] at h1; exact Option.some.inj h1.symm
    have hpv : inSiteSet ι Λ v := hemb ▸ (embΛ ⟨x, hxΛ⟩).2
    have hpv' : inSiteSet ι (closedCube z (R - 1)) v := hpv
    have hsymm : embΛ.symm ⟨v, hpv⟩ = ⟨x, hxΛ⟩ := by
      apply embΛ.injective
      rw [Equiv.apply_symm_apply]
      exact Subtype.ext hemb.symm
    have hjoin : join (ξ, η) v = ξ ⟨v, hpv⟩ := by
      simp [join, Equiv.piEquivPiSubtypeProd, hpv']
    rw [hjoin]
    simp only [hpv, ↓reduceDIte]
    rw [hsymm]
    simp only [hxB]
    congr 1
    exact Subtype.ext hemb.symm
  let g_of : ({v : V // ¬ inSiteSet ι Λ v} → Bool) → Site → ℝ := fun η x =>
    if hx : x ∈ Λ then inducedField (inSiteSet ι Λ) G.J g_ext η (embΛ ⟨x, hx⟩) else 0
  have hg_zero_on_U : ∀ (η : {v : V // ¬ inSiteSet ι Λ v} → Bool) (x : Site), x ∈ U → g_of η x = 0 := by
    intro η x hxU
    have hxΛ : x ∈ Λ := hU_sub_Λ hxU
    simp only [g_of, hxΛ, ↓reduceDIte, inducedField]
    have hg_x0 : g_ext (embΛ ⟨x, hxΛ⟩).1 = 0 :=
      hg0 x hxΛ (embΛ ⟨x, hxΛ⟩).1 (htoV_some ⟨x, hxΛ⟩)
    rw [hg_x0, zero_add]
    refine Finset.sum_eq_zero fun w _ => ?_
    have hx_lt_R1 : supDist x z < R - 1 :=
      (mem_openCube_iff_supDist z x (by omega)).mp hxU
    have hF0 : F.J (embΛ ⟨x, hxΛ⟩).1 w.1 = 0 := by
      rw [hHom.interior_bonds x (by omega) (embΛ ⟨x, hxΛ⟩).1 (htoV_some ⟨x, hxΛ⟩) w.1]
      have hnex : ¬ ∃ y ∈ closedCube z R, ι y = some w.1 ∧ Adjacent x y := by
        rintro ⟨y, _, hιy, hadj⟩
        have hyΛ : y ∈ Λ := by
          rw [mem_closedCube_iff_supDist]
          have hd1 : supDist y x ≤ 1 := by
            rw [supDist_symm]; exact supDist_le_one_of_adjacent hadj
          have hd2 := supDist_triangle y x z
          omega
        exact w.2 ⟨y, hyΛ, hιy⟩
      simp only [hnex, ↓reduceIte]
    have hG0 : G.J (embΛ ⟨x, hxΛ⟩).1 w.1 = 0 :=
      le_antisymm ((hsub _ _).trans_eq hF0) (G.nonneg _ _)
    rw [hG0, zero_mul]
  obtain ⟨E₀, hE₀_nn, hE₀_sand⟩ :=
    couplingLaw_markov_sandwich hU_sub_Λ hB_sub (fun x y => hJ_lat_coup.symm x y)
      (hsep J_lat hJ_lat_coup 0) Φ_B hΦ_B_nn
  refine ⟨E₀, hE₀_nn, fun η => ?_⟩
  simp_rw [hΦ_eq_B]
  have hrel := gibbsMean_relabel embΛ
    (fun u w : Λ => J_lat u.1 w.1)
    (fun u w : {v : V // inSiteSet ι Λ v} => G.J u.1 w.1)
    (fun x : Λ => g_of η x.1)
    (inducedField (inSiteSet ι Λ) G.J g_ext η)
    (fun u w => by simp only [J_lat, u.2, w.2, ↓reduceDIte])
    (fun u => by simp only [g_of, u.2, ↓reduceDIte])
    (fun ξ : {v : V // inSiteSet ι Λ v} → Bool => Φ_B (fun x : B_lat => ξ (embΛ ⟨x.1, hB_sub_Λ x.2⟩)))
  simp only [Equiv.symm_apply_apply] at hrel
  rw [← hrel]
  exact hE₀_sand (g_of η) (hg_zero_on_U η)

end GhostAndHomogeneousHelpers

/-! ### 3. Tilted Frame, Finite-Box / Ghost Bridges, `(B.10)`–`(B.13)`, and FKG Mixing -/

section TiltedFrame

/-- Combined patch magnetic field `Φ(x) = ∑_i 1_{Q_{4r}(z_i)}(x) π_i(x)`. -/
noncomputable def patchField (r : ℕ) {n : ℕ} (z : Fin n → Site) (π : Fin n → Site → ℝ)
    (x : Site) : ℝ :=
  ∑ i : Fin n, if x ∈ closedCube (z i) (4 * r) then π i x else 0

/-- Patch magnetic field with patch `i₀` omitted (`Φ^{(i₀)}` in Lemma B.11). -/
noncomputable def patchFieldWithout {n : ℕ} (i₀ : Fin n) (r : ℕ) (z : Fin n → Site)
    (π : Fin n → Site → ℝ) (x : Site) : ℝ :=
  ∑ i ∈ Finset.univ.erase i₀, if x ∈ closedCube (z i) (4 * r) then π i x else 0

/-- Single-patch magnetic field `Φ_{i₀}(x) = 1_{Q_{4r}(z_{i₀})}(x) π_{i₀}(x)`. -/
noncomputable def singlePatchField {n : ℕ} (i₀ : Fin n) (r : ℕ) (z : Fin n → Site)
    (π : Fin n → Site → ℝ) (x : Site) : ℝ :=
  if x ∈ closedCube (z i₀) (4 * r) then π i₀ x else 0

/-- Radius `M_supp` such that `cube M` contains `closedCube (z i) (4 * r)` for all `i : Fin n`
whenever `M ≥ patchSupportRadius r z`. -/
def patchSupportRadius (r : ℕ) {n : ℕ} (z : Fin n → Site) : ℕ :=
  Finset.univ.sup (fun i : Fin n => supNorm (z i)) + 4 * r + 1

theorem mem_cube_iff_supNorm (x : Site) (M : ℕ) :
    x ∈ cube M ↔ supNorm x ≤ M := by
  simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc, supNorm, Finset.sup_le_iff,
    Finset.mem_univ, forall_true_left]
  refine forall_congr' fun _ => by omega

theorem closedCube_subset_cube {z₀ : Site} {R M : ℕ} (h : supNorm z₀ + R ≤ M) :
    closedCube z₀ R ⊆ cube M := by
  intro x hx
  rw [mem_cube_iff_supNorm]
  have hxz : supDist x z₀ ≤ R := (mem_closedCube_iff_supDist z₀ x R).mp hx
  have htri : supDist x 0 ≤ supDist x z₀ + supDist z₀ 0 := supDist_triangle x z₀ 0
  have h0 : ∀ w : Site, supDist w 0 = supNorm w := fun w => by simp [supDist]
  rw [h0, h0] at htri
  omega

theorem patch_closedCube_subset_cube {r M : ℕ} {n : ℕ} {z : Fin n → Site}
    (hM : patchSupportRadius r z ≤ M) (i : Fin n) :
    closedCube (z i) (4 * r) ⊆ cube M := by
  apply closedCube_subset_cube
  have h1 : supNorm (z i) ≤ Finset.univ.sup (fun j : Fin n => supNorm (z j)) :=
    Finset.le_sup (f := fun j : Fin n => supNorm (z j)) (Finset.mem_univ i)
  unfold patchSupportRadius at hM
  omega

theorem boundaryField_eq_zero_of_closedCube_subset_cube {β' : ℝ} {z₀ : Site} {R M : ℕ}
    (hsub : closedCube z₀ (R + 1) ⊆ cube M) {x : Site} (hx : x ∈ closedCube z₀ R) :
    boundaryField β' (cube M) (fun _ => 1) x = 0 := by
  unfold boundaryField
  have hempty : neighbours x \ cube M = ∅ := by
    rw [Finset.sdiff_eq_empty_iff_subset]
    intro y hy
    apply hsub
    rw [mem_closedCube_iff_supDist]
    have hadj : Adjacent x y := (Finset.mem_filter.mp hy).2
    have hd1 : supDist y x ≤ 1 := by
      rw [supDist_symm]; exact supDist_le_one_of_adjacent hadj
    have hd2 : supDist x z₀ ≤ R := (mem_closedCube_iff_supDist z₀ x R).mp hx
    exact (supDist_triangle y x z₀).trans (by omega)
  rw [hempty, Finset.sum_empty, mul_zero]

theorem patchField_nonneg (r : ℕ) {n : ℕ} (z : Fin n → Site) {π : Fin n → Site → ℝ}
    (hπ : ∀ i x, 0 ≤ π i x) (x : Site) :
    0 ≤ patchField r z π x :=
  Finset.sum_nonneg fun i _ => by
    by_cases h : x ∈ closedCube (z i) (4 * r) <;> simp [h, hπ i x]

theorem patchFieldWithout_nonneg {n : ℕ} (i₀ : Fin n) (r : ℕ) (z : Fin n → Site)
    {π : Fin n → Site → ℝ} (hπ : ∀ i x, 0 ≤ π i x) (x : Site) :
    0 ≤ patchFieldWithout i₀ r z π x :=
  Finset.sum_nonneg fun i _ => by
    by_cases h : x ∈ closedCube (z i) (4 * r) <;> simp [h, hπ i x]

theorem singlePatchField_nonneg {n : ℕ} (i₀ : Fin n) (r : ℕ) (z : Fin n → Site)
    {π : Fin n → Site → ℝ} (hπ : ∀ i x, 0 ≤ π i x) (x : Site) :
    0 ≤ singlePatchField i₀ r z π x := by
  unfold singlePatchField
  by_cases h : x ∈ closedCube (z i₀) (4 * r) <;> simp [h, hπ i₀ x]

theorem patchField_split {n : ℕ} (i₀ : Fin n) (r : ℕ) (z : Fin n → Site) (π : Fin n → Site → ℝ)
    (x : Site) :
    patchField r z π x = patchFieldWithout i₀ r z π x + singlePatchField i₀ r z π x := by
  unfold patchField patchFieldWithout singlePatchField
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), add_comm]

theorem patchField_eq_zero_of_far {r : ℕ} {n : ℕ} {z : Fin n → Site} (π : Fin n → Site → ℝ)
    {x : Site} (hfar : ∀ i : Fin n, 4 * r < supDist x (z i)) :
    patchField r z π x = 0 := by
  unfold patchField
  refine Finset.sum_eq_zero fun i _ => ite_eq_right_iff.mpr fun hx => ?_
  have h1 := (mem_closedCube_iff_supDist (z i) x (4 * r)).mp hx
  have h2 := hfar i
  omega

theorem patchFieldWithout_eq_zero_of_far {r : ℕ} {n : ℕ} {i₀ : Fin n} {z : Fin n → Site}
    (π : Fin n → Site → ℝ) {x : Site}
    (hfar : ∀ j : Fin n, j ≠ i₀ → 4 * r < supDist x (z j)) :
    patchFieldWithout i₀ r z π x = 0 := by
  unfold patchFieldWithout
  refine Finset.sum_eq_zero fun j hj => ite_eq_right_iff.mpr fun hx => ?_
  have h1 := (mem_closedCube_iff_supDist (z j) x (4 * r)).mp hx
  have h2 := hfar j (Finset.mem_erase.mp hj).1
  omega

theorem linearSpin_patchField_eq {r M : ℕ} {n : ℕ} {z : Fin n → Site} {π : Fin n → Site → ℝ}
    (hM : patchSupportRadius r z ≤ M) (τ : cube M → Bool) :
    linearSpin (fun v : cube M => patchField r z π v.1) τ =
      patchSpinSum r z π (extend (cube M) τ) := by
  unfold linearSpin patchField patchSpinSum
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsub := patch_closedCube_subset_cube hM i
  have h1 :
      (∑ v : cube M, (if v.1 ∈ closedCube (z i) (4 * r) then π i v.1 else 0) * spin (τ v)) =
      ∑ x ∈ cube M,
        (if x ∈ closedCube (z i) (4 * r) then π i x else 0) * spin (extend (cube M) τ x) := by
    rw [← Finset.sum_coe_sort (cube M)]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp [extend, v.2]
  rw [h1, ← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun x hx => ?_
    simp [hx]
  · intro x _ hnot; simp [hnot]

theorem continuous_patchSpinSum (r : ℕ) {n : ℕ} (z : Fin n → Site) (π : Fin n → Site → ℝ) :
    Continuous (patchSpinSum r z π) := by
  unfold patchSpinSum
  exact continuous_finsetSum Finset.univ fun i _ =>
    continuous_finsetSum (closedCube (z i) (4 * r)) fun x _ =>
      continuous_const.mul (continuous_spin_at x)

theorem abs_patchSpinSum_le_card {r : ℕ} {n : ℕ} {z : Fin n → Site} {π : Fin n → Site → ℝ}
    (hπ0 : ∀ i x, 0 ≤ π i x) (hπ1 : ∀ i, ∑ x ∈ closedCube (z i) (4 * r), π i x = 1)
    (σ : Site → Bool) :
    |patchSpinSum r z π σ| ≤ (n : ℝ) := by
  unfold patchSpinSum
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i : Fin n, |∑ x ∈ closedCube (z i) (4 * r), π i x * spin (σ x)|
      ≤ ∑ i : Fin n, ∑ x ∈ closedCube (z i) (4 * r), |π i x * spin (σ x)| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin n, ∑ x ∈ closedCube (z i) (4 * r), π i x := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
        rw [abs_mul, abs_of_nonneg (hπ0 i x)]
        cases σ x <;> simp [spin]
    _ = (n : ℝ) := by simp [hπ1]

/-! ### 3.1. Infinite-Volume Tilted Observables and Finite-Box Convergence -/

/-- Infinite-volume normalizing factor `⟨exp(b X)⟩^+_{β'}`. -/
noncomputable def tiltZ (β' b : ℝ) (r : ℕ) {n : ℕ} (z : Fin n → Site) (π : Fin n → Site → ℝ) : ℝ :=
  plusExpect β' (fun σ => Real.exp (b * patchSpinSum r z π σ))

/-- Log-Laplace transform `φ_{β'}(b) = log ⟨exp(b X)⟩^+_{β'}`. -/
noncomputable def tiltPhi (β' b : ℝ) (r : ℕ) {n : ℕ} (z : Fin n → Site) (π : Fin n → Site → ℝ) : ℝ :=
  Real.log (tiltZ β' b r z π)

/-- Infinite-volume tilted expectation `E_b[F] = ⟨exp(b X) F⟩^+_{β'} / ⟨exp(b X)⟩^+_{β'}`. -/
noncomputable def tiltExpect (β' b : ℝ) (r : ℕ) {n : ℕ} (z : Fin n → Site)
    (π : Fin n → Site → ℝ) (F : (Site → Bool) → ℝ) : ℝ :=
  plusExpect β' (fun σ => Real.exp (b * patchSpinSum r z π σ) * F σ) / tiltZ β' b r z π

noncomputable def tiltU (β' u : ℝ) (r : ℕ) {n : ℕ} (z : Fin n → Site)
    (π : Fin n → Site → ℝ) (x : Site) : ℝ :=
  tiltExpect β' u r z π (fun σ => spin (σ x))

noncomputable def tiltV (β' u : ℝ) (r : ℕ) {n : ℕ} (z : Fin n → Site)
    (π : Fin n → Site → ℝ) (x : Site) : ℝ :=
  tiltExpect β' (-u) r z π (fun σ => spin (σ x))

noncomputable def tiltW (β' u : ℝ) (r : ℕ) {n : ℕ} (z : Fin n → Site)
    (π : Fin n → Site → ℝ) (x : Site) : ℝ :=
  tiltU β' u r z π x - tiltV β' u r z π x

noncomputable def tiltRho (β' u : ℝ) (r : ℕ) {n : ℕ} (z : Fin n → Site)
    (π : Fin n → Site → ℝ) (x : Site) : ℝ :=
  tiltV β' u r z π x / tiltU β' u r z π x

noncomputable def tiltPairDelta (β' u : ℝ) (r : ℕ) {n : ℕ} (z : Fin n → Site)
    (π : Fin n → Site → ℝ) (x y : Site) : ℝ :=
  tiltExpect β' u r z π (fun σ => spin (σ x) * spin (σ y)) -
    tiltExpect β' (-u) r z π (fun σ => spin (σ x) * spin (σ y))

noncomputable def tiltEdgeDelta (β' u : ℝ) (r : ℕ) {n : ℕ} (z : Fin n → Site)
    (π : Fin n → Site → ℝ) (e : Site × Fin 3) : ℝ :=
  tiltPairDelta β' u r z π e.1 (e.1 + Pi.single e.2 1)

theorem tiltZ_ge_exp_neg {β' b : ℝ} {r : ℕ} {n : ℕ} {z : Fin n → Site} {π : Fin n → Site → ℝ}
    (hπ0 : ∀ i x, 0 ≤ π i x) (hπ1 : ∀ i, ∑ x ∈ closedCube (z i) (4 * r), π i x = 1) :
    Real.exp (-(|b| * (n : ℝ))) ≤ tiltZ β' b r z π ∧
    tiltZ β' b r z π ≤ Real.exp (|b| * (n : ℝ)) := by
  unfold tiltZ plusExpect
  let μ : Measure (Site → Bool) := (plusState β' : Measure (Site → Bool))
  have hcont : Continuous (fun σ : Site → Bool => Real.exp (b * patchSpinSum r z π σ)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_patchSpinSum r z π))
  have hub : ∀ σ : Site → Bool,
      Real.exp (-(|b| * (n : ℝ))) ≤ Real.exp (b * patchSpinSum r z π σ) ∧
      Real.exp (b * patchSpinSum r z π σ) ≤ Real.exp (|b| * (n : ℝ)) := fun σ => by
    have habs : |b * patchSpinSum r z π σ| ≤ |b| * (n : ℝ) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_patchSpinSum_le_card hπ0 hπ1 σ) (abs_nonneg b)
    exact ⟨Real.exp_le_exp.mpr (abs_le.mp habs).1, Real.exp_le_exp.mpr (abs_le.mp habs).2⟩
  have hint : Integrable (fun σ : Site → Bool => Real.exp (b * patchSpinSum r z π σ)) μ := by
    refine ⟨hcont.aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (C := Real.exp (|b| * (n : ℝ))) (Eventually.of_forall fun σ => ?_)⟩
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact (hub σ).2
  have hconst_lo : ∫ _ : Site → Bool, Real.exp (-(|b| * (n : ℝ))) ∂μ =
      Real.exp (-(|b| * (n : ℝ))) := by simp [μ]
  have hconst_hi : ∫ _ : Site → Bool, Real.exp (|b| * (n : ℝ)) ∂μ =
      Real.exp (|b| * (n : ℝ)) := by simp [μ]
  exact ⟨hconst_lo ▸ integral_mono (integrable_const _) hint (fun σ => (hub σ).1),
    hconst_hi ▸ integral_mono hint (integrable_const _) (fun σ => (hub σ).2)⟩

theorem tiltZ_pos {β' b : ℝ} {r : ℕ} {n : ℕ} {z : Fin n → Site} {π : Fin n → Site → ℝ}
    (hπ0 : ∀ i x, 0 ≤ π i x) (hπ1 : ∀ i, ∑ x ∈ closedCube (z i) (4 * r), π i x = 1) :
    0 < tiltZ β' b r z π :=
  lt_of_lt_of_le (Real.exp_pos _) (tiltZ_ge_exp_neg hπ0 hπ1).1

/-- Finite-box identity connecting `gibbsMean` under `boundaryField + b * patchField` to `plusBoxExpect`. -/
theorem boxTilt_gibbsMean_eq {β' b : ℝ} {r M : ℕ} {n : ℕ} {z : Fin n → Site}
    {π : Fin n → Site → ℝ} (hM : patchSupportRadius r z ≤ M) (F : (Site → Bool) → ℝ) :
    let J_M : cube M → cube M → ℝ := fun u_v v_v => coupling β' u_v.1 v_v.1
    let g_plus : cube M → ℝ := fun v => boundaryField β' (cube M) (fun _ => 1) v.1
    let g_b : cube M → ℝ := fun v => g_plus v + b * patchField r z π v.1
    plusBoxExpect β' (cube M) (fun σ => Real.exp (b * patchSpinSum r z π σ)) =
      partitionFn J_M g_b / partitionFn J_M g_plus ∧
    gibbsMean J_M g_b (fun τ => F (extend (cube M) τ)) =
      plusBoxExpect β' (cube M) (fun σ => Real.exp (b * patchSpinSum r z π σ) * F σ) /
        plusBoxExpect β' (cube M) (fun σ => Real.exp (b * patchSpinSum r z π σ)) := by
  intro J_M g_plus g_b
  have hw : ∀ τ : cube M → Bool,
      weight J_M g_b τ =
        weight J_M g_plus τ * Real.exp (b * patchSpinSum r z π (extend (cube M) τ)) := by
    intro τ
    rw [weight, weight, ← Real.exp_add, ← linearSpin_patchField_eq hM τ]
    congr 1
    dsimp only [g_b]
    simp only [interaction, linearSpin, add_mul, Finset.sum_add_distrib, Finset.mul_sum,
      mul_assoc]
    ring
  have hZ0 := partitionFn_pos J_M g_plus
  have hZb := partitionFn_pos J_M g_b
  have hZ_eq : partitionFn J_M g_b =
      ∑ τ : cube M → Bool,
        weight J_M g_plus τ * Real.exp (b * patchSpinSum r z π (extend (cube M) τ)) := by
    unfold partitionFn
    exact Finset.sum_congr rfl fun τ _ => hw τ
  have hpe_Z : plusBoxExpect β' (cube M) (fun σ => Real.exp (b * patchSpinSum r z π σ)) =
      partitionFn J_M g_b / partitionFn J_M g_plus := by
    unfold plusBoxExpect boxExpect gibbsMean
    rw [hZ_eq]
  refine ⟨hpe_Z, ?_⟩
  rw [hpe_Z]
  unfold plusBoxExpect boxExpect gibbsMean
  have hnum_eq :
      (∑ τ : cube M → Bool,
        weight J_M g_plus τ *
          (Real.exp (b * patchSpinSum r z π (extend (cube M) τ)) * F (extend (cube M) τ))) =
      ∑ τ : cube M → Bool, weight J_M g_b τ * F (extend (cube M) τ) := by
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [← mul_assoc, ← hw τ]
  rw [hnum_eq]
  dsimp only [J_M, g_plus] at hZ0 hZb ⊢
  field_simp [hZ0.ne', hZb.ne']

theorem tendsto_plusBoxExpect_tiltZ {β' b : ℝ} {r : ℕ} {n : ℕ} {z : Fin n → Site}
    {π : Fin n → Site → ℝ}
    (hplus : Tendsto (fun M : ℕ => plusBoxLaw β' (cube M) 0) atTop (𝓝 (plusState β')))
    (hπ0 : ∀ i x, 0 ≤ π i x) (hπ1 : ∀ i, ∑ x ∈ closedCube (z i) (4 * r), π i x = 1) :
    Tendsto (fun M : ℕ =>
        plusBoxExpect β' (cube M) (fun σ => Real.exp (b * patchSpinSum r z π σ)))
      atTop (𝓝 (tiltZ β' b r z π)) := by
  let G : (Site → Bool) → ℝ := fun σ => Real.exp (b * patchSpinSum r z π σ)
  have hG_cont : Continuous G :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_patchSpinSum r z π))
  have hG_bnd : ∀ σ : Site → Bool, |G σ| ≤ Real.exp (|b| * (n : ℝ)) := fun σ => by
    rw [abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr ?_
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_patchSpinSum_le_card hπ0 hπ1 σ) (abs_nonneg b)
  simpa [integral_plusBoxLaw_eq_plusBoxExpect', tiltZ, plusExpect, G] using
    tendsto_integral_of_bounded hplus hG_cont hG_bnd

theorem tendsto_boxTilt_gibbsMean {β' b : ℝ} {r : ℕ} {n : ℕ} {z : Fin n → Site}
    {π : Fin n → Site → ℝ}
    (hplus : Tendsto (fun M : ℕ => plusBoxLaw β' (cube M) 0) atTop (𝓝 (plusState β')))
    (hπ0 : ∀ i x, 0 ≤ π i x) (hπ1 : ∀ i, ∑ x ∈ closedCube (z i) (4 * r), π i x = 1)
    {F : (Site → Bool) → ℝ} (hF_cont : Continuous F) {B : ℝ} (hF_bnd : ∀ σ, |F σ| ≤ B) :
    Tendsto (fun M : ℕ =>
        gibbsMean (fun u_v v_v : cube M => coupling β' u_v.1 v_v.1)
          (fun v : cube M => boundaryField β' (cube M) (fun _ => 1) v.1 + b * patchField r z π v.1)
          (fun τ => F (extend (cube M) τ)))
      atTop (𝓝 (tiltExpect β' b r z π F)) := by
  let G : (Site → Bool) → ℝ := fun σ => Real.exp (b * patchSpinSum r z π σ) * F σ
  have hG_cont : Continuous G :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_patchSpinSum r z π))).mul hF_cont
  have hB0 : 0 ≤ max B 0 := le_max_right B 0
  have hG_bnd : ∀ σ : Site → Bool, |G σ| ≤ Real.exp (|b| * (n : ℝ)) * max B 0 := fun σ => by
    dsimp [G]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (b * patchSpinSum r z π σ) ≤ Real.exp (|b| * (n : ℝ)) := by
      refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_patchSpinSum_le_card hπ0 hπ1 σ) (abs_nonneg b)
    exact mul_le_mul hexp ((hF_bnd σ).trans (le_max_left B 0)) (abs_nonneg _) (Real.exp_pos _).le
  have ht_num : Tendsto (fun M : ℕ => plusBoxExpect β' (cube M) G)
      atTop (𝓝 (plusExpect β' G)) := by
    simpa [integral_plusBoxLaw_eq_plusBoxExpect', plusExpect] using
      tendsto_integral_of_bounded hplus hG_cont hG_bnd
  have ht_den := tendsto_plusBoxExpect_tiltZ (b := b) hplus hπ0 hπ1
  have hden_ne : tiltZ β' b r z π ≠ 0 := (tiltZ_pos hπ0 hπ1).ne'
  have ht_quot : Tendsto (fun M : ℕ =>
      plusBoxExpect β' (cube M) G /
        plusBoxExpect β' (cube M) (fun σ => Real.exp (b * patchSpinSum r z π σ)))
      atTop (𝓝 (tiltExpect β' b r z π F)) :=
    ht_num.div ht_den hden_ne
  refine ht_quot.congr' ?_
  filter_upwards [eventually_ge_atTop (patchSupportRadius r z)] with M hM
  exact ((boxTilt_gibbsMean_eq hM F).2).symm

theorem tendsto_boxTilt_spin {β' b : ℝ} {r : ℕ} {n : ℕ} {z : Fin n → Site}
    {π : Fin n → Site → ℝ}
    (hplus : Tendsto (fun M : ℕ => plusBoxLaw β' (cube M) 0) atTop (𝓝 (plusState β')))
    (hπ0 : ∀ i x, 0 ≤ π i x) (hπ1 : ∀ i, ∑ x ∈ closedCube (z i) (4 * r), π i x = 1)
    (w : Site) :
    Tendsto (fun M : ℕ =>
        gibbsMean (fun u_v v_v : cube M => coupling β' u_v.1 v_v.1)
          (fun v : cube M => boundaryField β' (cube M) (fun _ => 1) v.1 + b * patchField r z π v.1)
          (fun τ => spin (extend (cube M) τ w)))
      atTop (𝓝 (tiltExpect β' b r z π (fun σ => spin (σ w)))) := by
  have habs : ∀ σ : Site → Bool, |spin (σ w)| ≤ 1 := fun σ => by cases σ w <;> simp [spin]
  exact (tendsto_boxTilt_gibbsMean (b := b) hplus hπ0 hπ1 (continuous_spin_at w) habs).congr
    fun M => congrArg (gibbsMean _ _) (funext fun _ => rfl)

theorem tendsto_boxTilt_pair {β' b : ℝ} {r : ℕ} {n : ℕ} {z : Fin n → Site}
    {π : Fin n → Site → ℝ}
    (hplus : Tendsto (fun M : ℕ => plusBoxLaw β' (cube M) 0) atTop (𝓝 (plusState β')))
    (hπ0 : ∀ i x, 0 ≤ π i x) (hπ1 : ∀ i, ∑ x ∈ closedCube (z i) (4 * r), π i x = 1)
    (x y : Site) :
    Tendsto (fun M : ℕ =>
        gibbsMean (fun u_v v_v : cube M => coupling β' u_v.1 v_v.1)
          (fun v : cube M => boundaryField β' (cube M) (fun _ => 1) v.1 + b * patchField r z π v.1)
          (fun τ => spin (extend (cube M) τ x) * spin (extend (cube M) τ y)))
      atTop (𝓝 (tiltExpect β' b r z π (fun σ => spin (σ x) * spin (σ y)))) := by
  have habs : ∀ σ : Site → Bool, |spin (σ x) * spin (σ y)| ≤ 1 := fun σ => by
    rw [abs_mul]; cases σ x <;> cases σ y <;> norm_num [spin]
  exact (tendsto_boxTilt_gibbsMean (b := b) hplus hπ0 hπ1 (continuous_spin_pair x y) habs).congr
    fun M => congrArg (gibbsMean _ _) (funext fun _ => rfl)

theorem plusExpect_spin_eq_spontMag {β' : ℝ}
    (htrans : ∀ z₀ : Site,
      (plusState β' : Measure (Site → Bool)).map (fun σ y => σ (y + z₀)) =
        (plusState β' : Measure (Site → Bool)))
    (x : Site) :
    plusExpect β' (fun σ => spin (σ x)) = spontMag β' := by
  unfold spontMag plusExpect
  let T_x : (Site → Bool) → (Site → Bool) := fun σ y => σ (y + x)
  have hT_meas : Measurable T_x :=
    Measurable.of_eval fun y => measurable_pi_apply (y + x)
  have hmap := htrans x
  calc (∫ σ, spin (σ x) ∂(plusState β' : Measure (Site → Bool)))
      = ∫ σ, spin ((T_x σ) 0) ∂(plusState β' : Measure (Site → Bool)) := by
        simp [T_x]
    _ = ∫ σ, spin (σ 0) ∂((plusState β' : Measure (Site → Bool)).map T_x) :=
        (integral_map hT_meas.aemeasurable (continuous_spin_at 0).aestronglyMeasurable).symm
    _ = ∫ σ, spin (σ 0) ∂(plusState β' : Measure (Site → Bool)) := by rw [hmap]

/-! ### 3.2. Association, Lebowitz–Pfister `(B.10)`, Positive-Tilt Cost `(B.11)`, and Means `(B.12)` -/

/-- Abstract spin-flip identity on any `[Fintype W]` (avoids kernel `whnf` unfolding of `cube M`). -/
theorem gibbsMean_exp_neg_linearSpin_eq {W : Type*} [Fintype W] [DecidableEq W]
    (J : W → W → ℝ) (g φ : W → ℝ) (u : ℝ) :
    gibbsMean J g (fun τ => Real.exp (-u * linearSpin φ τ)) =
      gibbsMean J (fun v => -g v) (fun τ => Real.exp (u * linearSpin φ τ)) := by
  unfold gibbsMean partitionFn
  have hinv : Function.Involutive (fun (τ : W → Bool) v => !τ v) :=
    fun τ => by funext v; simp
  have hlin_not : ∀ τ : W → Bool, linearSpin φ (fun v => !τ v) = -linearSpin φ τ := by
    intro τ; unfold linearSpin
    simp_rw [spin_not, mul_neg, Finset.sum_neg_distrib]
  have hnum :
      (∑ τ : W → Bool, weight J g τ * Real.exp (-u * linearSpin φ τ)) =
      ∑ τ : W → Bool, weight J (fun v => -g v) τ * Real.exp (u * linearSpin φ τ) := by
    rw [← Equiv.sum_comp hinv.toPerm]
    refine Finset.sum_congr rfl fun τ _ => ?_
    change weight J g (fun v => !τ v) * Real.exp (-u * linearSpin φ (fun v => !τ v)) = _
    have hwf := weight_flip J (fun v => -g v) τ
    have hneg_neg : (fun v : W => -(-g v)) = g := by funext v; ring
    rw [hneg_neg] at hwf
    rw [hwf, hlin_not τ, neg_mul_neg]
  have hden :
      (∑ τ : W → Bool, weight J g τ) = ∑ τ : W → Bool, weight J (fun v => -g v) τ := by
    rw [← Equiv.sum_comp hinv.toPerm]
    refine Finset.sum_congr rfl fun τ _ => ?_
    change weight J g (fun v => !τ v) = _
    have hwf := weight_flip J (fun v => -g v) τ
    have hneg_neg : (fun v : W => -(-g v)) = g := by funext v; ring
    rwa [hneg_neg] at hwf
  rw [hnum, hden]

/-- Elementary Jensen inequality for `Real.exp` on any probability space (via `1 + y ≤ exp y`). -/
theorem exp_integral_le_integral_exp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ}
    (hY : Integrable Y μ) (hexp : Integrable (fun ω => Real.exp (Y ω)) μ) :
    Real.exp (∫ ω, Y ω ∂μ) ≤ ∫ ω, Real.exp (Y ω) ∂μ := by
  let m := ∫ ω, Y ω ∂μ
  have hpt : ∀ ω, 1 + (Y ω - m) ≤ Real.exp (-m) * Real.exp (Y ω) := fun ω => by
    have h1 := Real.add_one_le_exp (Y ω - m)
    rw [add_comm] at h1
    calc 1 + (Y ω - m) ≤ Real.exp (Y ω - m) := h1
      _ = Real.exp (-m) * Real.exp (Y ω) := by rw [← Real.exp_add]; congr 1; ring
  have hint_sub : Integrable (fun ω => Y ω - m) μ := hY.sub (integrable_const m)
  have hint_lhs : Integrable (fun ω => 1 + (Y ω - m)) μ :=
    (integrable_const 1).add hint_sub
  have hle := integral_mono hint_lhs (hexp.const_mul (Real.exp (-m))) hpt
  have hlhs : ∫ ω, (1 + (Y ω - m)) ∂μ = 1 := by
    rw [integral_add (integrable_const 1) hint_sub,
      integral_sub hY (integrable_const m)]
    simp [m]
  rw [hlhs, integral_const_mul] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos m).le
  rwa [mul_one, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul

/-- Basic association and Lebowitz–Pfister bounds on `tiltU`, `tiltV`, `tiltW`, `tiltRho`,
`tiltPairDelta`, and `tiltPhi`. -/
theorem tilt_basic_and_lp_bounds {β' u : ℝ} {r : ℕ} {n : ℕ} {z : Fin n → Site}
    {π : Fin n → Site → ℝ}
    (hβ' : 0 ≤ β') (hu : 0 ≤ u)
    (hplus : Tendsto (fun M : ℕ => plusBoxLaw β' (cube M) 0) atTop (𝓝 (plusState β')))
    (htrans : ∀ z₀ : Site,
      (plusState β' : Measure (Site → Bool)).map (fun σ y => σ (y + z₀)) =
        (plusState β' : Measure (Site → Bool)))
    (hπ0 : ∀ i x, 0 ≤ π i x) (hπ1 : ∀ i, ∑ x ∈ closedCube (z i) (4 * r), π i x = 1) :
    (∀ x : Site,
      |tiltV β' u r z π x| ≤ tiltU β' u r z π x ∧
      0 ≤ tiltW β' u r z π x ∧
      tiltV β' u r z π x ≤ spontMag β' ∧
      spontMag β' ≤ tiltU β' u r z π x) ∧
    (∀ x y : Site,
      |tiltU β' u r z π x * tiltV β' u r z π y -
        tiltU β' u r z π y * tiltV β' u r z π x| ≤
        tiltPairDelta β' u r z π x y ∧
      0 ≤ tiltPairDelta β' u r z π x y) ∧
    (∀ x y : Site, 0 < tiltU β' u r z π x → 0 < tiltU β' u r z π y →
      tiltU β' u r z π x * tiltU β' u r z π y *
        |tiltRho β' u r z π x - tiltRho β' u r z π y| ≤
        tiltPairDelta β' u r z π x y) ∧
    (0 ≤ tiltPhi β' u r z π - tiltPhi β' (-u) r z π) ∧
    (u * (n : ℝ) * spontMag β' ≤ tiltPhi β' u r z π) ∧
    (tiltPhi β' (-u) r z π ≤ -(u * tiltExpect β' (-u) r z π (patchSpinSum r z π))) := by
  have habs_spin : ∀ (x : Site) (σ : Site → Bool), |spin (σ x)| ≤ 1 := fun x σ => by
    cases σ x <;> simp [spin]
  have habs_pair : ∀ (x y : Site) (σ : Site → Bool), |spin (σ x) * spin (σ y)| ≤ 1 := fun x y σ => by
    rw [abs_mul]; cases σ x <;> cases σ y <;> norm_num [spin]
  have h1 : ∀ x : Site,
      |tiltV β' u r z π x| ≤ tiltU β' u r z π x ∧
      0 ≤ tiltW β' u r z π x ∧
      tiltV β' u r z π x ≤ spontMag β' ∧
      spontMag β' ≤ tiltU β' u r z π x := by
    intro x
    have htU := tendsto_boxTilt_gibbsMean (b := u) hplus hπ0 hπ1 (continuous_spin_at x) (habs_spin x)
    have htV := tendsto_boxTilt_gibbsMean (b := -u) hplus hπ0 hπ1 (continuous_spin_at x) (habs_spin x)
    have ht0 : Tendsto (fun M : ℕ => plusBoxExpect β' (cube M) (fun σ => spin (σ x)))
        atTop (𝓝 (spontMag β')) := by
      rw [← plusExpect_spin_eq_spontMag htrans x]
      simpa [integral_plusBoxLaw_eq_plusBoxExpect', plusExpect] using
        tendsto_integral_of_bounded hplus (continuous_spin_at x) (habs_spin x)
    have hV_le_0 : tiltV β' u r z π x ≤ spontMag β' := by
      refine le_of_tendsto_of_tendsto htV ht0 ?_
      filter_upwards [eventually_ge_atTop (max (patchSupportRadius r z) (supNorm x))] with M hM
      have hxM : x ∈ cube M := (mem_cube_iff_supNorm x M).mpr ((le_max_right _ _).trans hM)
      unfold plusBoxExpect boxExpect
      have hext : ∀ τ : cube M → Bool, spin (extend (cube M) τ x) = spin (τ ⟨x, hxM⟩) :=
        fun τ => by simp [extend, hxM]
      simp_rw [hext]
      exact spinMean_mono (fun u_v v_v : cube M => coupling β' u_v.1 v_v.1)
        (fun u_v v_v => coupling_nonneg' hβ' u_v.1 v_v.1)
        (fun v => by
          have := mul_nonneg hu (patchField_nonneg r z hπ0 v.1)
          linarith) ⟨x, hxM⟩
    have h0_le_U : spontMag β' ≤ tiltU β' u r z π x := by
      refine le_of_tendsto_of_tendsto ht0 htU ?_
      filter_upwards [eventually_ge_atTop (max (patchSupportRadius r z) (supNorm x))] with M hM
      have hxM : x ∈ cube M := (mem_cube_iff_supNorm x M).mpr ((le_max_right _ _).trans hM)
      unfold plusBoxExpect boxExpect
      have hext : ∀ τ : cube M → Bool, spin (extend (cube M) τ x) = spin (τ ⟨x, hxM⟩) :=
        fun τ => by simp [extend, hxM]
      simp_rw [hext]
      exact spinMean_mono (fun u_v v_v : cube M => coupling β' u_v.1 v_v.1)
        (fun u_v v_v => coupling_nonneg' hβ' u_v.1 v_v.1)
        (fun v => le_add_of_nonneg_right (mul_nonneg hu (patchField_nonneg r z hπ0 v.1))) ⟨x, hxM⟩
    have habsV_le_U : |tiltV β' u r z π x| ≤ tiltU β' u r z π x := by
      refine le_of_tendsto_of_tendsto htV.abs htU ?_
      filter_upwards [eventually_ge_atTop (max (patchSupportRadius r z) (supNorm x))] with M hM
      have hxM : x ∈ cube M := (mem_cube_iff_supNorm x M).mpr ((le_max_right _ _).trans hM)
      have hext : ∀ τ : cube M → Bool, spin (extend (cube M) τ x) = spin (τ ⟨x, hxM⟩) :=
        fun τ => by simp [extend, hxM]
      simp_rw [hext]
      let J_M : cube M → cube M → ℝ := fun u_v v_v => coupling β' u_v.1 v_v.1
      let g_p : cube M → ℝ := fun v => boundaryField β' (cube M) (fun _ => 1) v.1 + u * patchField r z π v.1
      let g_m : cube M → ℝ := fun v => boundaryField β' (cube M) (fun _ => 1) v.1 + -u * patchField r z π v.1
      change |spinMean J_M g_m ⟨x, hxM⟩| ≤ spinMean J_M g_p ⟨x, hxM⟩
      rw [abs_le]
      refine ⟨?_, spinMean_mono J_M (fun u_v v_v => coupling_nonneg' hβ' u_v.1 v_v.1)
        (fun v => by
          dsimp [g_m, g_p]
          have := mul_nonneg hu (patchField_nonneg r z hπ0 v.1)
          linarith) ⟨x, hxM⟩⟩
      rw [← spinMean_neg]
      exact spinMean_mono J_M (fun u_v v_v => coupling_nonneg' hβ' u_v.1 v_v.1)
        (fun v => by
          dsimp [g_m, g_p]
          have hbf := boundaryField_one_nonneg' hβ' (cube M) v.1
          linarith) ⟨x, hxM⟩
    refine ⟨habsV_le_U, ?_, hV_le_0, h0_le_U⟩
    unfold tiltW
    linarith [(le_abs_self (tiltV β' u r z π x)).trans habsV_le_U]
  have h2 : ∀ x y : Site,
      |tiltU β' u r z π x * tiltV β' u r z π y -
        tiltU β' u r z π y * tiltV β' u r z π x| ≤
        tiltPairDelta β' u r z π x y ∧
      0 ≤ tiltPairDelta β' u r z π x y := by
    intro x y
    have htUx := tendsto_boxTilt_gibbsMean (b := u) hplus hπ0 hπ1 (continuous_spin_at x) (habs_spin x)
    have htUy := tendsto_boxTilt_gibbsMean (b := u) hplus hπ0 hπ1 (continuous_spin_at y) (habs_spin y)
    have htVx := tendsto_boxTilt_gibbsMean (b := -u) hplus hπ0 hπ1 (continuous_spin_at x) (habs_spin x)
    have htVy := tendsto_boxTilt_gibbsMean (b := -u) hplus hπ0 hπ1 (continuous_spin_at y) (habs_spin y)
    have htP_p := tendsto_boxTilt_gibbsMean (b := u) hplus hπ0 hπ1 (continuous_spin_pair x y) (habs_pair x y)
    have htP_m := tendsto_boxTilt_gibbsMean (b := -u) hplus hπ0 hπ1 (continuous_spin_pair x y) (habs_pair x y)
    have hlp : |tiltU β' u r z π x * tiltV β' u r z π y -
        tiltU β' u r z π y * tiltV β' u r z π x| ≤
        tiltPairDelta β' u r z π x y := by
      refine le_of_tendsto_of_tendsto ((htUx.mul htVy).sub (htUy.mul htVx)).abs (htP_p.sub htP_m) ?_
      filter_upwards [eventually_ge_atTop (max (patchSupportRadius r z) (max (supNorm x) (supNorm y)))] with M hM
      have hxM : x ∈ cube M := (mem_cube_iff_supNorm x M).mpr
        ((le_max_left _ _).trans ((le_max_right _ _).trans hM))
      have hyM : y ∈ cube M := (mem_cube_iff_supNorm y M).mpr
        ((le_max_right _ _).trans ((le_max_right _ _).trans hM))
      have hext_x : ∀ τ : cube M → Bool, spin (extend (cube M) τ x) = spin (τ ⟨x, hxM⟩) :=
        fun τ => by simp [extend, hxM]
      have hext_y : ∀ τ : cube M → Bool, spin (extend (cube M) τ y) = spin (τ ⟨y, hyM⟩) :=
        fun τ => by simp [extend, hyM]
      simp_rw [hext_x, hext_y]
      exact lebowitz_pfister_proof
        (fun u_v v_v : cube M => coupling β' u_v.1 v_v.1)
        (fun u_v v_v => coupling_nonneg' hβ' u_v.1 v_v.1)
        (fun v => boundaryField β' (cube M) (fun _ => 1) v.1 + u * patchField r z π v.1)
        (fun v => boundaryField β' (cube M) (fun _ => 1) v.1 + -u * patchField r z π v.1)
        (fun v => by
          rw [abs_le]
          have hbf := boundaryField_one_nonneg' hβ' (cube M) v.1
          have hpf := mul_nonneg hu (patchField_nonneg r z hπ0 v.1)
          constructor <;> linarith)
        ⟨x, hxM⟩ ⟨y, hyM⟩
    exact ⟨hlp, (abs_nonneg _).trans hlp⟩
  have h3 : ∀ x y : Site, 0 < tiltU β' u r z π x → 0 < tiltU β' u r z π y →
      tiltU β' u r z π x * tiltU β' u r z π y *
        |tiltRho β' u r z π x - tiltRho β' u r z π y| ≤
        tiltPairDelta β' u r z π x y := by
    intro x y hUx hUy
    have heq : tiltU β' u r z π x * tiltU β' u r z π y *
        |tiltRho β' u r z π x - tiltRho β' u r z π y| =
        |tiltU β' u r z π x * tiltV β' u r z π y -
          tiltU β' u r z π y * tiltV β' u r z π x| := by
      unfold tiltRho
      rw [← abs_of_pos (mul_pos hUx hUy), ← abs_mul]
      have hid : tiltU β' u r z π x * tiltU β' u r z π y *
          (tiltV β' u r z π x / tiltU β' u r z π x - tiltV β' u r z π y / tiltU β' u r z π y) =
          -(tiltU β' u r z π x * tiltV β' u r z π y - tiltU β' u r z π y * tiltV β' u r z π x) := by
        field_simp [hUx.ne', hUy.ne']
        ring
      rw [hid, abs_neg]
    rw [heq]; exact (h2 x y).1
  have h4 : 0 ≤ tiltPhi β' u r z π - tiltPhi β' (-u) r z π := by
    unfold tiltPhi
    rw [sub_nonneg]
    apply Real.log_le_log (tiltZ_pos hπ0 hπ1)
    refine le_of_tendsto_of_tendsto
      (tendsto_plusBoxExpect_tiltZ (b := -u) hplus hπ0 hπ1)
      (tendsto_plusBoxExpect_tiltZ (b := u) hplus hπ0 hπ1) ?_
    filter_upwards [eventually_ge_atTop (patchSupportRadius r z)] with M hM
    unfold plusBoxExpect boxExpect
    simp_rw [← linearSpin_patchField_eq hM]
    let J_M : cube M → cube M → ℝ := fun u_v v_v => coupling β' u_v.1 v_v.1
    let g_plus : cube M → ℝ := fun v => boundaryField β' (cube M) (fun _ => 1) v.1
    let Φ_M : cube M → ℝ := fun v => patchField r z π v.1
    rw [gibbsMean_exp_neg_linearSpin_eq J_M g_plus Φ_M u]
    refine gibbsMean_mono_of_field_le' J_M (fun u_v v_v => coupling_nonneg' hβ' u_v.1 v_v.1)
      (fun v => by
        have := boundaryField_one_nonneg' hβ' (cube M) v.1
        linarith) ?_
    intro σ τ hστ
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (spin_mono (hστ v)) (patchField_nonneg r z hπ0 v.1)) hu)
  have h5 : u * (n : ℝ) * spontMag β' ≤ tiltPhi β' u r z π := by
    let μ : Measure (Site → Bool) := (plusState β' : Measure (Site → Bool))
    have hX_cont := continuous_patchSpinSum r z π
    have hX_int : Integrable (fun σ : Site → Bool => u * patchSpinSum r z π σ) μ := by
      refine ⟨(continuous_const.mul hX_cont).aestronglyMeasurable,
        HasFiniteIntegral.of_bounded (C := u * (n : ℝ)) (Eventually.of_forall fun σ => ?_)⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hu]
      exact mul_le_mul_of_nonneg_left (abs_patchSpinSum_le_card hπ0 hπ1 σ) hu
    have hexp_int : Integrable (fun σ : Site → Bool => Real.exp (u * patchSpinSum r z π σ)) μ := by
      refine ⟨(Real.continuous_exp.comp (continuous_const.mul hX_cont)).aestronglyMeasurable,
        HasFiniteIntegral.of_bounded (C := Real.exp (u * (n : ℝ))) (Eventually.of_forall fun σ => ?_)⟩
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
      rw [abs_mul, abs_of_nonneg hu]
      exact mul_le_mul_of_nonneg_left (abs_patchSpinSum_le_card hπ0 hπ1 σ) hu
    have hjensen : Real.exp (∫ σ, u * patchSpinSum r z π σ ∂μ) ≤
        ∫ σ, Real.exp (u * patchSpinSum r z π σ) ∂μ :=
      exp_integral_le_integral_exp hX_int hexp_int
    have hE0_X : ∫ σ, u * patchSpinSum r z π σ ∂μ = u * (n : ℝ) * spontMag β' := by
      rw [integral_const_mul]
      unfold patchSpinSum
      rw [integral_finsetSum Finset.univ (fun i _ =>
        integrable_finsetSum _ fun x _ => by
          refine ⟨(continuous_const.mul (continuous_spin_at x)).aestronglyMeasurable,
            HasFiniteIntegral.of_bounded (C := |π i x|) (Eventually.of_forall fun σ => ?_)⟩
          rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (habs_spin x σ))]
      have hi : ∀ i : Fin n,
          (∫ σ, ∑ x ∈ closedCube (z i) (4 * r), π i x * spin (σ x) ∂μ) = spontMag β' := by
        intro i
        rw [integral_finsetSum _ fun x _ => by
          refine ⟨(continuous_const.mul (continuous_spin_at x)).aestronglyMeasurable,
            HasFiniteIntegral.of_bounded (C := |π i x|) (Eventually.of_forall fun σ => ?_)⟩
          rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (habs_spin x σ)]
        have hx_eq : ∀ x : Site, ∫ σ, π i x * spin (σ x) ∂μ = π i x * spontMag β' := fun x => by
          rw [integral_const_mul]; congr 1
          exact plusExpect_spin_eq_spontMag htrans x
        simp_rw [hx_eq, ← Finset.sum_mul, hπ1 i, one_mul]
      simp_rw [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [hE0_X] at hjensen
    unfold tiltPhi tiltZ plusExpect
    exact (Real.le_log_iff_exp_le (tiltZ_pos hπ0 hπ1)).mpr hjensen
  have h6 : tiltPhi β' (-u) r z π ≤ -(u * tiltExpect β' (-u) r z π (patchSpinSum r z π)) := by
    -- Pointwise `1 + u * (X(σ) - E_{-u}[X]) ≤ exp(u * (X(σ) - E_{-u}[X]))`; integrate against `E_{-u}`!
    let m_neg := tiltExpect β' (-u) r z π (patchSpinSum r z π)
    let Z_neg := tiltZ β' (-u) r z π
    have hZ_pos : 0 < Z_neg := tiltZ_pos hπ0 hπ1
    let μ : Measure (Site → Bool) := (plusState β' : Measure (Site → Bool))
    have hX_cont := continuous_patchSpinSum r z π
    have h1_int : Integrable (fun σ : Site → Bool =>
        Real.exp (-u * patchSpinSum r z π σ)) μ := by
      refine ⟨(Real.continuous_exp.comp (continuous_const.mul hX_cont)).aestronglyMeasurable,
        HasFiniteIntegral.of_bounded (C := Real.exp (|(-u)| * (n : ℝ))) (Eventually.of_forall fun σ => ?_)⟩
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_patchSpinSum_le_card hπ0 hπ1 σ) (abs_nonneg _)
    have hX_w_int : Integrable (fun σ : Site → Bool =>
        Real.exp (-u * patchSpinSum r z π σ) * patchSpinSum r z π σ) μ := by
      refine ⟨((Real.continuous_exp.comp (continuous_const.mul hX_cont)).mul hX_cont).aestronglyMeasurable,
        HasFiniteIntegral.of_bounded (C := Real.exp (|(-u)| * (n : ℝ)) * (n : ℝ)) (Eventually.of_forall fun σ => ?_)⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (-u * patchSpinSum r z π σ) ≤ Real.exp (|(-u)| * (n : ℝ)) := by
        refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_patchSpinSum_le_card hπ0 hπ1 σ) (abs_nonneg _)
      exact mul_le_mul hexp (abs_patchSpinSum_le_card hπ0 hπ1 σ) (abs_nonneg _) (Real.exp_pos _).le
    have hpt : ∀ σ : Site → Bool,
        Real.exp (-u * patchSpinSum r z π σ) * (1 + u * (patchSpinSum r z π σ - m_neg)) ≤
        Real.exp (-(u * m_neg)) := by
      intro σ
      have h1 := Real.add_one_le_exp (u * (patchSpinSum r z π σ - m_neg))
      rw [add_comm] at h1
      calc Real.exp (-u * patchSpinSum r z π σ) * (1 + u * (patchSpinSum r z π σ - m_neg))
          ≤ Real.exp (-u * patchSpinSum r z π σ) * Real.exp (u * (patchSpinSum r z π σ - m_neg)) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = Real.exp (-(u * m_neg)) := by rw [← Real.exp_add]; congr 1; ring
    have hlhs_int : Integrable (fun σ : Site → Bool =>
        Real.exp (-u * patchSpinSum r z π σ) * (1 + u * (patchSpinSum r z π σ - m_neg))) μ := by
      have heq : (fun σ : Site → Bool =>
          Real.exp (-u * patchSpinSum r z π σ) * (1 + u * (patchSpinSum r z π σ - m_neg))) =
          fun σ => (1 - u * m_neg) * Real.exp (-u * patchSpinSum r z π σ) +
            u * (Real.exp (-u * patchSpinSum r z π σ) * patchSpinSum r z π σ) := by
        funext σ; ring
      rw [heq]
      exact (h1_int.const_mul _).add (hX_w_int.const_mul _)
    have hint_le := integral_mono hlhs_int (integrable_const _) hpt
    have hlhs_val : (∫ σ, Real.exp (-u * patchSpinSum r z π σ) *
        (1 + u * (patchSpinSum r z π σ - m_neg)) ∂μ) = Z_neg := by
      have heq : (fun σ : Site → Bool =>
          Real.exp (-u * patchSpinSum r z π σ) * (1 + u * (patchSpinSum r z π σ - m_neg))) =
          fun σ => (1 - u * m_neg) * Real.exp (-u * patchSpinSum r z π σ) +
            u * (Real.exp (-u * patchSpinSum r z π σ) * patchSpinSum r z π σ) := by
        funext σ; ring
      rw [heq, integral_add (h1_int.const_mul _) (hX_w_int.const_mul _),
        integral_const_mul, integral_const_mul]
      change (1 - u * m_neg) * Z_neg +
          u * plusExpect β' (fun σ => Real.exp (-u * patchSpinSum r z π σ) * patchSpinSum r z π σ) = Z_neg
      have hm_eq : plusExpect β' (fun σ => Real.exp (-u * patchSpinSum r z π σ) * patchSpinSum r z π σ) =
          m_neg * Z_neg := by
        dsimp [m_neg, Z_neg]; unfold tiltExpect
        exact (div_mul_cancel₀ _ hZ_pos.ne').symm
      rw [hm_eq]; ring
    have hrhs_val : ∫ _ : Site → Bool, Real.exp (-(u * m_neg)) ∂μ = Real.exp (-(u * m_neg)) := by
      simp [μ]
    rw [hlhs_val, hrhs_val] at hint_le
    unfold tiltPhi
    exact (Real.log_le_iff_le_exp hZ_pos).mpr hint_le
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- **Equation `(B.11)` (`tilt:plus`):** positive-tilt log-Laplace bound at `β` under
`IsAdmissiblePatchFamily β r a C₃ C₄ H z π` with `16 ≤ H` and `1 ≤ C₃`. -/
theorem tiltPhi_pos_le_of_admissible {β u₀ a C₃ C₄ H : ℝ} {r n : ℕ}
    {z : Fin n → Site} {π : Fin n → Site → ℝ}
    (hβ : 0 ≤ β) (hu₀ : 0 ≤ u₀) (hC₃ : 1 ≤ C₃) (hH : 16 ≤ H)
    (hAr : 0 < criticalA r)
    (hplus : Tendsto (fun M : ℕ => plusBoxLaw β (cube M) 0) atTop (𝓝 (plusState β)))
    (htrans : ∀ z₀ : Site,
      (plusState β : Measure (Site → Bool)).map (fun σ y => σ (y + z₀)) =
        (plusState β : Measure (Site → Bool)))
    (htrunc_nn : ∀ x y : Site, 0 ≤ truncPair β x y)
    (hadm : TiltGapAssembly.IsAdmissiblePatchFamily β r a C₃ C₄ H z π) :
    let u := u₀ * (criticalA r) ^ (-(1 / 2 : ℝ))
    tiltPhi β u r z π ≤ u * (n : ℝ) * spontMag β + C₃ * u₀ ^ 2 * (n : ℝ) ∧
    -(u * (n : ℝ) * spontMag β) ≤ tiltPhi β (-u) r z π := by
  intro u
  have hπ0 : ∀ i x, 0 ≤ π i x := fun i => (hadm.1 i).1
  have hπ1 : ∀ i, ∑ x ∈ closedCube (z i) (4 * r), π i x = 1 := fun i => (hadm.1 i).2.2.1
  have hu : 0 ≤ u := mul_nonneg hu₀ (Real.rpow_nonneg hAr.le _)
  -- Lower bound on `tiltPhi β (-u)` by Jensen's inequality on `plusState β`:
  have hneg_lb : -(u * (n : ℝ) * spontMag β) ≤ tiltPhi β (-u) r z π := by
    let μ : Measure (Site → Bool) := (plusState β : Measure (Site → Bool))
    have hX_cont := continuous_patchSpinSum r z π
    have habs_spin : ∀ (x : Site) (σ : Site → Bool), |spin (σ x)| ≤ 1 := fun x σ => by
      cases σ x <;> simp [spin]
    have hX_int : Integrable (fun σ : Site → Bool => -u * patchSpinSum r z π σ) μ := by
      refine ⟨(continuous_const.mul hX_cont).aestronglyMeasurable,
        HasFiniteIntegral.of_bounded (C := |(-u)| * (n : ℝ)) (Eventually.of_forall fun σ => ?_)⟩
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_patchSpinSum_le_card hπ0 hπ1 σ) (abs_nonneg _)
    have hexp_int : Integrable (fun σ : Site → Bool => Real.exp (-u * patchSpinSum r z π σ)) μ := by
      refine ⟨(Real.continuous_exp.comp (continuous_const.mul hX_cont)).aestronglyMeasurable,
        HasFiniteIntegral.of_bounded (C := Real.exp (|(-u)| * (n : ℝ))) (Eventually.of_forall fun σ => ?_)⟩
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_patchSpinSum_le_card hπ0 hπ1 σ) (abs_nonneg _)
    have hjensen := exp_integral_le_integral_exp hX_int hexp_int
    have hE0_X : ∫ σ, -u * patchSpinSum r z π σ ∂μ = -(u * (n : ℝ) * spontMag β) := by
      rw [integral_const_mul]
      unfold patchSpinSum
      rw [integral_finsetSum Finset.univ (fun i _ =>
        integrable_finsetSum _ fun x _ => by
          refine ⟨(continuous_const.mul (continuous_spin_at x)).aestronglyMeasurable,
            HasFiniteIntegral.of_bounded (C := |π i x|) (Eventually.of_forall fun σ => ?_)⟩
          rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (habs_spin x σ))]
      have hi : ∀ i : Fin n,
          (∫ σ, ∑ x ∈ closedCube (z i) (4 * r), π i x * spin (σ x) ∂μ) = spontMag β := by
        intro i
        rw [integral_finsetSum _ fun x _ => by
          refine ⟨(continuous_const.mul (continuous_spin_at x)).aestronglyMeasurable,
            HasFiniteIntegral.of_bounded (C := |π i x|) (Eventually.of_forall fun σ => ?_)⟩
          rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (habs_spin x σ)]
        have hx_eq : ∀ x : Site, ∫ σ, π i x * spin (σ x) ∂μ = π i x * spontMag β := fun x => by
          rw [integral_const_mul]; congr 1
          exact plusExpect_spin_eq_spontMag htrans x
        simp_rw [hx_eq, ← Finset.sum_mul, hπ1 i, one_mul]
      simp_rw [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [hE0_X] at hjensen
    unfold tiltPhi tiltZ plusExpect
    exact (Real.le_log_iff_exp_le (tiltZ_pos hπ0 hπ1)).mpr hjensen
  -- Upper bound on `tiltPhi β u` via `log_gibbsMean_exp_le_of_nonneg_field` on `cube M` and `M → ∞`:
  refine ⟨?_, hneg_lb⟩
  have ht_lhs : Tendsto (fun M : ℕ =>
      Real.log (plusBoxExpect β (cube M) (fun σ => Real.exp (u * patchSpinSum r z π σ))))
      atTop (𝓝 (tiltPhi β u r z π)) :=
    ((tendsto_plusBoxExpect_tiltZ (b := u) hplus hπ0 hπ1).log (tiltZ_pos hπ0 hπ1).ne')
  have ht_X : Tendsto (fun M : ℕ => plusBoxExpect β (cube M) (patchSpinSum r z π))
      atTop (𝓝 (plusExpect β (patchSpinSum r z π))) := by
    simpa [integral_plusBoxLaw_eq_plusBoxExpect', plusExpect] using
      tendsto_integral_of_bounded hplus (continuous_patchSpinSum r z π)
        (abs_patchSpinSum_le_card hπ0 hπ1)
  have ht_X2 : Tendsto (fun M : ℕ =>
      plusBoxExpect β (cube M) (fun σ => patchSpinSum r z π σ * patchSpinSum r z π σ))
      atTop (𝓝 (plusExpect β (fun σ => patchSpinSum r z π σ * patchSpinSum r z π σ))) := by
    have hcont2 := (continuous_patchSpinSum r z π).mul (continuous_patchSpinSum r z π)
    have hbnd2 : ∀ σ, |patchSpinSum r z π σ * patchSpinSum r z π σ| ≤ (n : ℝ) * (n : ℝ) := fun σ => by
      rw [abs_mul]
      exact mul_le_mul (abs_patchSpinSum_le_card hπ0 hπ1 σ) (abs_patchSpinSum_le_card hπ0 hπ1 σ)
        (abs_nonneg _) (Nat.cast_nonneg n)
    simpa [integral_plusBoxLaw_eq_plusBoxExpect', plusExpect] using
      tendsto_integral_of_bounded hplus hcont2 hbnd2
  let V_inf : ℝ := plusExpect β (fun σ => patchSpinSum r z π σ * patchSpinSum r z π σ) -
      (plusExpect β (patchSpinSum r z π)) ^ 2
  have hlog_le_inf :
      tiltPhi β u r z π ≤ u * plusExpect β (patchSpinSum r z π) + (1 / 2 : ℝ) * u ^ 2 * V_inf := by
    have ht_rhs : Tendsto (fun M : ℕ =>
        u * plusBoxExpect β (cube M) (patchSpinSum r z π) +
          (1 / 2 : ℝ) * u ^ 2 *
            (plusBoxExpect β (cube M) (fun σ => patchSpinSum r z π σ * patchSpinSum r z π σ) -
              plusBoxExpect β (cube M) (patchSpinSum r z π) *
                plusBoxExpect β (cube M) (patchSpinSum r z π)))
        atTop (𝓝 (u * plusExpect β (patchSpinSum r z π) + (1 / 2 : ℝ) * u ^ 2 * V_inf)) := by
      dsimp [V_inf]; rw [sq (plusExpect β (patchSpinSum r z π))]
      exact (tendsto_const_nhds.mul ht_X).add
        (tendsto_const_nhds.mul (ht_X2.sub (ht_X.mul ht_X)))
    refine le_of_tendsto_of_tendsto ht_lhs ht_rhs ?_
    filter_upwards [eventually_ge_atTop (patchSupportRadius r z)] with M hM
    unfold plusBoxExpect boxExpect
    simp_rw [← linearSpin_patchField_eq hM]
    exact log_gibbsMean_exp_le_of_nonneg_field
      (fun u_v v_v : cube M => coupling β u_v.1 v_v.1)
      (fun u_v v_v => coupling_nonneg' hβ u_v.1 v_v.1)
      (fun v => boundaryField_one_nonneg' hβ (cube M) v.1)
      (fun v => patchField_nonneg r z hπ0 v.1) hu
  -- Evaluate `plusExpect β (patchSpinSum r z π)` and bound `V_inf ≤ 2 * C₃ * (n : ℝ) * criticalA r`:
  let μ : Measure (Site → Bool) := (plusState β : Measure (Site → Bool))
  have habs_spin : ∀ (x : Site) (σ : Site → Bool), |spin (σ x)| ≤ 1 := fun x σ => by
    cases σ x <;> simp [spin]
  have habs_pair : ∀ (x y : Site) (σ : Site → Bool), |spin (σ x) * spin (σ y)| ≤ 1 := fun x y σ => by
    rw [abs_mul]; cases σ x <;> cases σ y <;> norm_num [spin]
  have hmean_X : plusExpect β (patchSpinSum r z π) = (n : ℝ) * spontMag β := by
    change (∫ σ, patchSpinSum r z π σ ∂μ) = _
    unfold patchSpinSum
    rw [integral_finsetSum Finset.univ (fun i _ =>
      integrable_finsetSum _ fun x _ => by
        refine ⟨(continuous_const.mul (continuous_spin_at x)).aestronglyMeasurable,
          HasFiniteIntegral.of_bounded (C := |π i x|) (Eventually.of_forall fun σ => ?_)⟩
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (habs_spin x σ))]
    have hi : ∀ i : Fin n,
        (∫ σ, ∑ x ∈ closedCube (z i) (4 * r), π i x * spin (σ x) ∂μ) = spontMag β := by
      intro i
      rw [integral_finsetSum _ fun x _ => by
        refine ⟨(continuous_const.mul (continuous_spin_at x)).aestronglyMeasurable,
          HasFiniteIntegral.of_bounded (C := |π i x|) (Eventually.of_forall fun σ => ?_)⟩
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (habs_spin x σ)]
      have hx_eq : ∀ x : Site, ∫ σ, π i x * spin (σ x) ∂μ = π i x * spontMag β := fun x => by
        rw [integral_const_mul]; congr 1
        exact plusExpect_spin_eq_spontMag htrans x
      simp_rw [hx_eq, ← Finset.sum_mul, hπ1 i, one_mul]
    simp_rw [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hV_eq : V_inf =
      ∑ i : Fin n, ∑ j : Fin n,
        ∑ x ∈ closedCube (z i) (4 * r), ∑ y ∈ closedCube (z j) (4 * r),
          π i x * π j y * truncPair β x y := by
    dsimp [V_inf]
    rw [hmean_X]
    have hX2_expand : (fun σ : Site → Bool => patchSpinSum r z π σ * patchSpinSum r z π σ) =
        fun σ => ∑ i : Fin n, ∑ j : Fin n,
          ∑ x ∈ closedCube (z i) (4 * r), ∑ y ∈ closedCube (z j) (4 * r),
            (π i x * π j y) * (spin (σ x) * spin (σ y)) := by
      funext σ; unfold patchSpinSum
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    unfold plusExpect
    rw [hX2_expand]
    have hint_xy : ∀ (i j : Fin n) (x y : Site),
        Integrable (fun σ : Site → Bool => (π i x * π j y) * (spin (σ x) * spin (σ y))) μ :=
      fun i j x y => by
        refine ⟨(continuous_const.mul (continuous_spin_pair x y)).aestronglyMeasurable,
          HasFiniteIntegral.of_bounded (C := |π i x * π j y|) (Eventually.of_forall fun σ => ?_)⟩
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (habs_pair x y σ)
    rw [integral_finsetSum Finset.univ fun i _ =>
      integrable_finsetSum Finset.univ fun j _ =>
        integrable_finsetSum _ fun x _ =>
          integrable_finsetSum _ fun y _ => hint_xy i j x y]
    have hsum_m2 : ((n : ℝ) * spontMag β) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n,
          ∑ x ∈ closedCube (z i) (4 * r), ∑ y ∈ closedCube (z j) (4 * r),
            π i x * π j y * spontMag β ^ 2 := by
      have h1 : ∀ i j : Fin n,
          ∑ x ∈ closedCube (z i) (4 * r), ∑ y ∈ closedCube (z j) (4 * r),
            π i x * π j y * spontMag β ^ 2 = spontMag β ^ 2 := by
        intro i j
        have hx : ∀ x : Site,
            ∑ y ∈ closedCube (z j) (4 * r), π i x * π j y * spontMag β ^ 2 =
              π i x * spontMag β ^ 2 := fun x => by
          simp_rw [mul_assoc (π i x), ← Finset.mul_sum, ← Finset.sum_mul, hπ1 j, one_mul]
        simp_rw [hx, ← Finset.sum_mul, hπ1 i, one_mul]
      simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [hsum_m2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum Finset.univ fun j _ =>
      integrable_finsetSum _ fun x _ =>
        integrable_finsetSum _ fun y _ => hint_xy i j x y, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun x _ =>
      integrable_finsetSum _ fun y _ => hint_xy i j x y, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_finsetSum _ fun y _ => hint_xy i j x y, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [integral_const_mul]
    unfold truncPair plusPair plusExpect
    ring
  have hV_le : V_inf ≤ 2 * C₃ * (n : ℝ) * criticalA r := by
    rw [hV_eq]
    have hi_le : ∀ i : Fin n,
        (∑ j : Fin n, ∑ x ∈ closedCube (z i) (4 * r), ∑ y ∈ closedCube (z j) (4 * r),
          π i x * π j y * truncPair β x y) ≤ (C₃ + 1) * criticalA r := by
      intro i
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have hdiag : (∑ x ∈ closedCube (z i) (4 * r), ∑ y ∈ closedCube (z i) (4 * r),
          π i x * π i y * truncPair β x y) ≤ C₃ * criticalA r := by
        refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_).trans (hadm.1 i).2.2.2
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hπ0 i x) (hπ0 i y))
        unfold truncPair; linarith [sq_nonneg (spontMag β)]
      have hoff : (∑ j ∈ Finset.univ.erase i,
          ∑ x ∈ closedCube (z i) (4 * r), ∑ y ∈ closedCube (z j) (4 * r),
            π i x * π j y * truncPair β x y) ≤ criticalA r := by
        rw [Finset.sum_comm]
        calc (∑ x ∈ closedCube (z i) (4 * r), ∑ j ∈ Finset.univ.erase i,
              ∑ y ∈ closedCube (z j) (4 * r), π i x * π j y * truncPair β x y)
            = ∑ x ∈ closedCube (z i) (4 * r), π i x *
                (∑ j ∈ Finset.univ.erase i, ∑ y ∈ closedCube (z j) (4 * r),
                  π j y * truncPair β x y) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun y _ => by ring
          _ ≤ ∑ x ∈ closedCube (z i) (4 * r), π i x * criticalA r := by
              refine Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ?_ (hπ0 i x)
              refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ =>
                Finset.sum_nonneg fun y _ => mul_nonneg (hπ0 j y) (htrunc_nn x y)).trans (hadm.2.2.2 x)
              intro j hj
              have hne : j ≠ i := (Finset.mem_erase.mp hj).1
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
              have hsep : H * (r : ℝ) ≤ (supDist (z i) (z j) : ℝ) := hadm.2.2.1 i j hne.symm
              have hxz : (supDist x (z i) : ℝ) ≤ 4 * (r : ℝ) := by
                exact_mod_cast (mem_closedCube_iff_supDist (z i) x (4 * r)).mp hx
              have htri : (supDist (z i) (z j) : ℝ) ≤ (supDist (z i) x : ℝ) + (supDist x (z j) : ℝ) := by
                exact_mod_cast supDist_triangle (z i) x (z j)
              rw [supDist_symm (z i) x] at htri
              have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
              nlinarith
          _ = criticalA r := by rw [← Finset.sum_mul, hπ1 i, one_mul]
      linarith
    calc (∑ i : Fin n, ∑ j : Fin n, ∑ x ∈ closedCube (z i) (4 * r), ∑ y ∈ closedCube (z j) (4 * r),
          π i x * π j y * truncPair β x y)
        ≤ ∑ _i : Fin n, (C₃ + 1) * criticalA r := Finset.sum_le_sum fun i _ => hi_le i
      _ = (n : ℝ) * ((C₃ + 1) * criticalA r) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ 2 * C₃ * (n : ℝ) * criticalA r := by
          calc (n : ℝ) * ((C₃ + 1) * criticalA r)
              = (C₃ + 1) * ((n : ℝ) * criticalA r) := by ring
            _ ≤ (2 * C₃) * ((n : ℝ) * criticalA r) :=
                mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (Nat.cast_nonneg n) hAr.le)
            _ = 2 * C₃ * (n : ℝ) * criticalA r := by ring
  have hu2_Ar : u ^ 2 * criticalA r = u₀ ^ 2 := by
    dsimp [u]
    rw [mul_pow, ← Real.rpow_natCast ((criticalA r) ^ (-(1 / 2 : ℝ))) 2,
      ← Real.rpow_mul hAr.le]
    have hexp : -(1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 := by norm_num
    rw [hexp, Real.rpow_neg_one, mul_assoc, inv_mul_cancel₀ hAr.ne', mul_one]
  calc tiltPhi β u r z π
      ≤ u * plusExpect β (patchSpinSum r z π) + (1 / 2 : ℝ) * u ^ 2 * V_inf := hlog_le_inf
    _ ≤ u * ((n : ℝ) * spontMag β) + (1 / 2 : ℝ) * u ^ 2 * (2 * C₃ * (n : ℝ) * criticalA r) := by
        rw [hmean_X]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hV_le (by positivity))
    _ = u * (n : ℝ) * spontMag β + C₃ * (u ^ 2 * criticalA r) * (n : ℝ) := by ring
    _ = u * (n : ℝ) * spontMag β + C₃ * u₀ ^ 2 * (n : ℝ) := by rw [hu2_Ar]

/-- **Equation `(B.12)` (`tilt:means`):** for `0 ≤ β' ≤ β` and any site `x` at distance at least
`H * r / 4` from every patch center `z j`, `tiltU β' u r z π x ≤ spontMag β + u₀ * √(criticalA r)`. -/
theorem tiltU_far_le_of_admissible {β' β u₀ a C₃ C₄ H : ℝ} {r n : ℕ}
    {z : Fin n → Site} {π : Fin n → Site → ℝ}
    (hβ' : 0 ≤ β') (hle : β' ≤ β) (hu₀ : 0 ≤ u₀) (hAr : 0 < criticalA r)
    (hplus' : Tendsto (fun M : ℕ => plusBoxLaw β' (cube M) 0) atTop (𝓝 (plusState β')))
    (hplus : Tendsto (fun M : ℕ => plusBoxLaw β (cube M) 0) atTop (𝓝 (plusState β)))
    (htrans : ∀ z₀ : Site,
      (plusState β : Measure (Site → Bool)).map (fun σ y => σ (y + z₀)) =
        (plusState β : Measure (Site → Bool)))
    (hadm : TiltGapAssembly.IsAdmissiblePatchFamily β r a C₃ C₄ H z π)
    {x : Site} (hfar : ∀ j : Fin n, H * (r : ℝ) / 4 ≤ (supDist x (z j) : ℝ)) :
    let u := u₀ * (criticalA r) ^ (-(1 / 2 : ℝ))
    tiltU β' u r z π x ≤ spontMag β + u₀ * √(criticalA r) := by
  intro u
  have hβ : 0 ≤ β := hβ'.trans hle
  have hπ0 : ∀ i y, 0 ≤ π i y := fun i => (hadm.1 i).1
  have hπ1 : ∀ i, ∑ y ∈ closedCube (z i) (4 * r), π i y = 1 := fun i => (hadm.1 i).2.2.1
  have hu : 0 ≤ u := mul_nonneg hu₀ (Real.rpow_nonneg hAr.le _)
  have habs_spin : ∀ (w : Site) (σ : Site → Bool), |spin (σ w)| ≤ 1 := fun w σ => by
    cases σ w <;> simp [spin]
  have habs_pair : ∀ (w₁ w₂ : Site) (σ : Site → Bool), |spin (σ w₁) * spin (σ w₂)| ≤ 1 :=
    fun w₁ w₂ σ => by rw [abs_mul]; cases σ w₁ <;> cases σ w₂ <;> norm_num [spin]
  -- Step 1: `tiltU β' ≤ tiltU β` by Griffiths II (`gibbsMean_spinProd_mono`) on `cube M`.
  have hmono_beta : tiltU β' u r z π x ≤ tiltU β u r z π x := by
    refine le_of_tendsto_of_tendsto
      (tendsto_boxTilt_gibbsMean (b := u) hplus' hπ0 hπ1 (continuous_spin_at x) (habs_spin x))
      (tendsto_boxTilt_gibbsMean (b := u) hplus hπ0 hπ1 (continuous_spin_at x) (habs_spin x)) ?_
    filter_upwards [eventually_ge_atTop (max (patchSupportRadius r z) (supNorm x))] with M hM
    have hxM : x ∈ cube M := (mem_cube_iff_supNorm x M).mpr ((le_max_right _ _).trans hM)
    have hext : ∀ τ : cube M → Bool, spin (extend (cube M) τ x) = spinProd (Pi.single ⟨x, hxM⟩ 1) τ :=
      fun τ => by simp [extend, hxM, spinProd_single]
    simp_rw [hext]
    exact gibbsMean_spinProd_mono
      (fun u_v v_v : cube M => coupling β' u_v.1 v_v.1)
      (fun u_v v_v : cube M => coupling β u_v.1 v_v.1)
      (fun u_v v_v => coupling_nonneg' hβ' u_v.1 v_v.1)
      (fun u_v v_v => by unfold coupling; split_ifs <;> linarith)
      (fun v => boundaryField β' (cube M) (fun _ => 1) v.1 + u * patchField r z π v.1)
      (fun v => boundaryField β (cube M) (fun _ => 1) v.1 + u * patchField r z π v.1)
      (fun v => add_nonneg (boundaryField_one_nonneg' hβ' (cube M) v.1)
        (mul_nonneg hu (patchField_nonneg r z hπ0 v.1)))
      (fun v => add_le_add
        (by
          unfold boundaryField
          exact mul_le_mul_of_nonneg_right hle (Finset.sum_nonneg fun _ _ => zero_le_one))
        le_rfl)
      _
  -- Step 2: `tiltU β ≤ spontMag β + u * ∑_j ∑_y π_j(y) truncPair β x y` via GHS (`spinMean_add_le_of_nonneg_field`).
  have ht_x0 : Tendsto (fun M : ℕ => plusBoxExpect β (cube M) (fun σ => spin (σ x)))
      atTop (𝓝 (spontMag β)) := by
    rw [← plusExpect_spin_eq_spontMag htrans x]
    simpa [integral_plusBoxLaw_eq_plusBoxExpect', plusExpect] using
      tendsto_integral_of_bounded hplus (continuous_spin_at x) (habs_spin x)
  have ht_cov : ∀ y : Site,
      Tendsto (fun M : ℕ => plusBoxCov β (cube M) x y) atTop (𝓝 (truncPair β x y)) := by
    intro y
    have ht_xy : Tendsto (fun M : ℕ => plusBoxExpect β (cube M) (fun σ => spin (σ x) * spin (σ y)))
        atTop (𝓝 (plusPair β x y)) := by
      simpa [integral_plusBoxLaw_eq_plusBoxExpect', plusPair, plusExpect] using
        tendsto_integral_of_bounded hplus (continuous_spin_pair x y) (habs_pair x y)
    have ht_y0 : Tendsto (fun M : ℕ => plusBoxExpect β (cube M) (fun σ => spin (σ y)))
        atTop (𝓝 (spontMag β)) := by
      rw [← plusExpect_spin_eq_spontMag htrans y]
      simpa [integral_plusBoxLaw_eq_plusBoxExpect', plusExpect] using
        tendsto_integral_of_bounded hplus (continuous_spin_at y) (habs_spin y)
    unfold plusBoxCov truncPair
    rw [sq]
    exact ht_xy.sub (ht_x0.mul ht_y0)
  have ht_rhs : Tendsto (fun M : ℕ =>
      plusBoxExpect β (cube M) (fun σ => spin (σ x)) +
        u * ∑ j : Fin n, ∑ y ∈ closedCube (z j) (4 * r), π j y * plusBoxCov β (cube M) x y)
      atTop (𝓝 (spontMag β +
        u * ∑ j : Fin n, ∑ y ∈ closedCube (z j) (4 * r), π j y * truncPair β x y)) :=
    ht_x0.add (tendsto_const_nhds.mul
      (tendsto_finsetSum Finset.univ fun j _ =>
        tendsto_finsetSum (closedCube (z j) (4 * r)) fun y _ =>
          tendsto_const_nhds.mul (ht_cov y)))
  have hub_beta : tiltU β u r z π x ≤
      spontMag β + u * ∑ j : Fin n, ∑ y ∈ closedCube (z j) (4 * r), π j y * truncPair β x y := by
    refine le_of_tendsto_of_tendsto
      (tendsto_boxTilt_gibbsMean (b := u) hplus hπ0 hπ1 (continuous_spin_at x) (habs_spin x))
      ht_rhs ?_
    filter_upwards [eventually_ge_atTop (max (patchSupportRadius r z) (supNorm x))] with M hM
    have hM_supp : patchSupportRadius r z ≤ M := (le_max_left _ _).trans hM
    have hxM : x ∈ cube M := (mem_cube_iff_supNorm x M).mpr ((le_max_right _ _).trans hM)
    have hghs := spinMean_add_le_of_nonneg_field
      (fun u_v v_v : cube M => coupling β u_v.1 v_v.1)
      (fun u_v v_v => coupling_nonneg' hβ u_v.1 v_v.1)
      (g₀ := fun v : cube M => boundaryField β (cube M) (fun _ => 1) v.1)
      (h := fun v : cube M => u * patchField r z π v.1)
      (fun v => boundaryField_one_nonneg' hβ (cube M) v.1)
      (fun v => mul_nonneg hu (patchField_nonneg r z hπ0 v.1))
      ⟨x, hxM⟩
    have hlhs : gibbsMean (fun u_v v_v : cube M => coupling β u_v.1 v_v.1)
        (fun v : cube M => boundaryField β (cube M) (fun _ => 1) v.1 + u * patchField r z π v.1)
        (fun τ => spin (extend (cube M) τ x)) =
        spinMean (fun u_v v_v : cube M => coupling β u_v.1 v_v.1)
          (fun v : cube M => boundaryField β (cube M) (fun _ => 1) v.1 + u * patchField r z π v.1)
          ⟨x, hxM⟩ := by
      unfold spinMean; congr 1; funext τ; simp [extend, hxM]
    have h0_eq : plusBoxExpect β (cube M) (fun σ => spin (σ x)) =
        spinMean (fun u_v v_v : cube M => coupling β u_v.1 v_v.1)
          (fun v : cube M => boundaryField β (cube M) (fun _ => 1) v.1) ⟨x, hxM⟩ := by
      unfold plusBoxExpect boxExpect spinMean
      congr 1; funext τ; simp [extend, hxM]
    have hsum_eq :
        (∑ v : cube M, (u * patchField r z π v.1) *
          gibbsCov (fun u_v v_v : cube M => coupling β u_v.1 v_v.1)
            (fun w : cube M => boundaryField β (cube M) (fun _ => 1) w.1)
            (fun τ => spin (τ ⟨x, hxM⟩)) (fun τ => spin (τ v))) =
        u * ∑ j : Fin n, ∑ y ∈ closedCube (z j) (4 * r), π j y * plusBoxCov β (cube M) x y := by
      unfold patchField
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsub := patch_closedCube_subset_cube hM_supp j
      have h1 :
          (∑ v : cube M,
            (u * (if v.1 ∈ closedCube (z j) (4 * r) then π j v.1 else 0)) *
              gibbsCov (fun u_v v_v : cube M => coupling β u_v.1 v_v.1)
                (fun w : cube M => boundaryField β (cube M) (fun _ => 1) w.1)
                (fun τ => spin (τ ⟨x, hxM⟩)) (fun τ => spin (τ v))) =
          ∑ y ∈ cube M,
            (u * (if y ∈ closedCube (z j) (4 * r) then π j y else 0)) *
              plusBoxCov β (cube M) x y := by
        rw [← Finset.sum_coe_sort (cube M)]
        refine Finset.sum_congr rfl fun v _ => ?_
        congr 1
        unfold gibbsCov plusBoxCov plusBoxExpect boxExpect
        have he1 : (fun σ : cube M → Bool => spin (extend (cube M) σ x) * spin (extend (cube M) σ v.1)) =
            fun τ => spin (τ ⟨x, hxM⟩) * spin (τ v) := by
          funext τ; simp [extend, hxM, v.2]
        have he2 : (fun σ : cube M → Bool => spin (extend (cube M) σ x)) =
            fun τ => spin (τ ⟨x, hxM⟩) := by
          funext τ; simp [extend, hxM]
        have he3 : (fun σ : cube M → Bool => spin (extend (cube M) σ v.1)) =
            fun τ => spin (τ v) := by
          funext τ; simp [extend, v.2]
        rw [he1, he2, he3]
      rw [h1, ← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun y hy => ?_
        simp only [hy, ↓reduceIte]; ring
      · intro y _ hnot; simp [hnot]
    rw [hlhs, h0_eq, ← hsum_eq]
    exact hghs
  have hfilter_univ :
      Finset.univ.filter (fun j : Fin n => H * (r : ℝ) / 4 ≤ (supDist x (z j) : ℝ)) =
      Finset.univ :=
    Finset.filter_true_of_mem fun j _ => hfar j
  have hcov_le_Ar :
      (∑ j : Fin n, ∑ y ∈ closedCube (z j) (4 * r), π j y * truncPair β x y) ≤ criticalA r := by
    rw [← hfilter_univ]; exact hadm.2.2.2 x
  have hu_Ar : u * criticalA r = u₀ * √(criticalA r) := by
    dsimp [u]
    rw [Real.rpow_neg hAr.le, ← Real.sqrt_eq_rpow]
    have hs : 0 < √(criticalA r) := Real.sqrt_pos.mpr hAr
    calc u₀ * (√(criticalA r))⁻¹ * criticalA r
        = u₀ * ((√(criticalA r))⁻¹ * (√(criticalA r) * √(criticalA r))) := by
          rw [Real.mul_self_sqrt hAr.le]; ring
      _ = u₀ * √(criticalA r) := by field_simp [hs.ne']
  calc tiltU β' u r z π x
      ≤ tiltU β u r z π x := hmono_beta
    _ ≤ spontMag β + u * ∑ j : Fin n, ∑ y ∈ closedCube (z j) (4 * r), π j y * truncPair β x y :=
        hub_beta
    _ ≤ spontMag β + u * criticalA r :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hcov_le_Ar hu)
    _ = spontMag β + u₀ * √(criticalA r) := by rw [hu_Ar]

/-! ### 3.3. Quantitative FKG Mixing Bound as `supNorm x → ∞` (Step 4 of Lemma B.12) -/

theorem abs_exp_sub_exp_le_max (a b : ℝ) :
    |Real.exp a - Real.exp b| ≤ Real.exp (max a b) * |a - b| := by
  rcases le_total b a with hba | hab
  · have h1 : Real.exp b ≤ Real.exp a := Real.exp_le_exp.mpr hba
    rw [abs_of_nonneg (sub_nonneg.mpr h1), max_eq_left hba, abs_of_nonneg (sub_nonneg.mpr hba)]
    have h2 := Real.add_one_le_exp (b - a)
    have h3 : 1 - Real.exp (b - a) ≤ a - b := by linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos a).le
    have h5 : Real.exp a * (1 - Real.exp (b - a)) = Real.exp a - Real.exp b := by
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 1; ring
    rwa [h5] at h4
  · have h1 : Real.exp a ≤ Real.exp b := Real.exp_le_exp.mpr hab
    rw [abs_sub_comm (Real.exp a), abs_of_nonneg (sub_nonneg.mpr h1), max_eq_right hab,
      abs_sub_comm a, abs_of_nonneg (sub_nonneg.mpr hab)]
    have h2 := Real.add_one_le_exp (a - b)
    have h3 : 1 - Real.exp (a - b) ≤ b - a := by linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos b).le
    have h5 : Real.exp b * (1 - Real.exp (a - b)) = Real.exp b - Real.exp a := by
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 1; ring
    rwa [h5] at h4

/-- Quantitative FKG mixing bound: at any fixed `β'`, `b`, and patch family `(z, π)`,
`|tiltExpect β' b r z π (spin_x) - spontMag β'| ≤ C_mix / D` whenever `supNorm x ≥ patchSupportRadius r z + D` (`D ≥ 1`). -/
theorem tiltExpect_spin_sub_spontMag_abs_le {β' b C_inv : ℝ} {r : ℕ} {n : ℕ}
    {z : Fin n → Site} {π : Fin n → Site → ℝ}
    (hβ' : 0 ≤ β') (hC_inv : 0 < C_inv) (hA1 : 0 < criticalA 1)
    (hplus : Tendsto (fun M : ℕ => plusBoxLaw β' (cube M) 0) atTop (𝓝 (plusState β')))
    (htrans_state : ∀ z₀ : Site,
      (plusState β' : Measure (Site → Bool)).map (fun σ y => σ (y + z₀)) =
        (plusState β' : Measure (Site → Bool)))
    (htrans_pair : ∀ u_s v_s z₀ : Site, truncPair β' (u_s + z₀) (v_s + z₀) = truncPair β' u_s v_s)
    (hinv1 : ∀ y : Site, 1 ≤ supNorm y → truncPair β' 0 y ≤ C_inv * (1 : ℝ) * criticalA 1 / (supNorm y : ℝ))
    (hπ0 : ∀ i y, 0 ≤ π i y) (hπ1 : ∀ i, ∑ y ∈ closedCube (z i) (4 * r), π i y = 1)
    {D : ℕ} (hD1 : 1 ≤ D) {x : Site} (hxD : patchSupportRadius r z + D ≤ supNorm x) :
    |tiltExpect β' b r z π (fun σ => spin (σ x)) - spontMag β'| ≤
      (Real.exp (2 * |b| * (n : ℝ)) * |b| * (n : ℝ) * (C_inv * criticalA 1)) / (D : ℝ) := by
  have habs_spin : ∀ (w : Site) (σ : Site → Bool), |spin (σ w)| ≤ 1 := fun w σ => by
    cases σ w <;> simp [spin]
  have habs_pair : ∀ (w₁ w₂ : Site) (σ : Site → Bool), |spin (σ w₁) * spin (σ w₂)| ≤ 1 :=
    fun w₁ w₂ σ => by rw [abs_mul]; cases σ w₁ <;> cases σ w₂ <;> norm_num [spin]
  have ht_x0 : Tendsto (fun M : ℕ => plusBoxExpect β' (cube M) (fun σ => spin (σ x)))
      atTop (𝓝 (spontMag β')) := by
    rw [← plusExpect_spin_eq_spontMag htrans_state x]
    simpa [integral_plusBoxLaw_eq_plusBoxExpect', plusExpect] using
      tendsto_integral_of_bounded hplus (continuous_spin_at x) (habs_spin x)
  have ht_cov : ∀ y : Site,
      Tendsto (fun M : ℕ => plusBoxCov β' (cube M) x y) atTop (𝓝 (truncPair β' x y)) := by
    intro y
    have ht_xy : Tendsto (fun M : ℕ => plusBoxExpect β' (cube M) (fun σ => spin (σ x) * spin (σ y)))
        atTop (𝓝 (plusPair β' x y)) := by
      simpa [integral_plusBoxLaw_eq_plusBoxExpect', plusPair, plusExpect] using
        tendsto_integral_of_bounded hplus (continuous_spin_pair x y) (habs_pair x y)
    have ht_y0 : Tendsto (fun M : ℕ => plusBoxExpect β' (cube M) (fun σ => spin (σ y)))
        atTop (𝓝 (spontMag β')) := by
      rw [← plusExpect_spin_eq_spontMag htrans_state y]
      simpa [integral_plusBoxLaw_eq_plusBoxExpect', plusExpect] using
        tendsto_integral_of_bounded hplus (continuous_spin_at y) (habs_spin y)
    unfold plusBoxCov truncPair
    rw [sq]
    exact ht_xy.sub (ht_x0.mul ht_y0)
  have ht_Z := tendsto_plusBoxExpect_tiltZ (b := b) hplus hπ0 hπ1
  have hZ_pos := tiltZ_pos (β' := β') (b := b) hπ0 hπ1
  have hstep_inf :
      |tiltExpect β' b r z π (fun σ => spin (σ x)) - spontMag β'| ≤
      (Real.exp (|b| * (n : ℝ)) * |b| / tiltZ β' b r z π) *
        ∑ i : Fin n, ∑ y ∈ closedCube (z i) (4 * r), π i y * truncPair β' x y := by
    have ht_lhs := ((tendsto_boxTilt_gibbsMean (b := b) hplus hπ0 hπ1
      (continuous_spin_at x) (habs_spin x)).sub ht_x0).abs
    have ht_rhs : Tendsto (fun M : ℕ =>
        (Real.exp (|b| * (n : ℝ)) * |b| /
          plusBoxExpect β' (cube M) (fun σ => Real.exp (b * patchSpinSum r z π σ))) *
          ∑ i : Fin n, ∑ y ∈ closedCube (z i) (4 * r), π i y * plusBoxCov β' (cube M) x y)
        atTop (𝓝 ((Real.exp (|b| * (n : ℝ)) * |b| / tiltZ β' b r z π) *
          ∑ i : Fin n, ∑ y ∈ closedCube (z i) (4 * r), π i y * truncPair β' x y)) :=
      (tendsto_const_nhds.div ht_Z hZ_pos.ne').mul
        (tendsto_finsetSum Finset.univ fun i _ =>
          tendsto_finsetSum (closedCube (z i) (4 * r)) fun y _ =>
            tendsto_const_nhds.mul (ht_cov y))
    refine le_of_tendsto_of_tendsto ht_lhs ht_rhs ?_
    filter_upwards [eventually_ge_atTop (max (patchSupportRadius r z) (supNorm x))] with M hM
    have hM_supp : patchSupportRadius r z ≤ M := (le_max_left _ _).trans hM
    have hxM : x ∈ cube M := (mem_cube_iff_supNorm x M).mpr ((le_max_right _ _).trans hM)
    let J_M : cube M → cube M → ℝ := fun u_v v_v => coupling β' u_v.1 v_v.1
    let g_plus : cube M → ℝ := fun v => boundaryField β' (cube M) (fun _ => 1) v.1
    let Φ_M : cube M → ℝ := fun v => patchField r z π v.1
    let E_exp := plusBoxExpect β' (cube M) (fun σ => Real.exp (b * patchSpinSum r z π σ))
    have hE_exp_pos : 0 < E_exp := by
      dsimp only [E_exp]
      rw [(boxTilt_gibbsMean_eq hM_supp (fun _ => 1)).1]
      exact div_pos (partitionFn_pos _ _) (partitionFn_pos _ _)
    have hdiff_cov :
        gibbsMean J_M (fun v => g_plus v + b * Φ_M v) (fun τ => spin (extend (cube M) τ x)) -
          plusBoxExpect β' (cube M) (fun σ => spin (σ x)) =
        gibbsCov J_M g_plus (fun τ => spin (τ ⟨x, hxM⟩))
          (fun τ => Real.exp (b * linearSpin Φ_M τ)) / E_exp := by
      have hbt := (boxTilt_gibbsMean_eq (β' := β') (b := b) (π := π) hM_supp (fun σ => spin (σ x))).2
      have hE_def : E_exp =
          gibbsMean J_M g_plus (fun τ => Real.exp (b * linearSpin Φ_M τ)) := by
        dsimp only [E_exp, J_M, g_plus, Φ_M]
        unfold plusBoxExpect boxExpect
        congr 1; funext τ; dsimp only
        rw [← linearSpin_patchField_eq hM_supp]
      have hnum_prod :
          plusBoxExpect β' (cube M)
            (fun σ => Real.exp (b * patchSpinSum r z π σ) * spin (σ x)) =
          gibbsMean J_M g_plus
            (fun τ => spin (τ ⟨x, hxM⟩) * Real.exp (b * linearSpin Φ_M τ)) := by
        dsimp only [J_M, g_plus, Φ_M]
        unfold plusBoxExpect boxExpect
        congr 1; funext τ; dsimp only
        rw [← linearSpin_patchField_eq hM_supp]
        simp [extend, hxM, mul_comm]
      have h0_spin : plusBoxExpect β' (cube M) (fun σ => spin (σ x)) =
          gibbsMean J_M g_plus (fun τ => spin (τ ⟨x, hxM⟩)) := by
        dsimp only [J_M, g_plus]
        unfold plusBoxExpect boxExpect
        congr 1; funext τ; simp [extend, hxM]
      have hbt' : gibbsMean J_M (fun v => g_plus v + b * Φ_M v)
          (fun τ => spin (extend (cube M) τ x)) =
          plusBoxExpect β' (cube M) (fun σ => Real.exp (b * patchSpinSum r z π σ) * spin (σ x)) / E_exp :=
        hbt
      rw [hbt', hnum_prod, h0_spin]
      unfold gibbsCov
      rw [← hE_def, sub_div, mul_div_cancel_right₀ _ hE_exp_pos.ne']
    rw [hdiff_cov, abs_div, abs_of_pos hE_exp_pos]
    have hcov_lip := gibbsCov_abs_le_sum_var_spin' J_M
      (fun u_v v_v => coupling_nonneg' hβ' u_v.1 v_v.1) g_plus
      (fun τ => spin (τ ⟨x, hxM⟩))
      (fun τ => Real.exp (b * linearSpin Φ_M τ))
      (fun u_v => if u_v = ⟨x, hxM⟩ then 1 else 0)
      (fun v_v => Real.exp (|b| * (n : ℝ)) * |b| * Φ_M v_v)
      (fun v_v τ => by
        by_cases hv : v_v = ⟨x, hxM⟩
        · subst hv; norm_num [spin]
        · have hne : (⟨x, hxM⟩ : cube M) ≠ v_v := fun h => hv h.symm
          simp [hv, Function.update_of_ne hne])
      (fun v_v τ => by
        have hlin_le : ∀ η : cube M → Bool, b * linearSpin Φ_M η ≤ |b| * (n : ℝ) := fun η => by
          rw [linearSpin_patchField_eq hM_supp η]
          refine (le_abs_self _).trans ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_patchSpinSum_le_card hπ0 hπ1 _) (abs_nonneg b)
        have hmax_le : Real.exp (max (b * linearSpin Φ_M (Function.update τ v_v true))
            (b * linearSpin Φ_M (Function.update τ v_v false))) ≤ Real.exp (|b| * (n : ℝ)) :=
          Real.exp_le_exp.mpr (max_le (hlin_le _) (hlin_le _))
        have hdiff_lin :
            b * linearSpin Φ_M (Function.update τ v_v true) -
              b * linearSpin Φ_M (Function.update τ v_v false) = 2 * b * Φ_M v_v := by
          rw [← mul_sub]
          unfold linearSpin
          rw [← Finset.sum_sub_distrib, Finset.sum_eq_single v_v]
          · simp [spin]; ring
          · intro w _ hw; simp [hw]
          · intro habs; exact absurd (Finset.mem_univ v_v) habs
        calc |Real.exp (b * linearSpin Φ_M (Function.update τ v_v true)) -
              Real.exp (b * linearSpin Φ_M (Function.update τ v_v false))|
            ≤ Real.exp (max (b * linearSpin Φ_M (Function.update τ v_v true))
                (b * linearSpin Φ_M (Function.update τ v_v false))) *
              |b * linearSpin Φ_M (Function.update τ v_v true) -
                b * linearSpin Φ_M (Function.update τ v_v false)| :=
              abs_exp_sub_exp_le_max _ _
          _ ≤ Real.exp (|b| * (n : ℝ)) * |2 * b * Φ_M v_v| := by
              rw [hdiff_lin]
              exact mul_le_mul_of_nonneg_right hmax_le (abs_nonneg _)
          _ = 2 * (Real.exp (|b| * (n : ℝ)) * |b| * Φ_M v_v) := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
                abs_of_nonneg (patchField_nonneg r z hπ0 v_v.1)]
              ring)
    have hsum_simp :
        (∑ u_v : cube M, ∑ v_v : cube M,
          (if u_v = ⟨x, hxM⟩ then (1 : ℝ) else 0) *
            (Real.exp (|b| * (n : ℝ)) * |b| * Φ_M v_v) *
            gibbsCov J_M g_plus (fun τ => spin (τ u_v)) (fun τ => spin (τ v_v))) =
        (Real.exp (|b| * (n : ℝ)) * |b|) *
          ∑ i : Fin n, ∑ y ∈ closedCube (z i) (4 * r), π i y * plusBoxCov β' (cube M) x y := by
      rw [Finset.sum_eq_single ⟨x, hxM⟩]
      · simp only [↓reduceIte, one_mul]
        dsimp only [Φ_M]
        unfold patchField
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hsub := patch_closedCube_subset_cube hM_supp i
        have h1 :
            (∑ v_v : cube M,
              (Real.exp (|b| * (n : ℝ)) * |b| *
                (if v_v.1 ∈ closedCube (z i) (4 * r) then π i v_v.1 else 0)) *
                gibbsCov J_M g_plus (fun τ => spin (τ ⟨x, hxM⟩)) (fun τ => spin (τ v_v))) =
            ∑ y ∈ cube M,
              (Real.exp (|b| * (n : ℝ)) * |b| *
                (if y ∈ closedCube (z i) (4 * r) then π i y else 0)) *
                plusBoxCov β' (cube M) x y := by
          rw [← Finset.sum_coe_sort (cube M)]
          refine Finset.sum_congr rfl fun v_v _ => ?_
          congr 1
          dsimp only [J_M, g_plus]
          unfold gibbsCov plusBoxCov plusBoxExpect boxExpect
          have he1 : (fun σ : cube M → Bool => spin (extend (cube M) σ x) * spin (extend (cube M) σ v_v.1)) =
              fun τ => spin (τ ⟨x, hxM⟩) * spin (τ v_v) := by
            funext τ; simp [extend, hxM, v_v.2]
          have he2 : (fun σ : cube M → Bool => spin (extend (cube M) σ x)) =
              fun τ => spin (τ ⟨x, hxM⟩) := by
            funext τ; simp [extend, hxM]
          have he3 : (fun σ : cube M → Bool => spin (extend (cube M) σ v_v.1)) =
              fun τ => spin (τ v_v) := by
            funext τ; simp [extend, v_v.2]
          rw [he1, he2, he3]
        rw [h1, ← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun y hy => ?_
          simp only [hy, ↓reduceIte]; ring
        · intro y _ hnot; simp [hnot]
      · intro u_v _ hne; simp [hne]
      · intro habs; exact absurd (Finset.mem_univ _) habs
    rw [hsum_simp] at hcov_lip
    calc |gibbsCov J_M g_plus (fun τ => spin (τ ⟨x, hxM⟩))
            (fun τ => Real.exp (b * linearSpin Φ_M τ))| / E_exp
        ≤ ((Real.exp (|b| * (n : ℝ)) * |b|) *
            ∑ i : Fin n, ∑ y ∈ closedCube (z i) (4 * r), π i y * plusBoxCov β' (cube M) x y) / E_exp :=
          div_le_div_of_nonneg_right hcov_lip hE_exp_pos.le
      _ = (Real.exp (|b| * (n : ℝ)) * |b| / E_exp) *
            ∑ i : Fin n, ∑ y ∈ closedCube (z i) (4 * r), π i y * plusBoxCov β' (cube M) x y := by
          ring
  have hZ_inv_le : Real.exp (|b| * (n : ℝ)) * |b| / tiltZ β' b r z π ≤
      Real.exp (2 * |b| * (n : ℝ)) * |b| := by
    have hZ_lb := (tiltZ_ge_exp_neg (β' := β') (b := b) hπ0 hπ1).1
    calc Real.exp (|b| * (n : ℝ)) * |b| / tiltZ β' b r z π
        ≤ Real.exp (|b| * (n : ℝ)) * |b| / Real.exp (-(|b| * (n : ℝ))) :=
          div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) hZ_lb
      _ = Real.exp (2 * |b| * (n : ℝ)) * |b| := by
          rw [div_eq_mul_inv, mul_right_comm, ← Real.exp_neg, neg_neg, ← Real.exp_add]
          congr 2; ring
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum_trunc :
      (∑ i : Fin n, ∑ y ∈ closedCube (z i) (4 * r), π i y * truncPair β' x y) ≤
      (n : ℝ) * ((C_inv * criticalA 1) / (D : ℝ)) := by
    have hpt : ∀ (i : Fin n) (y : Site), y ∈ closedCube (z i) (4 * r) →
        truncPair β' x y ≤ (C_inv * criticalA 1) / (D : ℝ) := by
      intro i y hy
      have hy_cube : y ∈ cube (patchSupportRadius r z) :=
        patch_closedCube_subset_cube le_rfl i hy
      have hy_norm : supNorm y ≤ patchSupportRadius r z :=
        (mem_cube_iff_supNorm y _).mp hy_cube
      have htri : supNorm x ≤ supDist x y + supNorm y := by
        have h1 := supDist_triangle x y 0
        simpa [supDist] using h1
      have hdist_D : D ≤ supNorm (y - x) := by
        have : supDist x y = supNorm (y - x) := by rw [supDist_symm]; rfl
        omega
      have htr_eq : truncPair β' x y = truncPair β' 0 (y - x) := by
        have h1 := htrans_pair 0 (y - x) x
        rwa [zero_add, sub_add_cancel] at h1
      rw [htr_eq]
      calc truncPair β' 0 (y - x)
          ≤ C_inv * (1 : ℝ) * criticalA 1 / (supNorm (y - x) : ℝ) :=
            hinv1 (y - x) (hD1.trans hdist_D)
        _ = (C_inv * criticalA 1) / (supNorm (y - x) : ℝ) := by ring
        _ ≤ (C_inv * criticalA 1) / (D : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hD_pos (Nat.cast_le.mpr hdist_D)
    calc (∑ i : Fin n, ∑ y ∈ closedCube (z i) (4 * r), π i y * truncPair β' x y)
        ≤ ∑ i : Fin n, ∑ y ∈ closedCube (z i) (4 * r), π i y * ((C_inv * criticalA 1) / (D : ℝ)) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun y hy =>
            mul_le_mul_of_nonneg_left (hpt i y hy) (hπ0 i y)
      _ = ∑ i : Fin n, ((C_inv * criticalA 1) / (D : ℝ)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_mul, hπ1 i, one_mul]
      _ = (n : ℝ) * ((C_inv * criticalA 1) / (D : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum_nn : 0 ≤ (n : ℝ) * ((C_inv * criticalA 1) / (D : ℝ)) := by positivity
  calc |tiltExpect β' b r z π (fun σ => spin (σ x)) - spontMag β'|
      ≤ (Real.exp (|b| * (n : ℝ)) * |b| / tiltZ β' b r z π) *
          ∑ i : Fin n, ∑ y ∈ closedCube (z i) (4 * r), π i y * truncPair β' x y := hstep_inf
    _ ≤ (Real.exp (|b| * (n : ℝ)) * |b| / tiltZ β' b r z π) *
          ((n : ℝ) * ((C_inv * criticalA 1) / (D : ℝ))) :=
        mul_le_mul_of_nonneg_left hsum_trunc (div_nonneg (by positivity) hZ_pos.le)
    _ ≤ (Real.exp (2 * |b| * (n : ℝ)) * |b|) *
          ((n : ℝ) * ((C_inv * criticalA 1) / (D : ℝ))) :=
        mul_le_mul_of_nonneg_right hZ_inv_le hsum_nn
    _ = (Real.exp (2 * |b| * (n : ℝ)) * |b| * (n : ℝ) * (C_inv * criticalA 1)) / (D : ℝ) := by
        ring

/-! ### 3.4. Temperature Selection with Small Bond Response `(B.13)` (`tilt:response`) -/

/-- Directed nearest-neighbor bonds `(x, d)` with both endpoints in `cube M`. -/
def boxIntBonds (M : ℕ) : Finset (Site × Fin 3) :=
  (cube M ×ˢ (Finset.univ : Finset (Fin 3))).filter fun e => e.1 + Pi.single e.2 1 ∈ cube M

lemma adjacent_iff_exists_dir' (a b : Site) :
    Adjacent a b ↔
      (∃ d : Fin 3, b = a + Pi.single d 1) ∨ (∃ d : Fin 3, a = b + Pi.single d 1) := by
  unfold Adjacent
  rw [Fin.sum_univ_three]
  constructor
  · intro h
    have h0 := abs_nonneg (a 0 - b 0)
    have h1 := abs_nonneg (a 1 - b 1)
    have h2 := abs_nonneg (a 2 - b 2)
    have hcases : (|a 0 - b 0| = 1 ∧ a 1 = b 1 ∧ a 2 = b 2) ∨
        (a 0 = b 0 ∧ |a 1 - b 1| = 1 ∧ a 2 = b 2) ∨
        (a 0 = b 0 ∧ a 1 = b 1 ∧ |a 2 - b 2| = 1) := by
      by_cases c0 : |a 0 - b 0| = 0
      · have e0 : a 0 = b 0 := sub_eq_zero.mp (abs_eq_zero.mp c0)
        by_cases c1 : |a 1 - b 1| = 0
        · have e1 : a 1 = b 1 := sub_eq_zero.mp (abs_eq_zero.mp c1)
          exact Or.inr (Or.inr ⟨e0, e1, by omega⟩)
        · have v1 : |a 1 - b 1| = 1 := by omega
          have c2 : |a 2 - b 2| = 0 := by omega
          exact Or.inr (Or.inl ⟨e0, v1, sub_eq_zero.mp (abs_eq_zero.mp c2)⟩)
      · have v0 : |a 0 - b 0| = 1 := by omega
        have c1 : |a 1 - b 1| = 0 := by omega
        have c2 : |a 2 - b 2| = 0 := by omega
        exact Or.inl ⟨v0, sub_eq_zero.mp (abs_eq_zero.mp c1), sub_eq_zero.mp (abs_eq_zero.mp c2)⟩
    rcases hcases with ⟨v0, e1, e2⟩ | ⟨e0, v1, e2⟩ | ⟨e0, e1, v2⟩
    · rcases eq_or_eq_neg_of_abs_eq v0 with hpos | hneg
      · exact Or.inr ⟨0, by funext i; fin_cases i <;> simp <;> omega⟩
      · exact Or.inl ⟨0, by funext i; fin_cases i <;> simp <;> omega⟩
    · rcases eq_or_eq_neg_of_abs_eq v1 with hpos | hneg
      · exact Or.inr ⟨1, by funext i; fin_cases i <;> simp <;> omega⟩
      · exact Or.inl ⟨1, by funext i; fin_cases i <;> simp <;> omega⟩
    · rcases eq_or_eq_neg_of_abs_eq v2 with hpos | hneg
      · exact Or.inr ⟨2, by funext i; fin_cases i <;> simp <;> omega⟩
      · exact Or.inl ⟨2, by funext i; fin_cases i <;> simp <;> omega⟩
  · rintro (⟨d, rfl⟩ | ⟨d, rfl⟩) <;> (fin_cases d <;> simp)

theorem interaction_box_affine (β' b : ℝ) (r M : ℕ) {n : ℕ} (z : Fin n → Site)
    (π : Fin n → Site → ℝ) (τ : cube M → Bool) :
    interaction (fun u_v v_v : cube M => coupling β' u_v.1 v_v.1)
      (fun v : cube M => boundaryField β' (cube M) (fun _ => 1) v.1 + b * patchField r z π v.1) τ =
    β' * ((∑ e ∈ boxIntBonds M, edgeSpin e (extend (cube M) τ)) +
          ∑ v : cube M, ((neighbours v.1 \ cube M).card : ℝ) * spin (τ v)) +
      b * linearSpin (fun v : cube M => patchField r z π v.1) τ := by
  unfold interaction linearSpin boundaryField
  have hfield :
      (∑ v : cube M,
        (β' * ∑ _w ∈ neighbours v.1 \ cube M, (1 : ℝ) + b * patchField r z π v.1) * spin (τ v)) =
      β' * (∑ v : cube M, ((neighbours v.1 \ cube M).card : ℝ) * spin (τ v)) +
        b * ∑ v : cube M, patchField r z π v.1 * spin (τ v) := by
    simp_rw [Finset.sum_const, nsmul_eq_mul, mul_one, add_mul, Finset.sum_add_distrib,
      mul_assoc, ← Finset.mul_sum]
  rw [hfield]
  have hdisj : ∀ a c : Site,
      ¬ ((∃ d : Fin 3, c = a + Pi.single d 1) ∧ (∃ d : Fin 3, a = c + Pi.single d 1)) := by
    rintro a c ⟨⟨d₁, hd₁⟩, ⟨d₂, hd₂⟩⟩
    have h1 : ∑ i : Fin 3, (c i - a i) = 1 := by subst hd₁; fin_cases d₁ <;> simp [Fin.sum_univ_three]
    have h2 : ∑ i : Fin 3, (c i - a i) = -1 := by subst hd₂; fin_cases d₂ <;> simp [Fin.sum_univ_three]
    omega
  have huniq : ∀ (a c : Site) (d₁ d₂ : Fin 3),
      c = a + Pi.single d₁ 1 → c = a + Pi.single d₂ 1 → d₁ = d₂ := by
    intro a c d₁ d₂ h1 h2
    by_contra hne
    have hv : (a + (Pi.single d₁ (1 : ℤ) : Site)) d₁ = (a + (Pi.single d₂ (1 : ℤ) : Site)) d₁ := by
      rw [← h1, ← h2]
    simp [Pi.single_eq_same, Pi.single_eq_of_ne hne] at hv
  have hbond :
      (1 / 2 : ℝ) * (∑ u_v : cube M, ∑ v_v : cube M,
        coupling β' u_v.1 v_v.1 * (spin (τ u_v) * spin (τ v_v))) =
      β' * ∑ e ∈ boxIntBonds M, edgeSpin e (extend (cube M) τ) := by
    have hsplit : ∀ u_v v_v : cube M,
        coupling β' u_v.1 v_v.1 * (spin (τ u_v) * spin (τ v_v)) =
        β' * ((if ∃ d : Fin 3, v_v.1 = u_v.1 + Pi.single d 1 then 1 else 0) * (spin (τ u_v) * spin (τ v_v)) +
              (if ∃ d : Fin 3, u_v.1 = v_v.1 + Pi.single d 1 then 1 else 0) * (spin (τ u_v) * spin (τ v_v))) := by
      intro u_v v_v
      unfold coupling
      by_cases hadj : Adjacent u_v.1 v_v.1
      · rw [if_pos hadj]
        rcases (adjacent_iff_exists_dir' u_v.1 v_v.1).mp hadj with h1 | h2
        · have hn2 : ¬ ∃ d : Fin 3, u_v.1 = v_v.1 + Pi.single d 1 := fun hc => hdisj _ _ ⟨h1, hc⟩
          simp [h1, hn2]
        · have hn1 : ¬ ∃ d : Fin 3, v_v.1 = u_v.1 + Pi.single d 1 := fun hc => hdisj _ _ ⟨hc, h2⟩
          simp [hn1, h2]
      · rw [if_neg hadj, zero_mul]
        have hn1 : ¬ ∃ d : Fin 3, v_v.1 = u_v.1 + Pi.single d 1 :=
          fun hc => hadj ((adjacent_iff_exists_dir' _ _).mpr (Or.inl hc))
        have hn2 : ¬ ∃ d : Fin 3, u_v.1 = v_v.1 + Pi.single d 1 :=
          fun hc => hadj ((adjacent_iff_exists_dir' _ _).mpr (Or.inr hc))
        simp [hn1, hn2]
    simp_rw [hsplit, ← Finset.mul_sum, Finset.sum_add_distrib]
    have hsymm_sum :
        (∑ u_v : cube M, ∑ v_v : cube M,
          (if ∃ d : Fin 3, u_v.1 = v_v.1 + Pi.single d 1 then (1 : ℝ) else 0) *
            (spin (τ u_v) * spin (τ v_v))) =
        ∑ u_v : cube M, ∑ v_v : cube M,
          (if ∃ d : Fin 3, v_v.1 = u_v.1 + Pi.single d 1 then (1 : ℝ) else 0) *
            (spin (τ u_v) * spin (τ v_v)) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun v_v _ => Finset.sum_congr rfl fun u_v _ => by ring
    rw [hsymm_sum]
    have hhalf_cancel :
        (1 / 2 : ℝ) * (β' * ((∑ u_v : cube M, ∑ v_v : cube M,
          (if ∃ d : Fin 3, v_v.1 = u_v.1 + Pi.single d 1 then (1 : ℝ) else 0) *
            (spin (τ u_v) * spin (τ v_v))) +
          (∑ u_v : cube M, ∑ v_v : cube M,
          (if ∃ d : Fin 3, v_v.1 = u_v.1 + Pi.single d 1 then (1 : ℝ) else 0) *
            (spin (τ u_v) * spin (τ v_v))))) =
        β' * ∑ u_v : cube M, ∑ v_v : cube M,
          (if ∃ d : Fin 3, v_v.1 = u_v.1 + Pi.single d 1 then (1 : ℝ) else 0) *
            (spin (τ u_v) * spin (τ v_v)) := by ring
    rw [hhalf_cancel]
    congr 1
    have hdir : ∀ u_v : cube M,
        (∑ v_v : cube M,
          (if ∃ d : Fin 3, v_v.1 = u_v.1 + Pi.single d 1 then (1 : ℝ) else 0) *
            (spin (τ u_v) * spin (τ v_v))) =
        ∑ d : Fin 3,
          if h : u_v.1 + Pi.single d 1 ∈ cube M
          then edgeSpin (u_v.1, d) (extend (cube M) τ) else 0 := by
      intro u_v
      have h1 : ∀ v_v : cube M,
          (if ∃ d : Fin 3, v_v.1 = u_v.1 + Pi.single d 1 then (1 : ℝ) else 0) *
            (spin (τ u_v) * spin (τ v_v)) =
          ∑ d : Fin 3, if v_v.1 = u_v.1 + Pi.single d 1 then spin (τ u_v) * spin (τ v_v) else 0 := by
        intro v_v
        by_cases hex : ∃ d : Fin 3, v_v.1 = u_v.1 + Pi.single d 1
        · obtain ⟨d₀, hd₀⟩ := hex
          rw [if_pos ⟨d₀, hd₀⟩, one_mul, Finset.sum_eq_single d₀]
          · simp [hd₀]
          · intro d _ hd; exact if_neg fun h' => hd (huniq u_v.1 v_v.1 d d₀ h' hd₀)
          · intro habs; exact absurd (Finset.mem_univ d₀) habs
        · rw [if_neg hex, zero_mul]
          exact (Finset.sum_eq_zero fun d _ => if_neg fun hd => hex ⟨d, hd⟩).symm
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases hm : u_v.1 + Pi.single d 1 ∈ cube M
      · rw [dif_pos hm, Finset.sum_eq_single ⟨u_v.1 + Pi.single d 1, hm⟩]
        · unfold edgeSpin; simp [extend, u_v.2, hm]
        · intro v_v _ hne; exact if_neg fun hv => hne (Subtype.ext hv)
        · intro habs; exact absurd (Finset.mem_univ _) habs
      · rw [dif_neg hm]
        refine Finset.sum_eq_zero fun v_v _ => if_neg ?_
        intro hv; apply hm; rw [← hv]; exact v_v.2
    simp_rw [hdir]
    unfold boxIntBonds
    rw [Finset.sum_filter, Finset.sum_product, ← Finset.sum_attach (cube M)]
    refine Finset.sum_congr rfl fun u_v _ => Finset.sum_congr rfl fun d _ => ?_
    by_cases hm : u_v.1 + Pi.single d 1 ∈ cube M <;> simp [hm]
  rw [hbond]; ring

/-- **Equation `(B.13)` (`tilt:response`):** on any interval `[β_lo, β]` with `0 ≤ β_lo < β`
where `plusBoxLaw` converges to `plusState`, `D_inf(β') ≤ D_inf(β)` for every `β' ∈ [β_lo, β]`,
and for every `η_pos > 0` there exists `β' ∈ [β_lo, β]` with `Summable (tiltEdgeDelta β' u r z π)`
and `∑' e, tiltEdgeDelta β' u r z π e ≤ (D_inf(β) + η_pos) / (β - β_lo)`. -/
theorem exists_temp_small_response {β_lo β u η_pos : ℝ} {r : ℕ} {n : ℕ}
    {z : Fin n → Site} {π : Fin n → Site → ℝ}
    (hβ_lo : 0 ≤ β_lo) (hlt : β_lo < β) (hu : 0 ≤ u) (hη : 0 < η_pos)
    (hplus : ∀ β' ∈ Set.Icc β_lo β,
      Tendsto (fun M : ℕ => plusBoxLaw β' (cube M) 0) atTop (𝓝 (plusState β')))
    (hπ0 : ∀ i x, 0 ≤ π i x) (hπ1 : ∀ i, ∑ x ∈ closedCube (z i) (4 * r), π i x = 1) :
    let D_inf (β' : ℝ) : ℝ := tiltPhi β' u r z π - tiltPhi β' (-u) r z π
    (∀ β' ∈ Set.Icc β_lo β, D_inf β' ≤ D_inf β) ∧
    ∃ β' ∈ Set.Icc β_lo β,
      Summable (tiltEdgeDelta β' u r z π) ∧
      ∑' e : Site × Fin 3, tiltEdgeDelta β' u r z π e ≤ (D_inf β + η_pos) / (β - β_lo) := by
  intro D_inf
  -- Finite-box difference `D_M(x)` and finite-box bond response `boxEdgeDelta M x e`:
  let J_M (M : ℕ) (x : ℝ) : cube M → cube M → ℝ := fun u_v v_v => coupling x u_v.1 v_v.1
  let g_M (M : ℕ) (x b : ℝ) : cube M → ℝ :=
    fun v => boundaryField x (cube M) (fun _ => 1) v.1 + b * patchField r z π v.1
  let H_bond (M : ℕ) (τ : cube M → Bool) : ℝ :=
    (∑ e ∈ boxIntBonds M, edgeSpin e (extend (cube M) τ)) +
      ∑ v : cube M, ((neighbours v.1 \ cube M).card : ℝ) * spin (τ v)
  let D_M (M : ℕ) (x : ℝ) : ℝ :=
    Real.log (partitionFn (J_M M x) (g_M M x u)) -
      Real.log (partitionFn (J_M M x) (g_M M x (-u)))
  let D_M' (M : ℕ) (x : ℝ) : ℝ :=
    gibbsMean (J_M M x) (g_M M x u) (H_bond M) -
      gibbsMean (J_M M x) (g_M M x (-u)) (H_bond M)
  let boxEdgeDelta (M : ℕ) (x : ℝ) (e : Site × Fin 3) : ℝ :=
    gibbsMean (J_M M x) (g_M M x u) (fun τ => edgeSpin e (extend (cube M) τ)) -
      gibbsMean (J_M M x) (g_M M x (-u)) (fun τ => edgeSpin e (extend (cube M) τ))
  have hD_M_eq_pe : ∀ {M : ℕ}, patchSupportRadius r z ≤ M → ∀ x : ℝ,
      D_M M x =
        Real.log (plusBoxExpect x (cube M) (fun σ => Real.exp (u * patchSpinSum r z π σ))) -
        Real.log (plusBoxExpect x (cube M) (fun σ => Real.exp (-u * patchSpinSum r z π σ))) := by
    intro M hM x
    rw [(boxTilt_gibbsMean_eq (β' := x) (b := u) hM (fun _ => 1)).1,
      (boxTilt_gibbsMean_eq (β' := x) (b := -u) hM (fun _ => 1)).1]
    have hZ0 := (partitionFn_pos (J_M M x) (fun v => boundaryField x (cube M) (fun _ => 1) v.1)).ne'
    have hZp := (partitionFn_pos (J_M M x) (g_M M x u)).ne'
    have hZm := (partitionFn_pos (J_M M x) (g_M M x (-u))).ne'
    rw [Real.log_div hZp hZ0, Real.log_div hZm hZ0]
    dsimp [D_M]; ring
  have hD_M_tendsto : ∀ x ∈ Set.Icc β_lo β,
      Tendsto (fun M : ℕ => D_M M x) atTop (𝓝 (D_inf x)) := by
    intro x hx
    have htp := (tendsto_plusBoxExpect_tiltZ (b := u) (hplus x hx) hπ0 hπ1).log (tiltZ_pos hπ0 hπ1).ne'
    have htm := (tendsto_plusBoxExpect_tiltZ (b := -u) (hplus x hx) hπ0 hπ1).log (tiltZ_pos hπ0 hπ1).ne'
    refine (htp.sub htm).congr' ?_
    filter_upwards [eventually_ge_atTop (patchSupportRadius r z)] with M hM
    exact (hD_M_eq_pe hM x).symm
  have hD_M_nonneg : ∀ {M : ℕ}, patchSupportRadius r z ≤ M → ∀ {x : ℝ}, 0 ≤ x → 0 ≤ D_M M x := by
    intro M hM x hx
    rw [hD_M_eq_pe hM x, sub_nonneg]
    have hpe_pos : 0 < plusBoxExpect x (cube M) (fun σ => Real.exp (-u * patchSpinSum r z π σ)) := by
      rw [(boxTilt_gibbsMean_eq (β' := x) (b := -u) hM (fun _ => 1)).1]
      exact div_pos (partitionFn_pos _ _) (partitionFn_pos _ _)
    apply Real.log_le_log hpe_pos
    unfold plusBoxExpect boxExpect
    simp_rw [← linearSpin_patchField_eq hM]
    let g_plus : cube M → ℝ := fun v => boundaryField x (cube M) (fun _ => 1) v.1
    let Φ_M : cube M → ℝ := fun v => patchField r z π v.1
    rw [gibbsMean_exp_neg_linearSpin_eq (J_M M x) g_plus Φ_M u]
    refine gibbsMean_mono_of_field_le' (J_M M x) (fun u_v v_v => coupling_nonneg' hx u_v.1 v_v.1)
      (fun v => by have := boundaryField_one_nonneg' hx (cube M) v.1; linarith) ?_
    intro σ τ hστ
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (spin_mono (hστ v)) (patchField_nonneg r z hπ0 v.1)) hu)
  have hweight_aff : ∀ (M : ℕ) (b x : ℝ) (τ : cube M → Bool),
      weight (J_M M x) (g_M M x b) τ =
        Real.exp (x * H_bond M τ + b * linearSpin (fun v : cube M => patchField r z π v.1) τ) := by
    intro M b x τ
    unfold weight
    rw [interaction_box_affine]
  have hcont_mean : ∀ (M : ℕ) (b : ℝ) (F : (cube M → Bool) → ℝ),
      Continuous (fun x : ℝ => gibbsMean (J_M M x) (g_M M x b) F) := by
    intro M b F
    unfold gibbsMean partitionFn
    simp_rw [hweight_aff M b]
    refine Continuous.div
      (continuous_finsetSum Finset.univ fun τ _ =>
        (Real.continuous_exp.comp ((continuous_id.mul continuous_const).add continuous_const)).mul
          continuous_const)
      (continuous_finsetSum Finset.univ fun τ _ =>
        Real.continuous_exp.comp ((continuous_id.mul continuous_const).add continuous_const))
      fun x => ?_
    exact (Finset.sum_pos (fun τ _ => Real.exp_pos _) Finset.univ_nonempty).ne'
  have hD_M_deriv : ∀ (M : ℕ) (x : ℝ), HasDerivAt (D_M M) (D_M' M x) x := by
    intro M x
    have hlog_b : ∀ b : ℝ,
        HasDerivAt (fun y : ℝ => Real.log (partitionFn (J_M M y) (g_M M y b)))
          (gibbsMean (J_M M x) (g_M M x b) (H_bond M)) x := by
      intro b
      have hw : ∀ τ : cube M → Bool,
          HasDerivAt (fun y : ℝ => weight (J_M M y) (g_M M y b) τ)
            (weight (J_M M x) (g_M M x b) τ * H_bond M τ) x := by
        intro τ
        simp_rw [hweight_aff M b]
        have hlin : HasDerivAt
            (fun y : ℝ => y * H_bond M τ + b * linearSpin (fun v : cube M => patchField r z π v.1) τ)
            (H_bond M τ) x := by
          simpa using ((hasDerivAt_id x).mul_const (H_bond M τ)).add_const
            (b * linearSpin (fun v : cube M => patchField r z π v.1) τ)
        exact hlin.exp
      have hZ : HasDerivAt (fun y : ℝ => partitionFn (J_M M y) (g_M M y b))
          (∑ τ : cube M → Bool, weight (J_M M x) (g_M M x b) τ * H_bond M τ) x := by
        have h1 := HasDerivAt.fun_sum fun (τ : cube M → Bool) (_ : τ ∈ Finset.univ) => hw τ
        simpa only [partitionFn] using h1
      exact hZ.log (partitionFn_pos (J_M M x) (g_M M x b)).ne'
    exact (hlog_b u).sub (hlog_b (-u))
  have hD_M'_decomp : ∀ (M : ℕ) (x : ℝ),
      D_M' M x = (∑ e ∈ boxIntBonds M, boxEdgeDelta M x e) +
        ∑ v : cube M, ((neighbours v.1 \ cube M).card : ℝ) *
          (spinMean (J_M M x) (g_M M x u) v - spinMean (J_M M x) (g_M M x (-u)) v) := by
    intro M x
    dsimp only [D_M', H_bond, boxEdgeDelta]
    rw [gibbsMean_add', gibbsMean_add']
    have hsum_e : ∀ b : ℝ,
        gibbsMean (J_M M x) (g_M M x b) (fun τ => ∑ e ∈ boxIntBonds M, edgeSpin e (extend (cube M) τ)) =
        ∑ e ∈ boxIntBonds M, gibbsMean (J_M M x) (g_M M x b) (fun τ => edgeSpin e (extend (cube M) τ)) := by
      intro b; unfold gibbsMean
      simp_rw [Finset.mul_sum, Finset.sum_div]
      rw [Finset.sum_comm]
    have hsum_v : ∀ b : ℝ,
        gibbsMean (J_M M x) (g_M M x b)
          (fun τ => ∑ v : cube M, ((neighbours v.1 \ cube M).card : ℝ) * spin (τ v)) =
        ∑ v : cube M, ((neighbours v.1 \ cube M).card : ℝ) * spinMean (J_M M x) (g_M M x b) v := by
      intro b; unfold spinMean gibbsMean
      simp_rw [Finset.mul_sum, Finset.sum_div]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun τ _ => by ring
    rw [hsum_e u, hsum_e (-u), hsum_v u, hsum_v (-u)]
    have h1 : (∑ e ∈ boxIntBonds M, gibbsMean (J_M M x) (g_M M x u) (fun τ => edgeSpin e (extend (cube M) τ))) -
        (∑ e ∈ boxIntBonds M, gibbsMean (J_M M x) (g_M M x (-u)) (fun τ => edgeSpin e (extend (cube M) τ))) =
        ∑ e ∈ boxIntBonds M,
          (gibbsMean (J_M M x) (g_M M x u) (fun τ => edgeSpin e (extend (cube M) τ)) -
           gibbsMean (J_M M x) (g_M M x (-u)) (fun τ => edgeSpin e (extend (cube M) τ))) :=
      (Finset.sum_sub_distrib _ _).symm
    have h2 : (∑ v : cube M, ((neighbours v.1 \ cube M).card : ℝ) * spinMean (J_M M x) (g_M M x u) v) -
        (∑ v : cube M, ((neighbours v.1 \ cube M).card : ℝ) * spinMean (J_M M x) (g_M M x (-u)) v) =
        ∑ v : cube M, ((neighbours v.1 \ cube M).card : ℝ) *
          (spinMean (J_M M x) (g_M M x u) v - spinMean (J_M M x) (g_M M x (-u)) v) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun v _ => by ring
    linarith
  have hboxEdge_nn : ∀ (M : ℕ) {x : ℝ}, 0 ≤ x → ∀ e ∈ boxIntBonds M, 0 ≤ boxEdgeDelta M x e := by
    intro M x hx e he
    have he1 : e.1 ∈ cube M := (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1
    have he2 : e.1 + Pi.single e.2 1 ∈ cube M := (Finset.mem_filter.mp he).2
    dsimp [boxEdgeDelta]
    have hext : ∀ τ : cube M → Bool,
        edgeSpin e (extend (cube M) τ) = spin (τ ⟨e.1, he1⟩) * spin (τ ⟨e.1 + Pi.single e.2 1, he2⟩) :=
      fun τ => by unfold edgeSpin; simp [extend, he1, he2]
    simp_rw [hext]
    have hlp := lebowitz_pfister_proof (J_M M x)
      (fun u_v v_v => coupling_nonneg' hx u_v.1 v_v.1)
      (g_M M x u) (g_M M x (-u))
      (fun v => by
        dsimp [g_M]; rw [abs_le]
        have hbf := boundaryField_one_nonneg' hx (cube M) v.1
        have hpf := mul_nonneg hu (patchField_nonneg r z hπ0 v.1)
        constructor <;> linarith)
      ⟨e.1, he1⟩ ⟨e.1 + Pi.single e.2 1, he2⟩
    exact (abs_nonneg _).trans hlp
  have hbdry_nn : ∀ (M : ℕ) {x : ℝ}, 0 ≤ x →
      0 ≤ ∑ v : cube M, ((neighbours v.1 \ cube M).card : ℝ) *
        (spinMean (J_M M x) (g_M M x u) v - spinMean (J_M M x) (g_M M x (-u)) v) := by
    intro M x hx
    refine Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr ?_)
    exact spinMean_mono (J_M M x) (fun u_v v_v => coupling_nonneg' hx u_v.1 v_v.1)
      (fun w => by
        dsimp [g_M]
        have := mul_nonneg hu (patchField_nonneg r z hπ0 w.1)
        linarith) v
  have hD_M'_nn : ∀ (M : ℕ) {x : ℝ}, 0 ≤ x → 0 ≤ D_M' M x := by
    intro M x hx
    rw [hD_M'_decomp]
    exact add_nonneg (Finset.sum_nonneg fun e he => hboxEdge_nn M hx e he) (hbdry_nn M hx)
  -- Part 1: `D_inf β' ≤ D_inf β` for all `β' ∈ [β_lo, β]`:
  have hD_mono_all : ∀ β' ∈ Set.Icc β_lo β, D_inf β' ≤ D_inf β := by
    intro β' hβ'_mem
    refine le_of_tendsto_of_tendsto (hD_M_tendsto β' hβ'_mem)
      (hD_M_tendsto β ⟨hlt.le, le_rfl⟩) ?_
    filter_upwards [eventually_ge_atTop 0] with M _
    have hmono : MonotoneOn (D_M M) (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x _ => (hD_M_deriv M x).continuousAt.continuousWithinAt)
        (fun x _ => (hD_M_deriv M x).differentiableAt.differentiableWithinAt) fun x hx => ?_
      rw [interior_Ici] at hx
      rw [(hD_M_deriv M x).deriv]
      exact hD_M'_nn M hx.le
    exact hmono (Set.mem_Ici.mpr (hβ_lo.trans hβ'_mem.1))
      (Set.mem_Ici.mpr (hβ_lo.trans hlt.le)) hβ'_mem.2
  refine ⟨hD_mono_all, ?_⟩
  -- Part 2: Integrate `∑_{e ∈ E_k} boxEdgeDelta M x e` over `Set.Ioc β_lo β`, pass `M → ∞` (Fatou) and `k → ∞` (MCT).
  let μ : Measure ℝ := volume.restrict (Set.Ioc β_lo β)
  let E_k (k : ℕ) : Finset (Site × Fin 3) := cube k ×ˢ (Finset.univ : Finset (Fin 3))
  have hEk_sub : ∀ {k M : ℕ}, k + 1 ≤ M → E_k k ⊆ boxIntBonds M := by
    intro k M hkM e he
    have he1_k : e.1 ∈ cube k := (Finset.mem_product.mp he).1
    have hnorm1 : supNorm e.1 ≤ k := (mem_cube_iff_supNorm e.1 k).mp he1_k
    have he1_M : e.1 ∈ cube M := (mem_cube_iff_supNorm e.1 M).mpr (by omega)
    have he2_M : e.1 + Pi.single e.2 1 ∈ cube M := by
      rw [mem_cube_iff_supNorm]
      have hd1 : supDist (e.1 + Pi.single e.2 1) e.1 ≤ 1 := by
        rw [supDist_symm]
        exact supDist_le_one_of_adjacent ((adjacent_iff_exists_dir' _ _).mpr (Or.inl ⟨e.2, rfl⟩))
      have htri := supDist_triangle (e.1 + Pi.single e.2 1) e.1 0
      have h0_1 : supDist e.1 0 = supNorm e.1 := by simp [supDist]
      have h0_2 : supDist (e.1 + Pi.single e.2 1) 0 = supNorm (e.1 + Pi.single e.2 1) := by
        simp [supDist]
      rw [h0_1, h0_2] at htri
      omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨he1_M, Finset.mem_univ _⟩, he2_M⟩
  let f_Mk (k M : ℕ) (x : ℝ) : ℝ≥0∞ :=
    (Set.Icc β_lo β).indicator
      (fun y => ENNReal.ofReal (∑ e ∈ E_k k, boxEdgeDelta M y e)) x
  let g_k (k : ℕ) (x : ℝ) : ℝ≥0∞ :=
    (Set.Icc β_lo β).indicator
      (fun y => ∑ e ∈ E_k k, ENNReal.ofReal (tiltEdgeDelta y u r z π e)) x
  have hf_Mk_meas : ∀ k M : ℕ, Measurable (f_Mk k M) := by
    intro k M
    refine Measurable.indicator ?_ isClosed_Icc.measurableSet
    refine ENNReal.measurable_ofReal.comp ?_
    exact (continuous_finsetSum (E_k k) fun e _ =>
      (hcont_mean M u _).sub (hcont_mean M (-u) _)).measurable
  have hf_Mk_tendsto : ∀ (k : ℕ) (x : ℝ),
      Tendsto (fun M : ℕ => f_Mk k M x) atTop (𝓝 (g_k k x)) := by
    intro k x
    by_cases hx : x ∈ Set.Icc β_lo β
    · simp only [f_Mk, g_k, Set.indicator_of_mem hx]
      have habs_edge : ∀ (e : Site × Fin 3) (σ : Site → Bool), |edgeSpin e σ| ≤ 1 := fun e σ => by
        unfold edgeSpin; rw [abs_mul]; cases σ e.1 <;> cases σ (e.1 + Pi.single e.2 1) <;> norm_num [spin]
      have ht_sum : Tendsto (fun M : ℕ => ∑ e ∈ E_k k, boxEdgeDelta M x e) atTop
          (𝓝 (∑ e ∈ E_k k, tiltEdgeDelta x u r z π e)) := by
        refine tendsto_finsetSum (E_k k) fun e _ => ?_
        have hcont_e : Continuous (edgeSpin e) :=
          continuous_spin_pair e.1 (e.1 + Pi.single e.2 1)
        exact (tendsto_boxTilt_gibbsMean (b := u) (hplus x hx) hπ0 hπ1 hcont_e (habs_edge e)).sub
          (tendsto_boxTilt_gibbsMean (b := -u) (hplus x hx) hπ0 hπ1 hcont_e (habs_edge e))
      have hnn_lim : ∀ e ∈ E_k k, 0 ≤ tiltEdgeDelta x u r z π e := by
        intro e _
        have hcont_e : Continuous (edgeSpin e) :=
          continuous_spin_pair e.1 (e.1 + Pi.single e.2 1)
        have habs_e : ∀ σ, |edgeSpin e σ| ≤ 1 := fun σ => by
          unfold edgeSpin; rw [abs_mul]; cases σ e.1 <;> cases σ (e.1 + Pi.single e.2 1) <;> norm_num [spin]
        have hte := (tendsto_boxTilt_gibbsMean (b := u) (hplus x hx) hπ0 hπ1 hcont_e habs_e).sub
          (tendsto_boxTilt_gibbsMean (b := -u) (hplus x hx) hπ0 hπ1 hcont_e habs_e)
        refine ge_of_tendsto hte ?_
        filter_upwards [eventually_ge_atTop (supNorm e.1 + 2)] with M hM
        exact hboxEdge_nn M (hβ_lo.trans hx.1) e
          (hEk_sub (by omega : supNorm e.1 + 1 ≤ M)
            (Finset.mem_product.mpr ⟨(mem_cube_iff_supNorm e.1 _).mpr le_rfl, Finset.mem_univ _⟩))
      rw [← ENNReal.ofReal_sum_of_nonneg hnn_lim]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht_sum
    · simp only [f_Mk, g_k, Set.indicator_of_notMem hx, tendsto_const_nhds]
  have hgk_aemeas : ∀ k : ℕ, AEMeasurable (g_k k) μ := fun k =>
    aemeasurable_of_tendsto_metrizable_ae' (fun M => (hf_Mk_meas k M).aemeasurable)
      (Eventually.of_forall fun x => hf_Mk_tendsto k x)
  have hf_Mk_lint : ∀ k : ℕ, ∀ {M : ℕ}, max (patchSupportRadius r z) (k + 1) ≤ M →
      ∫⁻ x, f_Mk k M x ∂μ ≤ ENNReal.ofReal (D_M M β) := by
    intro k M hM
    have hM_supp : patchSupportRadius r z ≤ M := (le_max_left _ _).trans hM
    have hM_k : k + 1 ≤ M := (le_max_right _ _).trans hM
    let S_Mk : ℝ → ℝ := fun y => ∑ e ∈ E_k k, boxEdgeDelta M y e
    have hS_cont : Continuous S_Mk :=
      continuous_finsetSum (E_k k) fun e _ => (hcont_mean M u _).sub (hcont_mean M (-u) _)
    have hD'_cont : Continuous (D_M' M) :=
      (hcont_mean M u _).sub (hcont_mean M (-u) _)
    have hS_nn_on : ∀ y ∈ Set.Icc β_lo β, 0 ≤ S_Mk y := fun y hy =>
      Finset.sum_nonneg fun e he => hboxEdge_nn M (hβ_lo.trans hy.1) e (hEk_sub hM_k he)
    have hS_le_D' : ∀ y ∈ Set.Icc β_lo β, S_Mk y ≤ D_M' M y := by
      intro y hy
      rw [hD_M'_decomp]
      have hx_nn : 0 ≤ y := hβ_lo.trans hy.1
      have hsub_sum : S_Mk y ≤ ∑ e ∈ boxIntBonds M, boxEdgeDelta M y e :=
        Finset.sum_le_sum_of_subset_of_nonneg (hEk_sub hM_k)
          fun e he _ => hboxEdge_nn M hx_nn e he
      linarith [hbdry_nn M hx_nn]
    have hint_le : ∫ y in β_lo..β, S_Mk y ≤ D_M M β := by
      have hmono := intervalIntegral.integral_mono_on hlt.le
        (hS_cont.intervalIntegrable (μ := volume) _ _)
        (hD'_cont.intervalIntegrable (μ := volume) _ _) hS_le_D'
      have hftc : ∫ y in β_lo..β, D_M' M y = D_M M β - D_M M β_lo :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun y _ => hD_M_deriv M y) (hD'_cont.intervalIntegrable (μ := volume) _ _)
      have hlo_nn := hD_M_nonneg hM_supp hβ_lo
      linarith
    have hcongr_μ : ∫⁻ x, f_Mk k M x ∂μ = ∫⁻ x, ENNReal.ofReal (S_Mk x) ∂μ := by
      refine setLIntegral_congr_fun measurableSet_Ioc ?_
      intro x hx
      have hx_cc : x ∈ Set.Icc β_lo β := Set.Ioc_subset_Icc_self hx
      simp [f_Mk, S_Mk, Set.indicator_of_mem hx_cc]
    rw [hcongr_μ]
    have hS_int_μ : Integrable S_Mk μ :=
      (hS_cont.intervalIntegrable β_lo β).1
    have hS_ae_nn : 0 ≤ᵐ[μ] S_Mk :=
      (ae_restrict_mem measurableSet_Ioc).mono fun x hx =>
        hS_nn_on x (Set.Ioc_subset_Icc_self hx)
    rw [← ofReal_integral_eq_lintegral_ofReal hS_int_μ hS_ae_nn,
      ← intervalIntegral.integral_of_le hlt.le]
    exact ENNReal.ofReal_le_ofReal hint_le
  have hgk_lint : ∀ k : ℕ, ∫⁻ x, g_k k x ∂μ ≤ ENNReal.ofReal (D_inf β) := by
    intro k
    have hliminf_pt : ∀ x : ℝ, g_k k x = liminf (fun M : ℕ => f_Mk k M x) atTop :=
      fun x => (hf_Mk_tendsto k x).liminf_eq.symm
    simp_rw [hliminf_pt]
    refine (lintegral_liminf_le (fun M => hf_Mk_meas k M)).trans ?_
    have ht_rhs : Tendsto (fun M : ℕ => ENNReal.ofReal (D_M M β)) atTop
        (𝓝 (ENNReal.ofReal (D_inf β))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hD_M_tendsto β ⟨hlt.le, le_rfl⟩)
    rw [← ht_rhs.liminf_eq]
    refine liminf_le_liminf ?_
    filter_upwards [eventually_ge_atTop (max (patchSupportRadius r z) (k + 1))] with M hM
    exact hf_Mk_lint k hM
  -- Monotone convergence as `k → ∞`:
  have hgk_mono : Monotone g_k := by
    intro k₁ k₂ hk x
    by_cases hx : x ∈ Set.Icc β_lo β
    · simp only [g_k, Set.indicator_of_mem hx]
      refine Finset.sum_le_sum_of_subset ?_
      intro e he
      have he1 : supNorm e.1 ≤ k₁ := (mem_cube_iff_supNorm e.1 k₁).mp (Finset.mem_product.mp he).1
      exact Finset.mem_product.mpr ⟨(mem_cube_iff_supNorm e.1 k₂).mpr (he1.trans hk), Finset.mem_univ _⟩
    · simp [g_k, Set.indicator_of_notMem hx]
  let G_inf (x : ℝ) : ℝ≥0∞ :=
    (Set.Icc β_lo β).indicator
      (fun y => ∑' e : Site × Fin 3, ENNReal.ofReal (tiltEdgeDelta y u r z π e)) x
  have hG_eq_iSup : ∀ x : ℝ, (⨆ k : ℕ, g_k k x) = G_inf x := by
    intro x
    by_cases hx : x ∈ Set.Icc β_lo β
    · simp only [g_k, G_inf, Set.indicator_of_mem hx]
      rw [ENNReal.tsum_eq_iSup_sum]
      apply le_antisymm
      · exact iSup_le fun k => le_iSup_of_le (E_k k) le_rfl
      · refine iSup_le fun s => ?_
        let K := s.sup fun e : Site × Fin 3 => supNorm e.1
        refine le_iSup_of_le K (Finset.sum_le_sum_of_subset fun e he => ?_)
        exact Finset.mem_product.mpr
          ⟨(mem_cube_iff_supNorm e.1 K).mpr (Finset.le_sup (f := fun w : Site × Fin 3 => supNorm w.1) he),
            Finset.mem_univ _⟩
    · simp [g_k, G_inf, Set.indicator_of_notMem hx]
  have hG_lint : ∫⁻ x, G_inf x ∂μ ≤ ENNReal.ofReal (D_inf β) := by
    simp_rw [← hG_eq_iSup]
    rw [lintegral_iSup' hgk_aemeas (Eventually.of_forall fun x k₁ k₂ hk => hgk_mono hk x)]
    exact iSup_le hgk_lint
  -- Extract a single `β' ∈ Set.Ioc β_lo β ⊆ Set.Icc β_lo β`:
  have hD_β_nn : 0 ≤ D_inf β := by
    refine ge_of_tendsto (hD_M_tendsto β ⟨hlt.le, le_rfl⟩) ?_
    filter_upwards [eventually_ge_atTop (patchSupportRadius r z)] with M hM
    exact hD_M_nonneg hM (hβ_lo.trans hlt.le)
  let B : ℝ := (D_inf β + η_pos) / (β - β_lo)
  have hlen_pos : 0 < β - β_lo := sub_pos.mpr hlt
  have hB_pos : 0 < B := div_pos (by linarith) hlen_pos
  have hex_pt : ∃ β' ∈ Set.Ioc β_lo β, G_inf β' ≤ ENNReal.ofReal B := by
    by_contra hnot
    push Not at hnot
    have hconst_le : ∫⁻ _x in Set.Ioc β_lo β, ENNReal.ofReal B ≤ ∫⁻ x, G_inf x ∂μ :=
      setLIntegral_mono' measurableSet_Ioc fun x hx => (hnot x hx).le
    rw [setLIntegral_const, Real.volume_Ioc, ← ENNReal.ofReal_mul hB_pos.le,
      div_mul_cancel₀ _ hlen_pos.ne'] at hconst_le
    have hcontra := (ENNReal.ofReal_le_ofReal_iff hD_β_nn).mp (hconst_le.trans hG_lint)
    linarith
  obtain ⟨β', hβ'_ioc, hG_β'⟩ := hex_pt
  have hβ'_cc : β' ∈ Set.Icc β_lo β := Set.Ioc_subset_Icc_self hβ'_ioc
  simp only [G_inf, Set.indicator_of_mem hβ'_cc] at hG_β'
  have hnn_e : ∀ e : Site × Fin 3, 0 ≤ tiltEdgeDelta β' u r z π e := by
    intro e
    have hcont_e : Continuous (edgeSpin e) := continuous_spin_pair e.1 (e.1 + Pi.single e.2 1)
    have habs_e : ∀ σ, |edgeSpin e σ| ≤ 1 := fun σ => by
      unfold edgeSpin; rw [abs_mul]; cases σ e.1 <;> cases σ (e.1 + Pi.single e.2 1) <;> norm_num [spin]
    have hte := (tendsto_boxTilt_gibbsMean (b := u) (hplus β' hβ'_cc) hπ0 hπ1 hcont_e habs_e).sub
      (tendsto_boxTilt_gibbsMean (b := -u) (hplus β' hβ'_cc) hπ0 hπ1 hcont_e habs_e)
    refine ge_of_tendsto hte ?_
    filter_upwards [eventually_ge_atTop (supNorm e.1 + 2)] with M hM
    exact hboxEdge_nn M (hβ_lo.trans hβ'_cc.1) e
      (hEk_sub (by omega : supNorm e.1 + 1 ≤ M)
        (Finset.mem_product.mpr ⟨(mem_cube_iff_supNorm e.1 _).mpr le_rfl, Finset.mem_univ _⟩))
  have hfin_sum_le : ∀ s : Finset (Site × Fin 3), ∑ e ∈ s, tiltEdgeDelta β' u r z π e ≤ B := by
    intro s
    have h1 : ENNReal.ofReal (∑ e ∈ s, tiltEdgeDelta β' u r z π e) ≤ ENNReal.ofReal B := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun e _ => hnn_e e)]
      exact (ENNReal.sum_le_tsum s).trans hG_β'
    exact (ENNReal.ofReal_le_ofReal_iff hB_pos.le).mp h1
  exact ⟨β', hβ'_cc, summable_of_sum_le hnn_e hfin_sum_le,
    Real.tsum_le_of_sum_le hnn_e hfin_sum_le⟩

/-! ### 3.5. One-Ghost and Two-Ghost Finite-Box Graph Bridges & Infinite-Volume Joining Corollaries -/

/-- Wrapper structure for `{ x : Site // x ∈ cube M }` with `Fintype.ofFinite` and `Classical.decEq`
so kernel `whnf` hits `Classical.choice` immediately and NEVER unfolds `cube M` combinators. -/
structure BoxSite (M : ℕ) where
  val : Site
  prop : val ∈ cube M

attribute [ext] BoxSite

instance instFiniteBoxSite (M : ℕ) : Finite (BoxSite M) :=
  Finite.of_equiv (cube M)
    { toFun := fun v => ⟨v.1, v.2⟩
      invFun := fun v => ⟨v.val, v.prop⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

noncomputable instance instFintypeBoxSite (M : ℕ) : Fintype (BoxSite M) :=
  Fintype.ofFinite (BoxSite M)

noncomputable instance instDecidableEqBoxSite (M : ℕ) : DecidableEq (BoxSite M) :=
  Classical.decEq _

def boxSiteEquiv (M : ℕ) : cube M ≃ BoxSite M where
  toFun v := ⟨v.1, v.2⟩
  invFun v := ⟨v.val, v.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Abstract 1-ghost graph on `W ⊕ Unit`. -/
def generalOneGhostGraph {W : Type*} [Fintype W] [DecidableEq W] (J : W → W → ℝ)
    (hJ_symm : ∀ u v, J u v = J v u) (hJ_nn : ∀ u v, 0 ≤ J u v)
    (hJ_diag : ∀ u, J u u = 0) (g_field : W → ℝ) (hg_nn : ∀ u, 0 ≤ g_field u) :
    FiniteGraph (W ⊕ Unit) where
  J a b := match a, b with
    | Sum.inl u, Sum.inl v => J u v
    | Sum.inl u, Sum.inr () => g_field u
    | Sum.inr (), Sum.inl v => g_field v
    | Sum.inr (), Sum.inr () => 0
  symm a b := by cases a <;> cases b <;> simp [hJ_symm]
  nonneg a b := by cases a <;> cases b <;> simp [hJ_nn, hg_nn]
  diag a := by cases a <;> simp [hJ_diag]

/-- Abstract 1-ghost conditioning identity on `W ⊕ Unit`. -/
theorem oneGhost_condMean_general {W : Type*} [Fintype W] [DecidableEq W]
    (J : W → W → ℝ) (hJ_symm : ∀ u v, J u v = J v u) (hJ_nn : ∀ u v, 0 ≤ J u v)
    (hJ_diag : ∀ u, J u u = 0) (g_bdry g_field : W → ℝ) (hg_nn : ∀ u, 0 ≤ g_field u)
    (b_sign : Bool) (f_box : (W → Bool) → ℝ) :
    (generalOneGhostGraph J hJ_symm hJ_nn hJ_diag g_field hg_nn).condMeanFieldOnConst
      (Sum.elim g_bdry (fun _ => 0)) {Sum.inr ()} b_sign
      (fun σ => f_box (fun v => σ (Sum.inl v))) =
    gibbsMean J (fun v => g_bdry v + spin b_sign * g_field v) f_box := by
  let F := generalOneGhostGraph J hJ_symm hJ_nn hJ_diag g_field hg_nn
  let g_ext : W ⊕ Unit → ℝ := Sum.elim g_bdry (fun _ => 0)
  let g_b : W → ℝ := fun v => g_bdry v + spin b_sign * g_field v
  let e_cfg : (W → Bool) × Bool ≃ (W ⊕ Unit → Bool) :=
    { toFun := fun p => Sum.elim p.1 (fun _ => p.2)
      invFun := fun σ => (fun v => σ (Sum.inl v), σ (Sum.inr ()))
      left_inv := fun ⟨_, _⟩ => Prod.ext (funext fun _ => rfl) rfl
      right_inv := fun σ => by
        funext w; cases w with
        | inl _ => rfl
        | inr u => cases u; rfl }
  have hw_eq : ∀ τ : W → Bool,
      weight F.J g_ext (e_cfg (τ, b_sign)) = weight J g_b τ := by
    intro τ
    unfold weight interaction
    congr 1
    have he_inl : ∀ v : W, e_cfg (τ, b_sign) (Sum.inl v) = τ v := fun _ => rfl
    have he_inr : e_cfg (τ, b_sign) (Sum.inr ()) = b_sign := rfl
    dsimp only [F, generalOneGhostGraph, g_ext, g_b]
    simp only [Fintype.sum_sum_type, Fintype.sum_unique,
      Sum.elim_inl, Sum.elim_inr, he_inl, he_inr, zero_mul, add_zero]
    have hcross1 :
        (∑ u : W, g_field u * (spin (τ u) * spin b_sign)) =
        ∑ u : W, (spin b_sign * g_field u) * spin (τ u) :=
      Finset.sum_congr rfl fun u _ => by ring
    have hcross2 :
        (∑ v : W, g_field v * (spin b_sign * spin (τ v))) =
        ∑ u : W, (spin b_sign * g_field u) * spin (τ u) :=
      Finset.sum_congr rfl fun u _ => by ring
    rw [Finset.sum_add_distrib, hcross1, hcross2]
    have hlin_add :
        (∑ x : W, (g_bdry x + spin b_sign * g_field x) * spin (τ x)) =
        (∑ x : W, g_bdry x * spin (τ x)) + ∑ x : W, (spin b_sign * g_field x) * spin (τ x) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun x _ => by ring
    rw [hlin_add]; ring
  unfold FiniteGraph.condMeanFieldOnConst gibbsMean partitionFn
  simp only [Finset.mem_singleton, forall_eq]
  rw [← Equiv.sum_comp e_cfg, ← Equiv.sum_comp e_cfg,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hsum_num :
      (∑ τ : W → Bool, ∑ c : Bool,
        if e_cfg (τ, c) (Sum.inr ()) = b_sign
        then weight F.J g_ext (e_cfg (τ, c)) * f_box (fun v => e_cfg (τ, c) (Sum.inl v)) else 0) =
      ∑ τ : W → Bool, weight J g_b τ * f_box τ := by
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.sum_eq_single b_sign]
    · have h1 : e_cfg (τ, b_sign) (Sum.inr ()) = b_sign := rfl
      have h2 : (fun v => e_cfg (τ, b_sign) (Sum.inl v)) = τ := rfl
      rw [ite_eq_left_iff.mpr fun h => absurd h1 h, hw_eq τ, h2]
    · intro c _ hc
      have h1 : e_cfg (τ, c) (Sum.inr ()) ≠ b_sign := hc
      exact ite_eq_right_iff.mpr fun h => absurd h h1
    · intro habs; exact absurd (Finset.mem_univ _) habs
  have hsum_den :
      (∑ τ : W → Bool, ∑ c : Bool,
        if e_cfg (τ, c) (Sum.inr ()) = b_sign
        then weight F.J g_ext (e_cfg (τ, c)) else 0) =
      ∑ τ : W → Bool, weight J g_b τ := by
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.sum_eq_single b_sign]
    · have h1 : e_cfg (τ, b_sign) (Sum.inr ()) = b_sign := rfl
      rw [ite_eq_left_iff.mpr fun h => absurd h1 h, hw_eq τ]
    · intro c _ hc
      have h1 : e_cfg (τ, c) (Sum.inr ()) ≠ b_sign := hc
      exact ite_eq_right_iff.mpr fun h => absurd h h1
    · intro habs; exact absurd (Finset.mem_univ _) habs
  rw [hsum_num, hsum_den]

/-- Abstract 2-ghost graph on `W ⊕ Bool`. -/
def generalTwoGhostGraph {W : Type*} [Fintype W] [DecidableEq W] (J : W → W → ℝ)
    (hJ_symm : ∀ u v, J u v = J v u) (hJ_nn : ∀ u v, 0 ≤ J u v)
    (hJ_diag : ∀ u, J u u = 0) (g_bdry g_field : W → ℝ)
    (hbdry_nn : ∀ u, 0 ≤ g_bdry u) (hg_nn : ∀ u, 0 ≤ g_field u) :
    FiniteGraph (W ⊕ Bool) where
  J a b := match a, b with
    | Sum.inl u, Sum.inl v => J u v
    | Sum.inl u, Sum.inr false => g_field u
    | Sum.inr false, Sum.inl v => g_field v
    | Sum.inl u, Sum.inr true => g_bdry u
    | Sum.inr true, Sum.inl v => g_bdry v
    | Sum.inr _, Sum.inr _ => 0
  symm a b := by
    rcases a with u | (_ | _) <;> rcases b with v | (_ | _) <;> simp [hJ_symm]
  nonneg a b := by
    rcases a with u | (_ | _) <;> rcases b with v | (_ | _) <;> simp [hJ_nn, hg_nn, hbdry_nn]
  diag a := by
    rcases a with u | (_ | _) <;> simp [hJ_diag]

/-- Abstract 2-ghost conditioning identity on `W ⊕ Bool`. -/
theorem twoGhost_condMeanSign_general {W : Type*} [Fintype W] [DecidableEq W]
    (J : W → W → ℝ) (hJ_symm : ∀ u v, J u v = J v u) (hJ_nn : ∀ u v, 0 ≤ J u v)
    (hJ_diag : ∀ u, J u u = 0) (g_bdry g_field : W → ℝ)
    (hbdry_nn : ∀ u, 0 ≤ g_bdry u) (hg_nn : ∀ u, 0 ≤ g_field u)
    (eqSign : Bool) (f : (W ⊕ Bool → Bool) → ℝ)
    (heven : ∀ σ : W ⊕ Bool → Bool, f (fun w => !σ w) = f σ) :
    (generalTwoGhostGraph J hJ_symm hJ_nn hJ_diag g_bdry g_field hbdry_nn hg_nn).condMeanSign
      (Sum.inr false) (Sum.inr true) eqSign f =
    gibbsMean J (fun v => g_bdry v + spin eqSign * g_field v)
      (fun τ => f (Sum.elim τ (fun b => if b then true else eqSign))) := by
  let F := generalTwoGhostGraph J hJ_symm hJ_nn hJ_diag g_bdry g_field hbdry_nn hg_nn
  let g_b : W → ℝ := fun v => g_bdry v + spin eqSign * g_field v
  let mkCfg (τ : W → Bool) (g_val : Bool) : W ⊕ Bool → Bool :=
    Sum.elim τ (fun b => if b then g_val else (if eqSign then g_val else !g_val))
  have hflip_mk : ∀ τ : W → Bool,
      mkCfg (fun v => !τ v) false = fun w => !(mkCfg τ true w) := by
    intro τ; funext w
    rcases w with v | (_ | _) <;> cases eqSign <;> simp [mkCfg]
  have hw_true : ∀ τ : W → Bool,
      weight F.J (fun _ => 0) (mkCfg τ true) = weight J g_b τ := by
    intro τ
    unfold weight interaction
    congr 1
    dsimp only [F, generalTwoGhostGraph, mkCfg]
    simp only [Fintype.sum_sum_type, Fintype.sum_bool, Sum.elim_inl, Sum.elim_inr,
      zero_mul, Finset.sum_const_zero, add_zero]
    have hs_eq : (if eqSign then true else !true) = eqSign := by cases eqSign <;> rfl
    simp only [↓reduceIte, Bool.false_eq_true, hs_eq]
    have hc1 : (∑ u : W, (g_bdry u * (spin (τ u) * spin true) + g_field u * (spin (τ u) * spin eqSign))) =
        ∑ u : W, g_b u * spin (τ u) :=
      Finset.sum_congr rfl fun u _ => by dsimp [g_b, spin]; cases eqSign <;> ring
    have hc2 : (∑ v : W, g_bdry v * (spin true * spin (τ v))) +
        (∑ v : W, g_field v * (spin eqSign * spin (τ v))) =
        ∑ u : W, g_b u * spin (τ u) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ => by dsimp [g_b, spin]; cases eqSign <;> ring
    rw [Finset.sum_add_distrib, hc1, hc2]; ring
  have hw_false : ∀ τ : W → Bool,
      weight F.J (fun _ => 0) (mkCfg τ false) = weight J g_b (fun v => !τ v) := by
    intro τ
    have h1 : mkCfg τ false = fun w => !(mkCfg (fun v => !τ v) true w) := by
      have := hflip_mk (fun v => !τ v)
      simp only [Bool.not_not] at this
      exact this
    rw [h1]
    have hwf := weight_flip F.J (fun _ : W ⊕ Bool => (0 : ℝ)) (mkCfg (fun v => !τ v) true)
    have h0neg : (fun _ : W ⊕ Bool => -(0 : ℝ)) = (fun _ : W ⊕ Bool => (0 : ℝ)) := by
      funext _; norm_num
    rw [h0neg] at hwf
    rw [hwf, hw_true]
  let e_all : (W → Bool) × (Bool × Bool) ≃ (W ⊕ Bool → Bool) :=
    { toFun := fun p => Sum.elim p.1 (fun b => if b then p.2.2 else p.2.1)
      invFun := fun σ => (fun v => σ (Sum.inl v), (σ (Sum.inr false), σ (Sum.inr true)))
      left_inv := fun ⟨_, _, _⟩ => Prod.ext (funext fun _ => rfl) (Prod.ext rfl rfl)
      right_inv := fun σ => by
        funext w; rcases w with _ | (_ | _) <;> rfl }
  have hzero_def : (0 : W ⊕ Bool → ℝ) = (fun _ => 0) := rfl
  have hsum_any : ∀ G : (W ⊕ Bool → Bool) → ℝ,
      (∀ σ, G (fun w => !σ w) = G σ) →
      (∑ σ : W ⊕ Bool → Bool,
        if (σ (Sum.inr false) == σ (Sum.inr true)) = eqSign
        then weight F.J 0 σ * G σ else 0) =
      2 * ∑ τ : W → Bool, weight J g_b τ * G (mkCfg τ true) := by
    intro G hGeven
    rw [hzero_def, ← Equiv.sum_comp e_all, Fintype.sum_prod_type]
    have hinner : ∀ τ : W → Bool,
        (∑ pq : Bool × Bool,
          if (e_all (τ, pq) (Sum.inr false) == e_all (τ, pq) (Sum.inr true)) = eqSign
          then weight F.J (fun _ => 0) (e_all (τ, pq)) * G (e_all (τ, pq)) else 0) =
        weight J g_b τ * G (mkCfg τ true) +
          weight J g_b (fun v => !τ v) * G (mkCfg (fun v => !τ v) true) := by
      intro τ
      simp only [Fintype.sum_prod_type, Fintype.sum_bool]
      have hG_f : G (mkCfg τ false) = G (mkCfg (fun v => !τ v) true) := by
        have h1 : mkCfg τ false = fun w => !(mkCfg (fun v => !τ v) true w) := by
          have := hflip_mk (fun v => !τ v); simp only [Bool.not_not] at this; exact this
        rw [h1, hGeven]
      have he_inr : ∀ p q : Bool,
          (e_all (τ, (p, q)) (Sum.inr false) == e_all (τ, (p, q)) (Sum.inr true)) = (p == q) :=
        fun _ _ => rfl
      simp only [he_inr]
      cases eqSign
      · have hmk_ft : e_all (τ, (false, true)) = mkCfg τ true := by
          funext w; rcases w with v | (_ | _) <;> rfl
        have hmk_tf : e_all (τ, (true, false)) = mkCfg τ false := by
          funext w; rcases w with v | (_ | _) <;> rfl
        simp only [beq_self_eq_true, Bool.true_eq_false, ↓reduceIte,
          show (true == false) = false from rfl, show (false == true) = false from rfl,
          zero_add, add_zero, hmk_ft, hmk_tf, hw_true, hw_false, hG_f]
        ring
      · have hmk_tt : e_all (τ, (true, true)) = mkCfg τ true := by
          funext w; rcases w with v | (_ | _) <;> rfl
        have hmk_ff : e_all (τ, (false, false)) = mkCfg τ false := by
          funext w; rcases w with v | (_ | _) <;> rfl
        simp only [beq_self_eq_true, ↓reduceIte,
          show (true == false) = false from rfl, show (false == true) = false from rfl,
          Bool.false_eq_true, add_zero, zero_add, hmk_tt, hmk_ff, hw_true, hw_false, hG_f]
    simp_rw [hinner, Finset.sum_add_distrib]
    have hperm_sum :
        (∑ τ : W → Bool, weight J g_b (fun v => !τ v) * G (mkCfg (fun v => !τ v) true)) =
        ∑ τ : W → Bool, weight J g_b τ * G (mkCfg τ true) := by
      have hinv : Function.Involutive (fun (τ : W → Bool) v => !τ v) :=
        fun τ => by funext v; simp
      exact Equiv.sum_comp hinv.toPerm (fun τ => weight J g_b τ * G (mkCfg τ true))
    rw [hperm_sum]; ring
  unfold FiniteGraph.condMeanSign gibbsMean partitionFn
  have hnum := hsum_any f heven
  have hden := hsum_any (fun _ => 1) (fun _ => rfl)
  simp only [mul_one] at hden
  rw [hnum, hden]
  have hmk_true_eq : ∀ τ : W → Bool,
      mkCfg τ true = Sum.elim τ (fun b => if b then true else eqSign) := by
    intro τ; funext w; rcases w with v | (_ | _) <;> cases eqSign <;> rfl
  simp_rw [hmk_true_eq]
  have hZ := (partitionFn_pos J g_b).ne'
  unfold partitionFn at hZ
  dsimp only [g_b] at hZ ⊢
  exact mul_div_mul_left _ _ (two_ne_zero)

abbrev OneGhostV (M : ℕ) := BoxSite M ⊕ Unit

def oneGhostS (M : ℕ) : OneGhostV M := Sum.inr ()

def oneGhostEmb (M : ℕ) (x : Site) : Option (OneGhostV M) :=
  if hx : x ∈ cube M then some (Sum.inl ⟨x, hx⟩) else none

theorem boundaryField_zero (β : ℝ) (Λ : Finset Site) (v : Site) :
    boundaryField β Λ 0 v = 0 := by
  unfold boundaryField
  have h0 : (∑ u ∈ neighbours v \ Λ, (0 : Site → ℝ) u) = 0 := Finset.sum_const_zero
  rw [h0, mul_zero]

theorem extend_cube_of_mem {M : ℕ} (τ : cube M → Bool) {x : Site} (hx : x ∈ cube M) :
    extend (cube M) τ x = τ ⟨x, hx⟩ := by
  unfold extend
  exact dite_cond_eq_true (eq_true hx)

theorem oneGhostEmb_of_mem {M : ℕ} {x : Site} (hx : x ∈ cube M) :
    oneGhostEmb M x = some (Sum.inl ⟨x, hx⟩) := by
  unfold oneGhostEmb
  exact dite_cond_eq_true (eq_true hx)

/-- Single-ghost finite-box graph on `BoxSite M ⊕ Unit`: interior lattice couplings `coupling β'`,
and ghost `Sum.inr ()` coupled to `Sum.inl v` with strength `g_field v.val ≥ 0`. -/
noncomputable def tiltOneGhostGraph {β' : ℝ} (hβ' : 0 ≤ β') (M : ℕ)
    (g_field : Site → ℝ) (hg_nn : ∀ x, 0 ≤ g_field x) : FiniteGraph (OneGhostV M) :=
  generalOneGhostGraph
    (fun u_v v_v : BoxSite M => coupling β' u_v.val v_v.val)
    (fun u_v v_v => coupling_symm' β' u_v.val v_v.val)
    (fun u_v v_v => coupling_nonneg' hβ' u_v.val v_v.val)
    (fun u_v => coupling_self' β' u_v.val)
    (fun v : BoxSite M => g_field v.val)
    (fun v => hg_nn v.val)

/-- Exterior plus-boundary field on `OneGhostV M` (zero on the ghost `Sum.inr ()`). -/
def oneGhostExtField (β' : ℝ) (M : ℕ) : OneGhostV M → ℝ :=
  Sum.elim (fun v => boundaryField β' (cube M) (fun _ => 1) v.val) (fun _ => 0)

theorem tiltOneGhostGraph_condMean_eq {β' : ℝ} (hβ' : 0 ≤ β') (M : ℕ)
    (g_field : Site → ℝ) (hg_nn : ∀ x, 0 ≤ g_field x)
    (b_sign : Bool) (f_box : (cube M → Bool) → ℝ) :
    (tiltOneGhostGraph hβ' M g_field hg_nn).condMeanFieldOnConst
      (oneGhostExtField β' M) {oneGhostS M} b_sign
      (fun σ => f_box (fun v => σ (Sum.inl (boxSiteEquiv M v)))) =
    gibbsMean (fun u_v v_v : cube M => coupling β' u_v.1 v_v.1)
      (fun v : cube M => boundaryField β' (cube M) (fun _ => 1) v.1 + spin b_sign * g_field v.1)
      f_box := by
  have h1 := oneGhost_condMean_general (W := BoxSite M)
    (fun u_v v_v : BoxSite M => coupling β' u_v.val v_v.val)
    (fun u_v v_v => coupling_symm' β' u_v.val v_v.val)
    (fun u_v v_v => coupling_nonneg' hβ' u_v.val v_v.val)
    (fun u_v => coupling_self' β' u_v.val)
    (fun v : BoxSite M => boundaryField β' (cube M) (fun _ => 1) v.val)
    (fun v : BoxSite M => g_field v.val)
    (fun v => hg_nn v.val) b_sign
    (fun τ : BoxSite M → Bool => f_box (fun v => τ (boxSiteEquiv M v)))
  have hrel := gibbsMean_relabel (boxSiteEquiv M)
    (fun u_v v_v : cube M => coupling β' u_v.1 v_v.1)
    (fun u_v v_v : BoxSite M => coupling β' u_v.val v_v.val)
    (fun v : cube M => boundaryField β' (cube M) (fun _ => 1) v.1 + spin b_sign * g_field v.1)
    (fun v : BoxSite M => boundaryField β' (cube M) (fun _ => 1) v.val + spin b_sign * g_field v.val)
    (fun _ _ => rfl) (fun _ => rfl)
    (fun τ : BoxSite M → Bool => f_box (fun v => τ (boxSiteEquiv M v)))
  have hf_eq : (fun σ : cube M → Bool =>
      f_box (fun v => σ ((boxSiteEquiv M).symm (boxSiteEquiv M v)))) = f_box := by
    funext σ; exact congrArg f_box (funext fun v => congrArg σ ((boxSiteEquiv M).symm_apply_apply v))
  rw [hf_eq] at hrel
  exact h1.trans hrel.symm

theorem tiltOneGhostGraph_homogeneous {β' : ℝ} (hβ' : 0 ≤ β') (M : ℕ)
    (g_field : Site → ℝ) (hg_nn : ∀ x, 0 ≤ g_field x)
    {z₀ : Site} {R_hom : ℕ}
    (hsub : closedCube z₀ (R_hom + 1) ⊆ cube M)
    (hg0 : ∀ x ∈ closedCube z₀ R_hom, g_field x = 0) :
    IsHomogeneousInCube (tiltOneGhostGraph hβ' M g_field hg_nn) (oneGhostEmb M) β' z₀ R_hom ∧
    (∀ x ∈ closedCube z₀ R_hom, ∀ v : OneGhostV M,
      oneGhostEmb M x = some v → oneGhostExtField β' M v = 0) ∧
    (∀ x ∈ closedCube z₀ R_hom, oneGhostEmb M x ≠ some (oneGhostS M)) := by
  have hsub0 : closedCube z₀ R_hom ⊆ cube M :=
    (AppA1Local261GProof.closedCube_mono z₀ (Nat.le_succ R_hom)).trans hsub
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_, fun x hx_lt vx hιx w => ?_⟩
    · simp [oneGhostEmb, hsub0 hx]
    · simp only [oneGhostEmb, hsub0 hx, hsub0 hy, ↓reduceDIte, Option.some.injEq] at hxy
      exact congrArg BoxSite.val (Sum.inl.inj hxy)
    · have hx_mem : x ∈ closedCube z₀ R_hom :=
        (mem_closedCube_iff_supDist z₀ x R_hom).mpr hx_lt.le
      have hxM : x ∈ cube M := hsub0 hx_mem
      simp only [oneGhostEmb, hxM, ↓reduceDIte, Option.some.injEq] at hιx
      subst hιx
      cases w with
      | inr u_unit =>
        cases u_unit
        have hnot : ¬ ∃ y ∈ closedCube z₀ R_hom, oneGhostEmb M y = some (Sum.inr ()) ∧ Adjacent x y := by
          rintro ⟨y, hy, hιy, _⟩
          simp [oneGhostEmb, hsub0 hy] at hιy
        simp [tiltOneGhostGraph, generalOneGhostGraph, hg0 x hx_mem, hnot]
      | inl w_v =>
        change coupling β' x w_v.val =
          if ∃ y ∈ closedCube z₀ R_hom, oneGhostEmb M y = some (Sum.inl w_v) ∧ Adjacent x y then β' else 0
        unfold coupling
        by_cases hadj : Adjacent x w_v.val
        · have hw_mem : w_v.val ∈ closedCube z₀ R_hom := by
            rw [mem_closedCube_iff_supDist]
            have hd1 : supDist w_v.val x ≤ 1 := by
              rw [supDist_symm]; exact supDist_le_one_of_adjacent hadj
            have hd2 := supDist_triangle w_v.val x z₀
            omega
          have hex : ∃ y ∈ closedCube z₀ R_hom, oneGhostEmb M y = some (Sum.inl w_v) ∧ Adjacent x y :=
            ⟨w_v.val, hw_mem, by simp [oneGhostEmb, w_v.prop], hadj⟩
          simp [hadj, hex]
        · have hnot : ¬ ∃ y ∈ closedCube z₀ R_hom, oneGhostEmb M y = some (Sum.inl w_v) ∧ Adjacent x y := by
            rintro ⟨y, hy, hιy, hadj'⟩
            simp only [oneGhostEmb, hsub0 hy, ↓reduceDIte, Option.some.injEq] at hιy
            have : y = w_v.val := congrArg BoxSite.val (Sum.inl.inj hιy)
            exact hadj (this ▸ hadj')
          simp [hadj, hnot]
  · intro x hx v hιx
    simp only [oneGhostEmb, hsub0 hx, ↓reduceDIte, Option.some.injEq] at hιx
    subst hιx
    exact boundaryField_eq_zero_of_closedCube_subset_cube hsub hx
  · intro x hx
    simp [oneGhostEmb, oneGhostS, hsub0 hx]

abbrev TwoGhostV (M : ℕ) := BoxSite M ⊕ Bool

def twoGhostS (M : ℕ) : TwoGhostV M := Sum.inr false

def twoGhostG (M : ℕ) : TwoGhostV M := Sum.inr true

def twoGhostEmb (M : ℕ) (x : Site) : Option (TwoGhostV M) :=
  if hx : x ∈ cube M then some (Sum.inl ⟨x, hx⟩) else none

theorem twoGhostEmb_of_mem {M : ℕ} {x : Site} (hx : x ∈ cube M) :
    twoGhostEmb M x = some (Sum.inl ⟨x, hx⟩) := by
  unfold twoGhostEmb
  exact dite_cond_eq_true (eq_true hx)

/-- Two-ghost zero-field finite-box graph on `BoxSite M ⊕ Bool`:
`twoGhostS = Sum.inr false` carries `g_field`, and `twoGhostG = Sum.inr true` carries plus boundary. -/
noncomputable def tiltTwoGhostGraph {β' : ℝ} (hβ' : 0 ≤ β') (M : ℕ)
    (g_field : Site → ℝ) (hg_nn : ∀ x, 0 ≤ g_field x) : FiniteGraph (TwoGhostV M) :=
  generalTwoGhostGraph
    (fun u_v v_v : BoxSite M => coupling β' u_v.val v_v.val)
    (fun u_v v_v => coupling_symm' β' u_v.val v_v.val)
    (fun u_v v_v => coupling_nonneg' hβ' u_v.val v_v.val)
    (fun u_v => coupling_self' β' u_v.val)
    (fun v : BoxSite M => boundaryField β' (cube M) (fun _ => 1) v.val)
    (fun v : BoxSite M => g_field v.val)
    (fun v => boundaryField_one_nonneg' hβ' (cube M) v.val)
    (fun v => hg_nn v.val)

/-- For any spin-flip-even observable `f` on `TwoGhostV M`, conditioning on `(σ s == σ g) = eqSign`
equals `gibbsMean` on `cube M` under `boundaryField + spin eqSign * g_field`, evaluated with `σ g = true` and `σ s = eqSign`. -/
theorem tiltTwoGhostGraph_condMeanSign_eq {β' : ℝ} (hβ' : 0 ≤ β') (M : ℕ)
    (g_field : Site → ℝ) (hg_nn : ∀ x, 0 ≤ g_field x)
    (eqSign : Bool) (f : (TwoGhostV M → Bool) → ℝ)
    (heven : ∀ σ : TwoGhostV M → Bool, f (fun w => !σ w) = f σ) :
    (tiltTwoGhostGraph hβ' M g_field hg_nn).condMeanSign
      (twoGhostS M) (twoGhostG M) eqSign f =
    gibbsMean (fun u_v v_v : cube M => coupling β' u_v.1 v_v.1)
      (fun v : cube M => boundaryField β' (cube M) (fun _ => 1) v.1 + spin eqSign * g_field v.1)
      (fun τ => f (Sum.elim (fun w : BoxSite M => τ ((boxSiteEquiv M).symm w))
        (fun b => if b then true else eqSign))) := by
  have h1 := twoGhost_condMeanSign_general (W := BoxSite M)
    (fun u_v v_v : BoxSite M => coupling β' u_v.val v_v.val)
    (fun u_v v_v => coupling_symm' β' u_v.val v_v.val)
    (fun u_v v_v => coupling_nonneg' hβ' u_v.val v_v.val)
    (fun u_v => coupling_self' β' u_v.val)
    (fun v : BoxSite M => boundaryField β' (cube M) (fun _ => 1) v.val)
    (fun v : BoxSite M => g_field v.val)
    (fun v => boundaryField_one_nonneg' hβ' (cube M) v.val)
    (fun v => hg_nn v.val) eqSign f heven
  have hrel := gibbsMean_relabel (boxSiteEquiv M)
    (fun u_v v_v : cube M => coupling β' u_v.1 v_v.1)
    (fun u_v v_v : BoxSite M => coupling β' u_v.val v_v.val)
    (fun v : cube M => boundaryField β' (cube M) (fun _ => 1) v.1 + spin eqSign * g_field v.1)
    (fun v : BoxSite M => boundaryField β' (cube M) (fun _ => 1) v.val + spin eqSign * g_field v.val)
    (fun _ _ => rfl) (fun _ => rfl)
    (fun τ : BoxSite M → Bool => f (Sum.elim τ (fun b => if b then true else eqSign)))
  exact h1.trans hrel.symm

theorem tiltTwoGhostGraph_homogeneous {β' : ℝ} (hβ' : 0 ≤ β') (M : ℕ)
    (g_field : Site → ℝ) (hg_nn : ∀ x, 0 ≤ g_field x)
    {z₀ : Site} {R_hom : ℕ}
    (hsub : closedCube z₀ (R_hom + 1) ⊆ cube M)
    (hg0 : ∀ x ∈ closedCube z₀ R_hom, g_field x = 0) :
    IsHomogeneousInCube (tiltTwoGhostGraph hβ' M g_field hg_nn) (twoGhostEmb M) β' z₀ R_hom ∧
    (∀ x ∈ closedCube z₀ R_hom,
      twoGhostEmb M x ≠ some (twoGhostS M) ∧ twoGhostEmb M x ≠ some (twoGhostG M)) := by
  have hsub0 : closedCube z₀ R_hom ⊆ cube M :=
    (AppA1Local261GProof.closedCube_mono z₀ (Nat.le_succ R_hom)).trans hsub
  refine ⟨⟨fun x hx => ?_, fun x hx y hy hxy => ?_, fun x hx_lt vx hιx w => ?_⟩, ?_⟩
  · simp [twoGhostEmb, hsub0 hx]
  · simp only [twoGhostEmb, hsub0 hx, hsub0 hy, ↓reduceDIte, Option.some.injEq] at hxy
    exact congrArg BoxSite.val (Sum.inl.inj hxy)
  · have hx_mem : x ∈ closedCube z₀ R_hom :=
      (mem_closedCube_iff_supDist z₀ x R_hom).mpr hx_lt.le
    have hxM : x ∈ cube M := hsub0 hx_mem
    simp only [twoGhostEmb, hxM, ↓reduceDIte, Option.some.injEq] at hιx
    subst hιx
    rcases w with w_v | (_ | _)
    · change coupling β' x w_v.val =
        if ∃ y ∈ closedCube z₀ R_hom, twoGhostEmb M y = some (Sum.inl w_v) ∧ Adjacent x y then β' else 0
      unfold coupling
      by_cases hadj : Adjacent x w_v.val
      · have hw_mem : w_v.val ∈ closedCube z₀ R_hom := by
          rw [mem_closedCube_iff_supDist]
          have hd1 : supDist w_v.val x ≤ 1 := by
            rw [supDist_symm]; exact supDist_le_one_of_adjacent hadj
          have hd2 := supDist_triangle w_v.val x z₀
          omega
        have hex : ∃ y ∈ closedCube z₀ R_hom, twoGhostEmb M y = some (Sum.inl w_v) ∧ Adjacent x y :=
          ⟨w_v.val, hw_mem, by simp [twoGhostEmb, w_v.prop], hadj⟩
        simp [hadj, hex]
      · have hnot : ¬ ∃ y ∈ closedCube z₀ R_hom, twoGhostEmb M y = some (Sum.inl w_v) ∧ Adjacent x y := by
          rintro ⟨y, hy, hιy, hadj'⟩
          simp only [twoGhostEmb, hsub0 hy, ↓reduceDIte, Option.some.injEq] at hιy
          have : y = w_v.val := congrArg BoxSite.val (Sum.inl.inj hιy)
          exact hadj (this ▸ hadj')
        simp [hadj, hnot]
    · have hnot : ¬ ∃ y ∈ closedCube z₀ R_hom, twoGhostEmb M y = some (Sum.inr false) ∧ Adjacent x y := by
        rintro ⟨y, hy, hιy, _⟩; simp [twoGhostEmb, hsub0 hy] at hιy
      simp [tiltTwoGhostGraph, generalTwoGhostGraph, hg0 x hx_mem, hnot]
    · have hnot : ¬ ∃ y ∈ closedCube z₀ R_hom, twoGhostEmb M y = some (Sum.inr true) ∧ Adjacent x y := by
        rintro ⟨y, hy, hιy, _⟩; simp [twoGhostEmb, hsub0 hy] at hιy
      simp [tiltTwoGhostGraph, generalTwoGhostGraph, boundaryField_eq_zero_of_closedCube_subset_cube hsub hx_mem, hnot]
  · intro x hx
    simp [twoGhostEmb, twoGhostS, twoGhostG, hsub0 hx]

set_option maxHeartbeats 1600000 in
/-- **Infinite-volume Step-2 Joining Corollary (`ThmA2JoinTwo` passed to `M → ∞`):**
directly bounds `∑_{x, y ∈ Q_ϱ(z₀)} η(x, y) * tiltPairDelta` in terms of `tiltPairDelta z₀ z₀'`. -/
theorem tilt_thm_A2_inf {β' u c₀ ε P C₁ C_A2 C₅ H₀_A2 H_step δ : ℝ} {C₂ r_sub r n : ℕ}
    {z : Fin n → Site} {π : Fin n → Site → ℝ}
    (hβ' : 0 ≤ β') (hu : 0 ≤ u) (hC₂ : 2 ≤ C₂)
    (hplus : Tendsto (fun M : ℕ => plusBoxLaw β' (cube M) 0) atTop (𝓝 (plusState β')))
    (hπ0 : ∀ i x, 0 ≤ π i x) (hπ1 : ∀ i, ∑ x ∈ closedCube (z i) (4 * r), π i x = 1)
    (hA2_at_β' :
      let N := firstExcessScale β' δ
      ∀ {V : Type} [Fintype V] [DecidableEq V] (F : FiniteGraph V) (ι : Site → Option V)
        (z₀ z₀' : Site) (vz vz' : V) (r_in : ℕ) (H_in : ℝ),
        H₀_A2 ≤ H_in → H_in ^ C₅ ≤ (r_in : ℝ) → (r_in : ℝ) ≤ c₀ * (N : ℝ) →
        Adjacent z₀ z₀' →
        IsHomogeneousInCube F ι β' z₀ (C₂ * r_in) →
        ι z₀ = some vz → ι z₀' = some vz' →
        let ϱ : ℕ := ⌊(r_in : ℝ) * H_in ^ (-ε)⌋₊
        ∀ (η : Site → Site → ℝ),
          (∀ x y, 0 ≤ η x y) →
          (∀ x y, η x y ≠ 0 → x ∈ closedCube z₀ ϱ ∧ y ∈ closedCube z₀ ϱ) →
          (∑ x ∈ closedCube z₀ ϱ, ∑ y ∈ closedCube z₀ ϱ, η x y = 1) →
          let η₁ : Site → ℝ := fun x => ∑ y ∈ closedCube z₀ ϱ, η x y
          let η₂ : Site → ℝ := fun y => ∑ x ∈ closedCube z₀ ϱ, η x y
          (∑ x ∈ closedCube z₀ ϱ, ∑ y ∈ closedCube z₀ ϱ, η₁ x * η₁ y * criticalPair x y) ≤
            H_in ^ C₁ * criticalA r_in →
          (∑ x ∈ closedCube z₀ ϱ, ∑ y ∈ closedCube z₀ ϱ, η₂ x * η₂ y * criticalPair x y) ≤
            H_in ^ C₁ * criticalA r_in →
          ∀ (s g : V),
            (∀ x ∈ closedCube z₀ (2 * r_in), ι x ≠ some s ∧ ι x ≠ some g) →
            0 < signMatchProb F s g → signMatchProb F s g < 1 →
            let Δ_F (f : (V → Bool) → ℝ) : ℝ :=
              F.condMeanSign s g true f - F.condMeanSign s g false f
            let X_η : (V → Bool) → ℝ := fun σ =>
              ∑ x ∈ closedCube z₀ ϱ, ∑ y ∈ closedCube z₀ ϱ,
                η x y *
                  match ι x, ι y with
                  | some vx, some vy => spin (σ vx) * spin (σ vy)
                  | _, _ => 0
            Δ_F X_η ≤
              C_A2 * (criticalA r_in / bondNorm (r_in : ℝ)) *
                Δ_F (fun σ => spin (σ vz) * spin (σ vz')) +
              H_in ^ (-P) * criticalA r_in)
    {z₀ z₀' : Site} (hadj : Adjacent z₀ z₀') (hr_sub1 : 1 ≤ r_sub)
    (hH₀ : H₀_A2 ≤ H_step) (hHC₅ : H_step ^ C₅ ≤ (r_sub : ℝ))
    (hrN : (r_sub : ℝ) ≤ c₀ * (firstExcessScale β' δ : ℝ))
    (hfar_z₀ : ∀ i : Fin n, 4 * r + C₂ * r_sub < supDist z₀ (z i))
    (hε0 : 0 ≤ ε) (hH_ge1 : 1 ≤ H_step)
    (η : Site → Site → ℝ)
    (hη_nn : ∀ x y, 0 ≤ η x y)
    (hη_supp : ∀ x y, η x y ≠ 0 →
      x ∈ closedCube z₀ ⌊(r_sub : ℝ) * H_step ^ (-ε)⌋₊ ∧
      y ∈ closedCube z₀ ⌊(r_sub : ℝ) * H_step ^ (-ε)⌋₊)
    (hη_sum : ∑ x ∈ closedCube z₀ ⌊(r_sub : ℝ) * H_step ^ (-ε)⌋₊,
      ∑ y ∈ closedCube z₀ ⌊(r_sub : ℝ) * H_step ^ (-ε)⌋₊, η x y = 1)
    (hη₁_en :
      let ϱ := ⌊(r_sub : ℝ) * H_step ^ (-ε)⌋₊
      let η₁ := fun x => ∑ y ∈ closedCube z₀ ϱ, η x y
      (∑ x ∈ closedCube z₀ ϱ, ∑ y ∈ closedCube z₀ ϱ, η₁ x * η₁ y * criticalPair x y) ≤
        H_step ^ C₁ * criticalA r_sub)
    (hη₂_en :
      let ϱ := ⌊(r_sub : ℝ) * H_step ^ (-ε)⌋₊
      let η₂ := fun y => ∑ x ∈ closedCube z₀ ϱ, η x y
      (∑ x ∈ closedCube z₀ ϱ, ∑ y ∈ closedCube z₀ ϱ, η₂ x * η₂ y * criticalPair x y) ≤
        H_step ^ C₁ * criticalA r_sub) :
    let ϱ := ⌊(r_sub : ℝ) * H_step ^ (-ε)⌋₊
    (∑ x ∈ closedCube z₀ ϱ, ∑ y ∈ closedCube z₀ ϱ, η x y * tiltPairDelta β' u r z π x y) ≤
      C_A2 * (criticalA r_sub / bondNorm (r_sub : ℝ)) * tiltPairDelta β' u r z π z₀ z₀' +
      H_step ^ (-P) * criticalA r_sub := by
  intro ϱ
  have hϱ_le : ϱ ≤ r_sub := by
    dsimp [ϱ]
    have hpow_le1 : H_step ^ (-ε) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hH_ge1 (by linarith)
    have hmul : (r_sub : ℝ) * H_step ^ (-ε) ≤ (r_sub : ℝ) :=
      mul_le_of_le_one_right (Nat.cast_nonneg r_sub) hpow_le1
    have hfl : (⌊(r_sub : ℝ) * H_step ^ (-ε)⌋₊ : ℝ) ≤ (r_sub : ℝ) :=
      (Nat.floor_le (by positivity)).trans hmul
    exact_mod_cast hfl
  let g_field : Site → ℝ := fun x => u * patchField r z π x
  have hg_nn : ∀ x, 0 ≤ g_field x := fun x => mul_nonneg hu (patchField_nonneg r z hπ0 x)
  have hg0_cube : ∀ x ∈ closedCube z₀ (C₂ * r_sub), g_field x = 0 := by
    intro x hx
    dsimp [g_field]
    rw [patchField_eq_zero_of_far π, mul_zero]
    intro i
    have hxz : supDist x z₀ ≤ C₂ * r_sub := (mem_closedCube_iff_supDist z₀ x _).mp hx
    have htri := supDist_triangle z₀ x (z i)
    rw [supDist_symm z₀ x] at htri
    have := hfar_z₀ i
    omega
  have ht_pair : ∀ x y : Site,
      Tendsto (fun M : ℕ =>
        gibbsMean (fun u_v v_v : cube M => coupling β' u_v.1 v_v.1)
          (fun v : cube M => boundaryField β' (cube M) (fun _ => 1) v.1 + u * patchField r z π v.1)
          (fun τ => spin (extend (cube M) τ x) * spin (extend (cube M) τ y)) -
        gibbsMean (fun u_v v_v : cube M => coupling β' u_v.1 v_v.1)
          (fun v : cube M => boundaryField β' (cube M) (fun _ => 1) v.1 + -u * patchField r z π v.1)
          (fun τ => spin (extend (cube M) τ x) * spin (extend (cube M) τ y)))
        atTop (𝓝 (tiltPairDelta β' u r z π x y)) := fun x y =>
    (tendsto_boxTilt_pair (b := u) hplus hπ0 hπ1 x y).sub
      (tendsto_boxTilt_pair (b := -u) hplus hπ0 hπ1 x y)
  have ht_lhs := tendsto_finsetSum (closedCube z₀ ϱ) fun x _ =>
    tendsto_finsetSum (closedCube z₀ ϱ) fun y _ =>
      (tendsto_const_nhds (x := η x y)).mul (ht_pair x y)
  have ht_rhs :=
    ((tendsto_const_nhds (x := C_A2 * (criticalA r_sub / bondNorm (r_sub : ℝ)))).mul
      (ht_pair z₀ z₀')).add
      (tendsto_const_nhds (x := H_step ^ (-P) * criticalA r_sub))
  refine le_of_tendsto_of_tendsto ht_lhs ht_rhs ?_
  filter_upwards [eventually_ge_atTop (max (patchSupportRadius r z) (supNorm z₀ + C₂ * r_sub + 2))] with M hM
  have hsub_hom : closedCube z₀ (C₂ * r_sub + 1) ⊆ cube M :=
    closedCube_subset_cube (by have := (le_max_right _ _).trans hM; omega)
  obtain ⟨F_M, hFM⟩ : ∃ F_M, F_M = tiltTwoGhostGraph hβ' M g_field hg_nn := ⟨_, rfl⟩
  have hHom_pair := tiltTwoGhostGraph_homogeneous hβ' M g_field hg_nn hsub_hom hg0_cube
  rw [← hFM] at hHom_pair
  obtain ⟨hHom_M, hno_gh⟩ := hHom_pair
  have hz₀_in : z₀ ∈ cube M := hsub_hom (mem_closedCube_self z₀ _)
  have hz₀'_in : z₀' ∈ cube M := by
    apply hsub_hom
    rw [mem_closedCube_iff_supDist, supDist_symm]
    have := supDist_le_one_of_adjacent hadj
    omega
  have h2_le_C₂ : 2 * r_sub ≤ C₂ * r_sub := Nat.mul_le_mul_right r_sub hC₂
  have hno_gh_2r : ∀ x ∈ closedCube z₀ (2 * r_sub),
      twoGhostEmb M x ≠ some (twoGhostS M) ∧ twoGhostEmb M x ≠ some (twoGhostG M) :=
    fun x hx => hno_gh x (AppA1Local261GProof.closedCube_mono z₀ h2_le_C₂ hx)
  have hsg_prob := signMatchProb_pos_lt_one F_M
    (fun h => Bool.noConfusion (Sum.inr.inj h) : twoGhostS M ≠ twoGhostG M)
  have hι_z₀ : twoGhostEmb M z₀ = some (Sum.inl ⟨z₀, hz₀_in⟩) := twoGhostEmb_of_mem hz₀_in
  have hι_z₀' : twoGhostEmb M z₀' = some (Sum.inl ⟨z₀', hz₀'_in⟩) := twoGhostEmb_of_mem hz₀'_in
  have hA2_M := hA2_at_β' F_M (twoGhostEmb M) z₀ z₀'
    (Sum.inl ⟨z₀, hz₀_in⟩) (Sum.inl ⟨z₀', hz₀'_in⟩) r_sub H_step
    hH₀ hHC₅ hrN hadj hHom_M hι_z₀ hι_z₀'
    η hη_nn hη_supp hη_sum hη₁_en hη₂_en
    (twoGhostS M) (twoGhostG M) hno_gh_2r hsg_prob.1 hsg_prob.2
  -- Rewrite `Δ_{F_M}` on `X_η` and on `σ_{vz} σ_{vz'}` to `cube M` Gibbs means:
  have hϱ_le_C₂ : ϱ ≤ C₂ * r_sub + 1 := by
    have : r_sub ≤ C₂ * r_sub := Nat.le_mul_of_pos_left r_sub (by omega)
    omega
  have hXη_even : ∀ σ : TwoGhostV M → Bool,
      (∑ x ∈ closedCube z₀ ϱ, ∑ y ∈ closedCube z₀ ϱ,
        η x y * match twoGhostEmb M x, twoGhostEmb M y with
          | some vx, some vy => spin (!σ vx) * spin (!σ vy)
          | _, _ => 0) =
      (∑ x ∈ closedCube z₀ ϱ, ∑ y ∈ closedCube z₀ ϱ,
        η x y * match twoGhostEmb M x, twoGhostEmb M y with
          | some vx, some vy => spin (σ vx) * spin (σ vy)
          | _, _ => 0) := by
    intro σ
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    cases twoGhostEmb M x <;> cases twoGhostEmb M y <;> simp [spin_not]
  have hzz'_even : ∀ σ : TwoGhostV M → Bool,
      spin (!σ (Sum.inl ⟨z₀, hz₀_in⟩)) * spin (!σ (Sum.inl ⟨z₀', hz₀'_in⟩)) =
      spin (σ (Sum.inl ⟨z₀, hz₀_in⟩)) * spin (σ (Sum.inl ⟨z₀', hz₀'_in⟩)) :=
    fun σ => by simp [spin_not]
  have hfield_t : (fun v : cube M => boundaryField β' (cube M) (fun _ => 1) v.1 + spin true * g_field v.1) =
      fun v => boundaryField β' (cube M) (fun _ => 1) v.1 + u * patchField r z π v.1 := by
    funext v; change _ + 1 * (u * _) = _; ring
  have hfield_f : (fun v : cube M => boundaryField β' (cube M) (fun _ => 1) v.1 + spin false * g_field v.1) =
      fun v => boundaryField β' (cube M) (fun _ => 1) v.1 + -u * patchField r z π v.1 := by
    funext v; change _ + (-1) * (u * _) = _; ring
  have hlhs_eq :
      (F_M.condMeanSign (twoGhostS M) (twoGhostG M) true
        (fun σ => ∑ x ∈ closedCube z₀ ϱ, ∑ y ∈ closedCube z₀ ϱ,
          η x y * match twoGhostEmb M x, twoGhostEmb M y with
            | some vx, some vy => spin (σ vx) * spin (σ vy)
            | _, _ => 0) -
       F_M.condMeanSign (twoGhostS M) (twoGhostG M) false
        (fun σ => ∑ x ∈ closedCube z₀ ϱ, ∑ y ∈ closedCube z₀ ϱ,
          η x y * match twoGhostEmb M x, twoGhostEmb M y with
            | some vx, some vy => spin (σ vx) * spin (σ vy)
            | _, _ => 0)) =
      ∑ x ∈ closedCube z₀ ϱ, ∑ y ∈ closedCube z₀ ϱ,
        η x y *
          (gibbsMean (fun u_v v_v : cube M => coupling β' u_v.1 v_v.1)
            (fun v : cube M => boundaryField β' (cube M) (fun _ => 1) v.1 + u * patchField r z π v.1)
            (fun τ => spin (extend (cube M) τ x) * spin (extend (cube M) τ y)) -
           gibbsMean (fun u_v v_v : cube M => coupling β' u_v.1 v_v.1)
            (fun v : cube M => boundaryField β' (cube M) (fun _ => 1) v.1 + -u * patchField r z π v.1)
            (fun τ => spin (extend (cube M) τ x) * spin (extend (cube M) τ y))) := by
    have ht1 := tiltTwoGhostGraph_condMeanSign_eq hβ' M g_field hg_nn true
      (fun σ => ∑ x ∈ closedCube z₀ ϱ, ∑ y ∈ closedCube z₀ ϱ,
        η x y * match twoGhostEmb M x, twoGhostEmb M y with
          | some vx, some vy => spin (σ vx) * spin (σ vy)
          | _, _ => 0) hXη_even
    have hf1 := tiltTwoGhostGraph_condMeanSign_eq hβ' M g_field hg_nn false
      (fun σ => ∑ x ∈ closedCube z₀ ϱ, ∑ y ∈ closedCube z₀ ϱ,
        η x y * match twoGhostEmb M x, twoGhostEmb M y with
          | some vx, some vy => spin (σ vx) * spin (σ vy)
          | _, _ => 0) hXη_even
    rw [← hFM] at ht1 hf1
    rw [ht1, hf1, hfield_t, hfield_f]
    have hpull : ∀ (g_cur : cube M → ℝ) (c_b : Bool),
        gibbsMean (fun u_v v_v : cube M => coupling β' u_v.1 v_v.1) g_cur
          (fun τ => ∑ x ∈ closedCube z₀ ϱ, ∑ y ∈ closedCube z₀ ϱ,
            η x y * match twoGhostEmb M x, twoGhostEmb M y with
              | some vx, some vy =>
                  spin (Sum.elim (fun w : BoxSite M => τ ((boxSiteEquiv M).symm w))
                    (fun b => if b then true else c_b) vx) *
                  spin (Sum.elim (fun w : BoxSite M => τ ((boxSiteEquiv M).symm w))
                    (fun b => if b then true else c_b) vy)
              | _, _ => 0) =
        ∑ x ∈ closedCube z₀ ϱ, ∑ y ∈ closedCube z₀ ϱ,
          η x y * gibbsMean (fun u_v v_v : cube M => coupling β' u_v.1 v_v.1) g_cur
            (fun τ => spin (extend (cube M) τ x) * spin (extend (cube M) τ y)) := by
      intro g_cur c_b
      unfold gibbsMean
      simp_rw [Finset.mul_sum, Finset.sum_div]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hxM : x ∈ cube M := hsub_hom (AppA1Local261GProof.closedCube_mono z₀ hϱ_le_C₂ hx)
      have hyM : y ∈ cube M := hsub_hom (AppA1Local261GProof.closedCube_mono z₀ hϱ_le_C₂ hy)
      have hιx : twoGhostEmb M x = some (Sum.inl ⟨x, hxM⟩) := twoGhostEmb_of_mem hxM
      have hιy : twoGhostEmb M y = some (Sum.inl ⟨y, hyM⟩) := twoGhostEmb_of_mem hyM
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      have hex_x : extend (cube M) τ x = τ ⟨x, hxM⟩ := extend_cube_of_mem τ hxM
      have hex_y : extend (cube M) τ y = τ ⟨y, hyM⟩ := extend_cube_of_mem τ hyM
      rw [hιx, hιy, hex_x, hex_y]
      dsimp only [Sum.elim_inl, boxSiteEquiv, Equiv.coe_fn_symm_mk]
      ring
    rw [hpull _ true, hpull _ false, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  have hrhs_eq :
      (F_M.condMeanSign (twoGhostS M) (twoGhostG M) true
        (fun σ => spin (σ (Sum.inl ⟨z₀, hz₀_in⟩)) * spin (σ (Sum.inl ⟨z₀', hz₀'_in⟩))) -
       F_M.condMeanSign (twoGhostS M) (twoGhostG M) false
        (fun σ => spin (σ (Sum.inl ⟨z₀, hz₀_in⟩)) * spin (σ (Sum.inl ⟨z₀', hz₀'_in⟩)))) =
      gibbsMean (fun u_v v_v : cube M => coupling β' u_v.1 v_v.1)
        (fun v : cube M => boundaryField β' (cube M) (fun _ => 1) v.1 + u * patchField r z π v.1)
        (fun τ => spin (extend (cube M) τ z₀) * spin (extend (cube M) τ z₀')) -
      gibbsMean (fun u_v v_v : cube M => coupling β' u_v.1 v_v.1)
        (fun v : cube M => boundaryField β' (cube M) (fun _ => 1) v.1 + -u * patchField r z π v.1)
        (fun τ => spin (extend (cube M) τ z₀) * spin (extend (cube M) τ z₀')) := by
    have ht1 := tiltTwoGhostGraph_condMeanSign_eq hβ' M g_field hg_nn true
      (fun σ => spin (σ (Sum.inl ⟨z₀, hz₀_in⟩)) * spin (σ (Sum.inl ⟨z₀', hz₀'_in⟩))) hzz'_even
    have hf1 := tiltTwoGhostGraph_condMeanSign_eq hβ' M g_field hg_nn false
      (fun σ => spin (σ (Sum.inl ⟨z₀, hz₀_in⟩)) * spin (σ (Sum.inl ⟨z₀', hz₀'_in⟩))) hzz'_even
    rw [← hFM] at ht1 hf1
    rw [ht1, hf1, hfield_t, hfield_f]
    have hfun : (fun τ : cube M → Bool =>
        spin (τ ⟨z₀, hz₀_in⟩) * spin (τ ⟨z₀', hz₀'_in⟩)) =
        fun τ => spin (extend (cube M) τ z₀) * spin (extend (cube M) τ z₀') := by
      funext τ
      have h1 : extend (cube M) τ z₀ = τ ⟨z₀, hz₀_in⟩ := extend_cube_of_mem τ hz₀_in
      have h2 : extend (cube M) τ z₀' = τ ⟨z₀', hz₀'_in⟩ := extend_cube_of_mem τ hz₀'_in
      rw [h1, h2]
    exact congrArg₂ Sub.sub (congrArg (gibbsMean _ _) hfun) (congrArg (gibbsMean _ _) hfun)
  calc ∑ x ∈ closedCube z₀ ϱ, ∑ y ∈ closedCube z₀ ϱ,
        η x y *
          (gibbsMean (fun u_v v_v : cube M => coupling β' u_v.1 v_v.1)
            (fun v : cube M => boundaryField β' (cube M) (fun _ => 1) v.1 + u * patchField r z π v.1)
            (fun τ => spin (extend (cube M) τ x) * spin (extend (cube M) τ y)) -
           gibbsMean (fun u_v v_v : cube M => coupling β' u_v.1 v_v.1)
            (fun v : cube M => boundaryField β' (cube M) (fun _ => 1) v.1 + -u * patchField r z π v.1)
            (fun τ => spin (extend (cube M) τ x) * spin (extend (cube M) τ y)))
      = F_M.condMeanSign (twoGhostS M) (twoGhostG M) true
          (fun σ => ∑ x ∈ closedCube z₀ ϱ, ∑ y ∈ closedCube z₀ ϱ,
            η x y * match twoGhostEmb M x, twoGhostEmb M y with
              | some vx, some vy => spin (σ vx) * spin (σ vy)
              | _, _ => 0) -
        F_M.condMeanSign (twoGhostS M) (twoGhostG M) false
          (fun σ => ∑ x ∈ closedCube z₀ ϱ, ∑ y ∈ closedCube z₀ ϱ,
            η x y * match twoGhostEmb M x, twoGhostEmb M y with
              | some vx, some vy => spin (σ vx) * spin (σ vy)
              | _, _ => 0) := hlhs_eq.symm
    _ ≤ C_A2 * (criticalA r_sub / bondNorm (r_sub : ℝ)) *
          (F_M.condMeanSign (twoGhostS M) (twoGhostG M) true
            (fun σ => spin (σ (Sum.inl ⟨z₀, hz₀_in⟩)) * spin (σ (Sum.inl ⟨z₀', hz₀'_in⟩))) -
           F_M.condMeanSign (twoGhostS M) (twoGhostG M) false
            (fun σ => spin (σ (Sum.inl ⟨z₀, hz₀_in⟩)) * spin (σ (Sum.inl ⟨z₀', hz₀'_in⟩)))) +
        H_step ^ (-P) * criticalA r_sub := by
          dsimp only [ϱ] at *
          convert hA2_M <;> (split <;> try split) <;> simp_all
    _ = C_A2 * (criticalA r_sub / bondNorm (r_sub : ℝ)) *
          (gibbsMean (fun u_v v_v : cube M => coupling β' u_v.1 v_v.1)
            (fun v : cube M => boundaryField β' (cube M) (fun _ => 1) v.1 + u * patchField r z π v.1)
            (fun τ => spin (extend (cube M) τ z₀) * spin (extend (cube M) τ z₀')) -
           gibbsMean (fun u_v v_v : cube M => coupling β' u_v.1 v_v.1)
            (fun v : cube M => boundaryField β' (cube M) (fun _ => 1) v.1 + -u * patchField r z π v.1)
            (fun τ => spin (extend (cube M) τ z₀) * spin (extend (cube M) τ z₀'))) +
        H_step ^ (-P) * criticalA r_sub := by rw [hrhs_eq]

set_option maxHeartbeats 1600000 in
/-- **Infinite-volume Step-3 Far-Ray Corollary (`LowTemp` Lemma 3.5 passed to `M → ∞`):**
directly bounds `tiltU x * tiltU y * |tiltRho x - tiltRho y|` in infinite volume from the
verbatim finite-graph `LowTemp` Lemma 3.5 inequality `|U vx * Vm vy - U vy * Vm vx| ≤ ...`. -/
theorem tilt_far_ray_inf {β β' u E η₀ K C_35 : ℝ} {r' s' r n : ℕ}
    {z : Fin n → Site} {π : Fin n → Site → ℝ}
    (hβ' : 0 ≤ β') (hu : 0 ≤ u) (hr'1 : 1 ≤ r')
    (hplus : Tendsto (fun M : ℕ => plusBoxLaw β' (cube M) 0) atTop (𝓝 (plusState β')))
    (hπ0 : ∀ i x, 0 ≤ π i x) (hπ1 : ∀ i, ∑ x ∈ closedCube (z i) (4 * r), π i x = 1)
    (h35_at_β :
      ∀ {V : Type} [Fintype V] [DecidableEq V] (F : FiniteGraph V) (ι : Site → Option V)
        (β'_in : ℝ) (x y : Site) (s g : V) (vx vy : V) (dir : Fin 3),
        criticalCoupling + (β - criticalCoupling) / 2 ≤ β'_in → β'_in ≤ β →
        supDist x y ≤ 200 * s' →
        IsHomogeneousInCube F ι β'_in x (2 * r') →
        ι x = some vx → ι y = some vy →
        s ≠ g →
        (∀ w ∈ closedCube x (2 * r'), ι w ≠ some s ∧ ι w ≠ some g) →
        let U (v : V) : ℝ := F.condMeanSign s g true (fun σ => spin (σ v) * spin (σ g))
        let Vm (v : V) : ℝ := F.condMeanSign s g false (fun σ => spin (σ v) * spin (σ g))
        let Δ (f : (V → Bool) → ℝ) : ℝ :=
          F.condMeanSign s g true f - F.condMeanSign s g false f
        (∀ w ∈ closedCube x r', ∀ vw : V, ι w = some vw → (r' : ℝ) ^ (-(2 : ℝ)) ≤ U vw) →
        ∀ (vx' : V), ι (x + Pi.single dir 1) = some vx' →
          |U vx * Vm vy - U vy * Vm vx| ≤
            C_35 * criticalA r' * (r' : ℝ) ^ (E + η₀) *
              Δ (fun σ => spin (σ vx) * spin (σ vx')) +
            (r' : ℝ) ^ (-K) *
              ∑ w ∈ closedCube x r', ∑ d : Fin 3,
                if w + Pi.single d 1 ∈ closedCube x r' then
                  match ι w, ι (w + Pi.single d 1) with
                  | some u₁, some u₂ => Δ (fun σ => spin (σ u₁) * spin (σ u₂))
                  | _, _ => 0
                else 0)
    (hβ'_lo : criticalCoupling + (β - criticalCoupling) / 2 ≤ β') (hβ'_hi : β' ≤ β)
    {x y : Site} (hxy_dist : supDist x y ≤ 200 * s')
    (hfar_x : ∀ i : Fin n, 4 * r + 2 * r' < supDist x (z i))
    (hU_cube_lb : ∀ w ∈ closedCube x r', 2 * (r' : ℝ) ^ (-(2 : ℝ)) ≤ tiltU β' u r z π w)
    (hUy_lb : 2 * (r' : ℝ) ^ (-(2 : ℝ)) ≤ tiltU β' u r z π y)
    (dir : Fin 3) :
    tiltU β' u r z π x * tiltU β' u r z π y *
        |tiltRho β' u r z π x - tiltRho β' u r z π y| ≤
      C_35 * criticalA r' * (r' : ℝ) ^ (E + η₀) * tiltEdgeDelta β' u r z π (x, dir) +
      (r' : ℝ) ^ (-K) *
        ∑ w ∈ closedCube x r', ∑ d : Fin 3, tiltEdgeDelta β' u r z π (w, d) := by
  let g_field : Site → ℝ := fun w => u * patchField r z π w
  have hg_nn : ∀ w, 0 ≤ g_field w := fun w => mul_nonneg hu (patchField_nonneg r z hπ0 w)
  have hg0_cube : ∀ w ∈ closedCube x (2 * r'), g_field w = 0 := by
    intro w hw
    dsimp [g_field]
    rw [patchField_eq_zero_of_far π, mul_zero]
    intro i
    have hwx : supDist w x ≤ 2 * r' := (mem_closedCube_iff_supDist x w _).mp hw
    have htri := supDist_triangle x w (z i)
    rw [supDist_symm x w] at htri
    have := hfar_x i
    omega
  have hr'_pos : 0 < (r' : ℝ) ^ (-(2 : ℝ)) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr hr'1) _
  have hUx_lb : 2 * (r' : ℝ) ^ (-(2 : ℝ)) ≤ tiltU β' u r z π x :=
    hU_cube_lb x (mem_closedCube_self x r')
  have hUx_pos : 0 < tiltU β' u r z π x := by linarith
  have hUy_pos : 0 < tiltU β' u r z π y := by linarith
  have htUx := tendsto_boxTilt_spin (b := u) hplus hπ0 hπ1 x
  have htUy := tendsto_boxTilt_spin (b := u) hplus hπ0 hπ1 y
  have htVx := tendsto_boxTilt_spin (b := -u) hplus hπ0 hπ1 x
  have htVy := tendsto_boxTilt_spin (b := -u) hplus hπ0 hπ1 y
  have ht_edge : ∀ e : Site × Fin 3,
      Tendsto (fun M : ℕ =>
        gibbsMean (fun u_v v_v : cube M => coupling β' u_v.1 v_v.1)
          (fun v : cube M => boundaryField β' (cube M) (fun _ => 1) v.1 + u * patchField r z π v.1)
          (fun τ => spin (extend (cube M) τ e.1) * spin (extend (cube M) τ (e.1 + Pi.single e.2 1))) -
        gibbsMean (fun u_v v_v : cube M => coupling β' u_v.1 v_v.1)
          (fun v : cube M => boundaryField β' (cube M) (fun _ => 1) v.1 + -u * patchField r z π v.1)
          (fun τ => spin (extend (cube M) τ e.1) * spin (extend (cube M) τ (e.1 + Pi.single e.2 1))))
        atTop (𝓝 (tiltEdgeDelta β' u r z π e)) := fun e =>
    (tendsto_boxTilt_pair (b := u) hplus hπ0 hπ1 e.1 (e.1 + Pi.single e.2 1)).sub
      (tendsto_boxTilt_pair (b := -u) hplus hπ0 hπ1 e.1 (e.1 + Pi.single e.2 1))
  have ht_lhs := (htUx.mul htUy).mul (((htVx.div htUx hUx_pos.ne').sub (htVy.div htUy hUy_pos.ne')).abs)
  have ht_rhs :=
    ((tendsto_const_nhds (x := C_35 * criticalA r' * (r' : ℝ) ^ (E + η₀))).mul
      (ht_edge (x, dir))).add
      ((tendsto_const_nhds (x := (r' : ℝ) ^ (-K))).mul
        (tendsto_finsetSum (closedCube x r') fun w _ =>
          tendsto_finsetSum Finset.univ fun d _ => ht_edge (w, d)))
  have hev_Ucube : ∀ᶠ M : ℕ in atTop,
      ∀ w ∈ closedCube x r',
        (r' : ℝ) ^ (-(2 : ℝ)) ≤
          gibbsMean (fun u_v v_v : cube M => coupling β' u_v.1 v_v.1)
            (fun v : cube M => boundaryField β' (cube M) (fun _ => 1) v.1 + u * patchField r z π v.1)
            (fun τ => spin (extend (cube M) τ w)) := by
    rw [Finset.eventually_all]
    intro w hw
    have htUw := tendsto_boxTilt_spin (b := u) hplus hπ0 hπ1 w
    have hUw_lb := hU_cube_lb w hw
    exact (htUw.eventually (Ioi_mem_nhds (by linarith : (r' : ℝ) ^ (-(2 : ℝ)) < tiltU β' u r z π w))).mono
      fun _ h => h.le
  have hev_Uy : ∀ᶠ M : ℕ in atTop,
      (r' : ℝ) ^ (-(2 : ℝ)) ≤
        gibbsMean (fun u_v v_v : cube M => coupling β' u_v.1 v_v.1)
          (fun v : cube M => boundaryField β' (cube M) (fun _ => 1) v.1 + u * patchField r z π v.1)
          (fun τ => spin (extend (cube M) τ y)) :=
    (htUy.eventually (Ioi_mem_nhds (by linarith : (r' : ℝ) ^ (-(2 : ℝ)) < tiltU β' u r z π y))).mono
      fun _ h => h.le
  refine le_of_tendsto_of_tendsto ht_lhs ht_rhs ?_
  filter_upwards [eventually_ge_atTop
    (max (patchSupportRadius r z) (max (supNorm x + 2 * r' + 2) (supNorm y + 1))),
    hev_Ucube, hev_Uy] with M hM hUcube_M hUy_M
  have hUx_M : (r' : ℝ) ^ (-(2 : ℝ)) ≤
      gibbsMean (fun u_v v_v : cube M => coupling β' u_v.1 v_v.1)
        (fun v : cube M => boundaryField β' (cube M) (fun _ => 1) v.1 + u * patchField r z π v.1)
        (fun τ => spin (extend (cube M) τ x)) :=
    hUcube_M x (mem_closedCube_self x r')
  have hsub_hom : closedCube x (2 * r' + 1) ⊆ cube M :=
    closedCube_subset_cube (by have := (le_max_left _ _).trans ((le_max_right _ _).trans hM); omega)
  have hx_in : x ∈ cube M := hsub_hom (mem_closedCube_self x _)
  have hy_in : y ∈ cube M := (mem_cube_iff_supNorm y M).mpr
    (by have := (le_max_right _ _).trans ((le_max_right _ _).trans hM); omega)
  have hx'_in : x + Pi.single dir 1 ∈ cube M := by
    apply hsub_hom
    rw [mem_closedCube_iff_supDist]
    have hd1 : supDist (x + Pi.single dir 1) x ≤ 1 := by
      rw [supDist_symm]
      exact supDist_le_one_of_adjacent ((adjacent_iff_exists_dir' _ _).mpr (Or.inl ⟨dir, rfl⟩))
    omega
  obtain ⟨F_M, hFM⟩ : ∃ F_M, F_M = tiltTwoGhostGraph hβ' M g_field hg_nn := ⟨_, rfl⟩
  have hHom_pair := tiltTwoGhostGraph_homogeneous hβ' M g_field hg_nn hsub_hom hg0_cube
  rw [← hFM] at hHom_pair
  obtain ⟨hHom_M, hno_gh⟩ := hHom_pair
  have hspin_g_even : ∀ v : BoxSite M, ∀ σ : TwoGhostV M → Bool,
      spin (!σ (Sum.inl v)) * spin (!σ (twoGhostG M)) =
      spin (σ (Sum.inl v)) * spin (σ (twoGhostG M)) :=
    fun v σ => by simp [spin_not]
  have hpair_even : ∀ v₁ v₂ : BoxSite M, ∀ σ : TwoGhostV M → Bool,
      spin (!σ (Sum.inl v₁)) * spin (!σ (Sum.inl v₂)) =
      spin (σ (Sum.inl v₁)) * spin (σ (Sum.inl v₂)) :=
    fun v₁ v₂ σ => by simp [spin_not]
  have hfield_t : (fun v : cube M => boundaryField β' (cube M) (fun _ => 1) v.1 + spin true * g_field v.1) =
      fun v => boundaryField β' (cube M) (fun _ => 1) v.1 + u * patchField r z π v.1 := by
    funext v; change _ + 1 * (u * _) = _; ring
  have hfield_f : (fun v : cube M => boundaryField β' (cube M) (fun _ => 1) v.1 + spin false * g_field v.1) =
      fun v => boundaryField β' (cube M) (fun _ => 1) v.1 + -u * patchField r z π v.1 := by
    funext v; change _ + (-1) * (u * _) = _; ring
  have hU_eq : ∀ (w : Site) (hw : w ∈ cube M),
      F_M.condMeanSign (twoGhostS M) (twoGhostG M) true
        (fun σ => spin (σ (Sum.inl ⟨w, hw⟩)) * spin (σ (twoGhostG M))) =
      gibbsMean (fun u_v v_v : cube M => coupling β' u_v.1 v_v.1)
        (fun v : cube M => boundaryField β' (cube M) (fun _ => 1) v.1 + u * patchField r z π v.1)
        (fun τ => spin (extend (cube M) τ w)) := by
    intro w hw
    have ht1 := tiltTwoGhostGraph_condMeanSign_eq hβ' M g_field hg_nn true
      (fun σ => spin (σ (Sum.inl ⟨w, hw⟩)) * spin (σ (twoGhostG M))) (hspin_g_even ⟨w, hw⟩)
    rw [← hFM] at ht1
    rw [ht1, hfield_t]
    refine congrArg (gibbsMean _ _) (funext fun τ => ?_)
    have hex : extend (cube M) τ w = τ ⟨w, hw⟩ := extend_cube_of_mem τ hw
    rw [hex]
    change spin (τ ⟨w, hw⟩) * 1 = spin (τ ⟨w, hw⟩)
    exact mul_one _
  have hV_eq : ∀ (w : Site) (hw : w ∈ cube M),
      F_M.condMeanSign (twoGhostS M) (twoGhostG M) false
        (fun σ => spin (σ (Sum.inl ⟨w, hw⟩)) * spin (σ (twoGhostG M))) =
      gibbsMean (fun u_v v_v : cube M => coupling β' u_v.1 v_v.1)
        (fun v : cube M => boundaryField β' (cube M) (fun _ => 1) v.1 + -u * patchField r z π v.1)
        (fun τ => spin (extend (cube M) τ w)) := by
    intro w hw
    have hf1 := tiltTwoGhostGraph_condMeanSign_eq hβ' M g_field hg_nn false
      (fun σ => spin (σ (Sum.inl ⟨w, hw⟩)) * spin (σ (twoGhostG M))) (hspin_g_even ⟨w, hw⟩)
    rw [← hFM] at hf1
    rw [hf1, hfield_f]
    refine congrArg (gibbsMean _ _) (funext fun τ => ?_)
    have hex : extend (cube M) τ w = τ ⟨w, hw⟩ := extend_cube_of_mem τ hw
    rw [hex]
    change spin (τ ⟨w, hw⟩) * 1 = spin (τ ⟨w, hw⟩)
    exact mul_one _
  have hΔ_eq : ∀ (w₁ w₂ : Site) (hw₁ : w₁ ∈ cube M) (hw₂ : w₂ ∈ cube M),
      (F_M.condMeanSign (twoGhostS M) (twoGhostG M) true
        (fun σ => spin (σ (Sum.inl ⟨w₁, hw₁⟩)) * spin (σ (Sum.inl ⟨w₂, hw₂⟩))) -
       F_M.condMeanSign (twoGhostS M) (twoGhostG M) false
        (fun σ => spin (σ (Sum.inl ⟨w₁, hw₁⟩)) * spin (σ (Sum.inl ⟨w₂, hw₂⟩)))) =
      gibbsMean (fun u_v v_v : cube M => coupling β' u_v.1 v_v.1)
        (fun v : cube M => boundaryField β' (cube M) (fun _ => 1) v.1 + u * patchField r z π v.1)
        (fun τ => spin (extend (cube M) τ w₁) * spin (extend (cube M) τ w₂)) -
      gibbsMean (fun u_v v_v : cube M => coupling β' u_v.1 v_v.1)
        (fun v : cube M => boundaryField β' (cube M) (fun _ => 1) v.1 + -u * patchField r z π v.1)
        (fun τ => spin (extend (cube M) τ w₁) * spin (extend (cube M) τ w₂)) := by
    intro w₁ w₂ hw₁ hw₂
    have ht1 := tiltTwoGhostGraph_condMeanSign_eq hβ' M g_field hg_nn true
      (fun σ => spin (σ (Sum.inl ⟨w₁, hw₁⟩)) * spin (σ (Sum.inl ⟨w₂, hw₂⟩))) (hpair_even ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩)
    have hf1 := tiltTwoGhostGraph_condMeanSign_eq hβ' M g_field hg_nn false
      (fun σ => spin (σ (Sum.inl ⟨w₁, hw₁⟩)) * spin (σ (Sum.inl ⟨w₂, hw₂⟩))) (hpair_even ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩)
    rw [← hFM] at ht1 hf1
    rw [ht1, hf1, hfield_t, hfield_f]
    have hfun : (fun τ : cube M → Bool =>
        spin (τ ⟨w₁, hw₁⟩) * spin (τ ⟨w₂, hw₂⟩)) =
        fun τ => spin (extend (cube M) τ w₁) * spin (extend (cube M) τ w₂) := by
      funext τ
      have h1 : extend (cube M) τ w₁ = τ ⟨w₁, hw₁⟩ := extend_cube_of_mem τ hw₁
      have h2 : extend (cube M) τ w₂ = τ ⟨w₂, hw₂⟩ := extend_cube_of_mem τ hw₂
      rw [h1, h2]
    exact congrArg₂ Sub.sub (congrArg (gibbsMean _ _) hfun) (congrArg (gibbsMean _ _) hfun)
  have hι_x : twoGhostEmb M x = some (Sum.inl ⟨x, hx_in⟩) := twoGhostEmb_of_mem hx_in
  have hι_y : twoGhostEmb M y = some (Sum.inl ⟨y, hy_in⟩) := twoGhostEmb_of_mem hy_in
  have hι_x' : twoGhostEmb M (x + Pi.single dir 1) = some (Sum.inl ⟨x + Pi.single dir 1, hx'_in⟩) :=
    twoGhostEmb_of_mem hx'_in
  have hsg_ne : twoGhostS M ≠ twoGhostG M :=
    fun h => Bool.noConfusion (Sum.inr.inj h)
  have h35_M := h35_at_β F_M (twoGhostEmb M) β' x y
    (twoGhostS M) (twoGhostG M) (Sum.inl ⟨x, hx_in⟩) (Sum.inl ⟨y, hy_in⟩) dir
    hβ'_lo hβ'_hi hxy_dist hHom_M
    hι_x hι_y hsg_ne hno_gh
    (fun w hw vw hιw => by
      have hw_in : w ∈ cube M := hsub_hom ((mem_closedCube_iff_supDist x w _).mpr
        (by have := (mem_closedCube_iff_supDist x w r').mp hw; omega))
      have hιw' : twoGhostEmb M w = some (Sum.inl ⟨w, hw_in⟩) := twoGhostEmb_of_mem hw_in
      have hveq : vw = Sum.inl ⟨w, hw_in⟩ := Option.some.inj (hιw.symm.trans hιw')
      subst hveq
      dsimp only
      rw [hU_eq w hw_in]
      exact hUcube_M w hw)
    (Sum.inl ⟨x + Pi.single dir 1, hx'_in⟩) hι_x'
  dsimp only at h35_M
  have hUx_p : 0 < gibbsMean (fun u_v v_v : cube M => coupling β' u_v.1 v_v.1)
      (fun v : cube M => boundaryField β' (cube M) (fun _ => 1) v.1 + u * patchField r z π v.1)
      (fun τ => spin (extend (cube M) τ x)) := hr'_pos.trans_le hUx_M
  have hUy_p : 0 < gibbsMean (fun u_v v_v : cube M => coupling β' u_v.1 v_v.1)
      (fun v : cube M => boundaryField β' (cube M) (fun _ => 1) v.1 + u * patchField r z π v.1)
      (fun τ => spin (extend (cube M) τ y)) := hr'_pos.trans_le hUy_M
  have hrat_eq :
      gibbsMean (fun u_v v_v : cube M => coupling β' u_v.1 v_v.1)
        (fun v : cube M => boundaryField β' (cube M) (fun _ => 1) v.1 + u * patchField r z π v.1)
        (fun τ => spin (extend (cube M) τ x)) *
      gibbsMean (fun u_v v_v : cube M => coupling β' u_v.1 v_v.1)
        (fun v : cube M => boundaryField β' (cube M) (fun _ => 1) v.1 + u * patchField r z π v.1)
        (fun τ => spin (extend (cube M) τ y)) *
      |gibbsMean (fun u_v v_v : cube M => coupling β' u_v.1 v_v.1)
          (fun v : cube M => boundaryField β' (cube M) (fun _ => 1) v.1 + -u * patchField r z π v.1)
          (fun τ => spin (extend (cube M) τ x)) /
        gibbsMean (fun u_v v_v : cube M => coupling β' u_v.1 v_v.1)
          (fun v : cube M => boundaryField β' (cube M) (fun _ => 1) v.1 + u * patchField r z π v.1)
          (fun τ => spin (extend (cube M) τ x)) -
        gibbsMean (fun u_v v_v : cube M => coupling β' u_v.1 v_v.1)
          (fun v : cube M => boundaryField β' (cube M) (fun _ => 1) v.1 + -u * patchField r z π v.1)
          (fun τ => spin (extend (cube M) τ y)) /
        gibbsMean (fun u_v v_v : cube M => coupling β' u_v.1 v_v.1)
          (fun v : cube M => boundaryField β' (cube M) (fun _ => 1) v.1 + u * patchField r z π v.1)
          (fun τ => spin (extend (cube M) τ y))| =
      |F_M.condMeanSign (twoGhostS M) (twoGhostG M) true
          (fun σ => spin (σ (Sum.inl ⟨x, hx_in⟩)) * spin (σ (twoGhostG M))) *
        F_M.condMeanSign (twoGhostS M) (twoGhostG M) false
          (fun σ => spin (σ (Sum.inl ⟨y, hy_in⟩)) * spin (σ (twoGhostG M))) -
       F_M.condMeanSign (twoGhostS M) (twoGhostG M) true
          (fun σ => spin (σ (Sum.inl ⟨y, hy_in⟩)) * spin (σ (twoGhostG M))) *
        F_M.condMeanSign (twoGhostS M) (twoGhostG M) false
          (fun σ => spin (σ (Sum.inl ⟨x, hx_in⟩)) * spin (σ (twoGhostG M)))| := by
    rw [← abs_of_pos (mul_pos hUx_p hUy_p), ← abs_mul, abs_sub_comm]
    rw [hU_eq x hx_in, hU_eq y hy_in, hV_eq x hx_in, hV_eq y hy_in]
    congr 1
    field_simp [hUx_p.ne', hUy_p.ne']
  refine le_trans (le_of_eq hrat_eq) ?_
  refine h35_M.trans ?_
  rw [hΔ_eq x (x + Pi.single dir 1) hx_in hx'_in]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (Nat.cast_nonneg r') _))
  refine Finset.sum_le_sum fun w hw => Finset.sum_le_sum fun d _ => ?_
  have hwx : supDist w x ≤ r' := (mem_closedCube_iff_supDist x w r').mp hw
  have hw_in : w ∈ cube M := hsub_hom ((mem_closedCube_iff_supDist x w _).mpr (by omega))
  have hwd_in : w + Pi.single d 1 ∈ cube M := by
    apply hsub_hom
    rw [mem_closedCube_iff_supDist]
    have hd1 : supDist (w + Pi.single d 1) w ≤ 1 := by
      rw [supDist_symm]
      exact supDist_le_one_of_adjacent ((adjacent_iff_exists_dir' _ _).mpr (Or.inl ⟨d, rfl⟩))
    have htri := supDist_triangle (w + Pi.single d 1) w x
    omega
  by_cases hwd_cube : w + Pi.single d 1 ∈ closedCube x r'
  · rw [if_pos hwd_cube]
    have hιw : twoGhostEmb M w = some (Sum.inl ⟨w, hw_in⟩) := twoGhostEmb_of_mem hw_in
    have hιwd : twoGhostEmb M (w + Pi.single d 1) = some (Sum.inl ⟨w + Pi.single d 1, hwd_in⟩) :=
      twoGhostEmb_of_mem hwd_in
    rw [hιw, hιwd]
    exact (hΔ_eq w (w + Pi.single d 1) hw_in hwd_in).le
  · rw [if_neg hwd_cube]
    have hext : ∀ τ : cube M → Bool,
        spin (extend (cube M) τ w) * spin (extend (cube M) τ (w + Pi.single d 1)) =
          spin (τ ⟨w, hw_in⟩) * spin (τ ⟨w + Pi.single d 1, hwd_in⟩) := fun τ => by
      rw [extend_cube_of_mem τ hw_in, extend_cube_of_mem τ hwd_in]
    simp_rw [hext]
    have hlp := lebowitz_pfister_proof
      (fun u_v v_v : cube M => coupling β' u_v.1 v_v.1)
      (fun u_v v_v => coupling_nonneg' hβ' u_v.1 v_v.1)
      (fun v : cube M => boundaryField β' (cube M) (fun _ => 1) v.1 + u * patchField r z π v.1)
      (fun v : cube M => boundaryField β' (cube M) (fun _ => 1) v.1 + -u * patchField r z π v.1)
      (fun v => by
        rw [abs_le]
        have hbf := boundaryField_one_nonneg' hβ' (cube M) v.1
        have hpf := mul_nonneg hu (patchField_nonneg r z hπ0 v.1)
        constructor <;> linarith)
      ⟨w, hw_in⟩ ⟨w + Pi.single d 1, hwd_in⟩
    exact (abs_nonneg _).trans hlp

end TiltedFrame

/-! ### 4. Lemma B.11 (`tilt:shell`): Shell-Piece Martingale, FKG Oscillation, and Iterated Defect -/

section LemmaB11Shell

section AbstractMartingaleFKG

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Conditional expectation on `F` with external field `g_ext` given `τ|_S = σ|_S`. -/
noncomputable def condMeanSet (F : FiniteGraph V) (g_ext : V → ℝ) (S : Finset V)
    (f : (V → Bool) → ℝ) (σ : V → Bool) : ℝ :=
  (∑ τ : V → Bool, if ∀ v ∈ S, τ v = σ v then weight F.J g_ext τ * f τ else 0) /
    (∑ τ : V → Bool, if ∀ v ∈ S, τ v = σ v then weight F.J g_ext τ else 0)

theorem condMeanSet_den_pos (F : FiniteGraph V) (g_ext : V → ℝ) (S : Finset V) (σ : V → Bool) :
    0 < ∑ τ : V → Bool, if ∀ v ∈ S, τ v = σ v then weight F.J g_ext τ else 0 :=
  Finset.sum_pos' (fun τ _ => by split_ifs <;> linarith [weight_pos F.J g_ext τ])
    ⟨σ, Finset.mem_univ _, by simp [weight_pos]⟩

theorem condMeanSet_congr_on (F : FiniteGraph V) (g_ext : V → ℝ) (S : Finset V)
    (f : (V → Bool) → ℝ) {σ₁ σ₂ : V → Bool} (h : ∀ v ∈ S, σ₁ v = σ₂ v) :
    condMeanSet F g_ext S f σ₁ = condMeanSet F g_ext S f σ₂ := by
  unfold condMeanSet
  have hiff : ∀ τ : V → Bool, (∀ v ∈ S, τ v = σ₁ v) ↔ (∀ v ∈ S, τ v = σ₂ v) :=
    fun τ => forall₂_congr fun v hv => by rw [h v hv]
  congr 1 <;>
    (refine Finset.sum_congr rfl fun τ _ => ?_
     by_cases h1 : ∀ v ∈ S, τ v = σ₂ v
     · rw [if_pos ((hiff τ).mpr h1), if_pos h1]
     · rw [if_neg (fun hc => h1 ((hiff τ).mp hc)), if_neg h1])

theorem condMeanSet_empty (F : FiniteGraph V) (g_ext : V → ℝ) (f : (V → Bool) → ℝ) (σ : V → Bool) :
    condMeanSet F g_ext ∅ f σ = gibbsMean F.J g_ext f := by
  unfold condMeanSet gibbsMean partitionFn
  simp

theorem condMeanSet_const (F : FiniteGraph V) (g_ext : V → ℝ) (S : Finset V) (c : ℝ) (σ : V → Bool) :
    condMeanSet F g_ext S (fun _ => c) σ = c := by
  unfold condMeanSet
  have hden := (condMeanSet_den_pos F g_ext S σ).ne'
  have hnum : (∑ τ : V → Bool, if ∀ v ∈ S, τ v = σ v then weight F.J g_ext τ * c else 0) =
      (∑ τ : V → Bool, if ∀ v ∈ S, τ v = σ v then weight F.J g_ext τ else 0) * c := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun τ _ => by split_ifs <;> ring
  rw [hnum, mul_div_cancel_left₀ c hden]

theorem condMeanSet_mono (F : FiniteGraph V) (g_ext : V → ℝ) (S : Finset V)
    {f₁ f₂ : (V → Bool) → ℝ} {σ : V → Bool}
    (hle : ∀ τ : V → Bool, (∀ v ∈ S, τ v = σ v) → f₁ τ ≤ f₂ τ) :
    condMeanSet F g_ext S f₁ σ ≤ condMeanSet F g_ext S f₂ σ := by
  unfold condMeanSet
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun τ _ => ?_)
    (condMeanSet_den_pos F g_ext S σ).le
  by_cases h : ∀ v ∈ S, τ v = σ v
  · rw [if_pos h, if_pos h]
    exact mul_le_mul_of_nonneg_left (hle τ h) (weight_pos F.J g_ext τ).le
  · rw [if_neg h, if_neg h]

theorem gibbsMean_condMeanSet_mul (F : FiniteGraph V) (g_ext : V → ℝ) (S : Finset V)
    (f g : (V → Bool) → ℝ)
    (hg : ∀ τ σ : V → Bool, (∀ v ∈ S, τ v = σ v) → g τ = g σ) :
    gibbsMean F.J g_ext (fun σ => condMeanSet F g_ext S f σ * g σ) =
      gibbsMean F.J g_ext (fun σ => f σ * g σ) := by
  let D (σ : V → Bool) : ℝ := ∑ τ : V → Bool, if ∀ v ∈ S, τ v = σ v then weight F.J g_ext τ else 0
  have hD_pos : ∀ σ, 0 < D σ := condMeanSet_den_pos F g_ext S
  have hD_eq : ∀ τ σ, (∀ v ∈ S, τ v = σ v) → D σ = D τ := fun τ σ h => by
    dsimp only [D]
    refine Finset.sum_congr rfl fun η _ => ?_
    have hiff : (∀ v ∈ S, η v = σ v) ↔ (∀ v ∈ S, η v = τ v) :=
      forall₂_congr fun v hv => by rw [h v hv]
    by_cases h1 : ∀ v ∈ S, η v = τ v
    · rw [if_pos ((hiff).mpr h1), if_pos h1]
    · rw [if_neg (fun hc => h1 (hiff.mp hc)), if_neg h1]
  unfold gibbsMean condMeanSet
  congr 1
  have h1 : ∀ σ : V → Bool,
      weight F.J g_ext σ *
        (((∑ τ : V → Bool, if ∀ v ∈ S, τ v = σ v then weight F.J g_ext τ * f τ else 0) / D σ) * g σ) =
      ∑ τ : V → Bool,
        if ∀ v ∈ S, τ v = σ v then weight F.J g_ext σ * (weight F.J g_ext τ * f τ * g τ / D τ) else 0 := by
    intro σ
    rw [mul_comm _ (g σ), ← mul_assoc, ← mul_div_assoc, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun τ _ => ?_
    by_cases h : ∀ v ∈ S, τ v = σ v
    · rw [if_pos h, if_pos h, hD_eq τ σ h, hg τ σ h]; ring
    · rw [if_neg h, if_neg h]; ring
  rw [Finset.sum_congr rfl fun σ _ => h1 σ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have h2 : (∑ σ : V → Bool,
      if ∀ v ∈ S, τ v = σ v then weight F.J g_ext σ * (weight F.J g_ext τ * f τ * g τ / D τ) else 0) =
      D τ * (weight F.J g_ext τ * f τ * g τ / D τ) := by
    dsimp only [D]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hiff : (∀ v ∈ S, τ v = σ v) ↔ (∀ v ∈ S, σ v = τ v) :=
      forall₂_congr fun _ _ => eq_comm
    by_cases h : ∀ v ∈ S, σ v = τ v
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (fun hc => h (hiff.mp hc)), if_neg h, zero_mul]
  rw [h2, mul_div_cancel₀ _ (hD_pos τ).ne']
  ring

theorem condMeanSet_tower (F : FiniteGraph V) (g_ext : V → ℝ) {S₁ S₂ : Finset V}
    (hsub : S₁ ⊆ S₂) (f : (V → Bool) → ℝ) (σ₀ : V → Bool) :
    condMeanSet F g_ext S₁ (condMeanSet F g_ext S₂ f) σ₀ = condMeanSet F g_ext S₁ f σ₀ := by
  let D₂ (σ : V → Bool) : ℝ := ∑ τ : V → Bool, if ∀ v ∈ S₂, τ v = σ v then weight F.J g_ext τ else 0
  have hD₂_pos : ∀ σ, 0 < D₂ σ := condMeanSet_den_pos F g_ext S₂
  have hD₂_eq : ∀ τ σ, (∀ v ∈ S₂, τ v = σ v) → D₂ σ = D₂ τ := fun τ σ h => by
    dsimp only [D₂]
    refine Finset.sum_congr rfl fun η _ => ?_
    have hiff : (∀ v ∈ S₂, η v = σ v) ↔ (∀ v ∈ S₂, η v = τ v) :=
      forall₂_congr fun v hv => by rw [h v hv]
    by_cases h1 : ∀ v ∈ S₂, η v = τ v
    · rw [if_pos (hiff.mpr h1), if_pos h1]
    · rw [if_neg (fun hc => h1 (hiff.mp hc)), if_neg h1]
  unfold condMeanSet
  congr 1
  have h1 : ∀ σ : V → Bool,
      (if ∀ v ∈ S₁, σ v = σ₀ v then
        weight F.J g_ext σ *
          ((∑ τ : V → Bool, if ∀ v ∈ S₂, τ v = σ v then weight F.J g_ext τ * f τ else 0) / D₂ σ)
       else 0) =
      ∑ τ : V → Bool,
        if (∀ v ∈ S₁, σ v = σ₀ v) ∧ (∀ v ∈ S₂, τ v = σ v) then
          weight F.J g_ext σ * (weight F.J g_ext τ * f τ / D₂ τ)
        else 0 := by
    intro σ
    by_cases hσ : ∀ v ∈ S₁, σ v = σ₀ v
    · rw [if_pos hσ, ← mul_div_assoc, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun τ _ => ?_
      by_cases hτ : ∀ v ∈ S₂, τ v = σ v
      · rw [if_pos hτ, if_pos ⟨hσ, hτ⟩, hD₂_eq τ σ hτ]; ring
      · rw [if_neg hτ, if_neg (fun hc => hτ hc.2)]; ring
    · rw [if_neg hσ]
      symm; refine Finset.sum_eq_zero fun τ _ => if_neg (fun hc => hσ hc.1)
  rw [Finset.sum_congr rfl fun σ _ => h1 σ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  by_cases hτ₀ : ∀ v ∈ S₁, τ v = σ₀ v
  · rw [if_pos hτ₀]
    have h2 : (∑ σ : V → Bool,
        if (∀ v ∈ S₁, σ v = σ₀ v) ∧ (∀ v ∈ S₂, τ v = σ v) then
          weight F.J g_ext σ * (weight F.J g_ext τ * f τ / D₂ τ)
        else 0) =
        D₂ τ * (weight F.J g_ext τ * f τ / D₂ τ) := by
      dsimp only [D₂]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hiff : ((∀ v ∈ S₁, σ v = σ₀ v) ∧ (∀ v ∈ S₂, τ v = σ v)) ↔ (∀ v ∈ S₂, σ v = τ v) := by
        refine ⟨fun h v hv => (h.2 v hv).symm, fun h => ⟨fun v hv => ?_, fun v hv => (h v hv).symm⟩⟩
        rw [h v (hsub hv), hτ₀ v hv]
      by_cases h : ∀ v ∈ S₂, σ v = τ v
      · rw [if_pos (hiff.mpr h), if_pos h]
      · rw [if_neg (fun hc => h (hiff.mp hc)), if_neg h, zero_mul]
    rw [h2, mul_div_cancel₀ _ (hD₂_pos τ).ne']
  · rw [if_neg hτ₀]
    refine Finset.sum_eq_zero fun σ _ => ?_
    have hnot : ¬ ((∀ v ∈ S₁, σ v = σ₀ v) ∧ (∀ v ∈ S₂, τ v = σ v)) := by
      rintro ⟨h1, h2⟩
      exact hτ₀ fun v hv => (h2 v (hsub hv)).trans (h1 v hv)
    exact if_neg hnot

/-- Conditioning `F` on `Finset.univ.filter (fun v => ¬ p v)` coincides with `gibbsMean`
on `{v : V // p v}` under `inducedField p F.J g_ext`. -/
theorem condMeanSet_eq_gibbsMean_of_pred (F : FiniteGraph V) (g_ext : V → ℝ)
    (p : V → Prop) [DecidablePred p] (f : (V → Bool) → ℝ) (σ : V → Bool) :
    let join := (Equiv.piEquivPiSubtypeProd p (fun _ => Bool)).symm
    let η_σ : {v : V // ¬ p v} → Bool := fun w => σ w.1
    condMeanSet F g_ext (Finset.univ.filter fun v => ¬ p v) f σ =
      gibbsMean (fun u w : {v : V // p v} => F.J u.1 w.1)
        (inducedField p F.J g_ext η_σ)
        (fun ξ => f (join (ξ, η_σ))) := by
  intro join η_σ
  have hin : ∀ ξ η (u : {v : V // p v}), join (ξ, η) u.1 = ξ u := fun ξ η u => by
    simp [join, Equiv.piEquivPiSubtypeProd, u.2]
  have hout : ∀ ξ η (w : {v : V // ¬ p v}), join (ξ, η) w.1 = η w := fun ξ η w => by
    simp [join, Equiv.piEquivPiSubtypeProd, w.2]
  have hw_split : ∀ ξ η,
      weight F.J g_ext (join (ξ, η)) =
        outerWeight p F.J g_ext η *
          weight (fun u w : {v : V // p v} => F.J u.1 w.1) (inducedField p F.J g_ext η) ξ := by
    intro ξ η
    have hq := quadratic_split p F.J F.symm g_ext (fun v => spin (join (ξ, η) v))
    simp only [hin, hout] at hq
    rw [weight, interaction, hq, Real.exp_add, mul_comm]; rfl
  have hcond_iff : ∀ ξ η,
      (∀ v ∈ Finset.univ.filter (fun v => ¬ p v), join (ξ, η) v = σ v) ↔ η = η_σ := by
    intro ξ η
    constructor
    · intro h; funext w
      have hw_mem : w.1 ∈ Finset.univ.filter (fun v => ¬ p v) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩
      have := h w.1 hw_mem
      rwa [hout ξ η w] at this
    · intro h v hv
      subst h
      have hnp : ¬ p v := (Finset.mem_filter.mp hv).2
      exact hout ξ η_σ ⟨v, hnp⟩
  have hsum_any : ∀ G : (V → Bool) → ℝ,
      (∑ τ : V → Bool, if ∀ v ∈ Finset.univ.filter (fun v => ¬ p v), τ v = σ v
        then weight F.J g_ext τ * G τ else 0) =
      outerWeight p F.J g_ext η_σ *
        ∑ ξ : {v : V // p v} → Bool,
          weight (fun u w : {v : V // p v} => F.J u.1 w.1) (inducedField p F.J g_ext η_σ) ξ *
            G (join (ξ, η_σ)) := by
    intro G
    rw [← Equiv.sum_comp join, Fintype.sum_prod_type_right]
    rw [Finset.sum_eq_single η_σ]
    · simp only [hcond_iff, ↓reduceIte, hw_split, mul_assoc, ← Finset.mul_sum]
    · intro η _ hne
      refine Finset.sum_eq_zero fun ξ _ => ?_
      have hnot : ¬ (∀ v ∈ Finset.univ.filter (fun v => ¬ p v), join (ξ, η) v = σ v) :=
        fun h => hne ((hcond_iff ξ η).mp h)
      exact if_neg hnot
    · intro habs; exact absurd (Finset.mem_univ _) habs
  unfold condMeanSet gibbsMean partitionFn
  have hnum := hsum_any f
  have hden := hsum_any (fun _ => 1)
  simp only [mul_one] at hden
  have hout_ne : outerWeight p F.J g_ext η_σ ≠ 0 := by
    unfold outerWeight; exact (Real.exp_pos _).ne'
  rw [hnum, hden, mul_div_mul_left _ _ hout_ne]

theorem isIncreasing_condMeanSet_spin (F : FiniteGraph V) (g_ext : V → ℝ) (S : Finset V) (s : V) :
    IsIncreasing' (condMeanSet F g_ext S (fun τ => spin (τ s))) := by
  intro σ₁ σ₂ hle
  by_cases hs : s ∈ S
  · have hEq : ∀ σ : V → Bool, condMeanSet F g_ext S (fun τ => spin (τ s)) σ = spin (σ s) := by
      intro σ
      rw [← condMeanSet_const F g_ext S (spin (σ s)) σ]
      unfold condMeanSet
      congr 1
      refine Finset.sum_congr rfl fun τ _ => ?_
      by_cases h : ∀ v ∈ S, τ v = σ v
      · rw [if_pos h, if_pos h]; dsimp only; rw [h s hs]
      · rw [if_neg h, if_neg h]
    rw [hEq σ₁, hEq σ₂]
    exact spin_mono (hle s)
  · let p : V → Prop := fun v => v ∉ S
    have hS_eq : S = Finset.univ.filter (fun v => ¬ p v) := by
      ext v; simp [p]
    rw [hS_eq, condMeanSet_eq_gibbsMean_of_pred, condMeanSet_eq_gibbsMean_of_pred]
    let us : {v : V // p v} := ⟨s, hs⟩
    have hjoin_s : ∀ (η : {v : V // ¬ p v} → Bool) (ξ : {v : V // p v} → Bool),
        (Equiv.piEquivPiSubtypeProd p (fun _ => Bool)).symm (ξ, η) s = ξ us := fun η ξ => by
      change (Equiv.piEquivPiSubtypeProd p (fun _ => Bool)).symm (ξ, η) us.1 = ξ us
      simp [Equiv.piEquivPiSubtypeProd, us.2]
    simp_rw [hjoin_s]
    exact spinMean_mono (fun u w : {v : V // p v} => F.J u.1 w.1)
      (fun u w => F.nonneg u.1 w.1)
      (fun u => by
        dsimp [inducedField]
        refine add_le_add le_rfl (Finset.sum_le_sum fun w _ => ?_)
        exact mul_le_mul_of_nonneg_left (spin_mono (hle w.1)) (F.nonneg u.1 w.1))
      us

/-- **FKG sandwich increment bound (version 3 Lemma B.11):**
for any sets `S, B ⊆ V`, the `L¹` martingale increment from `S` to `S ∪ B` is at most `D_osc(B)`. -/
theorem condMeanSet_increment_l1_le_osc (F : FiniteGraph V) (g_ext : V → ℝ)
    (S B : Finset V) (s : V) :
    gibbsMean F.J g_ext (fun σ =>
      |condMeanSet F g_ext (S ∪ B) (fun τ => spin (τ s)) σ -
       condMeanSet F g_ext S (fun τ => spin (τ s)) σ|) ≤
      F.condMeanFieldOnConst g_ext B true (fun τ => spin (τ s)) -
      F.condMeanFieldOnConst g_ext B false (fun τ => spin (τ s)) := by
  let μ_SB := condMeanSet F g_ext (S ∪ B) (fun τ => spin (τ s))
  let μ_S := condMeanSet F g_ext S (fun τ => spin (τ s))
  have hinc_SB : IsIncreasing' μ_SB := isIncreasing_condMeanSet_spin F g_ext (S ∪ B) s
  let σ_hi (σ : V → Bool) : V → Bool := fun v => if v ∈ B then true else σ v
  let σ_lo (σ : V → Bool) : V → Bool := fun v => if v ∈ B then false else σ v
  have hpt_abs : ∀ σ : V → Bool, |μ_SB σ - μ_S σ| ≤ μ_SB (σ_hi σ) - μ_SB (σ_lo σ) := by
    intro σ
    have h1 : μ_SB (σ_lo σ) ≤ μ_SB σ := hinc_SB _ _ fun v => by
      dsimp [σ_lo]; split_ifs <;> cases σ v <;> decide
    have h2 : μ_SB σ ≤ μ_SB (σ_hi σ) := hinc_SB _ _ fun v => by
      dsimp [σ_hi]; split_ifs <;> cases σ v <;> decide
    have hfib : ∀ τ : V → Bool, (∀ v ∈ S, τ v = σ v) →
        μ_SB (σ_lo σ) ≤ μ_SB τ ∧ μ_SB τ ≤ μ_SB (σ_hi σ) := by
      intro τ hτ
      let τ' : V → Bool := fun v => if v ∈ S ∪ B then τ v else σ v
      have hcongr : μ_SB τ = μ_SB τ' :=
        condMeanSet_congr_on F g_ext (S ∪ B) _ fun v hv => by dsimp [τ']; rw [if_pos hv]
      rw [hcongr]
      refine ⟨hinc_SB _ _ fun v => ?_, hinc_SB _ _ fun v => ?_⟩
      · dsimp [σ_lo, τ']
        by_cases hvB : v ∈ B
        · rw [if_pos hvB]; exact Bool.false_le _
        · rw [if_neg hvB]
          by_cases hvS : v ∈ S
          · rw [if_pos (Finset.mem_union_left B hvS), hτ v hvS]
          · have hvSB : v ∉ S ∪ B := fun h => (Finset.mem_union.mp h).elim hvS hvB
            rw [if_neg hvSB]
      · dsimp [σ_hi, τ']
        by_cases hvB : v ∈ B
        · rw [if_pos hvB]; exact Bool.le_true _
        · rw [if_neg hvB]
          by_cases hvS : v ∈ S
          · rw [if_pos (Finset.mem_union_left B hvS), hτ v hvS]
          · have hvSB : v ∉ S ∪ B := fun h => (Finset.mem_union.mp h).elim hvS hvB
            rw [if_neg hvSB]
    have htower : μ_S σ = condMeanSet F g_ext S μ_SB σ :=
      (condMeanSet_tower F g_ext Finset.subset_union_left _ σ).symm
    have h3 : μ_SB (σ_lo σ) ≤ μ_S σ := by
      rw [htower, ← condMeanSet_const F g_ext S (μ_SB (σ_lo σ)) σ]
      exact condMeanSet_mono F g_ext S fun τ hτ => (hfib τ hτ).1
    have h4 : μ_S σ ≤ μ_SB (σ_hi σ) := by
      rw [htower, ← condMeanSet_const F g_ext S (μ_SB (σ_hi σ)) σ]
      exact condMeanSet_mono F g_ext S fun τ hτ => (hfib τ hτ).2
    rw [abs_le]; constructor <;> linarith
  have hmean_abs : gibbsMean F.J g_ext (fun σ => |μ_SB σ - μ_S σ|) ≤
      gibbsMean F.J g_ext (fun σ => μ_SB (σ_hi σ)) -
        gibbsMean F.J g_ext (fun σ => μ_SB (σ_lo σ)) := by
    have hle : gibbsMean F.J g_ext (fun σ => |μ_SB σ - μ_S σ|) ≤
        gibbsMean F.J g_ext (fun σ => μ_SB (σ_hi σ) + -(μ_SB (σ_lo σ))) := by
      unfold gibbsMean
      exact div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun σ _ =>
          mul_le_mul_of_nonneg_left (by linarith [hpt_abs σ]) (weight_pos F.J g_ext σ).le)
        (partitionFn_pos F.J g_ext).le
    rw [gibbsMean_add'] at hle
    have hneg : gibbsMean F.J g_ext (fun σ => -(μ_SB (σ_lo σ))) =
        -gibbsMean F.J g_ext (fun σ => μ_SB (σ_lo σ)) := by
      unfold gibbsMean
      simp_rw [mul_neg, Finset.sum_neg_distrib, neg_div]
    linarith
  -- Upper FKG bound on `E[μ_SB ∘ σ_hi]`:
  let ind_t : (V → Bool) → ℝ := fun σ => if ∀ v ∈ B, σ v = true then 1 else 0
  have hind_t_pos : 0 < gibbsMean F.J g_ext ind_t :=
    div_pos (Finset.sum_pos' (fun σ _ => by dsimp [ind_t]; split_ifs <;> linarith [weight_pos F.J g_ext σ])
      ⟨fun _ => true, Finset.mem_univ _, by simp [ind_t, weight_pos]⟩)
      (partitionFn_pos F.J g_ext)
  have hfkg_hi : gibbsMean F.J g_ext (fun σ => μ_SB (σ_hi σ)) ≤
      F.condMeanFieldOnConst g_ext B true (fun τ => spin (τ s)) := by
    have hinc1 : IsIncreasing' (fun σ => μ_SB (σ_hi σ)) := fun σ₁ σ₂ h =>
      hinc_SB _ _ fun v => by dsimp [σ_hi]; split_ifs; exact le_rfl; exact h v
    have hinc2 : IsIncreasing' ind_t := fun σ₁ σ₂ h => by
      dsimp [ind_t]
      by_cases h1 : ∀ v ∈ B, σ₁ v = true
      · have h2 : ∀ v ∈ B, σ₂ v = true := fun v hv => by
          have hle := h v; rw [h1 v hv] at hle
          cases hσ₂ : σ₂ v
          · rw [hσ₂] at hle; exact absurd hle (by decide)
          · rfl
        rw [if_pos h1, if_pos h2]
      · rw [if_neg h1]; split_ifs <;> norm_num
    have hcov := fkg_gibbsCov_nonneg' F.J F.nonneg g_ext hinc1 hinc2
    unfold gibbsCov at hcov
    have hprod_eq : (fun σ => μ_SB (σ_hi σ) * ind_t σ) = (fun σ => μ_SB σ * ind_t σ) := by
      funext σ; dsimp [ind_t]
      by_cases h1 : ∀ v ∈ B, σ v = true
      · have hhi : σ_hi σ = σ := by
          funext v; dsimp [σ_hi]; by_cases hv : v ∈ B; rw [if_pos hv, h1 v hv]; rw [if_neg hv]
        rw [if_pos h1, hhi]
      · rw [if_neg h1, mul_zero, mul_zero]
    rw [hprod_eq, gibbsMean_condMeanSet_mul F g_ext (S ∪ B) _ ind_t (fun τ σ h => by
      dsimp [ind_t]
      have hiff : (∀ v ∈ B, τ v = true) ↔ (∀ v ∈ B, σ v = true) :=
        forall₂_congr fun v hv => by rw [h v (Finset.mem_union_right S hv)]
      by_cases h1 : ∀ v ∈ B, σ v = true
      · rw [if_pos (hiff.mpr h1), if_pos h1]
      · rw [if_neg (fun hc => h1 (hiff.mp hc)), if_neg h1])] at hcov
    have hle_div : gibbsMean F.J g_ext (fun σ => μ_SB (σ_hi σ)) ≤
        gibbsMean F.J g_ext (fun σ => spin (σ s) * ind_t σ) / gibbsMean F.J g_ext ind_t :=
      (le_div_iff₀ hind_t_pos).mpr (by linarith)
    refine hle_div.trans_eq ?_
    unfold gibbsMean FiniteGraph.condMeanFieldOnConst
    have hZ := (partitionFn_pos F.J g_ext).ne'
    rw [div_div_div_cancel_right₀ hZ]
    congr 1 <;> (refine Finset.sum_congr rfl fun σ _ => ?_; dsimp [ind_t]; split_ifs <;> ring)
  -- Lower FKG bound on `E[μ_SB ∘ σ_lo]`:
  let ind_f : (V → Bool) → ℝ := fun σ => if ∀ v ∈ B, σ v = false then 1 else 0
  have hind_f_pos : 0 < gibbsMean F.J g_ext ind_f :=
    div_pos (Finset.sum_pos' (fun σ _ => by dsimp [ind_f]; split_ifs <;> linarith [weight_pos F.J g_ext σ])
      ⟨fun _ => false, Finset.mem_univ _, by simp [ind_f, weight_pos]⟩)
      (partitionFn_pos F.J g_ext)
  have hfkg_lo : F.condMeanFieldOnConst g_ext B false (fun τ => spin (τ s)) ≤
      gibbsMean F.J g_ext (fun σ => μ_SB (σ_lo σ)) := by
    have hinc1 : IsIncreasing' (fun σ => μ_SB (σ_lo σ)) := fun σ₁ σ₂ h =>
      hinc_SB _ _ fun v => by dsimp [σ_lo]; split_ifs; exact le_rfl; exact h v
    have hinc2 : IsIncreasing' (fun σ => -ind_f σ) := fun σ₁ σ₂ h => by
      dsimp [ind_f]
      by_cases h2 : ∀ v ∈ B, σ₂ v = false
      · have h1 : ∀ v ∈ B, σ₁ v = false := fun v hv => by
          have hle := h v; rw [h2 v hv] at hle
          cases hσ₁ : σ₁ v
          · rfl
          · rw [hσ₁] at hle; exact absurd hle (by decide)
        rw [if_pos h1, if_pos h2]
      · rw [if_neg h2]; split_ifs <;> norm_num
    have hcov := fkg_gibbsCov_nonneg' F.J F.nonneg g_ext hinc1 hinc2
    unfold gibbsCov at hcov
    have hneg1 : gibbsMean F.J g_ext (fun σ => -ind_f σ) = -gibbsMean F.J g_ext ind_f := by
      unfold gibbsMean; simp_rw [mul_neg, Finset.sum_neg_distrib, neg_div]
    have hprod_eq : (fun σ => μ_SB (σ_lo σ) * -ind_f σ) = (fun σ => -(μ_SB σ * ind_f σ)) := by
      funext σ; dsimp [ind_f]
      by_cases h1 : ∀ v ∈ B, σ v = false
      · have hlo : σ_lo σ = σ := by
          funext v; dsimp [σ_lo]; by_cases hv : v ∈ B; rw [if_pos hv, h1 v hv]; rw [if_neg hv]
        rw [if_pos h1, hlo]; ring
      · rw [if_neg h1]; ring
    have hneg2 : gibbsMean F.J g_ext (fun σ => -(μ_SB σ * ind_f σ)) =
        -gibbsMean F.J g_ext (fun σ => μ_SB σ * ind_f σ) := by
      unfold gibbsMean; simp_rw [mul_neg, Finset.sum_neg_distrib, neg_div]
    rw [hneg1, hprod_eq, hneg2, gibbsMean_condMeanSet_mul F g_ext (S ∪ B) _ ind_f (fun τ σ h => by
      dsimp [ind_f]
      have hiff : (∀ v ∈ B, τ v = false) ↔ (∀ v ∈ B, σ v = false) :=
        forall₂_congr fun v hv => by rw [h v (Finset.mem_union_right S hv)]
      by_cases h1 : ∀ v ∈ B, σ v = false
      · rw [if_pos (hiff.mpr h1), if_pos h1]
      · rw [if_neg (fun hc => h1 (hiff.mp hc)), if_neg h1])] at hcov
    have hge_div : gibbsMean F.J g_ext (fun σ => spin (σ s) * ind_f σ) / gibbsMean F.J g_ext ind_f ≤
        gibbsMean F.J g_ext (fun σ => μ_SB (σ_lo σ)) :=
      (div_le_iff₀ hind_f_pos).mpr (by linarith)
    refine le_trans (le_of_eq ?_) hge_div
    unfold gibbsMean FiniteGraph.condMeanFieldOnConst
    have hZ := (partitionFn_pos F.J g_ext).ne'
    rw [div_div_div_cancel_right₀ hZ]
    congr 1 <;> (refine Finset.sum_congr rfl fun σ _ => ?_; dsimp [ind_f]; split_ifs <;> ring)
  linarith

/-- **Martingale + FKG Separating-Cover Covariance Inequality (version 3 Lemma B.11):**
if `P_K = ⋃_{k < K} B_piece k` separates `p_cut` (containing `vx`, excluding `s`) from the rest
of `F`, and the conditional mean of `spin_{vx}` inside `p_loc` (disjoint from `P_K`) is bounded
in absolute value by `M_x`, then `Cov(σ_s, σ_{vx}) ≤ M_x * ∑_{k < K} D_osc(B_piece k)`. -/
theorem cov_le_cond_spin_mul_sum_osc (F : FiniteGraph V) (g_ext : V → ℝ) (s vx : V)
    (p_cut p_loc : V → Prop) [DecidablePred p_cut] [DecidablePred p_loc]
    (K : ℕ) (B_piece : ℕ → Finset V)
    (hvx_cut : p_cut vx) (hs_cut : ¬ p_cut s)
    (hdisj_cut : ∀ v ∈ (Finset.range K).biUnion B_piece, ¬ p_cut v)
    (hcut_bonds : ∀ u : V, p_cut u → ∀ w : V, ¬ p_cut w →
      w ∉ (Finset.range K).biUnion B_piece → F.J u w = 0)
    (hdisj_loc : ∀ v ∈ (Finset.range K).biUnion B_piece, ¬ p_loc v)
    {M_x : ℝ} (hMx_nn : 0 ≤ M_x)
    (hMx : ∀ η : {v : V // ¬ p_loc v} → Bool,
      |gibbsMean (fun u w : {v : V // p_loc v} => F.J u.1 w.1)
        (inducedField p_loc F.J g_ext η)
        (fun ξ => spin ((Equiv.piEquivPiSubtypeProd p_loc (fun _ => Bool)).symm (ξ, η) vx))| ≤ M_x) :
    gibbsCov F.J g_ext (fun σ => spin (σ s)) (fun σ => spin (σ vx)) ≤
      M_x * ∑ k ∈ Finset.range K,
        (F.condMeanFieldOnConst g_ext (B_piece k) true (fun σ => spin (σ s)) -
         F.condMeanFieldOnConst g_ext (B_piece k) false (fun σ => spin (σ s))) := by
  let P (k : ℕ) : Finset V := (Finset.range k).biUnion B_piece
  let μ_s (k : ℕ) : (V → Bool) → ℝ := condMeanSet F g_ext (P k) (fun τ => spin (τ s))
  let μ_x (k : ℕ) : (V → Bool) → ℝ := condMeanSet F g_ext (P k) (fun τ => spin (τ vx))
  have hP_zero : P 0 = ∅ := by simp [P]
  have hP_succ : ∀ k : ℕ, P (k + 1) = P k ∪ B_piece k := fun k => by
    dsimp [P]; rw [Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]
  have hP_mono : ∀ {k : ℕ}, k ≤ K → P k ⊆ P K := fun hk =>
    Finset.biUnion_subset_biUnion_of_subset_left B_piece (Finset.range_mono hk)
  -- Conditional independence across `P K`:
  have hcond_indep : gibbsMean F.J g_ext (fun σ => μ_s K σ * μ_x K σ) =
      gibbsMean F.J g_ext (fun σ => spin (σ s) * spin (σ vx)) := by
    let S_cut : Finset V := Finset.univ.filter (fun v => ¬ p_cut v)
    have hPK_sub : P K ⊆ S_cut := fun v hv =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdisj_cut v hv⟩
    let mx_cut := condMeanSet F g_ext S_cut (fun τ => spin (τ vx))
    have hmx_const : ∀ τ σ : V → Bool, (∀ v ∈ P K, τ v = σ v) → mx_cut τ = mx_cut σ := by
      intro τ σ hEq
      dsimp [mx_cut]
      rw [condMeanSet_eq_gibbsMean_of_pred, condMeanSet_eq_gibbsMean_of_pred]
      have hjoin_vx : ∀ (η : {v : V // ¬ p_cut v} → Bool) (ξ : {v : V // p_cut v} → Bool),
          (Equiv.piEquivPiSubtypeProd p_cut (fun _ => Bool)).symm (ξ, η) vx = ξ ⟨vx, hvx_cut⟩ :=
        fun η ξ => by
          change (Equiv.piEquivPiSubtypeProd p_cut (fun _ => Bool)).symm (ξ, η)
            (⟨vx, hvx_cut⟩ : {v : V // p_cut v}).1 = _
          simp [Equiv.piEquivPiSubtypeProd, hvx_cut]
      simp_rw [hjoin_vx]
      have hind_eq : inducedField p_cut F.J g_ext (fun w => τ w.1) =
          inducedField p_cut F.J g_ext (fun w => σ w.1) := by
        funext u; dsimp [inducedField]; congr 1
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases hwP : w.1 ∈ P K
        · rw [hEq w.1 hwP]
        · rw [hcut_bonds u.1 u.2 w.1 w.2 hwP, zero_mul, zero_mul]
      rw [hind_eq]
    have hμx_eq : ∀ σ : V → Bool, μ_x K σ = mx_cut σ := by
      intro σ
      dsimp only [μ_x]
      rw [← condMeanSet_tower F g_ext hPK_sub (fun τ => spin (τ vx)) σ]
      change condMeanSet F g_ext (P K) mx_cut σ = mx_cut σ
      rw [← condMeanSet_const F g_ext (P K) (mx_cut σ) σ]
      unfold condMeanSet; congr 1
      refine Finset.sum_congr rfl fun τ _ => ?_
      by_cases h : ∀ v ∈ P K, τ v = σ v
      · rw [if_pos h, if_pos h, hmx_const τ σ h]
      · rw [if_neg h, if_neg h]
    have hprod_tower : gibbsMean F.J g_ext (fun σ => spin (σ s) * spin (σ vx)) =
        gibbsMean F.J g_ext (fun σ => mx_cut σ * spin (σ s)) := by
      have hs_mem : s ∈ S_cut := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs_cut⟩
      have h1 := gibbsMean_condMeanSet_mul F g_ext S_cut (fun τ => spin (τ vx))
        (fun τ => spin (τ s)) (fun τ σ h => by rw [h s hs_mem])
      dsimp [mx_cut]; rw [h1]
      exact congrArg (gibbsMean F.J g_ext) (funext fun σ => mul_comm _ _)
    rw [hprod_tower]
    have h2 := gibbsMean_condMeanSet_mul F g_ext (P K) (fun τ => spin (τ s)) mx_cut hmx_const
    dsimp [μ_s]; simp_rw [hμx_eq]
    rw [h2]
    exact congrArg (gibbsMean F.J g_ext) (funext fun σ => mul_comm _ _)
  -- Telescoping martingale decomposition:
  have hstep_id : ∀ k : ℕ,
      gibbsMean F.J g_ext (fun σ => (μ_s (k + 1) σ - μ_s k σ) * μ_x (k + 1) σ) =
      gibbsMean F.J g_ext (fun σ => μ_s (k + 1) σ * μ_x (k + 1) σ) -
        gibbsMean F.J g_ext (fun σ => μ_s k σ * μ_x k σ) := by
    intro k
    have hsub_k : P k ⊆ P (k + 1) := by rw [hP_succ]; exact Finset.subset_union_left
    have ht1 : gibbsMean F.J g_ext (fun σ => μ_x (k + 1) σ * μ_s k σ) =
        gibbsMean F.J g_ext (fun σ => spin (σ vx) * μ_s k σ) :=
      gibbsMean_condMeanSet_mul F g_ext (P (k + 1)) (fun τ => spin (τ vx)) (μ_s k)
        (fun τ σ h => condMeanSet_congr_on F g_ext (P k) _ fun v hv => h v (hsub_k hv))
    have ht2 : gibbsMean F.J g_ext (fun σ => μ_x k σ * μ_s k σ) =
        gibbsMean F.J g_ext (fun σ => spin (σ vx) * μ_s k σ) :=
      gibbsMean_condMeanSet_mul F g_ext (P k) (fun τ => spin (τ vx)) (μ_s k)
        (fun τ σ h => condMeanSet_congr_on F g_ext (P k) _ h)
    have hcomm1 : gibbsMean F.J g_ext (fun σ => μ_s k σ * μ_x (k + 1) σ) =
        gibbsMean F.J g_ext (fun σ => μ_x k σ * μ_s k σ) :=
      calc gibbsMean F.J g_ext (fun σ => μ_s k σ * μ_x (k + 1) σ)
          = gibbsMean F.J g_ext (fun σ => μ_x (k + 1) σ * μ_s k σ) :=
            congrArg (gibbsMean F.J g_ext) (funext fun _ => mul_comm _ _)
        _ = gibbsMean F.J g_ext (fun σ => spin (σ vx) * μ_s k σ) := ht1
        _ = gibbsMean F.J g_ext (fun σ => μ_x k σ * μ_s k σ) := ht2.symm
    have hlin : gibbsMean F.J g_ext (fun σ => (μ_s (k + 1) σ - μ_s k σ) * μ_x (k + 1) σ) =
        gibbsMean F.J g_ext (fun σ => μ_s (k + 1) σ * μ_x (k + 1) σ) -
          gibbsMean F.J g_ext (fun σ => μ_s k σ * μ_x (k + 1) σ) := by
      unfold gibbsMean
      rw [← sub_div, ← Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hlin, hcomm1]
    have hcomm2 : gibbsMean F.J g_ext (fun σ => μ_x k σ * μ_s k σ) =
        gibbsMean F.J g_ext (fun σ => μ_s k σ * μ_x k σ) :=
      congrArg (gibbsMean F.J g_ext) (funext fun _ => mul_comm _ _)
    rw [hcomm2]
  have htele : gibbsCov F.J g_ext (fun σ => spin (σ s)) (fun σ => spin (σ vx)) =
      ∑ k ∈ Finset.range K,
        gibbsMean F.J g_ext (fun σ => (μ_s (k + 1) σ - μ_s k σ) * μ_x (k + 1) σ) := by
    simp_rw [hstep_id]
    rw [Finset.sum_range_sub (fun k => gibbsMean F.J g_ext (fun σ => μ_s k σ * μ_x k σ)) K]
    rw [hcond_indep]
    have h0 : gibbsMean F.J g_ext (fun σ => μ_s 0 σ * μ_x 0 σ) =
        gibbsMean F.J g_ext (fun σ => spin (σ s)) * gibbsMean F.J g_ext (fun σ => spin (σ vx)) := by
      have hms0 : ∀ σ, μ_s 0 σ = gibbsMean F.J g_ext (fun τ => spin (τ s)) := fun σ => by
        dsimp [μ_s]; rw [hP_zero, condMeanSet_empty]
      have hmx0 : ∀ σ, μ_x 0 σ = gibbsMean F.J g_ext (fun τ => spin (τ vx)) := fun σ => by
        dsimp [μ_x]; rw [hP_zero, condMeanSet_empty]
      simp_rw [hms0, hmx0]
      unfold gibbsMean
      have hZ := (partitionFn_pos F.J g_ext).ne'
      rw [← Finset.sum_mul]
      change (partitionFn F.J g_ext * _) / partitionFn F.J g_ext = _
      exact mul_div_cancel_left₀ _ hZ
    unfold gibbsCov
    rw [h0]
  -- Pointwise bound `|μ_x (k + 1) σ| ≤ M_x` for `k < K`:
  have hμx_abs : ∀ k < K, ∀ σ : V → Bool, |μ_x (k + 1) σ| ≤ M_x := by
    intro k hk σ
    let S_loc : Finset V := Finset.univ.filter (fun v => ¬ p_loc v)
    have hsub_loc : P (k + 1) ⊆ S_loc := fun v hv =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdisj_loc v (hP_mono (Nat.succ_le_of_lt hk) hv)⟩
    dsimp [μ_x]
    rw [← condMeanSet_tower F g_ext hsub_loc (fun τ => spin (τ vx)) σ]
    have hall : ∀ τ : V → Bool,
        -M_x ≤ condMeanSet F g_ext S_loc (fun η => spin (η vx)) τ ∧
        condMeanSet F g_ext S_loc (fun η => spin (η vx)) τ ≤ M_x := by
      intro τ
      rw [← abs_le, condMeanSet_eq_gibbsMean_of_pred]
      exact hMx (fun w => τ w.1)
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · rw [← condMeanSet_const F g_ext (P (k + 1)) (-M_x) σ]
      exact condMeanSet_mono F g_ext (P (k + 1)) fun τ _ => (hall τ).1
    · rw [← condMeanSet_const F g_ext (P (k + 1)) M_x σ]
      exact condMeanSet_mono F g_ext (P (k + 1)) fun τ _ => (hall τ).2
  rw [htele, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk_lt : k < K := Finset.mem_range.mp hk
  have hterm : gibbsMean F.J g_ext (fun σ => (μ_s (k + 1) σ - μ_s k σ) * μ_x (k + 1) σ) ≤
      M_x * gibbsMean F.J g_ext (fun σ => |μ_s (k + 1) σ - μ_s k σ|) := by
    unfold gibbsMean
    rw [← mul_div_assoc, Finset.mul_sum]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun σ _ => ?_)
      (partitionFn_pos F.J g_ext).le
    have h1 : (μ_s (k + 1) σ - μ_s k σ) * μ_x (k + 1) σ ≤
        |μ_s (k + 1) σ - μ_s k σ| * M_x := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hμx_abs k hk_lt σ) (abs_nonneg _)
    calc weight F.J g_ext σ * ((μ_s (k + 1) σ - μ_s k σ) * μ_x (k + 1) σ)
        ≤ weight F.J g_ext σ * (|μ_s (k + 1) σ - μ_s k σ| * M_x) :=
          mul_le_mul_of_nonneg_left h1 (weight_pos F.J g_ext σ).le
      _ = M_x * (weight F.J g_ext σ * |μ_s (k + 1) σ - μ_s k σ|) := by ring
  refine hterm.trans (mul_le_mul_of_nonneg_left ?_ hMx_nn)
  dsimp [μ_s]
  rw [hP_succ k]
  exact condMeanSet_increment_l1_le_osc F g_ext (P k) (B_piece k) s

end AbstractMartingaleFKG

/-! ### 4.2. Greedy Surface Cover, Shell Set `shellSet`, and Bounded Iterated Defect -/

/-- Bounded `m`-step defect iteration (requiring `hstep` only for `j < m`). -/
theorem iterated_defect_le_m {ℓ₀ C₁ : ℝ} (hℓ₀ : 2 ≤ ℓ₀)
    (D Z : ℕ → ℝ) {m : ℕ}
    (hstep : ∀ j < m, D j ≤ ℓ₀ ^ (-(10 : ℝ)) * D (j + 1) + C₁ * Z j) :
    D 0 ≤ C₁ * ∑ j ∈ Finset.range m, ℓ₀ ^ (-(10 * (j : ℝ))) * Z j +
      ℓ₀ ^ (-(10 * (m : ℝ))) * D m := by
  have hℓ₀_pos : 0 < ℓ₀ := by linarith
  induction m with
  | zero => simp
  | succ k ih =>
    have ih_k := ih fun j hj => hstep j (Nat.lt_succ_of_lt hj)
    have hk_nn : 0 ≤ ℓ₀ ^ (-(10 * (k : ℝ))) := Real.rpow_nonneg hℓ₀_pos.le _
    have h1 := mul_le_mul_of_nonneg_left (hstep k (Nat.lt_succ_self k)) hk_nn
    have hexp : ℓ₀ ^ (-(10 * ((k + 1 : ℕ) : ℝ))) = ℓ₀ ^ (-(10 * (k : ℝ))) * ℓ₀ ^ (-(10 : ℝ)) := by
      rw [show -(10 * ((k + 1 : ℕ) : ℝ)) = -(10 * (k : ℝ)) + -(10 : ℝ) by push_cast; ring,
        Real.rpow_add hℓ₀_pos]
    rw [Finset.sum_range_succ, hexp]
    linarith

/-- Greedy `b`-separated cover of the cube surface `S_surf = closedCube z₀ r_rad \ openCube z₀ r_rad`
with at most `54 * ((r_rad + b) / b)^2` centers `y ∈ S_surf`. -/
theorem exists_surface_cover (z₀ : Site) {r_rad b : ℕ} (hb : 1 ≤ b) (h2b : 2 * b ≤ r_rad) :
    let S_surf := closedCube z₀ r_rad \ openCube z₀ r_rad
    ∃ Y_cov : Finset Site,
      Y_cov ⊆ S_surf ∧
      S_surf ⊆ Y_cov.biUnion (fun y => closedCube y b) ∧
      (Y_cov.card : ℝ) ≤ 54 * (((r_rad + b : ℕ) : ℝ) / (b : ℝ)) ^ 2 := by
  intro S_surf
  have hex_pack : ∀ S : Finset Site, S ⊆ S_surf →
      ∃ Y : Finset Site, Y ⊆ S ∧
        (∀ u ∈ S, ∃ y ∈ Y, supDist u y ≤ b) ∧
        (∀ y₁ ∈ Y, ∀ y₂ ∈ Y, y₁ ≠ y₂ → b < supDist y₁ y₂) := by
    intro S hS_sub
    induction S using Finset.induction_on with
    | empty => exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩
    | insert x T hx ih =>
      obtain ⟨Y, hYT, hcovT, hsepY⟩ := ih ((Finset.subset_insert x T).trans hS_sub)
      by_cases hex : ∃ y ∈ Y, supDist x y ≤ b
      · refine ⟨Y, hYT.trans (Finset.subset_insert x T), ?_, hsepY⟩
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | huT
        · exact hex
        · exact hcovT u huT
      · push Not at hex
        refine ⟨insert x Y, Finset.insert_subset_insert x hYT, ?_, ?_⟩
        · intro u hu
          rcases Finset.mem_insert.mp hu with rfl | huT
          · exact ⟨u, Finset.mem_insert_self u Y, by rw [supDist_self]; omega⟩
          · obtain ⟨y, hy, hdy⟩ := hcovT u huT
            exact ⟨y, Finset.mem_insert_of_mem hy, hdy⟩
        · intro y₁ hy₁ y₂ hy₂ hne
          rcases Finset.mem_insert.mp hy₁ with rfl | hy₁Y
          · rcases Finset.mem_insert.mp hy₂ with rfl | hy₂Y
            · exact absurd rfl hne
            · exact hex y₂ hy₂Y
          · rcases Finset.mem_insert.mp hy₂ with rfl | hy₂Y
            · rw [supDist_symm]; exact hex y₁ hy₁Y
            · exact hsepY y₁ hy₁Y y₂ hy₂Y hne
  obtain ⟨Y_cov, hY_sub, hY_cov, hY_sep⟩ := hex_pack S_surf (Finset.Subset.refl _)
  refine ⟨Y_cov, hY_sub, ?_, ?_⟩
  · intro u hu
    obtain ⟨y, hy, hdy⟩ := hY_cov u hu
    exact Finset.mem_biUnion.mpr ⟨y, hy, (mem_closedCube_iff_supDist y u b).mpr hdy⟩
  · -- Disjointness of `closedCube y (b / 2)` inside the thin annulus around `r_rad`:
    have hr_rad1 : 1 ≤ r_rad := by omega
    have hsurf_dist : ∀ y ∈ Y_cov, supDist y z₀ = r_rad := by
      intro y hy
      have hyS := hY_sub hy
      have h1 := (mem_closedCube_iff_supDist z₀ y r_rad).mp (Finset.mem_sdiff.mp hyS).1
      have h2 : ¬ supDist y z₀ < r_rad := fun hlt =>
        (Finset.mem_sdiff.mp hyS).2 ((mem_openCube_iff_supDist z₀ y hr_rad1).mpr hlt)
      omega
    have hdisj : (Y_cov : Set Site).PairwiseDisjoint (fun y => closedCube y (b / 2)) := by
      intro y₁ hy₁ y₂ hy₂ hne
      change Disjoint (closedCube y₁ (b / 2)) (closedCube y₂ (b / 2))
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      have hd1 := (mem_closedCube_iff_supDist y₁ w (b / 2)).mp hw₁
      have hd2 := (mem_closedCube_iff_supDist y₂ w (b / 2)).mp hw₂
      have htri := supDist_triangle y₁ w y₂
      rw [supDist_symm y₁ w] at htri
      have hgt := hY_sep y₁ hy₁ y₂ hy₂ hne
      omega
    let R_hi : ℕ := r_rad + b / 2
    let R_lo : ℕ := r_rad - b / 2 - 1
    have hR_lo_le : R_lo ≤ R_hi := by omega
    have hsub_ann : Y_cov.biUnion (fun y => closedCube y (b / 2)) ⊆
        closedCube z₀ R_hi \ closedCube z₀ R_lo := by
      intro w hw
      obtain ⟨y, hy, hwy⟩ := Finset.mem_biUnion.mp hw
      have hdy : supDist w y ≤ b / 2 := (mem_closedCube_iff_supDist y w (b / 2)).mp hwy
      have hyz : supDist y z₀ = r_rad := hsurf_dist y hy
      have ht1 := supDist_triangle w y z₀
      have ht2 := supDist_triangle y w z₀
      rw [supDist_symm y w] at ht2
      refine Finset.mem_sdiff.mpr ⟨(mem_closedCube_iff_supDist z₀ w R_hi).mpr (by omega), ?_⟩
      rw [mem_closedCube_iff_supDist]; omega
    have hcard_union : Y_cov.card * (2 * (b / 2) + 1) ^ 3 ≤
        (2 * R_hi + 1) ^ 3 - (2 * R_lo + 1) ^ 3 := by
      have h1 : (Y_cov.biUnion fun y => closedCube y (b / 2)).card =
          Y_cov.card * (2 * (b / 2) + 1) ^ 3 := by
        rw [Finset.card_biUnion hdisj]
        simp_rw [card_closedCube, Finset.sum_const, smul_eq_mul]
      have h2 : (closedCube z₀ R_hi \ closedCube z₀ R_lo).card =
          (2 * R_hi + 1) ^ 3 - (2 * R_lo + 1) ^ 3 := by
        rw [Finset.card_sdiff,
          Finset.inter_eq_left.mpr (AppA1Local261GProof.closedCube_mono z₀ hR_lo_le),
          card_closedCube, card_closedCube]
      rw [← h1, ← h2]
      exact Finset.card_le_card hsub_ann
    have hnat_ineq : Y_cov.card * b ^ 2 ≤ 54 * (r_rad + b) ^ 2 := by
      set D : ℕ := 2 * (b / 2) + 1
      have hD_ge_b : b ≤ D := by omega
      have hD_pos : 1 ≤ D := by omega
      set A : ℕ := 2 * R_hi + 1
      set B : ℕ := 2 * R_lo + 1
      have hB_le_A : B ≤ A := by omega
      have hAB_diff : A - B = 2 * D := by dsimp [A, B, D, R_hi, R_lo]; omega
      have hA_ub : A ≤ 3 * (r_rad + b) := by dsimp [A, R_hi]; omega
      have hdiff_cube : A ^ 3 - B ^ 3 ≤ 54 * (r_rad + b) ^ 2 * D := by
        zify [hB_le_A, show B ^ 3 ≤ A ^ 3 from Nat.pow_le_pow_left hB_le_A 3] at hAB_diff ⊢
        have hA_z : (A : ℤ) ≤ 3 * ((r_rad : ℤ) + (b : ℤ)) := by exact_mod_cast hA_ub
        have hB_z : (0 : ℤ) ≤ (B : ℤ) := Nat.cast_nonneg B
        have hBA_z : (B : ℤ) ≤ (A : ℤ) := Nat.cast_le.mpr hB_le_A
        have hfac : (A : ℤ) ^ 3 - (B : ℤ) ^ 3 =
            ((A : ℤ) - (B : ℤ)) * ((A : ℤ) ^ 2 + (A : ℤ) * (B : ℤ) + (B : ℤ) ^ 2) := by ring
        have hsq : (A : ℤ) ^ 2 + (A : ℤ) * (B : ℤ) + (B : ℤ) ^ 2 ≤ 3 * (A : ℤ) ^ 2 := by nlinarith
        have h3A : 3 * (A : ℤ) ^ 2 ≤ 27 * ((r_rad : ℤ) + (b : ℤ)) ^ 2 := by nlinarith
        have hD_z : (0 : ℤ) ≤ (D : ℤ) := Nat.cast_nonneg D
        rw [hfac, hAB_diff]
        nlinarith
      have hlhs_le : (Y_cov.card * b ^ 2) * D ≤ Y_cov.card * D ^ 3 := by
        have hb2 : b ^ 2 ≤ D ^ 2 := Nat.pow_le_pow_left hD_ge_b 2
        calc (Y_cov.card * b ^ 2) * D ≤ (Y_cov.card * D ^ 2) * D :=
              Nat.mul_le_mul_right D (Nat.mul_le_mul_left Y_cov.card hb2)
          _ = Y_cov.card * D ^ 3 := by ring
      have hmul_D : (Y_cov.card * b ^ 2) * D ≤ (54 * (r_rad + b) ^ 2) * D :=
        hlhs_le.trans (hcard_union.trans hdiff_cube)
      exact Nat.le_of_mul_le_mul_right hmul_D (by omega)
    have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos hb_pos)]
    have hcast : ((Y_cov.card * b ^ 2 : ℕ) : ℝ) ≤ ((54 * (r_rad + b) ^ 2 : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat_ineq
    push_cast at hcast ⊢
    linarith

/-- Annular shell `S_i = Q_{5 r + 10 r_sub}(z_i) \ Q_{5 r + 5 r_sub}(z_i)` around patch `i`. -/
def shellSet (r r_sub : ℕ) (z₀ : Site) : Finset Site :=
  closedCube z₀ (5 * r + 10 * r_sub) \ closedCube z₀ (5 * r + 5 * r_sub)

theorem shellSet_card_bounds {r r_sub K_sh : ℕ} (hr_sub1 : 1 ≤ r_sub) (hr_le : r ≤ K_sh * r_sub)
    (z₀ : Site) :
    1 ≤ (shellSet r r_sub z₀).card ∧
    ((shellSet r r_sub z₀).card : ℝ) ≤ (10 * (K_sh : ℝ) + 21) ^ 3 * (r_sub : ℝ) ^ 3 := by
  have hsub : closedCube z₀ (5 * r + 5 * r_sub) ⊆ closedCube z₀ (5 * r + 10 * r_sub) :=
    AppA1Local261GProof.closedCube_mono z₀ (by omega)
  have hcard : (shellSet r r_sub z₀).card =
      (2 * (5 * r + 10 * r_sub) + 1) ^ 3 - (2 * (5 * r + 5 * r_sub) + 1) ^ 3 := by
    unfold shellSet
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, card_closedCube, card_closedCube]
  refine ⟨?_, ?_⟩
  · rw [hcard]
    have hlt : 2 * (5 * r + 5 * r_sub) + 1 < 2 * (5 * r + 10 * r_sub) + 1 := by omega
    have hpow_lt : (2 * (5 * r + 5 * r_sub) + 1) ^ 3 < (2 * (5 * r + 10 * r_sub) + 1) ^ 3 :=
      Nat.pow_lt_pow_left hlt (by decide)
    omega
  · have hub_nat : (shellSet r r_sub z₀).card ≤ (2 * (5 * r + 10 * r_sub) + 1) ^ 3 := by
      rw [hcard]; exact Nat.sub_le _ _
    have hside : (2 * (5 * r + 10 * r_sub) + 1 : ℕ) ≤ (10 * K_sh + 21) * r_sub := by
      have : 5 * r ≤ 5 * K_sh * r_sub := by nlinarith
      nlinarith
    have hpow : ((2 * (5 * r + 10 * r_sub) + 1) ^ 3 : ℕ) ≤ ((10 * K_sh + 21) * r_sub) ^ 3 :=
      Nat.pow_le_pow_left hside 3
    have hcast : ((shellSet r r_sub z₀).card : ℝ) ≤ (((10 * K_sh + 21) * r_sub : ℕ) : ℝ) ^ 3 := by
      exact_mod_cast hub_nat.trans hpow
    calc ((shellSet r r_sub z₀).card : ℝ)
        ≤ (((10 * K_sh + 21) * r_sub : ℕ) : ℝ) ^ 3 := hcast
      _ = (10 * (K_sh : ℝ) + 21) ^ 3 * (r_sub : ℝ) ^ 3 := by push_cast; ring

theorem closedCube_subset_shellSet {r r_sub : ℕ} (hr_sub1 : 1 ≤ r_sub) {z₀ y : Site}
    (hy : supDist y z₀ = 5 * r + 7 * r_sub) {s : ℕ} (hs : s ≤ r_sub) :
    closedCube y s ⊆ shellSet r r_sub z₀ := by
  intro w hw
  have hwy : supDist w y ≤ s := (mem_closedCube_iff_supDist y w s).mp hw
  have ht1 := supDist_triangle w y z₀
  have ht2 := supDist_triangle y w z₀
  rw [supDist_symm y w] at ht2
  unfold shellSet
  refine Finset.mem_sdiff.mpr ⟨(mem_closedCube_iff_supDist z₀ w _).mpr (by omega), ?_⟩
  rw [mem_closedCube_iff_supDist]; omega

end LemmaB11Shell

end AppBTiltPropB7

end IsingOrderedGap
