-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B4Components
public import IsingOrderedGap.Proofs.AppA_LossMatrix

@[expose] public section

open scoped Classical
open Finset

namespace IsingOrderedGap.AppAB4

/-! The two source factors in Lemma C.2. After averaging the first spin, its
conditional mean only sees exterior spins coupled to the first neighborhood.
Thus it stays fixed when we average over the second neighborhood. -/

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Mean at a free vertex with the spins of σ fixed on D. -/
private noncomputable def sourceMean (J : FiniteGraph V) {D : Finset V} {k : V}
    (hk : k ∉ D) (σ : V → Bool) : ℝ :=
  spinMean (fun x y : {v : V // v ∉ D} => J.J x.val y.val)
    (inducedField (fun v => v ∉ D) J.J 0 (fun q => σ q.val)) ⟨k, hk⟩

private lemma abs_sourceMean_le (J : FiniteGraph V) {D : Finset V} {k : V}
    (hk : k ∉ D) (σ : V → Bool) :
    |sourceMean J hk σ| ≤ J.condMeanOnConst D true (fun ξ => spin (ξ k)) := by
  have h := AppAFull.abs_condMean_le_condMeanOnConst_true J D
    (fun v => if v = k then 1 else 0)
    (fun _ => by split <;> norm_num)
    (fun v hv => ite_eq_right (fun he : v = k => hk (he ▸ hv)))
    (fun v => σ v.val)
  have hspin (ξ : {v : V // v ∉ D} → Bool) :
      (∑ v : {v : V // v ∉ D}, (if v.val = k then (1 : ℝ) else 0) * spin (ξ v)) =
        spin (ξ ⟨k, hk⟩) := by
    rw [sum_eq_single (⟨k, hk⟩ : {v : V // v ∉ D})]
    · simp
    · intro v _ hv
      rw [ite_eq_right (show v.val ≠ k from fun e => hv (Subtype.ext e)), zero_mul]
    · exact fun h => (h (mem_univ _)).elim
  simp only [hspin] at h
  simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte] at h
  exact h

private lemma sourceMean_congr (J : FiniteGraph V) {D : Finset V} {k : V}
    (hk : k ∉ D) {σ σ' : V → Bool}
    (h : ∀ x, x ∉ D → ∀ y ∈ D, J.J x y ≠ 0 → σ y = σ' y) :
    sourceMean J hk σ = sourceMean J hk σ' := by
  unfold sourceMean
  congr 1
  funext x
  unfold inducedField
  refine congrArg (_ + ·) (sum_congr rfl fun y _ => ?_)
  by_cases hxy : J.J x.val y.val = 0
  · rw [hxy, zero_mul, zero_mul]
  · simp only [h x.val x.property y.val (not_not.mp y.property) hxy]

/-- An exterior observable can be kept fixed when replacing a source spin
by its conditional mean. -/
private lemma sum_weight_spin_mul (J : FiniteGraph V) {D : Finset V} {k : V}
    (hk : k ∉ D) (f : (V → Bool) → ℝ)
    (hf : ∀ σ σ', (∀ v ∈ D, σ v = σ' v) → f σ = f σ') :
    (∑ σ, weight J.J 0 σ * (spin (σ k) * f σ)) =
      ∑ σ, weight J.J 0 σ * (sourceMean J hk σ * f σ) := by
  let p (v : V) := v ∉ D
  let K := fun x y : {v // p v} => J.J x.val y.val
  let F := fun ξ : {v // p v} → Bool => spin (ξ ⟨k, hk⟩)
  let G := fun η : {v // ¬ p v} → Bool =>
    f (fun v => if h : p v then true else η ⟨v, h⟩)
  let m := fun η => gibbsMean K (inducedField p J.J 0 η) F
  have hG (σ : V → Bool) : G (fun v => σ v.val) = f σ :=
    hf _ _ fun v hv => dite_eq_right (show ¬ p v from not_not.mpr hv)
  have h₁ := sum_weight_split p J.J J.symm 0 F G
  have h₂ := sum_weight_split p J.J J.symm 0 (fun _ => 1) (fun η => m η * G η)
  simp only [hG, one_mul, mul_one] at h₁ h₂
  refine h₁.trans (Eq.trans ?_ h₂.symm)
  refine sum_congr rfl fun η _ => ?_
  rw [mul_comm (m η), mul_assoc (G η)]
  refine congrArg (outerWeight p J.J 0 η * ·) (congrArg (G η * ·) ?_)
  exact (div_mul_cancel₀ _ (partitionFn_pos K (inducedField p J.J 0 η)).ne').symm

/-- Two separated source spins against a signed exterior observable, in
unnormalized Gibbs weights. -/
theorem sum_weight_spin_pair_le_pins (J : FiniteGraph V) (k l : V) (N O : Finset V)
    (hk : k ∈ N) (hl : l ∈ O) (hd : Disjoint N O)
    (hzero : ∀ x ∈ N, ∀ y ∈ O, J.J x y = 0)
    (f : (V → Bool) → ℝ) {P : ℝ} (hbound : ∀ σ, |f σ| ≤ P)
    (hloc : ∀ σ σ', (∀ v, v ∉ N ∪ O → σ v = σ' v) → f σ = f σ') :
    (∑ σ, weight J.J 0 σ * (spin (σ k) * spin (σ l)) * f σ) ≤
      partitionFn J.J 0 * (P * J.condMeanOnConst (univ \ N) true (fun σ => spin (σ k)) *
        J.condMeanOnConst (univ \ O) true (fun σ => spin (σ l))) := by
  have hk' : k ∉ univ \ N := by simp [hk]
  have hl' : l ∉ univ \ O := by simp [hl]
  have h₁ := sum_weight_spin_mul J hk' (fun σ => spin (σ l) * f σ) (by
    intro σ σ' he
    have he_l := he l (mem_sdiff.mpr ⟨mem_univ _, disjoint_right.mp hd hl⟩)
    have he_f := hloc σ σ' fun v hv =>
      he v (mem_sdiff.mpr ⟨mem_univ _, fun h => hv (mem_union_left _ h)⟩)
    rw [he_l, he_f])
  have h₂ := sum_weight_spin_mul J hl' (fun σ => sourceMean J hk' σ * f σ) (by
    intro σ σ' he
    have he_k : sourceMean J hk' σ = sourceMean J hk' σ' := by
      refine sourceMean_congr J hk' fun x hx y _ hxy => ?_
      have hxN : x ∈ N := by simpa using hx
      exact he y (mem_sdiff.mpr ⟨mem_univ _, fun hy => hxy (hzero x hxN y hy)⟩)
    have he_f := hloc σ σ' fun v hv =>
      he v (mem_sdiff.mpr ⟨mem_univ _, fun h => hv (mem_union_right _ h)⟩)
    rw [he_k, he_f])
  calc
    _ = ∑ σ, weight J.J 0 σ * (sourceMean J hk' σ * (spin (σ l) * f σ)) := by
      simpa only [mul_assoc] using h₁
    _ = ∑ σ, weight J.J 0 σ * (sourceMean J hl' σ * (sourceMean J hk' σ * f σ)) := by
      refine Eq.trans (sum_congr rfl fun σ _ => ?_) h₂
      rw [mul_left_comm (sourceMean J hk' σ)]
    _ ≤ _ := by
      rw [partitionFn, sum_mul]
      refine sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left ?_ (weight_pos _ _ σ).le
      have hP := (abs_nonneg _).trans (hbound σ)
      have hN := abs_sourceMean_le J hk' σ
      have hO := abs_sourceMean_le J hl' σ
      refine (le_abs_self _).trans ?_
      rw [mul_comm (sourceMean J hl' σ), mul_comm (sourceMean J hk' σ), abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (hbound σ) hN (abs_nonneg _) hP) hO (abs_nonneg _)
        (mul_nonneg hP ((abs_nonneg _).trans hN))

/-- Lemma C.2 for a pair of sources. Only the first configuration must
enter the observable through spins outside the two neighborhoods. -/
theorem two_copy_spin_pair_le_pins (J : FiniteGraph V) (k l : V) (N O : Finset V)
    (hk : k ∈ N) (hl : l ∈ O) (hd : Disjoint N O)
    (hzero : ∀ x ∈ N, ∀ y ∈ O, J.J x y = 0)
    (g : (V → Bool) → (V → Bool) → ℝ) {P : ℝ} (hbound : ∀ σ τ, |g σ τ| ≤ P)
    (hloc : ∀ σ σ' τ, (∀ v, v ∉ N ∪ O → σ v = σ' v) → g σ τ = g σ' τ) :
    (∑ σ, ∑ τ, weight J.J 0 σ * weight J.J 0 τ *
      (spin (σ k) * spin (σ l)) * g σ τ) / partitionFn J.J 0 ^ 2 ≤
      P * J.condMeanOnConst (univ \ N) true (fun σ => spin (σ k)) *
        J.condMeanOnConst (univ \ O) true (fun σ => spin (σ l)) := by
  rw [div_le_iff₀ (pow_pos (partitionFn_pos _ _) 2), sum_comm, mul_comm _ (_ ^ 2),
    sq, mul_assoc (partitionFn J.J 0), partitionFn, sum_mul]
  refine sum_le_sum fun τ _ => ?_
  have h := sum_weight_spin_pair_le_pins J k l N O hk hl hd hzero (fun σ => g σ τ)
    (fun σ => hbound σ τ) (fun σ σ' => hloc σ σ' τ)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h (weight_pos J.J 0 τ).le)
  rw [mul_sum]
  exact sum_congr rfl fun σ _ => by ring

end IsingOrderedGap.AppAB4
