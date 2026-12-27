-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B4Components

@[expose] public section

open scoped Classical

namespace IsingOrderedGap.AppAB4

/-! Finite averages in the cut and joining argument of Hot, Proposition 7.4.
The first pair of marks may have a joint law. Only discarded marks need
normalization in the two cut comparisons. -/

variable {V : Type} [Fintype V]

private lemma pair_weight_sum {μ ν : V → ℝ}
    (hμ : ∑ x, μ x = 1) (hν : ∑ y, ν y = 1) :
    ∑ x, ∑ y, μ x * ν y = 1 := by
  simp_rw [← Finset.mul_sum, hν, mul_one, hμ]

private lemma four_sum_factor (ρ : V → V → ℝ) (σ τ : V → ℝ)
    (k : ℝ) (p q : V → V → ℝ) :
    (∑ x, ∑ y, ∑ a, ∑ b, ρ x y * σ a * τ b * (k * (p x y * q a b))) =
      k * ((∑ x, ∑ y, ρ x y * p x y) * (∑ a, ∑ b, σ a * τ b * q a b)) := by
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

private lemma four_sum_le {ρ : V → V → ℝ} {σ τ : V → ℝ}
    (hρ : ∀ x y, 0 ≤ ρ x y) (hσ : ∀ a, 0 ≤ σ a) (hτ : ∀ b, 0 ≤ τ b)
    (f g : V → V → V → V → ℝ)
    (h : ∀ x y a b, ρ x y * σ a * τ b ≠ 0 → f x y a b ≤ g x y a b) :
    (∑ x, ∑ y, ∑ a, ∑ b, ρ x y * σ a * τ b * f x y a b) ≤
      ∑ x, ∑ y, ∑ a, ∑ b, ρ x y * σ a * τ b * g x y a b := by
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
    Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  by_cases hz : ρ x y * σ a * τ b = 0
  · simp [hz]
  exact mul_le_mul_of_nonneg_left (h x y a b hz)
    (mul_nonneg (mul_nonneg (hρ x y) (hσ a)) (hτ b))

/-- Average the fixed-endpoint joining bound over four independently sampled tips.
Window restrictions can be included in the two functions being averaged. -/
lemma average_four_tips {μ₁ μ₂ ν₁ ν₂ : V → ℝ} {pushI pushO : V → V → ℝ}
    {e m J : ℝ}
    (hμ₁ : ∀ u, 0 ≤ μ₁ u) (hμ₂ : ∀ v, 0 ≤ μ₂ v)
    (hν₁ : ∀ a, 0 ≤ ν₁ a) (hν₂ : ∀ b, 0 ≤ ν₂ b)
    (sμ₁ : ∑ u, μ₁ u = 1) (sμ₂ : ∑ v, μ₂ v = 1)
    (sν₁ : ∑ a, ν₁ a = 1) (sν₂ : ∑ b, ν₂ b = 1)
    (h : ∀ u v a b, μ₁ u * μ₂ v * ν₁ a * ν₂ b ≠ 0 →
      e / m ^ 2 * pushI u v * pushO a b ≤ J) :
    e / m ^ 2 * (∑ u, ∑ v, μ₁ u * μ₂ v * pushI u v) *
      (∑ a, ∑ b, ν₁ a * ν₂ b * pushO a b) ≤ J := by
  have hμ : ∀ u v, 0 ≤ μ₁ u * μ₂ v := fun u v => mul_nonneg (hμ₁ u) (hμ₂ v)
  have hs := four_sum_le hμ hν₁ hν₂ (fun u v a b => e / m ^ 2 * (pushI u v * pushO a b))
    (fun _ _ _ _ => J) (fun u v a b hw => by
      rw [← mul_assoc]
      exact h u v a b hw)
  have hconst := four_sum_factor (fun u v => μ₁ u * μ₂ v) ν₁ ν₂ J
    (fun _ _ => 1) (fun _ _ => 1)
  simp only [mul_one, pair_weight_sum sμ₁ sμ₂, pair_weight_sum sν₁ sν₂] at hconst
  rw [four_sum_factor, hconst] at hs
  rw [mul_assoc]
  exact hs

private lemma cut_scale {I O A m c d e p q : ℝ}
    (hI : 0 < I) (hO : 0 < O) (hA : 0 < A) (hm : 0 < m)
    (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (hi : I / 2 ≤ c * (A / m) ^ 2 * p) (ho : O / 2 ≤ d * q) :
    e / (4 * c * d) * (I * O) / A ^ 2 ≤ e / m ^ 2 * (p * q) := by
  have hprod := mul_le_mul hi ho (by positivity) ((by positivity : 0 ≤ I / 2).trans hi)
  calc
    _ = e / (c * d * A ^ 2) * (I / 2 * (O / 2)) := by
      field_simp
      norm_num
    _ ≤ e / (c * d * A ^ 2) * (c * (A / m) ^ 2 * p * (d * q)) :=
      mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = _ := by field_simp

/-- Integrate the two cuts and then join at the retained marks (Hot, lines 2655–2694).
The regular masses may include signed truncation corrections. The half-mass bounds
supply the signs needed when multiplying the two integrated comparisons. -/
lemma integrate_cut_inequalities
    {π₁ π₂ ν₁ ν₂ α₁ α₂ : V → ℝ} {η : V → V → ℝ}
    {I O A m c d e : ℝ} {iMass oMass : V → V → V → V → ℝ}
    {iTip oTip : V → V → ℝ} {J : V → V → V → V → ℝ}
    (hweights : ∀ v, 0 ≤ π₁ v ∧ 0 ≤ π₂ v ∧ 0 ≤ ν₁ v ∧ 0 ≤ ν₂ v ∧
      0 ≤ α₁ v ∧ 0 ≤ α₂ v)
    (hη : ∀ x y, 0 ≤ η x y)
    (sν₁ : ∑ u, ν₁ u = 1) (sν₂ : ∑ w, ν₂ w = 1) (sη : ∑ x, ∑ y, η x y = 1)
    (hI : 0 < I) (hO : 0 < O) (hA : 0 < A) (hm : 0 < m)
    (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (hiMass : I / 2 ≤ ∑ x, ∑ y, ∑ u, ∑ w, π₁ x * π₂ y * ν₁ u * ν₂ w * iMass x y u w)
    (hoMass : O / 2 ≤ ∑ x, ∑ y, ∑ a, ∑ b, η x y * α₁ a * α₂ b * oMass x y a b)
    (hiCut : ∀ x y u w, π₁ x * π₂ y * ν₁ u * ν₂ w ≠ 0 →
      iMass x y u w ≤ c * (A / m) ^ 2 * iTip x y)
    (hoCut : ∀ x y a b, η x y * α₁ a * α₂ b ≠ 0 →
      oMass x y a b ≤ d * oTip a b)
    (hJoin : ∀ x y a b, π₁ x * π₂ y * α₁ a * α₂ b ≠ 0 →
      e / m ^ 2 * (iTip x y * oTip a b) ≤ J x y a b) :
    e / (4 * c * d) * (I * O) / A ^ 2 ≤
      ∑ x, ∑ y, ∑ a, ∑ b, π₁ x * π₂ y * α₁ a * α₂ b * J x y a b := by
  have hπ : ∀ x y, 0 ≤ π₁ x * π₂ y :=
    fun x y => mul_nonneg (hweights x).1 (hweights y).2.1
  have hν₁ : ∀ u, 0 ≤ ν₁ u := fun u => (hweights u).2.2.1
  have hν₂ : ∀ w, 0 ≤ ν₂ w := fun w => (hweights w).2.2.2.1
  have hα₁ : ∀ a, 0 ≤ α₁ a := fun a => (hweights a).2.2.2.2.1
  have hα₂ : ∀ b, 0 ≤ α₂ b := fun b => (hweights b).2.2.2.2.2
  have hi : I / 2 ≤ c * (A / m) ^ 2 * (∑ x, ∑ y, π₁ x * π₂ y * iTip x y) := by
    refine hiMass.trans ((four_sum_le hπ hν₁ hν₂ iMass
      (fun x y _ _ => c * (A / m) ^ 2 * iTip x y) hiCut).trans_eq ?_)
    simpa only [mul_one, pair_weight_sum sν₁ sν₂] using
      four_sum_factor (fun x y => π₁ x * π₂ y) ν₁ ν₂ (c * (A / m) ^ 2) iTip (fun _ _ => 1)
  have ho : O / 2 ≤ d * (∑ a, ∑ b, α₁ a * α₂ b * oTip a b) := by
    refine hoMass.trans ((four_sum_le hη hα₁ hα₂ oMass
      (fun _ _ a b => d * oTip a b) hoCut).trans_eq ?_)
    simpa only [mul_one, one_mul, sη] using
      four_sum_factor η α₁ α₂ d (fun _ _ => 1) oTip
  refine (cut_scale hI hO hA hm hc hd he hi ho).trans ?_
  rw [← four_sum_factor]
  exact four_sum_le hπ hα₁ hα₂ _ J hJoin

end IsingOrderedGap.AppAB4
