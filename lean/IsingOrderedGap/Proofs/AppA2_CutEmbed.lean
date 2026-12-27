-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Earlier material and modification notices are listed in NOTICE.
module

public import IsingOrderedGap.Proofs.AppA2_CutLimit
public import IsingOrderedGap.Proofs.AppA2_ChiTools

/-! # Finite ghost graph rewrites for the cut in Proposition A.14 -/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace IsingOrderedGap.AppA2OrderPropA14

noncomputable def cutEmb (n : ℕ) : Site → Option (Option (cube n)) :=
  fun x => if hx : x ∈ cube n then some (some ⟨x, hx⟩) else none

noncomputable def cutMark (n : ℕ) (Q : Finset Site) : Option (cube n) → ℝ :=
  embeddedUniform (cutEmb n) Q

/-- Every vertex carrying nonzero mark is the lift of a site in `Q`. -/
theorem cutMark_support {n : ℕ} {Q : Finset Site} {v : Option (cube n)}
    (hv : cutMark n Q v ≠ 0) :
    ∃ x ∈ Q, ∃ hx : x ∈ cube n, v = some ⟨x, hx⟩ := by
  by_contra h
  apply hv
  unfold cutMark embeddedUniform embeddedWeight
  refine Finset.sum_eq_zero fun x hx => ?_
  apply if_neg
  intro he
  by_cases hxn : x ∈ cube n
  · rw [cutEmb, dif_pos hxn] at he
    exact h ⟨x, hx, hxn, (Option.some.inj he).symm⟩
  · rw [cutEmb, dif_neg hxn] at he
    cases he

/-- Transfer a weighted vertex sum to a site sum using agreement on the lifts.
The site function is defined on all of `Site`, so the sum needs no dependent binder. -/
theorem cutMark_sum {n : ℕ} {Q : Finset Site} (hQ : Q ⊆ cube n)
    (g : Option (cube n) → ℝ) (g' : Site → ℝ)
    (hg : ∀ (x : Site) (hx : x ∈ Q), g (some ⟨x, hQ hx⟩) = g' x) :
    (∑ v : Option (cube n), cutMark n Q v * g v) =
      ∑ x ∈ Q, uniformWeight Q x * g' x := by
  unfold cutMark embeddedUniform embeddedWeight
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => ?_
  have he : cutEmb n x = some (some ⟨x, hQ hx⟩) := by
    rw [cutEmb, dif_pos (hQ hx)]
  rw [Finset.sum_eq_single_of_mem
    (some ⟨x, hQ hx⟩ : Option (cube n)) (Finset.mem_univ _)]
  · rw [if_pos he, hg x hx]
  · intro v _ hv
    have hne : cutEmb n x ≠ some v :=
      fun he' => hv (Option.some.inj (he'.symm.trans he))
    rw [if_neg hne, zero_mul]

/-- Pairing a uniform mark with the ghost gives the averaged plus-box magnetization. -/
theorem cutMark_ghost {β : ℝ} (hβ : 0 ≤ β) {n : ℕ}
    {A : Finset Site} (hA : A ⊆ cube n) :
    (plusBoxGhostGraph β hβ (cube n)).pairMeasure
        (cutMark n A) (fun v => if v = none then 1 else 0) =
      ∑ x ∈ A, uniformWeight A x *
        plusBoxExpect β (cube n) (fun τ => spin (τ x)) := by
  obtain ⟨_, hp₁, _, _⟩ := plusBoxGhostGraph_properties β hβ (cube n)
  simp only [FiniteGraph.pairMeasure, mul_ite_zero, mul_one, ite_zero_mul,
    Fintype.sum_ite_eq']
  apply cutMark_sum hA
  intro x hx
  exact hp₁ ⟨x, hA hx⟩

/-- The self-pairing of a uniform mark is its plus-box second moment. -/
theorem cutMark_second {β : ℝ} (hβ : 0 ≤ β) {n : ℕ}
    {A : Finset Site} (hA : A ⊆ cube n) :
    (plusBoxGhostGraph β hβ (cube n)).pairMeasure (cutMark n A) (cutMark n A) =
      ∑ x ∈ A, ∑ y ∈ A, uniformWeight A x * uniformWeight A y *
        plusBoxExpect β (cube n) (fun τ => spin (τ x) * spin (τ y)) := by
  obtain ⟨_, _, hp₂, _⟩ := plusBoxGhostGraph_properties β hβ (cube n)
  unfold FiniteGraph.pairMeasure
  simp_rw [mul_assoc, ← Finset.mul_sum]
  apply cutMark_sum hA
  intro x hx
  apply cutMark_sum hA
  intro y hy
  exact hp₂ ⟨x, hA hx⟩ ⟨y, hA hy⟩

/-- In the product of the two lifted observables, the two ghost factors
coming from the second observable cancel. -/
private theorem cut_cov_lift {β : ℝ} (hβ : 0 ≤ β) {n : ℕ}
    (x y z : cube n) :
    (plusBoxGhostGraph β hβ (cube n)).cov
        (fun σ => spin (σ (some x)) * spin (σ none))
        (fun σ => spin (σ (some y)) * spin (σ (some z))) =
      cutBoxCov β n x.1 y.1 z.1 := by
  obtain ⟨hE, hp₁, hp₂, _⟩ := plusBoxGhostGraph_properties β hβ (cube n)
  have hcancel (a b c : Bool) :
      (spin a * spin c) * (spin b * spin c) = spin a * spin b := by
    rw [mul_mul_mul_comm, spin_mul_self, mul_one]
  have h₃ :
      (plusBoxGhostGraph β hβ (cube n)).expect
        (fun σ => (spin (σ (some x)) * spin (σ none)) *
          (spin (σ (some y)) * spin (σ (some z)))) =
        plusBoxExpect β (cube n)
          (fun τ => spin (τ x.1) * (spin (τ y.1) * spin (τ z.1))) := by
    unfold plusBoxExpect boxExpect
    rw [← hE]
    congr 1
    funext σ
    simp only [extend, x.2, y.2, z.2, ↓reduceDIte, spin_beq, hcancel]
  exact congrArg₂ (· - ·) h₃ (congrArg₂ (· * ·) (hp₁ x) (hp₂ y z))

/-- Transfer the three marked ghost-graph covariance sums to the finite-box
three-spin covariance used in `cutGridSum`. -/
theorem cutMark_cov {β : ℝ} (hβ : 0 ≤ β) {n : ℕ}
    {A B C : Finset Site}
    (hA : A ⊆ cube n) (hB : B ⊆ cube n) (hC : C ⊆ cube n) :
    (∑ x : Option (cube n), ∑ y : Option (cube n), ∑ z : Option (cube n),
      cutMark n A x * cutMark n B y * cutMark n C z *
        (plusBoxGhostGraph β hβ (cube n)).cov
          (fun σ => spin (σ x) * spin (σ none))
          (fun σ => spin (σ y) * spin (σ z))) =
      ∑ x ∈ A, ∑ y ∈ B, ∑ z ∈ C,
        uniformWeight A x * uniformWeight B y * uniformWeight C z *
          cutBoxCov β n x y z := by
  simp_rw [mul_assoc, ← Finset.mul_sum]
  apply cutMark_sum hA
  intro x hx
  apply cutMark_sum hB
  intro y hy
  apply cutMark_sum hC
  intro z hz
  exact cut_cov_lift hβ ⟨x, hA hx⟩ ⟨y, hB hy⟩ ⟨z, hC hz⟩

end IsingOrderedGap.AppA2OrderPropA14
