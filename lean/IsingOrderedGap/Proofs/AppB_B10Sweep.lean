-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppB_B10Tilt
public import IsingOrderedGap.Proofs.AppB_B10Volume

@[expose] public section

open Filter Topology Finset
open scoped BigOperators Classical

namespace IsingOrderedGap.AppBB10

/-! Losses and chronological clock events for a selected set of bands.
The estimates concern the ordinary, untilted distribution of histories. -/

structure BandReadings (ι : Type) where
  before : ι → ℝ
  inner : ι → ℝ
  outer : ι → ℝ
  after : ι → ℝ
  finalPair : ι → ℝ

namespace BandReadings
variable {ι : Type} [Fintype ι] (r : BandReadings ι)

noncomputable def triple (j : ι) : ℝ := r.before j + r.inner j + r.outer j

noncomputable def lost (M : ℝ) (A : Finset ι) : Finset ι :=
  A.filter fun j => M < r.before j ∨ M < r.inner j ∨ M < r.outer j

noncomputable def fire (M δ : ℝ) (A : Finset ι) : Finset ι :=
  A.filter fun j => r.before j ≤ M ∧ δ ≤ r.after j

noncomputable def good (M δ : ℝ) : Finset ι :=
  Finset.univ.filter fun j => r.inner j ≤ M ∧ r.outer j ≤ M ∧ r.finalPair j < δ

lemma cover [DecidableEq ι] (A : Finset ι) (M δ : ℝ)
    (h : ∀ j ∈ A, r.finalPair j ≤ r.after j) :
    A ⊆ r.lost M A ∪ r.fire M δ A ∪ r.good M δ := by
  intro j hj
  by_cases hl : j ∈ r.lost M A
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ hl)
  have hgood : r.before j ≤ M ∧ r.inner j ≤ M ∧ r.outer j ≤ M := by
    simpa only [lost, Finset.mem_filter, hj, true_and, not_or, not_lt] using hl
  obtain ⟨h₀,h₁,h₂⟩ := hgood
  by_cases ht : δ ≤ r.after j
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj,h₀,ht⟩))
  exact Finset.mem_union_right _ (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,h₁,h₂,(h j hj).trans_lt (lt_of_not_ge ht)⟩)

lemma many_lost (A : Finset ι) {M U : ℝ} (hU : 0 < U) (hM : 32 * U ≤ M)
    (hA : Fintype.card ι ≤ 8 * A.card)
    (hn : ∀ j ∈ A, 0 ≤ r.before j ∧ 0 ≤ r.inner j ∧ 0 ≤ r.outer j)
    (hl : A.card < 4 * (r.lost M A).card) :
    U * (Fintype.card ι : ℝ) < ∑ j ∈ A, r.triple j := by
  have hcount : (Fintype.card ι : ℝ) < 32 * ((r.lost M A).card : ℝ) := by
    exact_mod_cast (by omega : Fintype.card ι < 32 * (r.lost M A).card)
  calc
    _ < U * (32 * ((r.lost M A).card : ℝ)) := mul_lt_mul_of_pos_left hcount hU
    _ = ((r.lost M A).card : ℝ) * (32 * U) := by ring
    _ ≤ ((r.lost M A).card : ℝ) * M := mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg _)
    _ = ∑ _j ∈ r.lost M A, M := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ r.lost M A, r.triple j := by
      refine Finset.sum_le_sum fun j hj => ?_
      obtain ⟨ha,hm⟩ := Finset.mem_filter.mp hj
      obtain ⟨h₀,h₁,h₂⟩ := hn j ha
      unfold triple
      rcases hm with hm | hm | hm <;> linarith
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by
      intro j hj _
      obtain ⟨h₀,h₁,h₂⟩ := hn j hj
      exact add_nonneg (add_nonneg h₀ h₁) h₂)

end BandReadings

variable {ω ι : Type} [DecidableEq ι]

/-- The event with the central loss still small can be bounded using
the conditional first moment of the post-clock test. -/
lemma clock_markov (s : Finset ω) (p : ω → ℝ) (r : ω → BandReadings ι)
    (A S : Finset ι) (j : ι) (M δ t : ℝ) (hδ : 0 < δ)
    (hp : ∀ a ∈ s, 0 ≤ p a)
    (ht : ∀ a ∈ s, 0 ≤ (r a).after j)
    (hmean : (∑ a ∈ s, if S ⊆ (r a).fire M δ A ∧ (r a).before j ≤ M
      then p a * (r a).after j else 0) ≤
       δ * Real.exp (-t) * (∑ a ∈ s, if S ⊆ (r a).fire M δ A then p a else 0)) :
    (∑ a ∈ s, if S ⊆ (r a).fire M δ A ∧ j ∈ (r a).fire M δ A then p a else 0) ≤
      Real.exp (-t) * (∑ a ∈ s, if S ⊆ (r a).fire M δ A then p a else 0) := by
  apply le_of_mul_le_mul_left _ hδ
  rw [← mul_assoc, Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum ?_) hmean
  intro a ha
  by_cases h : S ⊆ (r a).fire M δ A ∧ j ∈ (r a).fire M δ A
  · obtain ⟨_,hpre,hpost⟩ := Finset.mem_filter.mp h.2
    rw [ite_eq_left h, ite_eq_left ⟨h.1,hpre⟩, mul_comm]
    exact mul_le_mul_of_nonneg_left hpost (hp a ha)
  · rw [ite_eq_right h, mul_zero]
    split_ifs
    · exact mul_nonneg (hp a ha) (ht a ha)
    · exact le_rfl

end IsingOrderedGap.AppBB10
