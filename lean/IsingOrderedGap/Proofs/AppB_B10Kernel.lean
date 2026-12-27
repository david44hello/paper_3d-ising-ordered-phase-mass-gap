-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppB_CapacityChain
public import IsingOrderedGap.Proofs.AppB_B10Vacancy
public import IsingOrderedGap.Proofs.AppB_B10Path

@[expose] public section

open scoped Classical

namespace IsingOrderedGap.AppBB10

/-! One band of the exposure process in LowTemp v4, Lemma 3.15.
The state records all surviving vertices. An unselected band has no clocks. -/

variable {V : Type} [Fintype V] [DecidableEq V]
    {W : Finset V → V → V → Finset V → ℝ}
    {Ψ : V → V → Finset V → ℝ} {Z : Finset V → ℝ}

/-- Transition from S to T after exposing the sites of E for time 1 / t. -/
noncomputable def bandKernel (W : Finset V → V → V → Finset V → ℝ)
    (E : Finset V) (t : ℝ) (S T : Finset V) : ℝ :=
  sweep W (E.toList.map fun g => (g, Real.exp (-(1 / t))))
    (fun U => if U = T then 1 else 0) S

@[simp] theorem bandKernel_empty (W : Finset V → V → V → Finset V → ℝ)
    (t : ℝ) (S T : Finset V) :
    bandKernel W ∅ t S T = if S = T then 1 else 0 := by
  simp [bandKernel, sweep]

private theorem sweep_expand (W : Finset V → V → V → Finset V → ℝ)
    (l : List (V × ℝ)) (f : Finset V → ℝ) (S : Finset V) :
    sweep W l f S = ∑ T, f T * sweep W l (fun U => if U = T then 1 else 0) S := by
  induction l generalizing S with
  | nil => simp [sweep, mul_ite]
  | cons a l ih =>
    rw [sweep_cons, funext ih, step_sum W a.1 a.2 Finset.univ
      (fun T U => f T * sweep W l (fun R => if R = T then 1 else 0) U)]
    simp only [step_const_mul, sweep_cons]

/-- The row acts on every real observable by the original sweep. -/
theorem bandKernel_apply (W : Finset V → V → V → Finset V → ℝ)
    (E : Finset V) (t : ℝ) (f : Finset V → ℝ) (S : Finset V) :
    (∑ T, bandKernel W E t S T * f T) =
      sweep W (E.toList.map fun g => (g, Real.exp (-(1 / t)))) f S := by
  rw [sweep_expand W _ f S]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem bandKernel_nonneg (hw : ∀ S g R, 0 ≤ W S g g R)
    (E : Finset V) {t : ℝ} (ht : 0 ≤ t) (S T : Finset V) :
    0 ≤ bandKernel W E t S T := by
  unfold bandKernel
  refine sweep_nonneg hw _ ?_ (fun _ => ite_nonneg zero_le_one le_rfl) S
  intro a ha
  obtain ⟨g, _, rfl⟩ := List.mem_map.mp ha
  exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (div_nonneg zero_le_one ht))⟩

theorem bandKernel_sum (hnorm : ∀ S g, g ∈ S → ∑ R, W S g g R = 1)
    (E : Finset V) (t : ℝ) (S : Finset V) :
    (∑ T, bandKernel W E t S T) = 1 := by
  simpa only [mul_one, sweep_const hnorm] using bandKernel_apply W E t (fun _ => 1) S

/-- Empty bands advance the path index without changing the state. -/
theorem bandKernel_markov {n : ℕ} (hw : ∀ S g R, 0 ≤ W S g g R)
    (hnorm : ∀ S g, g ∈ S → ∑ R, W S g g R = 1)
    (E : Fin n → Finset V) (t : Fin n → ℝ) (ht : ∀ i, (E i).Nonempty → 0 ≤ t i) :
    Path.Markov (n := n) (fun i => bandKernel W (E i) (t i)) := by
  refine ⟨?_, fun i => bandKernel_sum hnorm (E i) (t i)⟩
  intro i S T
  rcases (E i).eq_empty_or_nonempty with h | h
  · simp only [h, bandKernel_empty]
    exact ite_nonneg zero_le_one le_rfl
  · exact bandKernel_nonneg hw _ (ht i h) S T

/-- A sweep only removes vertices, regardless of its weights. -/
theorem bandKernel_eq_zero_of_not_subset (W : Finset V → V → V → Finset V → ℝ)
    (E : Finset V) (t : ℝ) {S T : Finset V} (h : ¬ T ⊆ S) :
    bandKernel W E t S T = 0 := by
  unfold bandKernel
  induction E.toList.map (fun g => (g, Real.exp (-(1 / t)))) generalizing S with
  | nil => exact ite_eq_right (fun he => h (le_of_eq he.symm))
  | cons a l ih =>
    have hr (R : Finset V) := ih (S := S \ R) (fun hs => h (hs.trans Finset.sdiff_subset))
    rw [sweep_cons]
    simp [step, ih h, hr]

theorem bandKernel_subset {E S T : Finset V} {t : ℝ}
    (h : 0 < bandKernel W E t S T) : T ⊆ S := by
  by_contra hn
  exact h.ne' (bandKernel_eq_zero_of_not_subset W E t hn)

/-- Expose C first, sweep its complement and restore C for the terminal test.
This identity includes components of zero weight and requires no visits. -/
theorem bandKernel_duality (cut : VacantCut W Ψ Z) (E : Finset V) (t : ℝ)
    (x y : V) (C : Finset V) (f : Finset V → ℝ) (S : Finset V) :
    (∑ T, bandKernel W E t S T * W T x y C * f T) =
      W S x y C * Real.exp (-(((C ∩ E).card : ℝ) / t)) *
        ∑ T, bandKernel W E t (S \ C) T * f (T ∪ C) := by
  calc
    _ = ∑ T, bandKernel W E t S T * (W T x y C * f T) := by simp only [mul_assoc]
    _ = _ := by
      rw [bandKernel_apply W E t (fun T => W T x y C * f T), sweep_commute cut,
        bandKernel_apply W E t (fun T => f (T ∪ C))]
      simp only [one_div, noRing_band]

/-- The one-band factor in LowTemp (3.9) for a fixed marked component. -/
theorem bandKernel_weight (cut : VacantCut W Ψ Z)
    (hnorm : ∀ S g, g ∈ S → ∑ R, W S g g R = 1)
    (E : Finset V) (t : ℝ) (x y : V) (C S : Finset V) :
    (∑ T, bandKernel W E t S T * W T x y C) =
      W S x y C * Real.exp (-(((C ∩ E).card : ℝ) / t)) := by
  simpa only [mul_one, bandKernel_sum hnorm] using
    bandKernel_duality cut E t x y C (fun _ => 1) S

/-- With one active vertex in the band, survival means its clock stayed silent. -/
theorem bandKernel_singleton (cut : VacantCut W Ψ Z)
    (hnorm : ∀ S g, g ∈ S → ∑ R, W S g g R = 1)
    {E : Finset V} {g : V} (hg : g ∈ E) (t : ℝ) :
    bandKernel W E t {g} {g} = Real.exp (-(1 / t)) := by
  have hdiag : W {g} g g {g} = 1 := by
    rw [← hnorm {g} g (Finset.mem_singleton_self _), Fintype.sum_eq_single {g}]
    intro R hR
    by_contra hn
    have hs := cut.support hn
    exact hR (le_antisymm hs.2.2 (Finset.singleton_subset_iff.mpr hs.1))
  have h := bandKernel_weight cut hnorm E t g g {g} {g}
  rw [Fintype.sum_eq_single {g}] at h
  · simpa only [hdiag, mul_one, one_mul, Finset.inter_eq_left.mpr
      (Finset.singleton_subset_iff.mpr hg), Finset.card_singleton, Nat.cast_one] using h
  · intro T hT
    by_contra hn
    have hsub : T ⊆ {g} := by
      by_contra hs
      exact left_ne_zero_of_mul hn (bandKernel_eq_zero_of_not_subset W E t hs)
    exact hT (le_antisymm hsub (cut.support (right_ne_zero_of_mul hn)).2.2)

/-- The time condition is necessary on every nonempty band. -/
theorem bandKernel_nonneg_iff (cut : VacantCut W Ψ Z)
    (hw : ∀ S g R, 0 ≤ W S g g R) (hnorm : ∀ S g, g ∈ S → ∑ R, W S g g R = 1)
    (E : Finset V) (t : ℝ) :
    (∀ S T, 0 ≤ bandKernel W E t S T) ↔ E = ∅ ∨ 0 ≤ t := by
  constructor
  · intro h
    rcases E.eq_empty_or_nonempty with he | ⟨g, hg⟩
    · exact Or.inl he
    have hle : bandKernel W E t {g} {g} ≤ 1 := by
      rw [← bandKernel_sum hnorm E t {g}]
      exact Finset.single_le_sum (f := bandKernel W E t {g}) (fun T _ => h _ T)
        (Finset.mem_univ _)
    rw [bandKernel_singleton cut hnorm hg, Real.exp_le_one_iff, neg_nonpos, one_div,
      inv_nonneg] at hle
    exact Or.inr hle
  · rintro (rfl | ht) S T
    · rw [bandKernel_empty]
      exact ite_nonneg zero_le_one le_rfl
    · exact bandKernel_nonneg hw E ht S T

end IsingOrderedGap.AppBB10
