-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppB_CapacityChain
public import IsingOrderedGap.Proofs.AppB_B10BandProcess

@[expose] public section

open scoped Classical

namespace IsingOrderedGap.AppBB10
namespace Path

/-! Conditional extra loss in the reverse exposure (LowTemp v4, Lemma 3.16).
The time index can stop just before a central band or after the last band. -/

variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}
    {W : Finset V → V → V → Finset V → ℝ}
    {Ψ : V → V → Finset V → ℝ} {Z : Finset V → ℝ}
    {E : Fin n → Finset V} {t : Fin n → ℝ}

/-- A second component avoiding all earlier bands keeps its expected weight off C. -/
lemma expect_restore_weight_of_disjoint (cut : VacantCut W Ψ Z)
    (hnorm : ∀ S g, g ∈ S → ∑ R, W S g g R = 1) (hp : Markov (bands W E t))
    (C : Finset V) (x y : V) (B : Finset V) (l : Fin (n + 1))
    (hB : ∀ i : Fin n, i.castSucc < l → Disjoint B (E i)) :
    expect (restore (bands W E t) C) Finset.univ (fun a => W (a l \ C) x y B) =
      W (Finset.univ \ C) x y B := by
  have hr := restore_markov _ hp C
  induction l using Fin.induction with
  | zero => exact expect_initial _ hr Finset.univ (fun S => W (S \ C) x y B)
  | succ i ih =>
    have hi : i.castSucc < i.succ := Nat.lt_succ_self i.val
    have he : B ∩ E i = ∅ := Finset.disjoint_iff_inter_eq_empty.mp (hB i hi)
    have hs := expect_step _ hr Finset.univ i (fun _ => 1) (fun _ _ _ => rfl)
      (fun _ T => W (T \ C) x y B)
    simp only [one_mul, restore_weight cut hnorm, he, Finset.card_empty, Nat.cast_zero,
      zero_div, neg_zero, Real.exp_zero, mul_one] at hs
    exact hs.trans (ih fun j hj => hB j (lt_trans hj hi))

/-- Only components leaving U can contribute to the expected drop in pair mass. -/
lemma restore_loss_le_hit (cut : VacantCut W Ψ Z)
    (hnorm : ∀ S g, g ∈ S → ∑ R, W S g g R = 1) (hw : ∀ S x y B, 0 ≤ W S x y B)
    (hp : Markov (bands W E t)) (C : Finset V) (x y : V) (U : Finset V) (l : Fin (n + 1))
    (hU : ∀ i : Fin n, i.castSucc < l → Disjoint U (E i)) :
    (∑ B, W (Finset.univ \ C) x y B) -
        expect (restore (bands W E t) C) Finset.univ (fun a => ∑ B, W (a l \ C) x y B) ≤
      ∑ B, if ¬ B ⊆ U then W (Finset.univ \ C) x y B else 0 := by
  have he : expect (restore (bands W E t) C) Finset.univ (fun a => ∑ B, W (a l \ C) x y B) =
      ∑ B, expect (restore (bands W E t) C) Finset.univ (fun a => W (a l \ C) x y B) := by
    simp only [expect, Finset.mul_sum]
    exact Finset.sum_comm
  rw [he, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun B _ => ?_
  by_cases hB : B ⊆ U
  · have hd : ∀ i : Fin n, i.castSucc < l → Disjoint B (E i) :=
      fun i hi => (hU i hi).mono_left hB
    rw [ite_eq_right (not_not.mpr hB),
      expect_restore_weight_of_disjoint cut hnorm hp C x y B l hd, sub_self]
  · rw [ite_eq_left hB]
    exact sub_le_self _ (Finset.sum_nonneg fun a _ =>
      mul_nonneg (weight_nonneg _ (restore_markov _ hp C) Finset.univ a) (hw _ x y B))

/-- Restoring C after each sweep leaves the surviving sets off C decreasing. -/
lemma restore_path_shrink (C : Finset V) (a : History (Finset V) n)
    (ha : 0 < weight (restore (bands W E t) C) Finset.univ a) :
    Antitone (fun i => a i \ C) := by
  refine Fin.antitone_iff_succ_le.mpr fun i => ?_
  have hn : restore (bands W E t) C i (a i.castSucc) (a i.succ) ≠ 0 := by
    intro h
    have hz := Finset.prod_eq_zero
      (f := fun j : Fin n => restore (bands W E t) C j (a j.castSucc) (a j.succ))
      (Finset.mem_univ i) h
    simp [weight, hz] at ha
  unfold restore at hn
  obtain ⟨U, _, hU⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  split at hU
  · rename_i he
    have hu : U ⊆ a i.castSucc \ C := by
      by_contra h
      exact hU (bandKernel_eq_zero_of_not_subset W (E i) (t i) h)
    change a i.succ \ C ⊆ a i.castSucc \ C
    rw [← he]
    intro z hz
    obtain ⟨hz', hzc⟩ := Finset.mem_sdiff.mp hz
    exact hu ((Finset.mem_union.mp hz').resolve_right hzc)
  · exact (hU rfl).elim

end Path
end IsingOrderedGap.AppBB10
