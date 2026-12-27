-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B4Components

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators Classical

namespace IsingOrderedGap.AppAB4

open IsingOrderedGap.AppBB10

/-! Deterministic erasure of every vacuum component meeting a specified
set, with the final state retained. -/

variable {V : Type} [Fintype V] [DecidableEq V]
variable {W : Law V} {Ψ : V → V → Finset V → ℝ} {Z : Finset V → ℝ}

noncomputable section

def flags (T : Finset V) : List (V × ℝ) := T.toList.map fun g => (g,0)

def eraseProb (W : Law V) (T S U : Finset V) : ℝ :=
  sweep W (flags T) (fun R => if R = U then 1 else 0) S

lemma erase_nn (h : Positive W) (T S U : Finset V) : 0 ≤ eraseProb W T S U := by
  apply sweep_nonneg (fun S g => h S g g)
  · simp [flags]
  · intro R; exact ite_nonneg zero_le_one le_rfl

lemma erase_apply (W : Law V) (T S : Finset V) (f : Finset V → ℝ) :
    (∑ U, eraseProb W T S U * f U) = sweep W (flags T) f S := by
  let F (U R : Finset V) := if R = U then f U else 0
  have hf : (fun R => ∑ U, F U R) = f := by
    funext R; simp [F]
  have hs := historySweep_sum W id (fun _ _ _ => 1) (flags T) F S
  simp only [historySweep_one_eq_sweep, hf] at hs
  refine Eq.trans ?_ hs.symm
  refine Finset.sum_congr rfl fun U _ => ?_
  have he : F U = fun R => f U * (if R = U then 1 else 0) := by
    funext R; simp [F, mul_ite]
  rw [he, mul_comm]
  unfold eraseProb
  clear hs
  generalize flags T = l
  induction l generalizing S with
  | nil => rfl
  | cons a l ih => rw [sweep_cons, sweep_cons, funext (fun S => (ih S).symm), step_const_mul]

lemma erase_sum (h : Normalized W) (T S : Finset V) :
    (∑ U, eraseProb W T S U) = 1 := by
  simpa only [mul_one, sweep_one h] using erase_apply W T S (fun _ => 1)

lemma erase_dual (cut : VacantCut W Ψ Z) (T S : Finset V)
    (x y : V) (C : Finset V) (f : Finset V → ℝ) :
    (∑ U, eraseProb W T S U * (W U x y C * f U)) =
      if Disjoint C T then W S x y C * (∑ R, eraseProb W T (S \ C) R * f (R ∪ C))
      else 0 := by
  have he : noRing (flags T) C = if Disjoint C T then 1 else 0 := by
    unfold flags
    rw [noRing_fixed]
    simp only [Finset.mem_toList]
    split_ifs with hh hd hd
    · obtain ⟨g,hg,hg'⟩ := hh
      exact absurd hg (Finset.disjoint_left.mp hd hg')
    · rfl
    · rfl
    · exact False.elim (hd (Finset.disjoint_right.mpr fun g hg hg' => hh ⟨g,hg,hg'⟩))
  rw [erase_apply, sweep_commute cut, he, erase_apply W T (S \ C) (fun R => f (R ∪ C))]
  split_ifs <;> simp

lemma erase_arm (cut : VacantCut W Ψ Z) (hn : Normalized W) (T S : Finset V)
    (x y : V) (P : Event V) :
    (∑ U, eraseProb W T S U * arm W U x y P) =
      arm W S x y (fun C => P C ∧ Disjoint C T) := by
  unfold arm
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun C _ => ?_
  by_cases hc : P C
  · simpa only [hc, ite_true, true_and, mul_one, erase_sum hn] using
      erase_dual cut T S x y C (fun _ => 1)
  · simp [hc]

end

end IsingOrderedGap.AppAB4
