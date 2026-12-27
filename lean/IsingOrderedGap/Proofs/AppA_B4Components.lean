-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppB_B10Active

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators Classical

namespace IsingOrderedGap.AppAB4

open IsingOrderedGap.AppBB10

/-! Local two-component weights for the joining argument. Both arms
are exposed in the same graph. Deleting a component removes its diagonal. -/

variable {V : Type} [Fintype V] [DecidableEq V]

abbrev Law (V : Type) := Finset V → V → V → Finset V → ℝ
abbrev Event (V : Type) := Finset V → Prop

noncomputable section

def arm (W : Law V) (S : Finset V) (x u : V) (P : Event V) : ℝ :=
  ∑ C, if P C then W S x u C else 0

def joint (W : Law V) (S : Finset V) (x u y v : V) (C D : Finset V) : ℝ :=
  W S x u C * W (S \ C) y v D

def two (W : Law V) (S : Finset V) (x u y v : V) (P Q : Event V) : ℝ :=
  ∑ C, ∑ D, if P C ∧ Q D then joint W S x u y v C D else 0

def all (V : Type) : Event V := fun _ => True

def avoid (Y : Finset V) : Event V := fun C => Disjoint C Y

variable {W : Law V} {Ψ : V → V → Finset V → ℝ} {Z : Finset V → ℝ}

def Positive (W : Law V) : Prop := ∀ S x y C, 0 ≤ W S x y C
def Normalized (W : Law V) : Prop := ∀ S g, g ∈ S → ∑ R, W S g g R = 1

lemma arm_nn (h : Positive W) (S : Finset V) (x u : V) (P : Event V) : 0 ≤ arm W S x u P :=
  Finset.sum_nonneg fun C _ => ite_nonneg (h _ _ _ _) le_rfl

lemma joint_nn (h : Positive W) (S : Finset V) (x u y v : V) (C D : Finset V) :
    0 ≤ joint W S x u y v C D := mul_nonneg (h _ _ _ _) (h _ _ _ _)

lemma two_nn (h : Positive W) (S : Finset V) (x u y v : V) (P Q : Event V) :
    0 ≤ two W S x u y v P Q :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    ite_nonneg (joint_nn h _ _ _ _ _ _ _) le_rfl

lemma two_swap (cut : VacantCut W Ψ Z) (S : Finset V) (x u y v : V) (P Q : Event V) :
    two W S x u y v P Q = two W S y v x u Q P := by
  unfold two
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun D _ => Finset.sum_congr rfl fun C _ => ?_
  by_cases hp : P C <;> simp [hp, joint, cut.swap S x u y v C D]

lemma two_expand (W : Law V) (S : Finset V) (x u y v : V) (P Q : Event V) :
    two W S x u y v P Q = ∑ C, if P C then W S x u C * arm W (S \ C) y v Q else 0 := by
  unfold two
  refine Finset.sum_congr rfl fun C _ => ?_
  by_cases hp : P C
  · simp only [hp, true_and, ite_true, arm, Finset.mul_sum, mul_ite, mul_zero, joint]
  · simp only [hp, false_and, ite_false, Finset.sum_const_zero]

lemma arm_all (W : Law V) (S : Finset V) (x u : V) :
    arm W S x u (all V) = ∑ C, W S x u C := by simp [arm, all]

lemma two_full [LinearOrder V] (F : FiniteGraph V)
    (hrc : ∀ J : FiniteGraph V, Nonempty (RandomCurrentModel J))
    (rc : RandomCurrentModel F) (x u y v : V) :
    two (activeW F) Finset.univ x u y v (all V) (all V) = rc.M x u y v := by
  rw [two_expand]
  unfold RandomCurrentModel.M
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [ite_eq_left (show all V C from trivial), arm_all, activeW_sum_eq_pairDeleted F hrc,
    activeW_univ F rc, Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)]

end

end IsingOrderedGap.AppAB4
