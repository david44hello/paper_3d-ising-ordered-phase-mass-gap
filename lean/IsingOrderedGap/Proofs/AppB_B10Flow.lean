-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppB_B10Path

@[expose] public section

open Finset
open scoped BigOperators Classical

namespace IsingOrderedGap.AppBB10

namespace Path
variable {X : Type} {n : ℕ}

/-- Telescope without division. In particular a zero edge weight or a
vanishing marked mass does not require a separate path measure. -/
lemma move_weight {n : ℕ} (p q : Fin n → ℝ) (w : Fin (n + 1) → ℝ)
    (h : ∀ i, p i * w i.succ = w i.castSucc * q i) :
    (∏ i, p i) * w (Fin.last n) = w 0 * ∏ i, q i := by
  induction n with
  | zero => simp [Fin.last]
  | succ n ih =>
    have htail := ih (fun i => p i.succ) (fun i => q i.succ)
      (fun i => w i.succ) (fun i => h i.succ)
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ q, mul_assoc]
    change p 0 * ((∏ i : Fin n, p i.succ) * w (Fin.last n).succ) = _
    rw [htail, ← mul_assoc, h 0, mul_assoc]
    rfl

lemma reverse_path (P R : Kernel X n) (start : X) (a : History X n)
    (W : X → ℝ) (cost : Fin n → ℝ)
    (h : ∀ i x y, P i x y * W y = W x * Real.exp (-cost i) * R i x y) :
    weight P start a * W (a (Fin.last n)) =
      W start * Real.exp (-(∑ i, cost i)) * weight R start a := by
  unfold weight
  by_cases ha : a 0 = start
  · rw [ite_eq_left ha, ite_eq_left ha]
    have ht := move_weight (fun i : Fin n => P i (a i.castSucc) (a i.succ))
      (fun i => Real.exp (-cost i) * R i (a i.castSucc) (a i.succ)) (fun i => W (a i))
      (fun i => by rw [h, mul_assoc])
    rw [ht, ha, Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_neg_distrib, mul_assoc]
  · rw [ite_eq_right ha, ite_eq_right ha, zero_mul, mul_zero]

/-- Construct the reverse transition on a finite state space. On states
of zero marked mass no conditioning is needed. -/
noncomputable def reverseKernel (P : Kernel X n) (W : X → ℝ) (cost : Fin n → ℝ) :
    Kernel X n := fun i x y =>
  if W x = 0 then P i x y else P i x y * W y / (W x * Real.exp (-cost i))

lemma reverseKernel_commute [Fintype X] (P : Kernel X n) (W : X → ℝ) (cost : Fin n → ℝ)
    (hp : Markov P) (hw : ∀ x, 0 ≤ W x)
    (hlaw : ∀ i x, (∑ y, P i x y * W y) = W x * Real.exp (-cost i)) :
    Markov (reverseKernel P W cost) ∧
    (∀ i x y, P i x y * W y =
      W x * Real.exp (-cost i) * reverseKernel P W cost i x y) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i x y
    unfold reverseKernel
    split
    · exact hp.1 i x y
    · exact div_nonneg (mul_nonneg (hp.1 i x y) (hw y)) (mul_nonneg (hw x) (Real.exp_pos _).le)
  · intro i x
    by_cases hx : W x = 0
    · simpa only [reverseKernel, ite_eq_left hx] using hp.2 i x
    · simp only [reverseKernel, ite_eq_right hx, div_eq_mul_inv, ← Finset.sum_mul, hlaw]
      exact mul_inv_cancel₀ (mul_ne_zero hx (Real.exp_pos _).ne')
  · intro i x y
    unfold reverseKernel
    by_cases hx : W x = 0
    · have hh := Finset.single_le_sum
        (f := fun z => P i x z * W z)
        (fun z _ => mul_nonneg (hp.1 i x z) (hw z)) (Finset.mem_univ y)
      rw [hlaw, hx, zero_mul] at hh
      rw [hx, zero_mul, zero_mul]
      exact le_antisymm hh (mul_nonneg (hp.1 _ _ _) (hw _))
    · rw [ite_eq_right hx, mul_comm (W x * Real.exp (-cost i)), div_mul_cancel₀ _ (mul_ne_zero hx (Real.exp_pos _).ne')]

end Path

end IsingOrderedGap.AppBB10
