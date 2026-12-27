-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B4Erased

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators Classical

namespace IsingOrderedGap.AppAB4

open IsingOrderedGap.AppBB10

/-! The protected change of endpoint, at fixed endpoints of the other
arm. The cost bound concerns the vacuum erasure of a single segment.
The projection is needed only on surviving graphs of controlled loss. -/

variable {V : Type} [Fintype V] [DecidableEq V]
variable {W : Law V} {Ψ : V → V → Finset V → ℝ} {Z : Finset V → ℝ}

private lemma half_retained {Ω : Type} [Fintype Ω] (p f : Ω → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hf : ∀ a, 0 ≤ f a) (ht : (∑ a, p a) = 1)
    {L : ℝ} (hL : 0 < L) (hcost : (∑ a, p a * f a) ≤ L) :
    1 / 2 ≤ ∑ a, p a * (if f a ≤ 2 * L then 1 else 0) := by
  have h : 2 * L * (∑ a, p a) ≤
      2 * L * (∑ a, p a * (if f a ≤ 2 * L then 1 else 0)) + ∑ a, p a * f a := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    split_ifs with ha
    · rw [mul_one]
      exact le_add_of_nonneg_right (mul_nonneg (hp a) (hf a))
    · rw [mul_zero, mul_zero, zero_add, mul_comm]
      exact mul_le_mul_of_nonneg_left (le_of_not_ge ha) (hp a)
  rw [ht] at h
  apply le_of_mul_le_mul_left _ hL
  linarith

lemma protected_projection (cut : VacantCut W Ψ Z) (hw : Positive W) (hn : Normalized W)
    (S T : Finset V) (k l : V) (G L : ℝ) (hG : 0 ≤ G) (hL : 0 < L)
    (ν : V → ℝ) (hν : ∀ v, 0 ≤ ν v) (good confined : Event V)
    (loss : Finset V → ℝ) (hloss : ∀ U, 0 ≤ loss U)
    (hcost : ∀ D, good D → Disjoint D T → W S k l D ≠ 0 →
      (∑ R, eraseProb W T (S \ D) R * loss (R ∪ D)) ≤ L)
    (hproj : ∀ U, eraseProb W T S U ≠ 0 → loss U ≤ 2 * L →
      arm W U k l (all V) ≤ G * ∑ v, ν v * arm W U k v confined) :
    arm W S k l (fun D => good D ∧ Disjoint D T) ≤
      2 * G * ∑ v, ν v * arm W S k v (fun D => confined D ∧ Disjoint D T) := by
  let keep (U : Finset V) : ℝ := if loss U ≤ 2 * L then 1 else 0
  have hk : ∀ U, 0 ≤ keep U := fun U => ite_nonneg zero_le_one le_rfl
  let q := eraseProb W T S
  have hs : (1 / 2 : ℝ) * arm W S k l (fun D => good D ∧ Disjoint D T) ≤
      ∑ U, q U * (arm W U k l (all V) * keep U) := by
    simp only [arm_all, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    unfold arm
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun D _ => ?_
    by_cases hd : good D ∧ Disjoint D T
    · rw [ite_eq_left hd]
      unfold q
      rw [erase_dual cut, ite_eq_left hd.2, mul_comm (1/2 : ℝ)]
      by_cases hz : W S k l D = 0
      · rw [hz, zero_mul, zero_mul]
      exact mul_le_mul_of_nonneg_left
        (half_retained _ (fun R => loss (R ∪ D)) (erase_nn hw T (S \ D))
          (fun R => hloss _) (erase_sum hn T (S \ D)) hL (hcost D hd.1 hd.2 hz))
        (hw S k l D)
    · rw [ite_eq_right hd, mul_zero]
      exact Finset.sum_nonneg fun U _ =>
        mul_nonneg (erase_nn hw T S U) (mul_nonneg (hw _ _ _ _) (hk U))
  have hu : (∑ U, q U * (arm W U k l (all V) * keep U)) ≤
      ∑ U, q U * (G * ∑ v, ν v * arm W U k v confined) := by
    refine Finset.sum_le_sum fun U _ => ?_
    by_cases hz : q U = 0
    · rw [hz, zero_mul, zero_mul]
    apply mul_le_mul_of_nonneg_left _ (erase_nn hw _ _ _)
    unfold keep
    split_ifs with hh
    · rw [mul_one]; exact hproj U hz hh
    · rw [mul_zero]
      exact mul_nonneg hG (Finset.sum_nonneg fun v _ => mul_nonneg (hν v) (arm_nn hw _ _ _ _))
  have he : (∑ U, q U * (G * ∑ v, ν v * arm W U k v confined)) =
      G * ∑ v, ν v * arm W S k v (fun D => confined D ∧ Disjoint D T) := by
    simp_rw [mul_left_comm (q _) G, ← Finset.mul_sum]
    congr 1
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← erase_arm cut hn]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun U _ => mul_left_comm _ _ _
  have h := (hs.trans hu).trans_eq he
  rw [mul_assoc]
  linarith only [h]


end IsingOrderedGap.AppAB4
