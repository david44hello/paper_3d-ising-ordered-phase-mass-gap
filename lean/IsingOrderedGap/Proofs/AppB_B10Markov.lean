-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppB_CapacityChain
public import IsingOrderedGap.Proofs.AppB_B10Path
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

open scoped Classical

namespace IsingOrderedGap.AppBB10
namespace Path

/-! Finite Markov histories for the chronological clock bound. Summing over
the last state removes a transition whenever the observable is already known. -/

variable {X : Type} {n : ℕ} [Fintype X]

lemma weight_nonneg (P : Kernel X n) (hP : Markov P) (start : X) (a : History X n) :
    0 ≤ weight P start a := by
  unfold weight
  exact ite_nonneg (Finset.prod_nonneg fun i _ => hP.1 i _ _) le_rfl

omit [Fintype X] in
private lemma weight_snoc (P : Kernel X (n + 1)) (start : X) (a : History X n) (y : X) :
    weight P start (Fin.snoc a y) =
      weight (n := n) (fun i => P i.castSucc) start a * P (Fin.last n) (a (Fin.last n)) y := by
  unfold weight
  rw [Fin.prod_univ_castSucc, Fin.snoc_apply_zero]
  simp only [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last,
    ite_mul, zero_mul]

private lemma expect_snoc (P : Kernel X (n + 1)) (start : X) (f : History X (n + 1) → ℝ) :
    expect P start f = expect (n := n) (fun i => P i.castSucc) start
      (fun a => ∑ y, P (Fin.last n) (a (Fin.last n)) y * f (Fin.snoc a y)) := by
  unfold expect
  rw [← (Fin.snocEquiv (n := n + 1) (fun _ => X)).sum_comp, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← mul_assoc, ← weight_snoc]
  rfl

private lemma markov_init (P : Kernel X (n + 1)) (hP : Markov P) :
    Markov (n := n) (fun i => P i.castSucc) :=
  ⟨fun i => hP.1 i.castSucc, fun i => hP.2 i.castSucc⟩

/-- At time zero every history of nonzero weight is at the prescribed start. -/
lemma expect_initial (P : Kernel X n) (hP : Markov P) (start : X) (F : X → ℝ) :
    expect P start (fun a => F (a 0)) = F start := by
  induction n with
  | zero =>
    unfold expect
    rw [Fintype.sum_eq_single (fun _ => start)]
    · simp [weight]
    · intro a ha
      have h : a 0 ≠ start := fun he => ha (funext fun i =>
        (congrArg a (Fin.fin_one_eq_zero i)).trans he)
      simp [weight, h]
  | succ n ih =>
    rw [expect_snoc]
    simp only [Fin.snoc_apply_zero, ← Finset.sum_mul, hP.2, one_mul]
    exact ih _ (markov_init P hP)

lemma weight_sum (P : Kernel X n) (hP : Markov P) (start : X) :
    (∑ a, weight P start a) = 1 := by
  simpa only [expect, mul_one] using expect_initial P hP start (fun _ => 1)

omit [Fintype X] in
private lemma snoc_agree {a b : History X n} {j : Fin (n + 1)}
    (h : ∀ i ≤ j, a i = b i) (x y : X) :
    ∀ i ≤ j.castSucc, (Fin.snoc a x : History X (n + 1)) i =
      (Fin.snoc b y : History X (n + 1)) i := by
  intro i hi
  cases i using Fin.lastCases with
  | last => exact absurd hi (not_le.mpr j.castSucc_lt_last)
  | cast i =>
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
    exact h i (Fin.castSucc_le_castSucc_iff.mp hi)

/-- Condition on the history through the state just before transition `j`. -/
lemma expect_step (P : Kernel X n) (hP : Markov P) (start : X) (j : Fin n)
    (f : History X n → ℝ)
    (hf : ∀ a b : History X n, (∀ i ≤ j.castSucc, a i = b i) → f a = f b)
    (g : X → X → ℝ) :
    expect P start (fun a => f a * g (a j.castSucc) (a j.succ)) =
      expect P start (fun a => f a * ∑ y, P j (a j.castSucc) y * g (a j.castSucc) y) := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    let f' : History X n → ℝ := fun a => f (Fin.snoc a start)
    have hsnoc (a : History X n) (y : X) : f (Fin.snoc a y) = f' a :=
      hf _ _ (snoc_agree (a := a) (b := a) (j := j) (fun _ _ => rfl) y start)
    rw [expect_snoc P, expect_snoc P]
    simp only [hsnoc, Fin.snoc_castSucc, ← Finset.sum_mul, hP.2, one_mul]
    cases j using Fin.lastCases with
    | last =>
      simp only [Fin.succ_last, Fin.snoc_last]
      congr 1
      funext a
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    | cast j =>
      simp only [Fin.succ_castSucc, Fin.snoc_castSucc, ← Finset.sum_mul, hP.2, one_mul]
      exact ih _ (markov_init P hP) j f' fun a b h => hf _ _ (snoc_agree h start start)

/-- A backward recursion preserves the expected value from time zero to the last state. -/
lemma expect_terminal (P : Kernel X n) (hP : Markov P) (start : X)
    (F : Fin (n + 1) → X → ℝ)
    (hF : ∀ i : Fin n, ∀ x, (∑ y, P i x y * F i.succ y) = F i.castSucc x) :
    expect P start (fun a => F (Fin.last n) (a (Fin.last n))) = F 0 start := by
  suffices ∀ k : Fin (n + 1), expect P start (fun a => F k (a k)) = F 0 start from this _
  intro k
  induction k using Fin.induction with
  | zero => exact expect_initial P hP start (F 0)
  | succ i ih =>
    have h := expect_step P hP start i (fun _ => 1) (fun _ _ _ => rfl) (fun _ y => F i.succ y)
    simp only [one_mul, hF] at h
    exact h.trans ih

end Path
end IsingOrderedGap.AppBB10
