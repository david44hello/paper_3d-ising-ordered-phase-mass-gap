-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppB_CapacityChain
public import IsingOrderedGap.Proofs.AppA_LossMatrix
public import IsingOrderedGap.Proofs.AppA_B6RandomCurrent

/-!
# Appendix B.2 — Marked exponential moments

LowTemp, Lemma 3.14. Apply Jensen on the complement of the marked component,
then remove the endpoint insertion before splitting the exponential into factors.
-/

@[expose] public section

open scoped Classical
open IsingOrderedGap.AppAFull

namespace IsingOrderedGap.AppBB10

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The zero extension gives the exact conditional mean even on deleted diagonal entries. -/
private lemma exp_le_deleted_mean (F : FiniteGraph V) (D : Finset V)
    (B : V → V → ℝ) (s : ℝ) :
    Real.exp (s * ∑ u : V, ∑ w : V, B u w * (F.pair u w - F.pairDeleted D u w)) ≤
      twoCopyMean (F.deleteVertices D).J (fun _ => 0) (fun p =>
        Real.exp (s * ∑ u : V, ∑ w : V, B u w *
          (F.pair u w - 2 * pqPDeleted D p.1 p.2 u * pqPDeleted D p.1 p.2 w))) := by
  let J := (F.deleteVertices D).J
  let Z := partitionFn J (fun _ => 0)
  have hZ : 0 < Z := partitionFn_pos _ _
  let μ (p : (V → Bool) × (V → Bool)) :=
    weight J (fun _ => 0) p.1 * weight J (fun _ => 0) p.2 / (Z * Z)
  have hμ (p) : 0 ≤ μ p :=
    div_nonneg (mul_nonneg (weight_pos _ _ _).le (weight_pos _ _ _).le) (mul_pos hZ hZ).le
  have hmass : ∑ p, μ p = 1 := by
    dsimp only [μ]
    rw [← Finset.sum_div, Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    exact div_self (mul_pos hZ hZ).ne'
  have mean (g : (V → Bool) × (V → Bool) → ℝ) :
      ∑ p, μ p * g p = twoCopyMean J (fun _ => 0) g := by
    simp only [μ, Z, div_mul_eq_mul_div, ← Finset.sum_div, twoCopyMean]
  let Q (p : (V → Bool) × (V → Bool)) (u w : V) :=
    2 * pqPDeleted D p.1 p.2 u * pqPDeleted D p.1 p.2 w
  have hdiff (u w : V) :
      ∑ p, μ p * (F.pair u w - Q p u w) = F.pair u w - F.pairDeleted D u w := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hmass, one_mul, mean (fun p => Q p u w)]
    exact congrArg (F.pair u w - ·) (twoCopyMean_deleted_quad_eq F D u w)
  let arg (p : (V → Bool) × (V → Bool)) :=
    s * ∑ u : V, ∑ w : V, B u w * (F.pair u w - Q p u w)
  have harg : ∑ p, μ p * arg p =
      s * ∑ u : V, ∑ w : V, B u w * (F.pair u w - F.pairDeleted D u w) := by
    dsimp only [arg]
    simp_rw [mul_left_comm _ s, ← Finset.mul_sum]
    apply congrArg (s * ·)
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← hdiff, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => mul_left_comm _ _ _
  rw [← harg]
  exact (jensen_exp_finset μ arg hμ hmass).trans_eq (mean (fun p => Real.exp (arg p)))

/-- Conditional Jensen and switching for an arbitrary matrix and real parameter. -/
theorem marked_exp_bound (F : FiniteGraph V) (rc : RandomCurrentModel F) (x y : V)
    (B : V → V → ℝ) (s : ℝ) :
    (∑ D : Finset V, rc.compWeight x y D *
      Real.exp (s * ∑ u : V, ∑ w : V, B u w * (F.pair u w - F.pairDeleted D u w))) ≤
    2 * twoCopyMean F.J (fun _ => 0) (fun p =>
      Real.exp (s * ∑ u : V, ∑ w : V, B u w *
        (F.pair u w - 2 * pqP p.1 p.2 u * pqP p.1 p.2 w))) := by
  let Φ (z : V → ℝ) := Real.exp (s * ∑ u : V, ∑ w : V, B u w * (F.pair u w - 2 * z u * z w))
  have hΦ (z) : 0 ≤ Φ z := (Real.exp_pos _).le
  have heven (z) : Φ (-z) = Φ z := by simp [Φ]
  calc
    _ ≤ ∑ D : Finset V, rc.compWeight x y D *
        twoCopyMean (F.deleteVertices D).J (fun _ => 0) (fun p => Φ (pqPDeleted D p.1 p.2)) :=
      Finset.sum_le_sum fun D _ =>
        mul_le_mul_of_nonneg_left (exp_le_deleted_mean F D B s) (rc.compWeight_nonneg x y D)
    _ = 2 * twoCopyMean F.J (fun _ => 0) (fun p =>
        pqQ p.1 p.2 x * pqQ p.1 p.2 y * Φ (pqP p.1 p.2)) :=
      (rc.switching_two_copy x y Φ hΦ heven).symm
    _ ≤ 2 * twoCopyMean F.J (fun _ => 0) (fun p => Φ (pqP p.1 p.2)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      unfold twoCopyMean
      have hZ := (partitionFn_pos F.J (fun _ => 0)).le
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun p _ => ?_) (mul_nonneg hZ hZ)
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (weight_pos _ _ _).le (weight_pos _ _ _).le)
      refine mul_le_of_le_one_left (hΦ _) ((le_abs_self _).trans ?_)
      have hb (u : V) : |pqQ p.1 p.2 u| ≤ 1 := by
        unfold pqQ
        cases p.1 u <;> cases p.2 u <;> norm_num [spin]
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hb y)).trans (hb x)

/-- Split a finite family of tests exactly, keeping the same two spins in every factor. -/
theorem marked_exp_bound_family {ι : Type*} [Fintype ι]
    (F : FiniteGraph V) (rc : RandomCurrentModel F) (x y : V)
    (M : ι → V → V → ℝ) (s : ℝ) :
    (∑ D : Finset V, rc.compWeight x y D *
      Real.exp (s * ∑ i : ι, ∑ u : V, ∑ w : V, M i u w * (F.pair u w - F.pairDeleted D u w))) ≤
    2 * twoCopyMean F.J 0 (fun p =>
      ∏ i : ι, Real.exp (s * ∑ u : V, ∑ w : V, M i u w *
        (F.pair u w - 2 * pqP p.1 p.2 u * pqP p.1 p.2 w))) := by
  have hsum (K : V → V → ℝ) :
      (∑ u : V, ∑ w : V, (∑ i : ι, M i u w) * K u w) =
      ∑ i : ι, ∑ u : V, ∑ w : V, M i u w * K u w := by
    simp_rw [Finset.sum_mul]
    symm
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_comm
  simpa only [Pi.zero_def, hsum, ← Real.exp_sum, ← Finset.mul_sum] using
    marked_exp_bound F rc x y (fun u w => ∑ i : ι, M i u w) s

end IsingOrderedGap.AppBB10
