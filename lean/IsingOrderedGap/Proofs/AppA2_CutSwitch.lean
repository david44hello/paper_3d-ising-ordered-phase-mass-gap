-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Earlier material and modification notices are listed in NOTICE.
module

public import IsingOrderedGap.Proofs.AppA_Full
public import IsingOrderedGap.Proofs.AppA2_ChiTools

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace IsingOrderedGap.AppA2OrderPropA14

/-- Finite switching and pinning estimate for Step 3 of Proposition A.14.
The high-loss term has the form used in `AppAFull.lem_A_5_uniform_in_loss`.
Only the two upper bounds on `Pr` are needed. -/
theorem compWeightMeasure_pin_le_tail_add_cov
    {V : Type*} [Fintype V] [DecidableEq V]
    {F : FiniteGraph V} (rc : RandomCurrentModel F) (g : V)
    (α γ ν : V → ℝ) (K Pr : Finset V → ℝ)
    {A m P C : ℝ}
    (hA : 0 < A) (hm : 0 < m) (hP : 1 ≤ P) (hC : 1 ≤ C)
    (hα : ∀ x, 0 ≤ α x) (hγ : ∀ y, 0 ≤ γ y) (hν : ∀ z, 0 ≤ ν z)
    (hνsum : ∑ z : V, ν z = 1) (hνg : ν g = 0)
    (hpair : ∀ z, ν z ≠ 0 → F.pair g z ≤ 2 * m)
    (hK : ∀ D, 0 ≤ K D)
    (hPr : ∀ D, Pr D ≤ 1)
    (hpin : ∀ D, Pr D ≤
      (C * K D ^ P *
        (F.deleteVertices D).pairMeasure (fun v => if v = g then 1 else 0) ν /
        √A) ^ 2)
    (T : ℝ) (hT : 1 ≤ T) :
    (∑ D : Finset V, compWeightMeasure rc α γ D * Pr D) ≤
      (∑ D : Finset V, if T < K D then compWeightMeasure rc α γ D else 0) +
      (C ^ 2 * (T ^ P) ^ 2 * (2 * m) / A) *
        (∑ x : V, ∑ y : V, ∑ z : V, α x * γ y * ν z *
          F.cov (fun σ => spin (σ x) * spin (σ g))
            (fun σ => spin (σ y) * spin (σ z))) := by
  let G (D : Finset V) : ℝ := ∑ z : V, ν z * F.pairDeleted D g z
  -- The diagonal term vanishes because the mark ν gives no mass to g.
  have hG_eq (D : Finset V) :
      (F.deleteVertices D).pairMeasure (fun v => if v = g then 1 else 0) ν =
        G D := by
    unfold FiniteGraph.pairMeasure
    rw [Finset.sum_eq_single g (fun v _ hv => by simp [hv])
      (fun h => absurd (Finset.mem_univ g) h)]
    simp only [↓reduceIte, one_mul, G]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : g = z
    · subst z
      simp only [hνg, zero_mul]
    · rw [deleteVertices_pair_eq_pairDeleted_of_ne F D hz]
  have hG_nonneg (D : Finset V) : 0 ≤ G D :=
    Finset.sum_nonneg fun z _ =>
      mul_nonneg (hν z) (AppAFull.pairDeleted_bounds F D g z).1
  have hG_le (D : Finset V) : G D ≤ 2 * m := by
    calc
      G D ≤ ∑ z : V, ν z * (2 * m) := by
        refine Finset.sum_le_sum fun z _ => ?_
        by_cases hz : ν z = 0
        · simp [hz]
        · exact mul_le_mul_of_nonneg_left
            ((AppAFull.pairDeleted_bounds F D g z).2.1.trans (hpair z hz))
            (hν z)
      _ = 2 * m := by rw [← Finset.sum_mul, hνsum, one_mul]
  let B : ℝ := C ^ 2 * (T ^ P) ^ 2 * (2 * m) / A
  have hB : 0 < B := by
    have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
    have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one hT
    dsimp only [B]
    positivity
  -- On the low-loss event, retain one factor of G for switching.
  have hlow (D : Finset V) (hD : K D ≤ T) : Pr D ≤ B * G D := by
    have hKpow : (K D ^ P) ^ 2 ≤ (T ^ P) ^ 2 :=
      pow_le_pow_left₀ (Real.rpow_nonneg (hK D) P)
        (Real.rpow_le_rpow (hK D) hD (zero_le_one.trans hP)) 2
    have hGsq : G D ^ 2 ≤ 2 * m * G D := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hG_le D) (hG_nonneg D)
    calc
      Pr D ≤ C ^ 2 * (K D ^ P) ^ 2 * G D ^ 2 / A := by
        simpa only [hG_eq D, div_pow, Real.sq_sqrt hA.le, mul_pow] using hpin D
      _ ≤ C ^ 2 * (T ^ P) ^ 2 * (2 * m * G D) / A :=
        div_le_div_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_left hKpow (sq_nonneg C)) hGsq
            (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))) hA.le
      _ = B * G D := by
        dsimp only [B]
        ring
  -- Split at T and extend the nonnegative low-loss contribution to all D.
  have hcut :
      (∑ D : Finset V, compWeightMeasure rc α γ D * Pr D) ≤
        (∑ D : Finset V, if T < K D then compWeightMeasure rc α γ D else 0) +
        B * (∑ D : Finset V, compWeightMeasure rc α γ D * G D) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun D _ => ?_
    have hW : 0 ≤ compWeightMeasure rc α γ D :=
      Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
        mul_nonneg (mul_nonneg (hα x) (hγ y)) (rc.compWeight_nonneg x y D)
    by_cases hD : T < K D
    · rw [if_pos hD]
      exact (mul_le_of_le_one_right hW (hPr D)).trans
        (le_add_of_nonneg_right (mul_nonneg hB.le (mul_nonneg hW (hG_nonneg D))))
    · rw [if_neg hD, zero_add, mul_left_comm B]
      exact mul_le_mul_of_nonneg_left (hlow D (le_of_not_gt hD)) hW
  -- Move the component sum inside the three mark sums.
  refine hcut.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hB.le))
  simp only [compWeightMeasure, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun y _ => ?_
  simp only [G, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun z _ => ?_
  -- The first switching term is exactly the required component sum.
  have hother :
      0 ≤ ∑ D : Finset V, rc.compWeight x z D * F.pairDeleted D g y :=
    Finset.sum_nonneg fun D _ =>
      mul_nonneg (rc.compWeight_nonneg x z D)
        (AppAFull.pairDeleted_bounds F D g y).1
  have hxyz : 0 ≤ α x * γ y * ν z :=
    mul_nonneg (mul_nonneg (hα x) (hγ y)) (hν z)
  rw [rc.switching_cov x g y z, mul_add]
  refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg hxyz hother))
  rw [Finset.mul_sum]
  refine le_of_eq (Finset.sum_congr rfl fun D _ => ?_)
  ring

end IsingOrderedGap.AppA2OrderPropA14
