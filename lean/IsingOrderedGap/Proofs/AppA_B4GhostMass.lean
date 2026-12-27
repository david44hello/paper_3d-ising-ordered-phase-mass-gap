-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B4Components
public import IsingOrderedGap.Proofs.AppA_B4ManyTubes
public import IsingOrderedGap.Proofs.AppA_LossMatrix

@[expose] public section

open scoped Classical

namespace IsingOrderedGap.AppAB4

open IsingOrderedGap.AppAFull IsingOrderedGap.AppBB10

/-! Outer two-ghost source factor. Expose the component from x to a
and keep the exclusion of b when summing out the other near mark y. -/

variable {V : Type} [Fintype V]

/-- First marginal of the joint law of the near marks. -/
noncomputable abbrev ghostMarginal (η : V → V → ℝ) (x : V) : ℝ := ∑ y, η x y

variable [DecidableEq V] {F : FiniteGraph V} {η : V → V → ℝ}

private lemma ghost_component_mass (rc : RandomCurrentModel F) (π : V → ℝ) (a b : V) :
    (∑ x, π x * ∑ D : Finset V, if b ∉ D then rc.compWeight x a D else 0) =
      ∑ D : Finset V, if b ∉ D then
        compWeightMeasure rc π (fun v => if v = a then 1 else 0) D else 0 := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun D _ => ?_
  by_cases hb : b ∈ D <;> simp [hb, compWeightMeasure, mul_ite, ite_mul]

variable [LinearOrder V]

/-- Dropping only the exclusion of y leaves precisely the event in A.6. -/
lemma sum_available_le_ghost_mass (rc : RandomCurrentModel F) (a b : V)
    (hη : ∀ x y, 0 ≤ η x y) :
    (∑ x, ∑ y, η x y * available F x a y b) ≤
      ∑ D : Finset V, if b ∉ D then
        compWeightMeasure rc (ghostMarginal η) (fun v => if v = a then 1 else 0) D else 0 := by
  rw [← ghost_component_mass]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [ghostMarginal, Finset.sum_mul]
  refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (hη x y)
  unfold available arm
  refine Finset.sum_le_sum fun D _ => ?_
  rw [activeW_univ F rc]
  by_cases hd : y ∉ D ∧ b ∉ D
  · rw [ite_eq_left hd, ite_eq_left hd.2]
  rw [ite_eq_right hd]
  exact ite_nonneg (rc.compWeight_nonneg _ _ _) le_rfl

/-- The source bound is needed only on the support of η. This estimate
is homogeneous in η, so its normalization is unnecessary. -/
theorem ghost_sources_le (rc : RandomCurrentModel F) (N O : Finset V) (a b : V)
    {U M : ℝ} (hη : ∀ x y, 0 ≤ η x y) (hM : 0 ≤ M)
    (hs : ∀ x y, η x y ≠ 0 → sources F N O y b ≤ M)
    (hA6 : (∑ D : Finset V, if b ∉ D then
        compWeightMeasure rc (ghostMarginal η) (fun v => if v = a then 1 else 0) D else 0) ≤ U) :
    (∑ x, ∑ y, ∑ a', ∑ b', η x y * (if a' = a then 1 else 0) * (if b' = b then 1 else 0) *
      (available F x a' y b' * sources F N O y b')) ≤ U * M := by
  calc
    _ = ∑ x, ∑ y, η x y * (available F x a y b * sources F N O y b) := by
      simp [mul_ite, ite_mul]
    _ ≤ (∑ x, ∑ y, η x y * available F x a y b) * M := by
      simp only [Finset.sum_mul]
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
      by_cases hxy : η x y = 0
      · simp [hxy]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (hs x y hxy) (mul_nonneg (hη x y)
        (arm_nn (activeW_nonneg F exists_randomCurrentModel) _ _ _ _))
    _ ≤ U * M := mul_le_mul_of_nonneg_right
      ((sum_available_le_ghost_mass rc a b hη).trans hA6) hM

/-- Apply the first conclusion of A.6 at π = η₁, s = a, g = b.
The self-pair estimate costs half the exponent of H. -/
theorem ghost_sources_le_of_A6 (rc : RandomCurrentModel F) (N O : Finset V) (a b : V)
    {M C_pairtail C H C₁ : ℝ} {r : ℕ} (hη : ∀ x y, 0 ≤ η x y) (hM : 0 ≤ M)
    (hs : ∀ x y, η x y ≠ 0 → sources F N O y b ≤ M)
    (htail : 0 ≤ C_pairtail) (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hpair : F.pairMeasure (ghostMarginal η) (ghostMarginal η) ≤ C * H ^ C₁ * criticalA r)
    (hA6 : let p := signMatchProb F a b
           (∑ D : Finset V, if b ∉ D then
             compWeightMeasure rc (ghostMarginal η) (fun v => if v = a then 1 else 0) D else 0) ≤
             C_pairtail * p * (1 - p) * √(F.pairMeasure (ghostMarginal η) (ghostMarginal η))) :
    let p := signMatchProb F a b
    (∑ x, ∑ y, ∑ a', ∑ b', η x y * (if a' = a then 1 else 0) * (if b' = b then 1 else 0) *
      (available F x a' y b' * sources F N O y b')) ≤
      C_pairtail * p * (1 - p) * (√C * H ^ (C₁ / 2) * √(criticalA r)) * M := by
  intro p
  have hp : 0 ≤ p ∧ p ≤ 1 := by
    dsimp [p, signMatchProb, FiniteGraph.expect]
    constructor
    · exact (gibbsMean_const F.J (fun _ => 0) 0).symm.le.trans
        (gibbsMean_mono _ _ fun σ => by split_ifs <;> norm_num)
    · exact (gibbsMean_mono F.J (fun _ => 0) fun σ => by split_ifs <;> norm_num).trans_eq
        (gibbsMean_const F.J (fun _ => 0) 1)
  refine ghost_sources_le rc N O a b hη hM hs (hA6.trans ?_)
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg htail hp.1) (sub_nonneg.mpr hp.2))
  refine (Real.sqrt_le_sqrt hpair).trans_eq ?_
  have hsq : H ^ C₁ = (H ^ (C₁ / 2)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hH]
    congr 1
    push_cast
    ring
  rw [hsq, Real.sqrt_mul (mul_nonneg hC (sq_nonneg _)), Real.sqrt_mul hC,
    Real.sqrt_sq (Real.rpow_nonneg hH _)]

end IsingOrderedGap.AppAB4
