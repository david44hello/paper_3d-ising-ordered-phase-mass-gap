-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppB_B10Clock
public import IsingOrderedGap.Proofs.AppB_B10Bulk
public import IsingOrderedGap.Proofs.AppB_B10Scales

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators Classical

namespace IsingOrderedGap.AppBB10

namespace Stack

/-- Common range of the clock, potential and viewer estimates. N refers to
the first excess in the units used in Ordered. -/
structure Window {M k K : ℕ} (s : Stack M k K) (N r R : ℕ) (η : ℝ) : Prop where
  k_pos : 1 ≤ k
  K_pos : 1 ≤ K
  mark_pos : 1 ≤ s.ρ
  r_min : 64 ≤ r
  bulk : 1000 * r ≤ N
  sep : ∀ i j : Fin k, i ≠ j → 18 * r ≤ supDist (s.y i) (s.y j)
  away : ∀ i, 3 * r ≤ supDist (s.y i) 0 ∧ 3 * r ≤ supDist (s.y i) s.x
  inside : ∀ i, closedCube (s.y i) r ⊆ cube M
  adm : ∀ i, AdmissibleAt s.β N M (s.y i)
  fit : ∀ j, 4 * ((R + 500) * s.radius j) ≤ r
  min_time : ∀ j, 2 ≤ η * (s.radius j : ℝ)

theorem fit_of_floor {M k K : ℕ} (s : Stack M k K) (r R : ℕ) (κ : ℝ)
    (hκ : 0 < κ) (hsmall : ((R : ℝ) + 500) * κ < 1 / 4)
    (hρ : s.ρ = ⌊(2 : ℝ) ^ (-(18 * (K + 2) : ℤ)) * κ * (r : ℝ)⌋₊)
    (j : Band k K) : 4 * ((R + 500) * s.radius j) ≤ r := by
  have hfloor : (s.ρ : ℝ) ≤ (2 : ℝ) ^ (-(18 * (K + 2) : ℤ)) * κ * (r : ℝ) := by
    rw [hρ]
    exact Nat.floor_le (by positivity)
  have hpow : (2 : ℝ) ^ (18 * (j.2.val + 2)) * (2 : ℝ) ^ (-(18 * (K + 2) : ℤ)) ≤ 1 := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    have he : (↑(18 * (j.2.val + 2) : ℕ) : ℤ) + -(18 * (K + 2) : ℤ) ≤ 0 := by
      have := j.2.isLt
      omega
    exact (zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2) he).trans (by norm_num)
  have hrad : (s.radius j : ℝ) ≤ κ * (r : ℝ) := by
    unfold radius
    push_cast
    refine (mul_le_mul_of_nonneg_left hfloor (by positivity : (0:ℝ) ≤ 2 ^ (18 * (j.2.val + 2)))).trans ?_
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hpow hκ.le).trans_eq (one_mul _)) (Nat.cast_nonneg _)
  apply Nat.cast_le (α := ℝ) |>.mp
  push_cast
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrad (by positivity))
    (by norm_num : (0 : ℝ) ≤ 4)).trans ?_
  calc
    _ = (4 * (((R : ℝ) + 500) * κ)) * r := by ring
    _ ≤ 1 * (r : ℝ) := mul_le_mul_of_nonneg_right (by linarith only [hsmall]) (Nat.cast_nonneg _)
    _ = _ := one_mul _

noncomputable def clockUnit (η : ℝ) (v : ℕ) : ℝ := ordU ⌊η * (v : ℝ)⌋₊

end Stack

end IsingOrderedGap.AppBB10
