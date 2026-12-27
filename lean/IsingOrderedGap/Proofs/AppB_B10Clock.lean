-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppB_B10Terminal

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators Classical

namespace IsingOrderedGap.AppBB10

namespace Stack
variable {M k K : ℕ} (s : Stack M k K)
noncomputable section

/-- Cost of forbidding flags on the selected component at one band.
The time unit t is kept explicit to allow the different normalizations
of the critical susceptibility in the two papers. -/
def cost (t : ℕ → ℝ) (j : Band k K) (C : Finset Site) : ℝ :=
  ((C ∩ s.band j).card : ℝ) / t (s.radius j)

lemma radius_min (j : Band k K) : 2 ^ 36 * s.ρ ≤ s.radius j := by
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 36 ≤ 18 * (j.2.val + 2) by omega))

lemma radius_pos (j : Band k K) (hρ : 1 ≤ s.ρ) : 1 ≤ s.radius j :=
  Nat.mul_pos (by positivity) hρ

/-- Combination of the per-band clock and viewer estimates. The input
on the terminal graph is exactly the product estimate for the cube
event. All counting and the two exposures are applied to the same marks. -/
theorem cap_bound (ν m δ B a ε H : ℝ) (R : ℕ) (t : ℕ → ℝ)
    (hB : 1 ≤ B) (hδ : 0 < δ) (hk : 1 ≤ k) (hK : 1 ≤ K)
    (hρ : 1 ≤ s.ρ) (ha : 0 < a) (he : 0 < ε) (hH : 0 < H)
    (hA : ∀ v : ℕ, 0 < criticalA v)
    (ht : ∀ j, 0 < t (s.radius j) ∧ a * s.U j ≤ t (s.radius j))
    (hh : s.Histories ν m δ (B + 5) (s.cost t))
    (hview : ∀ D ∈ (cube M).powerset, ∀ j, s.lowAt R ε D j → s.ViewerTest j D a ε H)
    (hpot : (∑ C ∈ (cube M).powerset,
        if k * K ≤ 8 * (s.potFail H C).card then s.W C else 0) ≤
      Real.exp (-((B + 2) * ((k * K : ℕ) : ℝ))))
    (hp : s.ProductTest ν m δ (B + 5)) :
    (∑ D ∈ (cube M).powerset.filter (s.deficient R ε), s.P D) ≤
      (4 / 3 : ℝ) * Real.exp (-(B * ((k * K : ℕ) : ℝ))) := by
  have hc : ∀ j, ∀ C ∈ (cube M).powerset, 0 ≤ s.cost t j C :=
    fun j _ _ => div_nonneg (Nat.cast_nonneg _) (ht j).1.le
  have hc1 : ∀ C ∈ (cube M).powerset, ∀ j ∈ s.volFail a C, s.cost t j C ≤ 1 := by
    intro C _ j hj
    exact (div_le_one (ht j).1).mpr (((Finset.mem_filter.mp hj).2).le.trans (ht j).2)
  exact s.transfer R ε a H B hk hK hρ ha he hH hA hview
    (s.visited_volume ν m δ B a (s.cost t) hB hδ hk hK hc hc1 hh hp) hpot

end
end Stack

end IsingOrderedGap.AppBB10
