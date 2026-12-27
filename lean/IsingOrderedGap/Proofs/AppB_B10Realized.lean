-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppB_CapacityChain
public import IsingOrderedGap.Proofs.AppB_B10Schedule

@[expose] public section

open scoped Classical

namespace IsingOrderedGap.AppBB10
namespace Stack

variable {M k K : ℕ} (s : Stack M k K) [LinearOrder (cube M)]

/-- The last state gives the subgraph for the product test. If either mark
was erased, the marked weight vanishes on every component. -/
theorem terminal_realized {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ)
    {ν μ : ℝ} (hmono : ∀ z : Site, ∀ u : ℕ, 1 ≤ u → ∀ D, s.loss μ z u D ≤ s.loss ν z u D)
    (η : ℝ) (A : Finset (Band k K)) (hρ : 1 ≤ s.ρ) :
    s.TerminalRealized μ (s.algo ν η A).trace := by
  intro a _
  change Trail M k K at a
  let S := a (Fin.last (Slots k K))
  let D := Finset.univ \ S
  have hmarked (C : Finset Site) :
      (s.algo ν η A).trace.marked a C =
        activeW s.F S ⟨0, s.h0⟩ ⟨s.x, s.hx⟩ (C.subtype (· ∈ cube M)) := rfl
  by_cases hs : (⟨0, s.h0⟩ : cube M) ∈ S ∧ (⟨s.x, s.hx⟩ : cube M) ∈ S
  · right
    refine ⟨s.deletedK D, s.deletedK_nonneg D, s.deletedK_le D, ?_, ?_⟩
    · intro C hC
      rw [hmarked, activeW, ite_eq_left hs]
      exact s.compWeightEdge_delete_eq_subWeight D C hC
    · rw [← s.deleteVertices_eq_boxSubFiniteGraph D]
      intro t j
      have hv : 64 ≤ s.radius j := by
        have hmin := s.radius_min j
        norm_num at hmin
        omega
      exact ⟨(s.terminal_inner_le_loss h μ j D).trans
          (hmono (s.y j.1) (s.radius j / 64) (by omega) D),
        (s.terminal_outer_le_loss h μ j D).trans
          (hmono (s.y j.1) (64 * s.radius j) (by omega) D),
        s.terminal_finalPair_eq_pairRatio μ j D hv⟩
  · left
    intro C _
    rw [hmarked, activeW, ite_eq_right hs]

/-- Only the reverse identity uses the starting weight. The two descriptions
of that weight agree on every component in the box. -/
theorem trace_bounds_of (ν η : ℝ) (A : Finset (Band k K)) (D Mloss d L : ℝ)
    (hδ : 0 < d) (hD : 0 ≤ D)
    (hAss : (s.algo ν η A).Assumptions (cube M).powerset A (s.cost (clockUnit η))
      (s.baseLoss ν) D Mloss d L) :
    (s.algo ν η A).trace.Bounds (cube M).powerset s.W (s.cost (clockUnit η))
      (s.baseLoss ν) A D Mloss d L := by
  have hb := Path.Process.trace_bounds (s.algo ν η A) hAss hδ hD
  refine { hb with reverse := ?_ }
  intro a ha C hC
  rw [← s.algo_start ν η A C hC]
  exact hb.reverse a ha C hC

end Stack
end IsingOrderedGap.AppBB10
