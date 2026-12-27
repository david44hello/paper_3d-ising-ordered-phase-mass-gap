-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppB_B10Post
public import IsingOrderedGap.Proofs.AppB_B10Increment

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators Classical

namespace IsingOrderedGap.AppBB10

namespace Stack
variable {M k K : ℕ} (s : Stack M k K) [LinearOrder (cube M)]

/-- Realize the history hypotheses on the space of paths of nested
surviving vertex sets. Every component is tested before summing the
cube-visit indicator. -/
theorem path_assumptions {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ)
    (ν η m d D L : ℝ) (A : Finset (Band k K))
    (ht : ∀ j, 0 < clockUnit η (s.radius j))
    (hs : s.StepEstimate ν η m d D)
    (hinc : ∀ a : Trail M k K, ∀ C ∈ (cube M).powerset,
      (∑ j ∈ A, ((s.algo ν η A).raw a).triple j) ≤ s.baseLoss ν C + s.totalExtra ν A a C)
    (hmean : ∀ C ∈ (cube M).powerset, Path.expect
      (Path.restore (s.forward η A) (C.subtype (· ∈ cube M))) Finset.univ
        (fun a => s.totalExtra ν A a C) ≤ L * (Fintype.card (Band k K) : ℝ)) :
    (s.algo ν η A).Assumptions (cube M).powerset A (s.cost (clockUnit η))
      (s.baseLoss ν) D m d L := by
  have hp := s.forward_prob A ht
  refine ⟨hp,fun C _ => Path.restore_markov _ hp _,?_,s.algo_normalized ν η A,
    s.algo_commute ν η A,?_,fun a C hc _ => hinc a C hc,hmean,?_,?_,?_,?_⟩
  · intro S C _
    exact activeW_nonneg s.F exists_randomCurrentModel S _ _ _
  · intro a C _
    refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun t _ => ?_
    exact s.increment_nn h ν _ a (j,t)
  · intro j _ S
    exact ⟨zero_le_one.trans (s.loss_ge_one h ν _ _ _),
      zero_le_one.trans (s.loss_ge_one h ν _ _ _), zero_le_one.trans (s.loss_ge_one h ν _ _ _)⟩
  · intro j _ S
    exact s.pairRatio_nonneg h j _
  · intro a ha j _
    exact s.post_mono h η A a ha j
  · exact s.post_step ν η m d D A hs

noncomputable def extraCost (ν L : ℝ) : ℝ :=
  13 ^ 3 * ((2 : ℝ) ^ ν / ((2 : ℝ) ^ ν - 1)) * (L * 27)

lemma extraCost_pos {ν L : ℝ} (hν : 0 < ν) (hL : 0 < L) : 0 < extraCost ν L := by
  have ht := sub_pos.mpr (Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) hν)
  unfold extraCost
  positivity

end Stack

end IsingOrderedGap.AppBB10
