-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppB_B10Schedule
public import IsingOrderedGap.Proofs.AppB_B10Hit

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators Classical

namespace IsingOrderedGap.AppBB10

namespace Stack

variable {M k K : ℕ} (s : Stack M k K)
variable [LinearOrder (cube M)]

/-- The one-band transition estimate needed for a history. -/
def StepEstimate (ζ η Mloss d D : ℝ) : Prop :=
  ∀ (j : Band k K) (S : State M),
    s.loss ζ (s.y j.1) (s.radius j) (Finset.univ \ S) ≤ Mloss →
    (∑ T, bandKernel (activeW s.F) ((s.band j).subtype (· ∈ cube M))
      (clockUnit η (s.radius j)) S T * s.pairRatio j (Finset.univ \ T)) ≤
      d * Real.exp (-(16 * (D + 3)))

/-- Along positive paths the post-step test dominates its terminal value. -/
lemma post_mono {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ)
    (η : ℝ) (A : Finset (Band k K)) (a : Trail M k K)
    (ha : 0 < Path.weight (s.forward η A) Finset.univ a) (j : Band k K) :
    s.pairRatio j (Finset.univ \ a (Fin.last _)) ≤
      s.pairRatio j (Finset.univ \ a ((order k K) j).succ) := by
  have hs := Path.bands_shrink (W := activeW s.F) (s.selected A) (s.unitAt η) a ha
  exact s.pairRatio_antitone h j
    (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (hs (Fin.le_last _)))

lemma post_step (ν η Mloss d D : ℝ) (A : Finset (Band k K))
    (hstep : s.StepEstimate ν η Mloss d D) (j : Band k K) (hj : j ∈ A)
    (S : State M) (hpre : s.loss ν (s.y j.1) (s.radius j) (Finset.univ \ S) ≤ Mloss) :
    (∑ T, s.forward η A (order k K j) S T * s.pairRatio j (Finset.univ \ T)) ≤
      d * Real.exp (-(16 * (D + 3))) := by
  simpa only [forward, Path.bands, selected, unitAt, Equiv.symm_apply_apply, ite_eq_left hj]
    using hstep j S hpre

/-- A transition estimate for ζ is also valid for a smaller exponent,
which raises every loss. -/
lemma step_weaken {ν ζ η Mloss d D : ℝ}
    (h : s.StepEstimate ζ η Mloss d D)
    (hle : ∀ j, ∀ C, s.loss ζ (s.y j.1) (s.radius j) C ≤ s.loss ν (s.y j.1) (s.radius j) C) :
    s.StepEstimate ν η Mloss d D :=
  fun j S hpre => h j S ((hle j _).trans hpre)

end Stack

end IsingOrderedGap.AppBB10
