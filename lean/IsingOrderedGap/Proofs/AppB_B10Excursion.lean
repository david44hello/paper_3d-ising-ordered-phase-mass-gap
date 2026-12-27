-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppB_CapacityChain
public import IsingOrderedGap.Proofs.AppB_B10Schedule
public import IsingOrderedGap.Proofs.AppB_B10Hit

@[expose] public section

open scoped Classical

namespace IsingOrderedGap.AppBB10
namespace Stack

open AppA2OrderPropA14 (mem_closedCube_iff_supDist supDist_symm)

variable {M k K : ℕ} (s : Stack M k K)

/-- The central test precedes its own sweep. Both auxiliary tests are
distinct from every swept band, even at the end of the schedule. -/
private lemma disjoint_before_test {N r R : ℕ} {η : ℝ} (hw : s.Window N r R η)
    (A : Finset (Band k K)) (i : Band k K × Fin 3) (x : cube M)
    (hx : x.val ∈ s.auxBand i) (j : Fin (Slots k K)) (hj : j.castSucc < atTest i) :
    Disjoint ((closedCube x.val (s.auxRadius i)).subtype (· ∈ cube M)) (s.selected A j) := by
  have hne : i ≠ ((order k K).symm j, 1) := by
    rintro rfl
    simp [atTest] at hj
  simp only [selected]
  split
  · refine Finset.disjoint_left.mpr fun z hz hb => ?_
    have hmem : z.val ∈ closedCube x.val (s.auxRadius i) := by simpa using hz
    have hband : z.val ∈ s.auxBand ((order k K).symm j, 1) := by simpa using hb
    have hdist := (mem_closedCube_iff_supDist _ _ _).mp hmem
    rw [supDist_symm] at hdist
    exact (hw.auxRadius_lt_supDist hne hx hband).not_ge hdist
  · exact disjoint_bot_right

variable [LinearOrder (cube M)]

/-- Ordered (v5), (2.4), in component weights on the surviving set.
The marks may coincide and missing rows have zero weight. -/
def Excursion (N : ℕ) (L : ℝ) : Prop :=
  ∀ (S : State M) (x y : cube M) (d : ℕ), 1 ≤ d → d ≤ N / 2 →
    (∑ B : State M, if ¬ B ⊆ ((closedCube x.val d).subtype (· ∈ cube M)) then
      activeW s.F S x y B else 0) ≤ L * ordA d

/-- LowTemp (166 v4), Lemma 3.16. A single excursion from the first mark
bounds the mean pair loss over the entire sweep up to the test. -/
theorem pair_loss_bound {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ)
    {N r R : ℕ} {η L : ℝ} (hw : s.Window N r R η) (hL : 0 ≤ L) (hexc : s.Excursion N L)
    (A : Finset (Band k K)) (ht : ∀ j, 0 < clockUnit η (s.radius j))
    (C : State M) (i : Band k K × Fin 3) (x y : cube M) (hx : x.val ∈ s.auxBand i) :
    s.F.pairDeleted C x y -
        (∑ a : Trail M k K, Path.weight (Path.restore (s.forward η A) C) Finset.univ a *
          s.F.pairDeleted (Finset.univ \ (a (atTest i) \ C)) x y) ≤
      (L * 27) * criticalA (s.auxRadius i) := by
  have hd := hw.auxRadius_pos i
  have hN : s.auxRadius i ≤ N / 2 := by
    have := hw.auxRadius_small i
    have := hw.bulk
    omega
  have hhit := Path.restore_loss_le_hit (E := s.selected A) (t := s.unitAt η)
    (activeW_vacantCut s.F) (activeW_vacuum_sum s.F exists_randomCurrentModel)
    (activeW_nonneg s.F exists_randomCurrentModel) (s.forward_prob A ht) C x y
    ((closedCube x.val (s.auxRadius i)).subtype (· ∈ cube M)) (atTest i)
    (s.disjoint_before_test hw A i x hx)
  have hpair := hhit.trans (hexc (Finset.univ \ C) x y (s.auxRadius i) hd hN)
  simp only [activeW_sum_eq_pairDeleted s.F exists_randomCurrentModel,
    Finset.sdiff_sdiff_eq_self (Finset.subset_univ C)] at hpair
  rw [mul_assoc L]
  exact hpair.trans (mul_le_mul_of_nonneg_left (ordA_bounds hd (h.critical.criticalA_pos _)).2 hL)

end Stack
end IsingOrderedGap.AppBB10
