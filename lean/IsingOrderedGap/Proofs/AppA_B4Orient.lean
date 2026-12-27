-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B4ManyTubes
public import IsingOrderedGap.Proofs.AppA_B4Apply
import all IsingOrderedGap.Proofs.AppA_B6Split

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators Classical

namespace IsingOrderedGap.AppAB4

open IsingOrderedGap.AppBB10

open IsingOrderedGap.AppAB6 IsingOrderedGap.AppAFull IsingOrderedGap.RandomCurrentMeet
  IsingOrderedGap.AppBB3Collapsed

/-! The outer family is cut in reverse order on each of its arms.
Reversing the sources leaves the entire law of the component unchanged. -/

variable {V : Type} [Fintype V] [DecidableEq V] [LinearOrder V]

lemma active_symm (F : FiniteGraph V) (S : Finset V) (i j : V) (D : Finset V) :
    activeW F S i j D = activeW F S j i D := by
  let J := F.deleteVertices (univ \ S)
  let G := fgEdgeGraph J
  rw [activeW,activeW]
  by_cases ha : i ∈ S ∧ j ∈ S
  · rw [ite_eq_left ha,ite_eq_left ha.symm]
    dsimp only [compWeightEdge]
    congr 1
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
    have he : hasExactSources G univ n i j ↔ hasExactSources G univ n j i := by
      unfold hasExactSources
      simp only [Bool.xor_comm]
    by_cases hs : hasExactSources G univ n i j
    · have h := (sources_mem_cluster G i j n m hs rfl).2
      rw [mem_cluster_single] at h
      have hc : clusterIn G univ {i} n m = clusterIn G univ {j} n m := by
        ext v
        rw [mem_cluster_single,mem_cluster_single]
        exact ⟨fun e => (G.connectedIn_symm _ n m h).trans e,fun e => h.trans e⟩
      simp only [← show G = fgEdgeGraph (F.deleteVertices (univ \ S)) from rfl, hs, he.mp hs, hc]
    · simp only [← show G = fgEdgeGraph (F.deleteVertices (univ \ S)) from rfl,
        hs,mt he.mpr hs,false_and,ite_false]
  · rw [ite_eq_right ha,ite_eq_right (mt and_comm.mpr ha)]

lemma two_turn (F : FiniteGraph V) (i j k l : V) (E : Event V) :
    two (activeW F) univ j i l k (all V) E = two (activeW F) univ i j k l (all V) E := by
  unfold two joint
  refine Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun D _ => ?_
  rw [active_symm F _ j i, active_symm F _ l k]

lemma two_event (F : FiniteGraph V) (rc : RandomCurrentModel F) (i j k l : V) (E : Event V) :
    two (activeW F) univ i j k l (all V) E =
      ∑ D, if E D then rc.compWeight k l D * F.pairDeleted D i j else 0 := by
  rw [two_swap (activeW_vacantCut F),two_expand]
  refine Finset.sum_congr rfl fun D _ => ?_
  rw [arm_all, activeW_sum_eq_pairDeleted F exists_randomCurrentModel, activeW_univ F rc,
    Finset.sdiff_sdiff_eq_self (Finset.subset_univ D)]

/-- The arguments are always listed near pair first, far pair second.
Only the choice of the retained endpoints changes. -/
def keep (b : Bool) (x a : V) : V := if b then x else a

noncomputable def piece (F : FiniteGraph V) (rc : RandomCurrentModel F)
    (x y a b : V) (D : Finset V) : ℝ := rc.compWeight y b D * F.pairDeleted D x a

omit [LinearOrder V] in
lemma piece_nn (F : FiniteGraph V) (rc : RandomCurrentModel F) (x y a b : V) (D : Finset V) :
    0 ≤ piece F rc x y a b D := by
  refine mul_nonneg (rc.compWeight_nonneg _ _ _) ?_
  unfold FiniteGraph.pairDeleted
  split
  · exact le_rfl
  · exact fg_pair_nonneg _ _ _

lemma two_oriented (F : FiniteGraph V) (rc : RandomCurrentModel F) (t : Bool)
    (x y a b : V) (E : Event V) :
    two (activeW F) univ (keep t x a) (keep (!t) x a) (keep t y b) (keep (!t) y b)
      (all V) E = ∑ D, if E D then piece F rc x y a b D else 0 := by
  cases t
  · exact (two_turn F x a y b E).trans (two_event F rc x a y b E)
  · exact two_event F rc x a y b E

end IsingOrderedGap.AppAB4
