-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppB_CapacityChain
public import IsingOrderedGap.Proofs.AppB_B10Match
public import IsingOrderedGap.Proofs.AppB_B10Vacancy

/-!
# Appendix B.2 — Component weights on the surviving vertices

Deletion sets incident couplings to zero while keeping the vertex type fixed.
The marks must therefore be restricted to the active set, even on the diagonal.
For a surviving mark, every component of nonzero weight stays inside that set.
-/

@[expose] public section

open scoped Classical
open IsingOrderedGap.AppAB6 IsingOrderedGap.RandomCurrentMeet

namespace IsingOrderedGap.AppBB10

variable {V : Type} [Fintype V] [DecidableEq V] (F : FiniteGraph V)

/-- The vacuum partition sum on the active set. -/
noncomputable def activeZ (S : Finset V) : ℝ :=
  currentZ (F.deleteVertices (Finset.univ \ S))

theorem activeZ_pos [LinearOrder V] (S : Finset V) : 0 < activeZ F S :=
  currentZ_pos _

private lemma activeZ_sdiff (S C : Finset V) :
    currentZ ((F.deleteVertices (Finset.univ \ S)).deleteVertices C) = activeZ F (S \ C) := by
  have hJ : ((F.deleteVertices (Finset.univ \ S)).deleteVertices C).J =
      (F.deleteVertices (Finset.univ \ (S \ C))).J := by
    funext u v
    by_cases hu : u ∈ C <;> by_cases hv : v ∈ C <;>
      simp [FiniteGraph.deleteVertices, hu, hv]
  unfold activeZ currentZ
  rw [hJ]

variable [LinearOrder V]

/-- Marked component weight on the surviving graph, extended by zero on missing rows. -/
noncomputable def activeW (S : Finset V) (x y : V) (C : Finset V) : ℝ :=
  if x ∈ S ∧ y ∈ S then compWeightEdge (F.deleteVertices (Finset.univ \ S)) x y C else 0

private lemma closed_of_zero_coupling {G : B6Graph V} {I : Finset (FgEdge V)}
    {n : B6Config V} (hn : G.currWeight I n ≠ 0)
    {e : FgEdge V} (he : e ∈ I) (hK : G.K e = 0) : n e = .closed := by
  have hw : (n e).weight (G.K e) ≠ 0 :=
    fun h => hn (Finset.prod_eq_zero he h)
  rw [hK] at hw
  cases h : n e <;> simp [h, EdgeState.weight] at hw ⊢

/-- For a nonzero pair of current weights all crossing bonds are closed in
both currents. This applies on any edge set, including the internal edges of C. -/
private lemma clusterIn_subset_active (S : Finset V) {x : V} (hx : x ∈ S)
    (I : Finset (FgEdge V)) (n m : B6Config V) :
    let G := fgEdgeGraph (F.deleteVertices (Finset.univ \ S))
    G.currWeight I n * G.currWeight I m ≠ 0 → clusterIn G I {x} n m ⊆ S := by
  intro G hw
  have hcut : ∀ e ∈ I, e ∉ edgesIn G I S ∪ edgesOut G I S →
      n e = .closed ∧ m e = .closed := by
    intro e he hcross
    have hK : G.K e = 0 := by
      change (if G.u e ∈ Finset.univ \ S ∨ G.v e ∈ Finset.univ \ S then 0
        else F.J (G.u e) (G.v e)) = 0
      apply ite_eq_left
      by_contra h
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_or, not_not] at h
      exact hcross (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, h⟩))
    exact ⟨closed_of_zero_coupling (left_ne_zero_of_mul hw) he hK,
      closed_of_zero_coupling (right_ne_zero_of_mul hw) he hK⟩
  intro z hz
  exact (((connectedIn_stays_of_no_cut G I S hcut).1 x hx z).mp
    ((mem_cluster_single G I x z n m).mp hz)).1

/-- From a surviving root, a component reaching an inactive vertex contributes zero. -/
theorem Ψ_pair_active_zero {S C : Finset V} {x : V} (y : V) (hx : x ∈ S) (hC : ¬ C ⊆ S) :
    Ψ_pair (F.deleteVertices (Finset.univ \ S)) x y C = 0 := by
  unfold Ψ_pair
  dsimp only
  refine Finset.sum_eq_zero fun n _ => Finset.sum_eq_zero fun m _ => ?_
  split
  · rename_i h
    by_contra hw
    apply hC
    rw [← h.2.2]
    exact clusterIn_subset_active F S hx _ n m hw
  · rfl

/-- Deleting vertices outside C preserves all the internal current weights. -/
theorem Ψ_pair_active_eq {S C : Finset V} (x y : V) (hC : C ⊆ S) :
    Ψ_pair (F.deleteVertices (Finset.univ \ S)) x y C = Ψ_pair F x y C := by
  let G := fgEdgeGraph F
  let H := fgEdgeGraph (F.deleteVertices (Finset.univ \ S))
  have hw (n : B6Config V) :
      H.currWeight (edgesIn H Finset.univ C) n = G.currWeight (edgesIn G Finset.univ C) n := by
    refine Finset.prod_congr rfl fun e he => ?_
    obtain ⟨hu, hv⟩ := (Finset.mem_filter.mp he).2
    have hK : H.K e = G.K e := by
      change (if G.u e ∈ Finset.univ \ S ∨ G.v e ∈ Finset.univ \ S then 0 else G.K e) = G.K e
      exact ite_eq_right fun h => h.elim
        (fun h' => (Finset.mem_sdiff.mp h').2 (hC hu))
        (fun h' => (Finset.mem_sdiff.mp h').2 (hC hv))
    rw [hK]
  unfold Ψ_pair
  dsimp only
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
  rw [hw n, hw m]
  rfl

/-- The internal factor comes from F itself. The exterior factor is the
square of the vacuum sum after erasing the whole marked component. -/
theorem activeW_vacantCut : VacantCut (activeW F) (Ψ_pair F) (activeZ F) where
  Z_pos := activeZ_pos F
  weight S x y C := by
    unfold activeW
    by_cases hs : x ∈ S ∧ y ∈ S
    · rw [ite_eq_left hs, compWeightEdge_eq_Ψ_pair]
      by_cases hc : C ⊆ S
      · have hZ := activeZ_sdiff F S C
        unfold currentZ at hZ
        simp only [hc, and_true, Ψ_pair_active_eq F x y hc, hZ]
        rfl
      · simp [hc, Ψ_pair_active_zero F y hs.1 hc]
    · have h : ¬ (x ∈ C ∧ y ∈ C ∧ C ⊆ S) :=
        fun h => hs ⟨h.2.2 h.1, h.2.2 h.2.1⟩
      rw [ite_eq_right hs, ite_eq_right h]

/-- At the start of erasure the weight is the original marked component law. -/
theorem activeW_univ (rc : RandomCurrentModel F) (x y : V) (C : Finset V) :
    activeW F Finset.univ x y C = rc.compWeight x y C := by
  have h : F.deleteVertices ∅ = F := by cases F; simp [FiniteGraph.deleteVertices]
  simp [activeW, h, rc_compWeight_eq_edge F rc]

variable (hrc : ∀ J : FiniteGraph V, Nonempty (RandomCurrentModel J))

include hrc

theorem activeW_nonneg (S : Finset V) (x y : V) (C : Finset V) :
    0 ≤ activeW F S x y C := by
  obtain ⟨rc⟩ := hrc (F.deleteVertices (Finset.univ \ S))
  rw [activeW, ← rc_compWeight_eq_edge _ rc]
  split
  · exact rc.compWeight_nonneg x y C
  · exact le_rfl

theorem activeW_vacuum_nonneg (S : Finset V) (g : V) (R : Finset V) :
    0 ≤ activeW F S g g R :=
  activeW_nonneg F hrc S g g R

/-- Summing over the component gives the zero-extended correlation, including
the case of a coincident pair of marks at an erased vertex. -/
theorem activeW_sum_eq_pairDeleted (S : Finset V) (x y : V) :
    ∑ C, activeW F S x y C = F.pairDeleted (Finset.univ \ S) x y := by
  obtain ⟨rc⟩ := hrc (F.deleteVertices (Finset.univ \ S))
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;>
    simp [activeW, FiniteGraph.pairDeleted, hx, hy, ← rc_compWeight_eq_edge _ rc,
      rc.compWeight_sum_eq_pair]

/-- A flag at a surviving site samples a probability law on components. -/
theorem activeW_vacuum_sum (S : Finset V) (g : V) (hg : g ∈ S) :
    ∑ R, activeW F S g g R = 1 := by
  rw [activeW_sum_eq_pairDeleted F hrc]
  simp [FiniteGraph.pairDeleted, hg, AppAFull.fg_pair_self]

end IsingOrderedGap.AppBB10
