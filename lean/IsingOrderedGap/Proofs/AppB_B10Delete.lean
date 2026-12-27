-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppB_CapacityChain
public import IsingOrderedGap.Proofs.AppB_B10Match
public import IsingOrderedGap.Proofs.AppB_B10Subgraph
public import IsingOrderedGap.Proofs.AppB_B10Stack
public import IsingOrderedGap.Proofs.AppB_B10Tail

/-!
# Appendix B.2 — The marked component after vertex deletion

The vertex set stays fixed. A bond incident to a deleted vertex has coupling
zero, so we can record the marked component in the original lattice coordinates.
-/

@[expose] public section

open scoped Classical
open IsingOrderedGap.AppBFull IsingOrderedGap.AppAB6

namespace IsingOrderedGap.AppBB10
namespace Stack

variable {M k K : ℕ} (s : Stack M k K) (D : Finset (cube M))

/-- Couplings of the surviving bonds, extended by zero to all box bonds. -/
noncomputable def deletedK (e : BoxEdge M) : ℝ :=
  if (boxEdgeGraph 0 M).u e ∈ D ∨ (boxEdgeGraph 0 M).v e ∈ D then 0 else max s.β 0

theorem deletedK_nonneg (e : BoxEdge M) : 0 ≤ s.deletedK D e := by
  unfold deletedK
  exact ite_nonneg le_rfl (le_max_right _ _)

theorem deletedK_le (e : BoxEdge M) : s.deletedK D e ≤ max s.β 0 := by
  unfold deletedK
  split
  · exact le_max_right _ _
  · exact le_rfl

/-- Deleting rows and columns of the interaction matrix deletes precisely
the bonds with an endpoint in `D`, in either orientation. -/
theorem deleteVertices_eq_boxSubFiniteGraph :
    s.F.deleteVertices D = boxSubFiniteGraph M (s.deletedK D) (s.deletedK_nonneg D) := by
  simp only [F, FiniteGraph.deleteVertices, boxSubFiniteGraph, FiniteGraph.mk.injEq]
  funext a b
  rw [Finset.ite_zero_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h : ((boxEdgeGraph 0 M).u e = a ∧ (boxEdgeGraph 0 M).v e = b) ∨
      ((boxEdgeGraph 0 M).u e = b ∧ (boxEdgeGraph 0 M).v e = a)
  · simp only [h, ↓reduceIte, deletedK]
    rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> simp only [hu, hv, or_comm]
  · simp [h]

/-- The component law on a box with arbitrary nonnegative bond couplings. -/
theorem rc_compWeight_eq_subWeight {x : Site}
    (h0 : (0 : Site) ∈ cube M) (hx : x ∈ cube M)
    (J : BoxEdge M → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (rc : RandomCurrentModel (boxSubFiniteGraph M J hJ)) (S : Finset (cube M)) :
    rc.compWeight ⟨0, h0⟩ ⟨x, hx⟩ S =
      subWeight h0 hx J hJ (S.map ⟨Subtype.val, Subtype.val_injective⟩) := by
  rw [rc_compWeight_eq_box J hJ rc]
  unfold subWeight
  dsimp only
  simp only [Finset.map_inj]

section Component

variable [LinearOrder (cube M)]

/-- The order used to enumerate edges does not affect the law in lattice
coordinates. Both enumerations give the same random-current model. -/
theorem compWeightEdge_eq_subWeight {x : Site}
    (h0 : (0 : Site) ∈ cube M) (hx : x ∈ cube M)
    (J : BoxEdge M → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (C : Finset Site) (hC : C ∈ (cube M).powerset) :
    compWeightEdge (boxSubFiniteGraph M J hJ) ⟨0, h0⟩ ⟨x, hx⟩ (C.subtype (· ∈ cube M)) =
      subWeight h0 hx J hJ C := by
  obtain ⟨rc⟩ := exists_randomCurrentModel (boxSubFiniteGraph M J hJ)
  rw [← rc_compWeight_eq_edge _ rc, rc_compWeight_eq_subWeight]
  apply congrArg (subWeight h0 hx J hJ)
  change (C.subtype (· ∈ cube M)).map (Function.Embedding.subtype _) = C
  rw [Finset.subtype_map]
  exact Finset.filter_true_of_mem fun _ hz => Finset.mem_powerset.mp hC hz

/-- Relabel the component by sites. This equality of the two fixed-vertex
models also holds for isolated marks and coincident marks. -/
theorem compWeightEdge_delete_eq_subWeight (C : Finset Site) (hC : C ∈ (cube M).powerset) :
    compWeightEdge (s.F.deleteVertices D) ⟨0, s.h0⟩ ⟨s.x, s.hx⟩ (C.subtype (· ∈ cube M)) =
      subWeight s.h0 s.hx (s.deletedK D) (s.deletedK_nonneg D) C := by
  rw [s.deleteVertices_eq_boxSubFiniteGraph D]
  exact compWeightEdge_eq_subWeight s.h0 s.hx _ _ C hC

theorem compWeightEdge_delete_nonneg (C : Finset Site) (hC : C ∈ (cube M).powerset) :
    0 ≤ compWeightEdge (s.F.deleteVertices D) ⟨0, s.h0⟩ ⟨s.x, s.hx⟩
      (C.subtype (· ∈ cube M)) := by
  rw [s.compWeightEdge_delete_eq_subWeight D C hC]
  exact subWeight_nonneg _ _ _ _ _

theorem compWeightEdge_delete_sum_nonneg :
    0 ≤ ∑ C ∈ (cube M).powerset, compWeightEdge (s.F.deleteVertices D)
      ⟨0, s.h0⟩ ⟨s.x, s.hx⟩ (C.subtype (· ∈ cube M)) :=
  Finset.sum_nonneg (s.compWeightEdge_delete_nonneg D)

theorem compWeightEdge_delete_sum_le_one :
    (∑ C ∈ (cube M).powerset, compWeightEdge (s.F.deleteVertices D)
      ⟨0, s.h0⟩ ⟨s.x, s.hx⟩ (C.subtype (· ∈ cube M))) ≤ 1 := by
  rw [Finset.sum_congr rfl (s.compWeightEdge_delete_eq_subWeight D)]
  exact subWeight_bound _ _ _ _

end Component
end Stack
end IsingOrderedGap.AppBB10
