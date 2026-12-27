-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B6Exposure
public import IsingOrderedGap.Proofs.AppA_B6Unique
public import IsingOrderedGap.Proofs.AppA_B6Probability

/-!
# Appendix A.2 (`B6`) Random-Current Cluster Law & Exposure Fubini Identity

Connects the abstract `RandomCurrentModel F` (which is unique by `RandomCurrentModel.compWeight_unique`)
to the explicit two-current `EdgeGraph` model on `fgEdgeGraph F`, yielding:
- `exists_twoCurr_cluster_law`: for any `F : FiniteGraph V`, `rc : RandomCurrentModel F`, and
  vertex `g : V`, there exist the two-sourceless-currents cluster law `P_C : Finset V → ℝ` and
  deleted-graph connection probability `Pr_conn : Finset V → Finset V → ℝ` satisfying:
  1. `P_C` is a probability distribution supported on clusters containing `g`;
  2. `∑_{C ∩ B ≠ ∅} P_C C ≤ (F.condMeanOnConst B true (σ_g)) ^ 2`;
  3. `0 ≤ Pr_conn D B ≤ 1` and `Pr_conn D B ≤ ((F.deleteVertices D).condMeanOnConst B true (σ_g)) ^ 2`;
  4. `∑_C P_C C * F.pairDeleted C x y = F.pair x y - F.pair x g * F.pair y g`;
  5. `∑_{C ∩ B ≠ ∅} P_C C * F.pairDeleted C x y = ∑_D rc.compWeight x y D * Pr_conn D B`.
-/

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators Classical

namespace IsingOrderedGap.AppAB6

open IsingOrderedGap.AppAFull
open IsingOrderedGap.RandomCurrentMeet
open IsingOrderedGap.AppBB3Collapsed

section TwoCurrentModel

variable {V : Type} [Fintype V] [DecidableEq V] [LinearOrder V]

end TwoCurrentModel

/-! ### 3. Public LinearOrder-Free Cluster Law Interface -/

/-- **Complete Two-Sourceless-Currents Cluster Law & Switching Exposure Interface:**
for any finite ferromagnetic graph `F`, its unique `rc : RandomCurrentModel F`, and any vertex `g`,
provides the cluster probability distribution `P_C` of `C_g` and deleted-graph hitting probability
`Pr_conn D B` satisfying all 5 properties required by `ordered_lem_4_1_cluster_separator`. -/
theorem exists_twoCurr_cluster_law {V : Type} [Fintype V] [DecidableEq V]
    (F : FiniteGraph V) (rc : RandomCurrentModel F) (g : V) :
    ∃ (P_C : Finset V → ℝ) (Pr_conn : Finset V → Finset V → ℝ),
      (∀ C, 0 ≤ P_C C) ∧
      (∀ C, g ∉ C → P_C C = 0) ∧
      (∑ C : Finset V, P_C C = 1) ∧
      (∀ B : Finset V, g ∉ B →
        (∑ C : Finset V, if (C ∩ B).Nonempty then P_C C else 0) ≤
          (F.condMeanOnConst B true (fun σ => spin (σ g))) ^ 2) ∧
      (∀ D B : Finset V, g ∉ B →
        0 ≤ Pr_conn D B ∧ Pr_conn D B ≤ 1 ∧
        Pr_conn D B ≤ ((F.deleteVertices D).condMeanOnConst B true (fun σ => spin (σ g))) ^ 2) ∧
      (∀ x y : V,
        (∑ C : Finset V, P_C C * F.pairDeleted C x y) = F.pair x y - F.pair x g * F.pair y g) ∧
      (∀ (x y : V) (B : Finset V), g ∉ B →
        (∑ C : Finset V, if (C ∩ B).Nonempty then P_C C * F.pairDeleted C x y else 0) =
          ∑ D : Finset V, rc.compWeight x y D * Pr_conn D B) := by
  letI : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  have hrc := rc_compWeight_eq_edge F rc
  refine ⟨compWeightEdge F g g, twoCurrConnectProb F g, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro C; rw [← hrc]; exact rc.compWeight_nonneg g g C
  · intro C hgC; rw [compWeightEdge_eq_Ψ_pair]; simp [hgC]
  · rw [← hrc, rc.compWeight_sum_eq_pair g g]
    unfold FiniteGraph.pair FiniteGraph.expect gibbsMean partitionFn
    have h1 : ∀ σ : V → Bool, spin (σ g) * spin (σ g) = 1 := fun σ => by cases σ g <;> norm_num [spin]
    simp_rw [h1, mul_one]; exact div_self (partitionFn_pos F.J 0).ne'
  · intro B hgB
    rw [twoCurr_hit]
    have hbd := (twoCurrConnectProb_bounds F g ∅ B hgB).2.2
    have hdel0 : F.deleteVertices ∅ = F := by cases F; simp [FiniteGraph.deleteVertices]
    rwa [hdel0] at hbd
  · exact fun D B hgB => twoCurrConnectProb_bounds F g D B hgB
  · intro x y
    have hcov := rc.switching_cov g x g y
    rw [hrc] at hcov
    have hM2_zero : (∑ D : Finset V, compWeightEdge F g y D * F.pairDeleted D x g) = 0 :=
      Finset.sum_eq_zero fun D _ => by
        by_cases hgD : g ∈ D
        · unfold FiniteGraph.pairDeleted; rw [ite_eq_left (Or.inr hgD), mul_zero]
        · rw [compWeightEdge_eq_Ψ_pair, ite_eq_right (fun h => hgD h.1), zero_mul]
    rw [hM2_zero, add_zero] at hcov
    rw [← hcov]
    unfold FiniteGraph.cov gibbsCov FiniteGraph.pair FiniteGraph.expect
    have h1 : (fun σ : V → Bool => spin (σ g) * spin (σ x) * (spin (σ g) * spin (σ y))) =
        (fun σ => spin (σ x) * spin (σ y)) := funext fun σ => by cases σ g <;> cases σ x <;> cases σ y <;> norm_num [spin]
    have h2 : (fun σ : V → Bool => spin (σ g) * spin (σ x)) = (fun σ => spin (σ x) * spin (σ g)) :=
      funext fun σ => mul_comm _ _
    have h3 : (fun σ : V → Bool => spin (σ g) * spin (σ y)) = (fun σ => spin (σ y) * spin (σ g)) :=
      funext fun σ => mul_comm _ _
    rw [h1, h2, h3]
  · intro x y B _
    rw [hrc]
    exact twoCurr_exposure_fubini F g x y B

end IsingOrderedGap.AppAB6
