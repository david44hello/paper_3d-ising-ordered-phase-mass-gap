-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppB_CapacityChain
public import IsingOrderedGap.Proofs.AppB_B10Base
public import IsingOrderedGap.Proofs.AppB_B10Terminal
public import IsingOrderedGap.Proofs.AppA_A3Pass

/-!
# Appendix B.2 — Deletion losses and the terminal pair test

Isolating deleted vertices retains their unit diagonal. Zero extension
therefore increases the loss, and gives the same pair test on disjoint bands.
-/

@[expose] public section

open scoped Classical

namespace IsingOrderedGap.AppBB10

open AppAFull

section FiniteGraph

variable {V : Type*} [Fintype V]

private lemma sum_matrix_mul {ι : Type*} (I : Finset ι) (f : V → V → ι → ℝ)
    (g : V → V → ℝ) :
    (∑ a : V, ∑ b : V, (∑ i ∈ I, f a b i) * g a b) =
      ∑ i ∈ I, ∑ a : V, ∑ b : V, f a b i * g a b := by
  simp only [Finset.sum_mul]
  symm
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

variable [DecidableEq V]

private lemma grid_loss_eq (F J : FiniteGraph V) (I : Finset Site)
    (w : Site → V → ℝ) (c A : ℝ) :
    c * (∑ x ∈ I, (F.pairMeasure (w x) (w x) - J.pairMeasure (w x) (w x)) / A) =
      ∑ a : V, ∑ b : V, (c / A * ∑ x ∈ I, w x a * w x b) * (F.pair a b - J.pair a b) := by
  simp only [FiniteGraph.pairMeasure, ← Finset.sum_sub_distrib, Finset.sum_div, Finset.mul_sum]
  rw [sum_matrix_mul]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => ?_
  ring

/-- The single-band form of the matrix expansion in Appendix A. -/
theorem bandLoss_eq_sum_bandLossMat (F J : FiniteGraph V) (ι : Site → Option V)
    (z : Site) (u : ℕ) (ν : ℝ) :
    bandLoss F J ι z u ν =
      1 + ∑ a : V, ∑ b : V, bandLossMat ι z ν {u} a b * (F.pair a b - J.pair a b) := by
  simp only [bandLoss, bandLossMat, Finset.sum_singleton]
  rw [add_right_inj, sum_matrix_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  apply grid_loss_eq

lemma pairDeleted_le_deleteVertices_pair (F : FiniteGraph V) (D : Finset V) (a b : V) :
    F.pairDeleted D a b ≤ (F.deleteVertices D).pair a b := by
  unfold FiniteGraph.pairDeleted
  split
  · exact fg_pair_nonneg _ _ _
  · exact le_rfl

/-- Deleting more vertices decreases the zero-extended pair, including on the diagonal. -/
lemma pairDeleted_antitone (F : FiniteGraph V) {D D' : Finset V} (hD : D ⊆ D') (a b : V) :
    F.pairDeleted D' a b ≤ F.pairDeleted D a b := by
  have hsub (p q : V) : p ∈ D ∨ q ∈ D → p ∈ D' ∨ q ∈ D' :=
    Or.imp (fun hp => hD hp) (fun hq => hD hq)
  by_cases hab : a ∈ D' ∨ b ∈ D'
  · rw [FiniteGraph.pairDeleted, ite_eq_left hab]
    exact (pairDeleted_bounds F D a b).1
  simp only [FiniteGraph.pairDeleted, ite_eq_right hab, ite_eq_right (mt (hsub a b) hab)]
  refine fg_pair_mono ?_ a b
  intro p q
  by_cases hpq : p ∈ D' ∨ q ∈ D'
  · exact (show (F.deleteVertices D').J p q = 0 by
      simp [FiniteGraph.deleteVertices, hpq]).trans_le ((F.deleteVertices D).nonneg p q)
  simp [FiniteGraph.deleteVertices, hpq, mt (hsub p q) hpq]

end FiniteGraph

/-- The only discrepancy between the two conventions is on deleted diagonal entries.
Disjoint tests give those entries coefficient zero. -/
lemma pairMeasure_eq_pairMeasureDeleted_of_disjoint {Λ I O : Finset Site}
    (F : FiniteGraph Λ) (D : Finset Λ) (hIO : Disjoint I O) :
    (F.deleteVertices D).pairMeasure (fun a => uniformWeight I a.val)
        (fun b => uniformWeight O b.val) =
      F.pairMeasureDeleted D (fun a => uniformWeight I a.val) (fun b => uniformWeight O b.val) := by
  unfold FiniteGraph.pairMeasure FiniteGraph.pairMeasureDeleted
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases hab : a = b
  · subst b
    by_cases ha : a.val ∈ I
    · simp [uniformWeight, Finset.disjoint_left.mp hIO ha]
    · simp [uniformWeight, ha]
  · rw [AppA2OrderPropA14.deleteVertices_pair_eq_pairDeleted_of_ne F D hab]

namespace Stack

variable {M k K : ℕ} (s : Stack M k K) {Δ E δ : ℝ}

lemma loss_ge_one (h : Stage1PublishedInputs Δ E δ) (ν : ℝ) (z : Site) (u : ℕ)
    (D : Finset (cube M)) :
    1 ≤ s.loss ν z u D := by
  unfold loss
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_)
  exact mul_nonneg (bandLossMat_nonneg _ _ _ _ (fun m _ => h.critical.criticalA_pos m) a b)
    (sub_nonneg.mpr (pairDeleted_bounds s.F D a b).2.1)

lemma bandLoss_le_loss (h : Stage1PublishedInputs Δ E δ) (ν : ℝ) (z : Site) (u : ℕ)
    (D : Finset (cube M)) :
    bandLoss s.F (s.F.deleteVertices D) (bandBoxEmb (cube M)) z u ν ≤ s.loss ν z u D := by
  rw [bandLoss_eq_sum_bandLossMat, loss]
  refine add_le_add le_rfl (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_)
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (pairDeleted_le_deleteVertices_pair s.F D a b) _)
    (bandLossMat_nonneg _ _ _ _ (fun m _ => h.critical.criticalA_pos m) a b)

lemma loss_mono (h : Stage1PublishedInputs Δ E δ) (ν : ℝ) (z : Site) (u : ℕ)
    {D D' : Finset (cube M)} (hD : D ⊆ D') :
    s.loss ν z u D ≤ s.loss ν z u D' := by
  unfold loss
  refine add_le_add le_rfl (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_)
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (pairDeleted_antitone s.F hD a b) _)
    (bandLossMat_nonneg _ _ _ _ (fun m _ => h.critical.criticalA_pos m) a b)

lemma terminal_inner_le_loss (h : Stage1PublishedInputs Δ E δ) (ν : ℝ)
    (j : Band k K) (D : Finset (cube M)) :
    (s.terminal ν (s.F.deleteVertices D)).inner j ≤ s.loss ν (s.y j.1) (s.radius j / 64) D :=
  s.bandLoss_le_loss h ν (s.y j.1) (s.radius j / 64) D

lemma terminal_outer_le_loss (h : Stage1PublishedInputs Δ E δ) (ν : ℝ)
    (j : Band k K) (D : Finset (cube M)) :
    (s.terminal ν (s.F.deleteVertices D)).outer j ≤ s.loss ν (s.y j.1) (64 * s.radius j) D :=
  s.bandLoss_le_loss h ν (s.y j.1) (64 * s.radius j) D

/-- The zero-extended version of the pair test on the inner and outer bands. -/
noncomputable def pairRatio (j : Band k K) (D : Finset (cube M)) : ℝ :=
  s.F.pairMeasureDeleted D
    (fun a => uniformWeight (bandSet (s.y j.1) (s.radius j / 64)) a.val)
    (fun b => uniformWeight (bandSet (s.y j.1) (64 * s.radius j)) b.val) /
      criticalA (s.radius j)

lemma terminal_bands_disjoint (j : Band k K) (hv : 64 ≤ s.radius j) :
    Disjoint (bandSet (s.y j.1) (s.radius j / 64)) (bandSet (s.y j.1) (64 * s.radius j)) := by
  refine Finset.disjoint_left.mpr fun x hi ho => ?_
  have h₁ : supDist x (s.y j.1) ≤ 6 * (s.radius j / 64) :=
    (auxBand_dist (s := s) (i := (j, 0)) (x := x) hi).2
  have h₂ : 2 * (64 * s.radius j) ≤ supDist x (s.y j.1) :=
    (auxBand_dist (s := s) (i := (j, 2)) (x := x) ho).1
  omega

lemma terminal_finalPair_eq_pairRatio (ν : ℝ) (j : Band k K) (D : Finset (cube M))
    (hv : 64 ≤ s.radius j) :
    (s.terminal ν (s.F.deleteVertices D)).finalPair j = s.pairRatio j D :=
  congrArg (· / criticalA (s.radius j))
    (pairMeasure_eq_pairMeasureDeleted_of_disjoint s.F D (s.terminal_bands_disjoint j hv))

private lemma uniformWeight_nonneg (I : Finset Site) (x : Site) : 0 ≤ uniformWeight I x := by
  unfold uniformWeight
  split <;> positivity

lemma pairRatio_nonneg (h : Stage1PublishedInputs Δ E δ) (j : Band k K) (D : Finset (cube M)) :
    0 ≤ s.pairRatio j D := by
  unfold pairRatio FiniteGraph.pairMeasureDeleted
  refine div_nonneg (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_)
    (h.critical.criticalA_pos _).le
  exact mul_nonneg (mul_nonneg (uniformWeight_nonneg _ _) (uniformWeight_nonneg _ _))
    (pairDeleted_bounds s.F D a b).1

lemma pairRatio_antitone (h : Stage1PublishedInputs Δ E δ) (j : Band k K) :
    Antitone (s.pairRatio j) := by
  intro D D' hD
  unfold pairRatio FiniteGraph.pairMeasureDeleted
  refine div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_) (h.critical.criticalA_pos _).le
  exact mul_le_mul_of_nonneg_left (pairDeleted_antitone s.F hD a b)
    (mul_nonneg (uniformWeight_nonneg _ _) (uniformWeight_nonneg _ _))

lemma terminal_finalPair_nonneg (h : Stage1PublishedInputs Δ E δ) (ν : ℝ)
    (j : Band k K) (D : Finset (cube M)) (hv : 64 ≤ s.radius j) :
    0 ≤ (s.terminal ν (s.F.deleteVertices D)).finalPair j := by
  rw [s.terminal_finalPair_eq_pairRatio ν j D hv]
  exact s.pairRatio_nonneg h j D

lemma terminal_finalPair_antitone (h : Stage1PublishedInputs Δ E δ) (ν : ℝ)
    (j : Band k K) (hv : 64 ≤ s.radius j) :
    Antitone (fun D => (s.terminal ν (s.F.deleteVertices D)).finalPair j) := by
  intro D D' hD
  dsimp only
  rw [s.terminal_finalPair_eq_pairRatio ν j D' hv, s.terminal_finalPair_eq_pairRatio ν j D hv]
  exact s.pairRatio_antitone h j hD

end Stack

end IsingOrderedGap.AppBB10
