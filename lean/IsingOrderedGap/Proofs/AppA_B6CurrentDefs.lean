-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B6CutInequality
public import IsingOrderedGap.Proofs.AppA_ComponentUniqueness

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators Classical

namespace IsingOrderedGap.AppAB6

open IsingOrderedGap.AppAFull
open IsingOrderedGap.RandomCurrentMeet
open IsingOrderedGap.AppBB3Collapsed

section TwoCurrentModel

variable {V : Type} [Fintype V] [DecidableEq V] [LinearOrder V]

lemma degBool_eq_sum (G : EdgeGraph V (FgEdge V)) (S : Finset (FgEdge V))
    (b : FgEdge V → Bool) (v : V) :
    G.degBool S b v = ∑ e ∈ S, if b e = true then
      (if G.u e = v then 1 else 0) + (if G.v e = v then 1 else 0) else 0 := by
  unfold EdgeGraph.degBool
  rw [Finset.card_eq_sum_ones, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e _ => by
    by_cases hb : b e = true <;> by_cases hu : G.u e = v <;> by_cases hv : G.v e = v <;>
      simp [hb, hu, hv]

lemma degSet_filter_eq_degBool (G : EdgeGraph V (FgEdge V)) (S : Finset (FgEdge V))
    (b : FgEdge V → Bool) (v : V) :
    G.degSet (S.filter fun e => b e = true) v = G.degBool S b v := by
  unfold EdgeGraph.degSet
  rw [degBool_eq_sum, degBool_eq_sum, Finset.sum_filter]
  exact Finset.sum_congr rfl fun e _ => by by_cases hb : b e = true <;> simp [hb]

lemma degBool_sum_even (G : EdgeGraph V (FgEdge V)) (S : Finset (FgEdge V))
    (b : FgEdge V → Bool) : Even (∑ v : V, G.degBool S b v) := by
  have hrew : (∑ v : V, G.degBool S b v) = ∑ e ∈ S, if b e = true then 2 else 0 := by
    simp_rw [degBool_eq_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs with hb
    · rw [Finset.sum_add_distrib]
      rw [Finset.sum_ite_eq, Finset.sum_ite_eq]
      simp
    · simp
  rw [hrew]
  refine ⟨∑ e ∈ S, if b e = true then 1 else 0, ?_⟩
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e _ => by split_ifs <;> omega

/-- A current `n` supported on `S` with exact odd-degree set `{x} △ {y}` (empty when `x = y`). -/
def hasExactSources (G : EdgeGraph V (FgEdge V)) (S : Finset (FgEdge V))
    (n : CurrentConfig (FgEdge V)) (x y : V) : Prop :=
  (∀ e ∉ S, n e = .closed) ∧
  ∀ v : V, decide (Odd (G.degOdd S n v)) = xor (decide (v = x)) (decide (v = y))

/-- A sourceless current `n` supported on `S`. -/
def isSourceless (G : EdgeGraph V (FgEdge V)) (S : Finset (FgEdge V))
    (n : CurrentConfig (FgEdge V)) : Prop :=
  (∀ e ∉ S, n e = .closed) ∧ ∀ v : V, ¬ Odd (G.degOdd S n v)

lemma hasExactSources_self_iff (G : EdgeGraph V (FgEdge V)) (S : Finset (FgEdge V))
    (n : CurrentConfig (FgEdge V)) (x : V) :
    hasExactSources G S n x x ↔ isSourceless G S n := by
  unfold hasExactSources isSourceless
  refine and_congr_right fun _ => forall_congr' fun v => ?_
  simp

/-- Scaling `G` by factor `2` on all couplings (`2 * K_e`). -/
def doubleEdgeGraph (G : EdgeGraph V (FgEdge V)) : EdgeGraph V (FgEdge V) where
  u := G.u
  v := G.v
  K e := 2 * G.K e
  K_nonneg e := mul_nonneg (by norm_num) (G.K_nonneg e)

/-- Connected component of `x` in single current `m` on edge set `S`. -/
noncomputable def singleClusterIn (G : EdgeGraph V (FgEdge V)) (S : Finset (FgEdge V))
    (x : V) (m : CurrentConfig (FgEdge V)) : Finset V :=
  Finset.univ.filter fun y => Relation.ReflTransGen (G.singleOpenAdj S m) x y

/-- Connected pair-source two-current cluster weight `Ψ_pair F x y D` on `edgesIn (fgEdgeGraph F) univ D`. -/
noncomputable def Ψ_pair (F : FiniteGraph V) (x y : V) (D : Finset V) : ℝ :=
  let G := fgEdgeGraph F
  let Sin := edgesIn G Finset.univ D
  ∑ n₁ : CurrentConfig (FgEdge V), ∑ n₂ : CurrentConfig (FgEdge V),
    if hasExactSources G Sin n₁ x y ∧ isSourceless G Sin n₂ ∧ clusterIn G Sin {x} n₁ n₂ = D
    then G.currWeight Sin n₁ * G.currWeight Sin n₂
    else 0

/-- Canonical `compWeightEdge F x y D` on `fgEdgeGraph F`. -/
noncomputable def compWeightEdge (F : FiniteGraph V) (x y : V) (D : Finset V) : ℝ :=
  let G := fgEdgeGraph F
  (∑ n₁ : CurrentConfig (FgEdge V), ∑ n₂ : CurrentConfig (FgEdge V),
    if hasExactSources G Finset.univ n₁ x y ∧ isSourceless G Finset.univ n₂ ∧
       clusterIn G Finset.univ {x} n₁ n₂ = D
    then G.currWeight Finset.univ n₁ * G.currWeight Finset.univ n₂
    else 0) /
  ((2 : ℝ) ^ (-(Fintype.card V : ℤ)) * partitionFn F.J 0) ^ 2

/-- Exact two-sourceless-currents probability on `F - D` that `g` connects to `B`. -/
noncomputable def twoCurrConnectProb (F : FiniteGraph V) (g : V) (D B : Finset V) : ℝ :=
  if g ∈ D then 0
  else
    let G := fgEdgeGraph F
    let Sout := edgesOut G Finset.univ D
    (∑ n₁ : CurrentConfig (FgEdge V), ∑ n₂ : CurrentConfig (FgEdge V),
      if isSourceless G Sout n₁ ∧ isSourceless G Sout n₂ ∧ G.setsConnectedIn Sout n₁ n₂ {g} (B \ D)
      then G.currWeight Sout n₁ * G.currWeight Sout n₂ else 0) /
    ((2 : ℝ) ^ (-(Fintype.card V : ℤ)) * partitionFn (F.deleteVertices D).J 0) ^ 2


end TwoCurrentModel
end IsingOrderedGap.AppAB6
