-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B6Split

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators Classical

namespace IsingOrderedGap.AppAB6

open IsingOrderedGap.AppAFull
open IsingOrderedGap.RandomCurrentMeet
open IsingOrderedGap.AppBB3Collapsed

section TwoCurrentModel

variable {V : Type} [Fintype V] [DecidableEq V] [LinearOrder V]

noncomputable def currentZ (F : FiniteGraph V) : ℝ :=
  (2 : ℝ) ^ (-(Fintype.card V : ℤ)) * partitionFn F.J 0

lemma currentZ_pos (F : FiniteGraph V) : 0 < currentZ F :=
  mul_pos (by positivity) (partitionFn_pos F.J 0)

lemma cluster_mass (F : FiniteGraph V) (x y : V) (D : Finset V) :
    let G := fgEdgeGraph F
    compWeightEdge F x y D =
      eventMass G Finset.univ x y (fun n m => clusterIn G Finset.univ {x} n m = D) / currentZ F ^ 2 := by
  intro G
  unfold compWeightEdge eventMass currentZ
  dsimp only
  congr 1
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
  split_ifs <;> rfl

lemma eventMass_out (F : FiniteGraph V) (D : Finset V) (x y : V) :
    let G := fgEdgeGraph F
    eventMass G (edgesOut G Finset.univ D) x y (fun _ _ => True) =
      (currentZ (F.deleteVertices D)) ^ 2 * (F.deleteVertices D).pair x y := by
  intro G
  let S := edgesOut G Finset.univ D
  let J := F.deleteVertices D
  have hZ : (∑ n, if isSourceless G S n then G.currWeight S n else 0) = currentZ J := by
    rw [sum_currWeight_sourceless_eq]
    unfold currentZ partitionFn
    congr 1
    exact Finset.sum_congr rfl fun σ _ => (fgEdgeGraph_weight_deleteVertices_eq F D σ).symm
  have hpair : (∑ n, if hasExactSources G S n x y then G.currWeight S n else 0) =
      currentZ J * J.pair x y := by
    rw [sum_currWeight_exactSources_eq]
    unfold currentZ FiniteGraph.pair FiniteGraph.expect gibbsMean
    simp only [Pi.zero_def]
    rw [mul_assoc, mul_comm (partitionFn J.J (fun _ => 0)) (_ / _),
      div_mul_cancel₀ _ (partitionFn_pos J.J (fun _ => 0)).ne']
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    exact congrArg (fun w => w * (spin (σ x) * spin (σ y)))
      (fgEdgeGraph_weight_deleteVertices_eq F D σ).symm
  have heq : currentZ J ^ 2 * J.pair x y = currentZ J * J.pair x y * currentZ J := by ring
  rw [heq, ← hpair, ← hZ, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
  by_cases hn : hasExactSources G S n x y <;> by_cases hm : isSourceless G S m <;>
    simp only [S] at hn hm ⊢ <;> simp only [hn, hm, and_true, and_false, false_and, ↓reduceIte, mul_zero, zero_mul]

lemma eventMass_out_self (F : FiniteGraph V) (D : Finset V) (x : V) :
    let G := fgEdgeGraph F
    eventMass G (edgesOut G Finset.univ D) x x (fun _ _ => True) =
      currentZ (F.deleteVertices D) ^ 2 := by
  intro G
  rw [eventMass_out]
  have hself : (F.deleteVertices D).pair x x = 1 := by
    have h1 : ∀ σ : V → Bool, spin (σ x) * spin (σ x) = 1 := fun σ => by cases σ x <;> norm_num [spin]
    unfold FiniteGraph.pair FiniteGraph.expect gibbsMean
    simp_rw [h1, mul_one]
    exact div_self (partitionFn_pos _ _).ne'
  rw [hself, mul_one]

lemma expose_inside (F : FiniteGraph V) (D : Finset V) (x y : V)
    (hx : x ∈ D) (hy : y ∈ D)
    (Q T : B6Config V → B6Config V → Prop)
    (hQ : ∀ n m b d : B6Config V,
      (∀ g ∉ D, ∀ z, (fgEdgeGraph F).connectedIn Finset.univ n m g z ↔
        z ∉ D ∧ (fgEdgeGraph F).connectedIn (edgesOut (fgEdgeGraph F) Finset.univ D) b d g z) →
      (Q n m ↔ T b d)) :
    let G := fgEdgeGraph F
    eventMass G Finset.univ x y (fun n m => clusterIn G Finset.univ {x} n m = D ∧ Q n m) =
      Ψ_pair F x y D * eventMass G (edgesOut G Finset.univ D) x x T := by
  have hzero : ∀ v ∉ D, parityAt x y v = false := by
    intro v hv
    exact parity_away (fun h => hv (h ▸ hx)) (fun h => hv (h ▸ hy))
  exact expose_cluster F D x y x y x x hx
    (fun v => by by_cases hv : v ∈ D <;> simp [hv, hzero])
    (fun v => by by_cases hv : v ∈ D <;> simp [hv, hzero, parity_self]) Q T hQ

/-- Cluster factorization for `compWeightEdge`:
`compWeightEdge F x y D = Ψ_pair F x y D * (2^{-|V|} Z_{F-D})^2 / (2^{-|V|} Z_F)^2` (when `x, y ∈ D`, else `0`). -/
lemma compWeightEdge_eq_Ψ_pair (F : FiniteGraph V) (x y : V) (D : Finset V) :
    compWeightEdge F x y D =
      if x ∈ D ∧ y ∈ D then
        Ψ_pair F x y D *
          ((2 : ℝ) ^ (-(Fintype.card V : ℤ)) * partitionFn (F.deleteVertices D).J 0) ^ 2 /
          ((2 : ℝ) ^ (-(Fintype.card V : ℤ)) * partitionFn F.J 0) ^ 2
      else 0 := by
  let G := fgEdgeGraph F
  rw [cluster_mass]
  by_cases h : x ∈ D ∧ y ∈ D
  · rw [ite_eq_left h]
    have hsplit := expose_inside F D x y h.1 h.2 (fun _ _ => True) (fun _ _ => True)
      (fun _ _ _ _ _ => Iff.rfl)
    dsimp only at hsplit
    simp only [and_true] at hsplit
    rw [hsplit, eventMass_out_self]
    rfl
  · rw [ite_eq_right h]
    have h0 : eventMass G Finset.univ x y
        (fun n m => clusterIn G Finset.univ {x} n m = D) = 0 := by
      refine Finset.sum_eq_zero fun n _ => Finset.sum_eq_zero fun m _ => ?_
      exact ite_eq_right fun hn => h (sources_mem_cluster G x y n m hn.1 hn.2.2)
    rw [h0, zero_div]

end TwoCurrentModel
end IsingOrderedGap.AppAB6
