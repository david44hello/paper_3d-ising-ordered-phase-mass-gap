-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B4Avoid

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators Classical

namespace IsingOrderedGap.AppAB4

open IsingOrderedGap.AppBB10

open IsingOrderedGap.AppAB6 IsingOrderedGap.RandomCurrentMeet

variable {V : Type} [Fintype V] [DecidableEq V] [LinearOrder V]

noncomputable def crossing (F : FiniteGraph V) (X Y : Finset V) : ℝ :=
  let G := fgEdgeGraph F
  G.twoCurrentEventWeight ∅ (fun n m => G.setsConnectedIn Finset.univ n m X Y) / currentZ F ^ 2

omit [LinearOrder V] in
private lemma event_cover {E : Type} [Fintype E] [DecidableEq E] (G : EdgeGraph V E) (X Y : Finset V)
    {ι κ : Type} (I : Finset ι) (J : Finset κ) (A : ι → Finset V) (B : κ → Finset V)
    (hx : X ⊆ I.biUnion A) (hy : Y ⊆ J.biUnion B) :
    G.twoCurrentEventWeight ∅ (fun n m => G.setsConnectedIn Finset.univ n m X Y) ≤
      ∑ i ∈ I, ∑ j ∈ J, G.twoCurrentEventWeight ∅
        (fun n m => G.setsConnectedIn Finset.univ n m (A i) (B j)) := by
  let f (S T : Finset V) (n m : CurrentConfig E) :=
    if G.hasSources Finset.univ n ∅ ∧ G.hasSources Finset.univ m ∅ ∧
      G.setsConnectedIn Finset.univ n m S T
    then G.currWeight Finset.univ n * G.currWeight Finset.univ m else 0
  have hf : ∀ S T n m, 0 ≤ f S T n m :=
    fun _ _ _ _ => ite_nonneg (mul_nonneg (G.currWeight_nonneg _ _) (G.currWeight_nonneg _ _)) le_rfl
  have hpoint (n m : CurrentConfig E) : f X Y n m ≤ ∑ i ∈ I, ∑ j ∈ J, f (A i) (B j) n m := by
    by_cases h : G.hasSources Finset.univ n ∅ ∧ G.hasSources Finset.univ m ∅ ∧
      G.setsConnectedIn Finset.univ n m X Y
    · obtain ⟨x,hx',y,hy',hconn⟩ := h.2.2
      obtain ⟨i,hi,hai⟩ := Finset.mem_biUnion.mp (hx hx')
      obtain ⟨j,hj,hbj⟩ := Finset.mem_biUnion.mp (hy hy')
      calc
        _ = f (A i) (B j) n m := by
          unfold f
          rw [ite_eq_left h, ite_eq_left ⟨h.1,h.2.1,x,hai,y,hbj,hconn⟩]
        _ ≤ ∑ j ∈ J, f (A i) (B j) n m :=
          Finset.single_le_sum (f := fun t => f (A i) (B t) n m) (fun _ _ => hf _ _ _ _) hj
        _ ≤ _ := Finset.single_le_sum (f := fun t => ∑ w ∈ J, f (A t) (B w) n m) (fun _ _ => Finset.sum_nonneg fun _ _ => hf _ _ _ _) hi
    · have hz : f X Y n m = 0 := ite_eq_right h
      rw [hz]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hf _ _ _ _
  unfold EdgeGraph.twoCurrentEventWeight
  rw [sum_comm_22 I J]
  exact Finset.sum_le_sum fun n _ => Finset.sum_le_sum fun m _ => hpoint n m

/-- A crossing must join two patches of the covers. Each pair is tested
in the same finite graph. -/
lemma crossing_cover (F : FiniteGraph V) (X Y : Finset V)
    {ι κ : Type} (I : Finset ι) (J : Finset κ) (A : ι → Finset V) (B : κ → Finset V)
    (hx : X ⊆ I.biUnion A) (hy : Y ⊆ J.biUnion B) :
    crossing F X Y ≤ ∑ i ∈ I, ∑ j ∈ J, crossing F (A i) (B j) := by
  unfold crossing
  simp_rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right (event_cover (fgEdgeGraph F) X Y I J A B hx hy) (sq_nonneg _)

/-- The half-weight survival estimate, uniformly in the previous erasures.
There are no assumptions on independence of patch events. -/
theorem intact_of_covers (F : FiniteGraph V) (X Y : Finset V) (hXY : Disjoint X Y)
    {ι κ : Type} (I : Finset ι) (J : Finset κ) (A : ι → Finset V) (B : κ → Finset V)
    (hx : X ⊆ I.biUnion A) (hy : Y ⊆ J.biUnion B) (δ : ℝ)
    (hb : (I.card : ℝ) * ((J.card : ℝ) * δ) ≤ 1 / 2)
    (ht : ∀ S : Finset V, ∀ i ∈ I, ∀ j ∈ J,
      crossing (F.deleteVertices (Finset.univ \ S)) (A i) (B j) ≤ δ) :
    ∀ S : Finset V, 1 / 2 ≤ intact (activeW F) S (X ∩ S) Y := by
  intro S
  let G := F.deleteVertices (Finset.univ \ S)
  have h : 1 - intact (activeW F) S (X ∩ S) Y ≤ 1 / 2 := by
    calc
      _ = crossing G X Y := one_sub_intact_eq_twoCurrentEventWeight F S X Y hXY
      _ ≤ ∑ i ∈ I, ∑ j ∈ J, crossing G (A i) (B j) := crossing_cover G X Y I J A B hx hy
      _ ≤ ∑ _i ∈ I, ∑ _j ∈ J, δ :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ht S i hi j hj
      _ ≤ 1 / 2 := by simpa only [Finset.sum_const, nsmul_eq_mul] using hb
  linarith

end IsingOrderedGap.AppAB4
