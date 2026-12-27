-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B4Visit
public import IsingOrderedGap.Proofs.AppA_B4Pins
public import IsingOrderedGap.Proofs.AppA_B4Collapsed
public import IsingOrderedGap.Proofs.AppA_B4Cost
import all IsingOrderedGap.Proofs.AppA_A4Harnack
import all IsingOrderedGap.Proofs.AppA_A6GhostBounds
import all IsingOrderedGap.Proofs.AppA2_OrderPropA14

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators Classical

namespace IsingOrderedGap.AppAB4

open IsingOrderedGap.AppBB10

open IsingOrderedGap.AppAFull IsingOrderedGap.AppAB6 IsingOrderedGap.RandomCurrentMeet

/-! Two-source form of the several-set estimate. Both source factors are
kept after the opposite component has been deleted. -/

variable {V I : Type} [Fintype V] [DecidableEq V] [LinearOrder V] [Fintype I]
variable {F J : FiniteGraph V} {ι : Site → Option V} {z : Site} {R b : ℕ}
variable {β H c C p : ℝ}

/-- Pinning outside the two source neighborhoods in the *original* graph. -/
noncomputable def sources (F : FiniteGraph V) (N O : Finset V) (k l : V) :=
  F.condMeanOnConst (univ \ N) true (fun σ => spin (σ k)) *
    F.condMeanOnConst (univ \ O) true (fun σ => spin (σ l))

omit [LinearOrder V] in
lemma sources_nn (F : FiniteGraph V) (N O : Finset V) (k l : V) : 0 ≤ sources F N O k l :=
  mul_nonneg (fg_condMeanOnConst_nonneg F _ k) (fg_condMeanOnConst_nonneg F _ l)

omit [LinearOrder V] in
lemma sources_mono (hj : J.IsSubgraph F) (N O : Finset V) (k l : V) :
    sources J N O k l ≤ sources F N O k l :=
  mul_le_mul (fg_condMeanOnConst_mono hj Finset.Subset.rfl k)
    (fg_condMeanOnConst_mono hj Finset.Subset.rfl l)
    (fg_condMeanOnConst_nonneg J _ l) (fg_condMeanOnConst_nonneg F _ k)

omit [LinearOrder V] in
private lemma subgraph_zero (hj : J.IsSubgraph F) {x y : V} (hz : F.J x y = 0) :
    J.J x y = 0 := le_antisymm ((hj x y).trans_eq hz) (J.nonneg _ _)

private lemma collapse_nn (G : EdgeGraph V (FgEdge V)) {U L B : Finset V} (hB : B ⊆ U \ L) :
    0 ≤ G.collapsedConnectProb U L B := by
  rw [collapsedConnectProb_eq]
  exact div_nonneg (M_local_bounds G hB (fun _ => true) (fun _ => true)).1 (sq_nonneg _)

lemma arm_dominated_by_full (F : FiniteGraph V) (S : Finset V) (k l : V) (e : Event V) :
    arm (activeW F) S k l e ≤ arm (activeW (F.deleteVertices (univ \ S))) univ k l e := by
  let J := F.deleteVertices (univ \ S)
  by_cases h : k ∈ S ∧ l ∈ S
  · have he : J.deleteVertices ∅ = J := by
      exact (show ∀ G : FiniteGraph V, G.deleteVertices ∅ = G from
        fun G => by cases G; simp [FiniteGraph.deleteVertices]) J
    change _ ≤ arm (activeW J) univ k l e
    unfold arm
    refine Finset.sum_le_sum fun D _ => ?_
    by_cases hd : e D
    · rw [ite_eq_left hd,ite_eq_left hd,activeW,activeW,ite_eq_left h,
        ite_eq_left ⟨mem_univ k,mem_univ l⟩,Finset.sdiff_self,he]
    · simp [hd]
  · have hn := arm_nn (activeW_nonneg J exists_randomCurrentModel) univ k l e
    simpa only [arm,activeW,ite_eq_right h,ite_self,Finset.sum_const_zero] using hn

theorem arm_many_sets (F : FiniteGraph V) (S N O : Finset V) (k l : V)
    (hk : k ∈ N) (hl : l ∈ O) (hno : Disjoint N O)
    (hz : ∀ x ∈ N, ∀ y ∈ O, F.J x y = 0)
    (U L B : I → Finset V) (hdis : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (hs : ∀ i, Disjoint (U i) (N ∪ O)) (hL : ∀ i, L i ⊆ U i)
    (hb : ∀ i, VisitBoundary (fgEdgeGraph (F.deleteVertices (univ \ S))) (U i) (L i))
    (hB : ∀ i, B i ⊆ U i \ L i) :
    let J := F.deleteVertices (univ \ S)
    arm (activeW F) S k l (fun D => ∀ i, ¬ Disjoint D (B i)) ≤
      (∏ i, (fgEdgeGraph J).collapsedConnectProb (U i) (L i) (B i)) * sources F N O k l := by
  intro J
  have hj : J.IsSubgraph F := active_sub F _
  have hk' (i : I) : k ∉ U i := Finset.disjoint_right.mp (hs i) (mem_union_left _ hk)
  have hl' (i : I) : l ∉ U i := Finset.disjoint_right.mp (hs i) (mem_union_right _ hl)
  refine (arm_dominated_by_full F S k l _).trans ((arm_visit_spin_bound J U L B
    hdis hL hb hB k l hk' hl').trans ?_)
  let G := fgEdgeGraph J
  let P := ∏ i, G.collapsedConnectProb (U i) (L i) (B i)
  have hp : 0 ≤ P := Finset.prod_nonneg fun i _ => collapse_nn G (hB i)
  have hg (σ τ) : |visitG G U L B σ τ| ≤ P := by
    obtain ⟨h₁,h₂⟩ := visitG_bounds G U L B hB σ τ
    rwa [abs_of_nonneg h₁]
  refine le_trans (two_copy_spin_pair_le_pins J k l N O hk hl hno
    (fun x hx y hy => subgraph_zero hj (hz x hx y hy)) _ hg ?_) ?_
  · intro σ τ ξ he
    refine visitG_congr G U L B ?_ (fun _ _ => rfl)
    intro x hx
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hx
    exact he x (Finset.disjoint_left.mp (hs i) (hL i hi))
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (sources_mono hj N O k l) hp

/-- Positive couplings cannot jump across the one-site boundary. -/
lemma cube_visit_boundary (hf : IsHomogeneousInCube F ι β z (20 * R))
    (hj : J.IsSubgraph F) (hR : 1 ≤ R) :
    VisitBoundary (fgEdgeGraph J) (embeddedFinset ι (closedCube z R))
      (embeddedFinset ι (closedCube z R \ openCube z R)) := by
  have hf' := isHomogeneousInCube_mono hR (AppA1Local261GProof.closedCube_mono z
    (by omega : R ≤ 20 * R)) hf
  have h (a b : V) (hne : J.J a b ≠ 0)
      (ha : a ∈ embeddedFinset ι (closedCube z R)) (hb : b ∉ embeddedFinset ι (closedCube z R)) :
      a ∈ embeddedFinset ι (closedCube z R \ openCube z R) := by
    obtain ⟨x,hx,he⟩ := (mem_embeddedFinset _ _ _).mp ha
    refine (mem_embeddedFinset _ _ _).mpr ⟨x,Finset.mem_sdiff.mpr ⟨hx,?_⟩,he⟩
    intro ho
    apply hne
    apply subgraph_zero hj
    rw [hf'.interior_bonds x ((mem_openCube_iff_supDist_lt _ _ _).mp ho) a he b]
    exact ite_eq_right fun ⟨y,hy,hy',_⟩ => hb ((mem_embeddedFinset _ _ _).mpr ⟨y,hy,hy'⟩)
  intro e he
  change J.J e.1.1 e.1.2 ≠ 0 at he
  exact ⟨fun hh => h _ _ he hh.1 hh.2,
    fun hh => h _ _ (by rw [J.symm]; exact he) hh.1 hh.2⟩

/-- The unnormalized bound factors into the two pins and one small
power for each visited patch. The patch radii and locations may vary. -/
theorem CollapsedConnectBound.multi (h : CollapsedConnectBound.{0} β H c C p)
    (F : FiniteGraph V) (S N O : Finset V) (k l : V)
    (hk : k ∈ N) (hl : l ∈ O) (hno : Disjoint N O)
    (hz : ∀ x ∈ N, ∀ y ∈ O, F.J x y = 0)
    (ι : Site → Option V) (x : I → Site) (R b : I → ℕ)
    (hR : ∀ i, 1 ≤ b i ∧ b i < R i)
    (hf : ∀ i, IsHomogeneousInCube F ι β (x i) (20 * R i))
    (hscale : ∀ i, ((20 * R i : ℕ) : ℝ) ≤ H)
    (hdis : ∀ i j, i ≠ j → Disjoint (embeddedFinset ι (closedCube (x i) (R i)))
      (embeddedFinset ι (closedCube (x j) (R j))))
    (hs : ∀ i, Disjoint (embeddedFinset ι (closedCube (x i) (R i))) (N ∪ O)) :
    arm (activeW F) S k l (fun D => ∀ i,
      ¬ Disjoint D (embeddedFinset ι (closedCube (x i) (b i)))) ≤
      (∏ i, C * ((b i : ℝ) / R i) ^ p) * sources F N O k l := by
  let U := fun i => embeddedFinset ι (closedCube (x i) (R i))
  let L := fun i => embeddedFinset ι (closedCube (x i) (R i) \ openCube (x i) (R i))
  let B := fun i => embeddedFinset ι (closedCube (x i) (b i))
  let J := F.deleteVertices (univ \ S)
  have hj : J.IsSubgraph F := active_sub F _
  have hb (i : I) : B i ⊆ U i \ L i := embedded_cube_interior (hf i) (hR i).2
  refine (arm_many_sets F S N O k l hk hl hno hz U L B hdis hs
    (fun i => embedded_shell_subset ι _ _) (fun i => cube_visit_boundary (hf i) hj
      ((hR i).1.trans (hR i).2.le)) hb).trans ?_
  refine mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ (fun i _ => collapse_nn _ (hb i))
    fun i _ => ?_) (sources_nn _ _ _ _ _)
  have he := h (F := F) (J := J) (z := x i) (R := R i) (b := b i) (B := B i)
    (hf i) hj (hscale i) (hR i).1 (hR i).2 (Finset.Subset.refl (B i))
  exact he.1.trans he.2

end IsingOrderedGap.AppAB4
