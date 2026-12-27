-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B4Components
public import IsingOrderedGap.Proofs.AppA_B4Reverse

@[expose] public section

open scoped Classical

namespace IsingOrderedGap.AppAB4

open IsingOrderedGap.AppAB6 IsingOrderedGap.AppBB10 IsingOrderedGap.RandomCurrentMeet

/-! The vacuum sweep exposes, in list order, the components meeting the flags
in a single pair of sourceless currents. Deleted vertices stay in the vertex
type, so we track the support of the currents when passing to exterior edges. -/

variable {V : Type} [Fintype V] [DecidableEq V] [LinearOrder V]

private noncomputable def missMass (F : FiniteGraph V) (X Y : Finset V) : ℝ :=
  let G := fgEdgeGraph F
  G.twoCurrentEventWeight ∅ (fun n m => ¬ G.setsConnectedIn Finset.univ n m X Y)

private lemma vacuum_iff (G : B6Graph V) (I : Finset (FgEdge V)) (n : B6Config V)
    (hn : onEdges I n) :
    isSourceless G I n ↔ G.hasSources Finset.univ n ∅ := by
  have hd (v : V) : G.degOdd I n v = G.degOdd Finset.univ n v := by
    simp only [EdgeGraph.degOdd, degBool_eq_sum]
    exact Finset.sum_subset (Finset.subset_univ I) fun e _ he => by
      simp [hn e he, EdgeState.isOdd]
  change (onEdges I n ∧ ∀ v, ¬ Odd (G.degOdd I n v)) ↔
    ∀ v, Odd (G.degOdd Finset.univ n v) ↔ v ∈ (∅ : Finset V)
  simp only [hd, Finset.notMem_empty, iff_false]
  exact ⟨And.right, fun h => ⟨hn, h⟩⟩

private lemma vacuum_univ (G : B6Graph V) (n : B6Config V) :
    isSourceless G Finset.univ n ↔ G.hasSources Finset.univ n ∅ :=
  vacuum_iff G _ n fun e he => absurd (Finset.mem_univ e) he

private lemma missMass_eq (F : FiniteGraph V) (X Y : Finset V) (g : V) :
    let G := fgEdgeGraph F
    missMass F X Y =
      eventMass G Finset.univ g g (fun n m => ¬ G.setsConnectedIn Finset.univ n m X Y) := by
  intro G
  unfold missMass eventMass EdgeGraph.twoCurrentEventWeight
  dsimp only
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
  simp only [hasExactSources_self_iff, vacuum_univ, G]
  split_ifs <;> rfl

private lemma vacuum_split (F : FiniteGraph V) (X Y : Finset V) :
    let G := fgEdgeGraph F
    missMass F X Y +
      G.twoCurrentEventWeight ∅ (fun n m => G.setsConnectedIn Finset.univ n m X Y) =
        currentZ F ^ 2 := by
  intro G
  have hz : (∑ n, if G.hasSources Finset.univ n ∅ then G.currWeight Finset.univ n else 0) =
      currentZ F := by
    simp_rw [← vacuum_univ]
    rw [sum_currWeight_sourceless_eq]
    unfold currentZ partitionFn
    congr 1
    exact Finset.sum_congr rfl fun σ _ => (fgEdgeGraph_weight_eq F σ).symm
  rw [sq, ← hz, Finset.sum_mul_sum]
  unfold missMass EdgeGraph.twoCurrentEventWeight
  dsimp only
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hn : G.hasSources Finset.univ n ∅ <;>
    by_cases hm : G.hasSources Finset.univ m ∅ <;>
    by_cases hc : G.setsConnectedIn Finset.univ n m X Y <;>
    simp only [G] at hn hm hc ⊢ <;> simp [hn, hm, hc]

private lemma out_support (F : FiniteGraph V) (D : Finset V) (n : B6Config V)
    (hw : (fgEdgeGraph (F.deleteVertices D)).currWeight Finset.univ n ≠ 0) :
    onEdges (edgesOut (fgEdgeGraph F) Finset.univ D) n := by
  intro e he
  let G := fgEdgeGraph F
  have hk : (fgEdgeGraph (F.deleteVertices D)).K e = 0 := by
    change (if G.u e ∈ D ∨ G.v e ∈ D then 0 else G.K e) = 0
    apply ite_eq_left
    by_contra h
    exact he (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_or.mp h⟩)
  have hne : (n e).weight ((fgEdgeGraph (F.deleteVertices D)).K e) ≠ 0 :=
    fun h => hw (Finset.prod_eq_zero (Finset.mem_univ e) h)
  rw [hk] at hne
  cases h : n e <;> simp [h, EdgeState.weight] at hne ⊢

private lemma out_weight (F : FiniteGraph V) (D : Finset V) (n : B6Config V)
    (hn : onEdges (edgesOut (fgEdgeGraph F) Finset.univ D) n) :
    (fgEdgeGraph F).currWeight (edgesOut (fgEdgeGraph F) Finset.univ D) n =
      (fgEdgeGraph (F.deleteVertices D)).currWeight Finset.univ n := by
  let G := fgEdgeGraph F
  let O := edgesOut G Finset.univ D
  unfold EdgeGraph.currWeight
  rw [← Finset.prod_subset (Finset.subset_univ O) (fun e _ he => by rw [hn e he]; rfl)]
  refine Finset.prod_congr rfl fun e he => ?_
  have h := (Finset.mem_filter.mp he).2
  change (n e).weight (G.K e) =
    (n e).weight (if G.u e ∈ D ∨ G.v e ∈ D then 0 else G.K e)
  rw [ite_eq_right (not_or.mpr h)]

private lemma exterior_hit (G : B6Graph V) (D X Y : Finset V) (hX : Disjoint X D)
    (n m b d : B6Config V)
    (h : ∀ x ∉ D, ∀ y, G.connectedIn Finset.univ n m x y ↔
      y ∉ D ∧ G.connectedIn (edgesOut G Finset.univ D) b d x y) :
    G.setsConnectedIn Finset.univ n m X Y ↔
      G.setsConnectedIn (edgesOut G Finset.univ D) b d X (Y \ D) := by
  constructor
  · rintro ⟨x, hx, y, hy, hc⟩
    obtain ⟨hyD, ho⟩ := (h x (Finset.disjoint_left.mp hX hx) y).mp hc
    exact ⟨x, hx, y, Finset.mem_sdiff.mpr ⟨hy, hyD⟩, ho⟩
  · rintro ⟨x, hx, y, hy, hc⟩
    obtain ⟨hyY, hyD⟩ := Finset.mem_sdiff.mp hy
    exact ⟨x, hx, y, hyY, (h x (Finset.disjoint_left.mp hX hx) y).mpr ⟨hyD, hc⟩⟩

/-- In the graph with zero incident couplings, nonzero terms are supported
on exterior edges. These give precisely the exterior vacuum sum. -/
private lemma missMass_delete (F : FiniteGraph V) (g : V) (D X Y : Finset V)
    (hX : Disjoint X D) :
    let G := fgEdgeGraph F
    let O := edgesOut G Finset.univ D
    missMass (F.deleteVertices D) X Y =
      eventMass G O g g (fun n m => ¬ G.setsConnectedIn O n m X (Y \ D)) := by
  intro G O
  change (fgEdgeGraph (F.deleteVertices D)).twoCurrentEventWeight ∅
    (fun n m => ¬ G.setsConnectedIn Finset.univ n m X Y) = _
  unfold EdgeGraph.twoCurrentEventWeight eventMass
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
  simp only [hasExactSources_self_iff]
  by_cases hs : onEdges O n ∧ onEdges O m
  · obtain ⟨hn, hm⟩ := hs
    have hcut := connectedIn_stays_of_no_cut G Finset.univ D (n₁ := n) (n₂ := m)
      (fun e _ he => by
        have he' : e ∉ O := fun h => he (Finset.mem_union_right _ h)
        exact ⟨hn e he', hm e he'⟩)
    have hc := exterior_hit G D X Y hX n m n m hcut.2
    rw [out_weight F D n hn, out_weight F D m hm]
    simp only [vacuum_iff G O n hn, vacuum_iff G O m hm, hc]
    exact if_congr Iff.rfl rfl rfl
  · have hw : (fgEdgeGraph (F.deleteVertices D)).currWeight Finset.univ n *
        (fgEdgeGraph (F.deleteVertices D)).currWeight Finset.univ m = 0 := by
      by_contra h
      exact hs ⟨out_support F D n (left_ne_zero_of_mul h),
        out_support F D m (right_ne_zero_of_mul h)⟩
    rw [hw, ite_self, ite_eq_right (fun h => hs ⟨h.1.1, h.2.1.1⟩)]

omit [Fintype V] [LinearOrder V] in
private lemma insert_sdiff_of_mem (Y D : Finset V) {g : V} (hg : g ∈ D) :
    insert g Y \ D = Y \ D := by
  ext y
  by_cases h : y = g <;> simp [h, hg]

/-- Split the avoidance probability by the component of g. When it meets X,
the avoidance event is impossible. Otherwise the remaining test is exterior. -/
private lemma missMass_insert (F : FiniteGraph V) (g : V) (X Y : Finset V) :
    missMass F X (insert g Y) / currentZ F ^ 2 =
      ∑ D, compWeightEdge F g g D *
        (if Disjoint X D then missMass (F.deleteVertices D) X Y /
          currentZ (F.deleteVertices D) ^ 2 else 0) := by
  let G := fgEdgeGraph F
  rw [missMass_eq F X _ g, eventMass_partition _ g g g, Finset.sum_div]
  refine Finset.sum_congr rfl fun D _ => ?_
  by_cases hg : g ∈ D
  · by_cases hX : Disjoint X D
    · let O := edgesOut G Finset.univ D
      have he := expose_inside F D g g hg hg
        (fun n m => ¬ G.setsConnectedIn Finset.univ n m X (insert g Y))
        (fun n m => ¬ G.setsConnectedIn O n m X (Y \ D))
        (fun n m b d hc => by
          have h := exterior_hit G D X (insert g Y) hX n m b d hc
          rw [insert_sdiff_of_mem Y D hg] at h
          exact not_congr h)
      rw [he, ite_eq_left hX, ← missMass_delete F g D X Y hX,
        compWeightEdge_eq_Ψ_pair, ite_eq_left ⟨hg, hg⟩]
      have hz := (currentZ_pos (F.deleteVertices D)).ne'
      change _ = Ψ_pair F g g D * currentZ (F.deleteVertices D) ^ 2 / currentZ F ^ 2 * _
      field_simp
    · rw [ite_eq_right hX, mul_zero, eventMass_zero G g g, zero_div]
      rintro n m _ ⟨hd, hno⟩
      apply hX
      refine Finset.disjoint_left.mpr fun x hx hxD => hno ?_
      rw [← hd, mem_cluster_single] at hxD
      exact ⟨x, hx, g, Finset.mem_insert_self _ _, G.connectedIn_symm _ n m hxD⟩
  · rw [compWeightEdge_eq_Ψ_pair, ite_eq_right (fun h => hg h.1), zero_mul,
      eventMass_zero G g g, zero_div]
    rintro n m _ ⟨hd, _⟩
    exact hg (hd ▸ mem_cluster_self G Finset.univ g n m)

omit [LinearOrder V] in
private lemma delete_active (F : FiniteGraph V) (S D : Finset V) :
    (F.deleteVertices (Finset.univ \ S)).deleteVertices D =
      F.deleteVertices (Finset.univ \ (S \ D)) := by
  have extJ : ∀ G H : FiniteGraph V, G.J = H.J → G = H := by
    rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h
    dsimp only at h
    cases h
    rfl
  apply extJ
  funext u v
  by_cases hu : u ∈ D <;> by_cases hv : v ∈ D <;>
    simp [FiniteGraph.deleteVertices, hu, hv]

/-- An inactive flag is isolated. Disjointness excludes a length-zero hit. -/
private lemma missMass_skip (F : FiniteGraph V) (S X Y : Finset V) (g : V)
    (hg : g ∉ S) (hx : g ∉ X) :
    let J := F.deleteVertices (Finset.univ \ S)
    missMass J X (insert g Y) = missMass J X Y := by
  intro J
  have hX : Disjoint X {g} := by simp [hx]
  have he : J.deleteVertices {g} = J := by
    rw [delete_active, Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hg]
  rw [← he, missMass_delete J g _ _ _ hX, missMass_delete J g _ _ _ hX,
    insert_sdiff_of_mem Y _ (Finset.mem_singleton_self g)]

omit [LinearOrder V] in
private lemma swept_test_zero (W : Law V) (l : List V) (K S : Finset V) (h : ¬ K ⊆ S) :
    sweep W (l.map (fun g => (g, 0))) (fun T => if K ⊆ T then 1 else 0) S = 0 := by
  induction l generalizing S with
  | nil => exact ite_eq_right h
  | cons g l ih =>
    have hr (D : Finset V) := ih (S \ D) (fun h' => h (h'.trans Finset.sdiff_subset))
    simp only [List.map_cons, sweep_cons, step, hr, ih S h, mul_zero, Finset.sum_const_zero,
      add_zero, ite_self]

private lemma sweep_miss (F : FiniteGraph V) (X S : Finset V) (l : List V)
    (hXY : Disjoint X l.toFinset) :
    let J := F.deleteVertices (Finset.univ \ S)
    sweep (activeW F) (l.map (fun g => (g, 0)))
      (fun T => if X ∩ S ⊆ T then 1 else 0) S =
        missMass J X l.toFinset / currentZ J ^ 2 := by
  induction l generalizing S with
  | nil =>
    intro J
    have hm : missMass J X ∅ = currentZ J ^ 2 := by
      have hz : (fgEdgeGraph J).twoCurrentEventWeight ∅
          (fun n m => (fgEdgeGraph J).setsConnectedIn Finset.univ n m X ∅) = 0 := by
        simp [EdgeGraph.twoCurrentEventWeight, EdgeGraph.setsConnectedIn]
      simpa only [hz, add_zero] using vacuum_split J X ∅
    rw [List.toFinset_nil, hm, div_self (pow_ne_zero _ (currentZ_pos J).ne')]
    exact ite_eq_left Finset.inter_subset_right
  | cons g l ih =>
    intro J
    rw [List.toFinset_cons, Finset.disjoint_insert_right] at hXY
    simp only [List.map_cons, sweep_cons, step, zero_mul, zero_add, sub_zero, one_mul,
      List.toFinset_cons]
    by_cases hg : g ∈ S
    · rw [ite_eq_left hg, missMass_insert]
      refine Finset.sum_congr rfl fun D _ => ?_
      have hw : activeW F S g g D = compWeightEdge J g g D :=
        ite_eq_left ⟨hg, hg⟩
      rw [← hw]
      by_cases h0 : activeW F S g g D = 0
      · rw [h0, zero_mul, zero_mul]
      have hD := ((activeW_vacantCut F).support h0).2.2
      apply congrArg (activeW F S g g D * ·)
      by_cases hx : Disjoint X D
      · have he : X ∩ S = X ∩ (S \ D) := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_sdiff]
          exact ⟨fun h => ⟨h.1, h.2, Finset.disjoint_left.mp hx h.1⟩, fun h => ⟨h.1, h.2.1⟩⟩
        rw [ite_eq_left hx, he, delete_active, ih _ hXY.2]
      · rw [ite_eq_right hx]
        apply swept_test_zero
        intro h
        exact hx (Finset.disjoint_left.mpr fun x hx' hd =>
          (Finset.mem_sdiff.mp (h (Finset.mem_inter.mpr ⟨hx', hD hd⟩))).2 hd)
    · rw [ite_eq_right hg, missMass_skip F S X _ g hg hXY.1]
      exact ih S hXY.2

/-- The probability that the vacuum sweep at Y erases some active vertex
of X equals the probability of an X-to-Y connection in two vacuum currents. -/
theorem one_sub_intact_eq_twoCurrentEventWeight (F : FiniteGraph V) (S X Y : Finset V)
    (hXY : Disjoint X Y) :
    let J := F.deleteVertices (Finset.univ \ S)
    1 - intact (activeW F) S (X ∩ S) Y =
      (fgEdgeGraph J).twoCurrentEventWeight ∅
        (fun n m => (fgEdgeGraph J).setsConnectedIn Finset.univ n m X Y) / currentZ J ^ 2 := by
  intro J
  have hm : intact (activeW F) S (X ∩ S) Y = missMass J X Y / currentZ J ^ 2 := by
    simpa only [intact, fixedSweep, J, Finset.toList_toFinset] using
      sweep_miss F X S Y.toList (by simpa only [Finset.toList_toFinset] using hXY)
  rw [hm, sub_eq_iff_eq_add, add_comm, ← add_div, vacuum_split,
    div_self (pow_ne_zero _ (currentZ_pos J).ne')]

end IsingOrderedGap.AppAB4
