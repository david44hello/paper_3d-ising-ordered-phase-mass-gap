-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppB_CapacityChain
public import IsingOrderedGap.Proofs.AppB_B10Joint
public import IsingOrderedGap.Proofs.AppA_B6RandomCurrent
public import IsingOrderedGap.Proofs.AppA_LossMatrix

/-!
# Appendix B.2 — Matching the box component law with the two-copy identity

Order the vertices lexicographically. Every box bond then has the same orientation
in both edge graphs. Extending both currents by closed states on the remaining
edges preserves their weights, sources and union component.
-/

@[expose] public section

open scoped Classical
open IsingOrderedGap.AppBFull IsingOrderedGap.RandomCurrentMeet IsingOrderedGap.AppAB6

namespace IsingOrderedGap.AppBB10

/-! ### Adding edges of coupling zero -/

section Inclusion

variable {V E T : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype T] [DecidableEq T]

/-- An orientation-preserving inclusion of edge sets with zero coupling off the image. -/
structure EdgeInclusion (G : EdgeGraph V E) (H : EdgeGraph V T) where
  edge : E ↪ T
  left : ∀ e, H.u (edge e) = G.u e
  right : ∀ e, H.v (edge e) = G.v e
  coupling : ∀ e, H.K (edge e) = G.K e
  zero : ∀ t ∉ Set.range edge, H.K t = 0

namespace EdgeInclusion

variable {G : EdgeGraph V E} {H : EdgeGraph V T} (ι : EdgeInclusion G H)

private noncomputable def liftCurrent (n : CurrentConfig E) : CurrentConfig T :=
  Function.extend ι.edge n (fun _ => .closed)

private lemma on_edge (n : CurrentConfig E) (e : E) :
    ι.liftCurrent n (ι.edge e) = n e :=
  ι.edge.injective.extend_apply _ _ _

private lemma off_edge (n : CurrentConfig E) (t : T) (ht : t ∉ Set.range ι.edge) :
    ι.liftCurrent n t = .closed :=
  Function.extend_apply' _ _ _ ht

private lemma injective : Function.Injective ι.liftCurrent := by
  intro n m h
  funext e
  rw [← ι.on_edge n e, ← ι.on_edge m e, h]

private lemma weight (n : CurrentConfig E) :
    G.currWeight Finset.univ n = H.currWeight Finset.univ (ι.liftCurrent n) := by
  refine Fintype.prod_of_injective ι.edge ι.edge.injective _ _ ?_ ?_
  · intro t ht
    rw [ι.off_edge n t ht]
    rfl
  · intro e
    rw [ι.on_edge, ι.coupling]

/-- A configuration outside the image opens some zero-coupling edge. -/
private lemma weight_zero (n : CurrentConfig T) (hn : n ∉ Set.range ι.liftCurrent) :
    H.currWeight Finset.univ n = 0 := by
  by_contra hw
  apply hn
  refine ⟨n ∘ ι.edge, ?_⟩
  funext t
  by_cases ht : t ∈ Set.range ι.edge
  · obtain ⟨e, rfl⟩ := ht
    exact ι.on_edge _ e
  rw [ι.off_edge _ t ht]
  have hne : (n t).weight (H.K t) ≠ 0 :=
    fun h => hw (Finset.prod_eq_zero (Finset.mem_univ t) h)
  rw [ι.zero t ht] at hne
  cases h : n t <;> simp [h, EdgeState.weight] at hne ⊢

private lemma degree (n : CurrentConfig E) (v : V) :
    G.degOdd Finset.univ n v = H.degOdd Finset.univ (ι.liftCurrent n) v := by
  unfold EdgeGraph.degOdd EdgeGraph.degBool
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  congr 1 <;> refine Fintype.sum_of_injective ι.edge ι.edge.injective _ _ ?_ ?_
  · intro t ht
    simp [ι.off_edge n t ht, EdgeState.isOdd]
  · intro e
    rw [ι.on_edge, ι.left]
  · intro t ht
    simp [ι.off_edge n t ht, EdgeState.isOdd]
  · intro e
    rw [ι.on_edge, ι.right]

private lemma sources (n : CurrentConfig E) (A : Finset V) :
    G.hasSources Finset.univ n A ↔ H.hasSources Finset.univ (ι.liftCurrent n) A := by
  refine forall_congr' fun v => ?_
  change (Odd (G.degOdd Finset.univ n v) ↔ v ∈ A) ↔
    (Odd (H.degOdd Finset.univ (ι.liftCurrent n) v) ↔ v ∈ A)
  rw [ι.degree]

private lemma adjacency (n m : CurrentConfig E) :
    G.openAdj Finset.univ n m = H.openAdj Finset.univ (ι.liftCurrent n) (ι.liftCurrent m) := by
  funext x y
  apply propext
  constructor
  · rintro ⟨e, _, hopen, hends⟩
    refine ⟨ι.edge e, Finset.mem_univ _, ?_, ?_⟩
    · rwa [ι.on_edge, ι.on_edge]
    · rwa [ι.left, ι.right]
  · rintro ⟨t, _, hopen, hends⟩
    by_cases ht : t ∈ Set.range ι.edge
    · obtain ⟨e, rfl⟩ := ht
      rw [ι.on_edge, ι.on_edge] at hopen
      rw [ι.left, ι.right] at hends
      exact ⟨e, Finset.mem_univ _, hopen, hends⟩
    · simp [ι.off_edge _ t ht, EdgeState.isOpen] at hopen

private lemma component (n m : CurrentConfig E) (x : V) :
    clusterIn G Finset.univ {x} n m =
      clusterIn H Finset.univ {x} (ι.liftCurrent n) (ι.liftCurrent m) := by
  unfold clusterIn EdgeGraph.connectedIn
  simp only [ι.adjacency]

include ι in
private lemma event (A : Finset V) (x : V) (D : Finset V) :
    G.twoCurrentEventWeight A (fun n m => clusterIn G Finset.univ {x} n m = D) =
      H.twoCurrentEventWeight A (fun n m => clusterIn H Finset.univ {x} n m = D) := by
  unfold EdgeGraph.twoCurrentEventWeight
  refine Fintype.sum_of_injective ι.liftCurrent ι.injective _ _ ?_ ?_
  · intro n hn
    simp [ι.weight_zero n hn]
  intro n
  refine Fintype.sum_of_injective ι.liftCurrent ι.injective _ _ ?_ ?_
  · intro m hm
    simp [ι.weight_zero m hm]
  intro m
  simp only [ι.sources, ι.component, ι.weight]
  congr 1

include ι in
private lemma hamiltonian (σ : V → Bool) :
    G.hamOn Finset.univ σ = H.hamOn Finset.univ σ := by
  unfold EdgeGraph.hamOn EdgeGraph.edgeSpin
  refine Fintype.sum_of_injective ι.edge ι.edge.injective _ _ ?_ ?_
  · intro t ht
    rw [ι.zero t ht, zero_mul]
  · intro e
    rw [ι.left, ι.right, ι.coupling]

end EdgeInclusion
end Inclusion

/-! ### The normalized component law -/

section ComponentLaw

variable {V E : Type} [Fintype V] [DecidableEq V] [LinearOrder V]
    [Fintype E] [DecidableEq E]

private lemma vacuum_iff (H : EdgeGraph V (FgEdge V)) (m : CurrentConfig (FgEdge V)) :
    isSourceless H Finset.univ m ↔ H.hasSources Finset.univ m ∅ := by
  simp [isSourceless, EdgeGraph.hasSources, EdgeGraph.degOdd, EdgeGraph.degBool]

private lemma marks_iff (H : EdgeGraph V (FgEdge V)) (n : CurrentConfig (FgEdge V)) (x y : V) :
    hasExactSources H Finset.univ n x y ↔
      H.hasSources Finset.univ n (if x = y then ∅ else {x, y}) := by
  by_cases h : x = y
  · subst y
    rw [hasExactSources_self_iff, ite_eq_left rfl, vacuum_iff]
  rw [ite_eq_right h]
  unfold hasExactSources
  rw [and_iff_right (fun e he => (he (Finset.mem_univ e)).elim)]
  refine forall_congr' fun v => ?_
  change (decide (Odd (H.degOdd Finset.univ n v)) = xor (decide (v = x)) (decide (v = y))) ↔
    (Odd (H.degOdd Finset.univ n v) ↔ v ∈ ({x, y} : Finset V))
  by_cases hv : v = x
  · subst v
    simp [h]
  by_cases hw : v = y
  · subst v
    simp [hv]
  · simp [hv, hw]

/-- The canonical component law is unchanged when the ordered pairs outside the
given edge graph carry zero couplings. -/
lemma compWeightEdge_of_edgeInclusion (F : FiniteGraph V)
    (G : EdgeGraph V E) (ι : EdgeInclusion G (fgEdgeGraph F)) (x y : V) (D : Finset V) :
    compWeightEdge F x y D =
      G.twoCurrentEventWeight (if x = y then ∅ else {x, y})
        (fun n m => clusterIn G Finset.univ {x} n m = D) /
      ((2 : ℝ) ^ (-(2 * Fintype.card V : ℤ)) *
        G.partFnOn Finset.univ Finset.univ (fun _ => true) ^ 2) := by
  have hZ : G.partFnOn Finset.univ Finset.univ (fun _ => true) = partitionFn F.J 0 := by
    rw [partFnOn_univ_eq]
    unfold partitionFn
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [ι.hamiltonian, fgEdgeGraph_weight_eq]
  rw [ι.event, hZ]
  unfold compWeightEdge
  dsimp only
  refine congrArg₂ (· / ·) ?_ ?_
  · unfold EdgeGraph.twoCurrentEventWeight
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
    simp only [marks_iff, vacuum_iff]
    congr 1
  · rw [mul_pow, sq ((2 : ℝ) ^ _), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      two_mul, neg_add]

end ComponentLaw

/-! ### The lexicographically ordered box -/

private noncomputable abbrev boxOrder (M : ℕ) : LinearOrder (cube M) :=
  LinearOrder.lift' (fun v : cube M => toLex v.val)
    (toLex.injective.comp Subtype.val_injective)

private lemma box_lt {M : ℕ} (e : BoxEdge M) :
    @LT.lt _ (boxOrder M).toLT ((boxEdgeGraph 0 M).u e) ((boxEdgeGraph 0 M).v e) := by
  change Pi.Lex (· < ·) (· < ·) e.1.1.1 (e.1.1.1 + Pi.single e.1.2 (1 : ℤ))
  refine ⟨e.1.2, ?_, ?_⟩
  · intro j hj
    simp [Pi.single_eq_of_ne hj.ne]
  · simp

private lemma endpoints_injective {M : ℕ} {e f : BoxEdge M}
    (h : (boxEdgeGraph 0 M).u e = (boxEdgeGraph 0 M).u f)
    (h' : (boxEdgeGraph 0 M).v e = (boxEdgeGraph 0 M).v f) : e = f := by
  apply Subtype.ext
  refine Prod.ext h ?_
  have hv : e.1.1.1 + (Pi.single e.1.2 (1 : ℤ) : Site) =
      f.1.1.1 + (Pi.single f.1.2 (1 : ℤ) : Site) := congrArg Subtype.val h'
  change e.1.1 = f.1.1 at h
  rw [h] at hv
  by_contra hne
  have heq := congrFun (add_left_cancel hv) e.1.2
  simp [Pi.single_eq_of_ne hne] at heq

private noncomputable def boxEdges (M : ℕ) : BoxEdge M ↪ @FgEdge (cube M) (boxOrder M) where
  toFun e := ⟨((boxEdgeGraph 0 M).u e, (boxEdgeGraph 0 M).v e), box_lt e⟩
  inj' := by
    intro e f h
    exact endpoints_injective (congrArg (fun t => t.val.1) h) (congrArg (fun t => t.val.2) h)

/-- Equality as unordered pairs reduces to equality of the ordered representatives. -/
private lemma ordered_eq {V : Type} [LinearOrder V] (a b : FgEdge V)
    (h : (a.1.1 = b.1.1 ∧ a.1.2 = b.1.2) ∨ (a.1.1 = b.1.2 ∧ a.1.2 = b.1.1)) :
    a = b := by
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Subtype.ext (Prod.ext h₁ h₂)
  · have ha := a.2
    rw [h₁, h₂] at ha
    exact (lt_asymm ha b.2).elim

private noncomputable def boxInclusion {M : ℕ} (K : BoxEdge M → ℝ) (hK : ∀ e, 0 ≤ K e) :
    letI := boxOrder M
    EdgeInclusion (boxSubEdgeGraph M K hK) (fgEdgeGraph (boxSubFiniteGraph M K hK)) := by
  letI := boxOrder M
  refine ⟨boxEdges M, fun _ => rfl, fun _ => rfl, ?_, ?_⟩
  · intro e
    unfold fgEdgeGraph boxSubFiniteGraph
    dsimp only
    rw [Finset.sum_eq_single_of_mem e (Finset.mem_univ _)]
    · exact ite_eq_left (Or.inl ⟨rfl, rfl⟩)
    · intro f _ hne
      exact ite_eq_right fun h => hne ((boxEdges M).injective
        (ordered_eq (boxEdges M f) (boxEdges M e) h))
  · intro t ht
    unfold fgEdgeGraph boxSubFiniteGraph
    dsimp only
    refine Finset.sum_eq_zero fun e _ => ite_eq_right fun h => ?_
    exact ht ⟨e, ordered_eq (boxEdges M e) t h⟩

/-- Component law in box coordinates, valid also after arbitrary bond deletions. -/
theorem rc_compWeight_eq_box {M : ℕ} (K : BoxEdge M → ℝ) (hK : ∀ e, 0 ≤ K e)
    (rc : RandomCurrentModel (boxSubFiniteGraph M K hK)) (a b : cube M) (D : Finset (cube M)) :
    let G := boxSubEdgeGraph M K hK
    rc.compWeight a b D =
      G.twoCurrentEventWeight (if a = b then ∅ else {a, b})
        (fun n m => clusterIn G Finset.univ {a} n m = D) /
      ((2 : ℝ) ^ (-(2 * Fintype.card (cube M) : ℤ)) *
        G.partFnOn Finset.univ Finset.univ (fun _ => true) ^ 2) := by
  let _ := boxOrder M
  rw [rc_compWeight_eq_edge _ rc]
  exact compWeightEdge_of_edgeInclusion _ _ (boxInclusion K hK) a b D

private lemma compWeightEdge_eq_pairWeight (M : ℕ) (β : ℝ) {x : Site}
    (h0 : (0 : Site) ∈ cube M) (hx : x ∈ cube M) (D : Finset (cube M)) :
    letI := boxOrder M
    let F := boxSubFiniteGraph M (fun _ => max β 0) (fun _ => le_max_right _ _)
    compWeightEdge F ⟨0, h0⟩ ⟨x, hx⟩ D =
      pairWeight β M h0 hx (D.map ⟨Subtype.val, Subtype.val_injective⟩) := by
  let _ := boxOrder M
  dsimp only
  rw [compWeightEdge_of_edgeInclusion _ _
    (boxInclusion (M := M) (fun _ => max β 0) (fun _ => le_max_right _ _))]
  unfold pairWeight pairCompSite
  dsimp only
  simp only [Finset.map_inj]
  rfl

/-- The abstract two-copy law on the full box is the marked union law in lattice coordinates. -/
theorem rc_compWeight_eq_pairWeight (M : ℕ) (β : ℝ) {x : Site}
    (h0 : (0 : Site) ∈ cube M) (hx : x ∈ cube M)
    (rc : RandomCurrentModel
      (boxSubFiniteGraph M (fun _ => max β 0) (fun _ => le_max_right _ _)))
    (D : Finset (cube M)) :
    rc.compWeight ⟨0, h0⟩ ⟨x, hx⟩ D =
      pairWeight β M h0 hx (D.map ⟨Subtype.val, Subtype.val_injective⟩) := by
  let _ := boxOrder M
  rw [rc_compWeight_eq_edge _ rc]
  exact compWeightEdge_eq_pairWeight M β h0 hx D

/-- Forgetting subtype proofs bijects finite vertex sets with the subsets of the box. -/
theorem sum_finset_cube_eq_powerset (M : ℕ) {α : Type*} [AddCommMonoid α]
    (f : Finset Site → α) :
    (∑ D : Finset (cube M), f (D.map ⟨Subtype.val, Subtype.val_injective⟩)) =
      ∑ C ∈ (cube M).powerset, f C := by
  let j : cube M ↪ Site := ⟨Subtype.val, Subtype.val_injective⟩
  refine Finset.sum_bij (fun D _ => D.map j) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro D _
    refine Finset.mem_powerset.mpr fun z hz => ?_
    obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hz
    exact v.2
  · exact fun _ _ _ _ h => Finset.map_injective j h
  · intro C hC
    refine ⟨C.subtype (· ∈ cube M), Finset.mem_univ _, ?_⟩
    change (C.subtype (· ∈ cube M)).map (Function.Embedding.subtype _) = C
    rw [Finset.subtype_map]
    exact Finset.filter_true_of_mem fun _ hz => Finset.mem_powerset.mp hC hz

/-- Transport a component sum, allowing the summand to depend on both the set and its weight. -/
theorem sum_compWeight_eq_pairWeight (M : ℕ) (β : ℝ) {x : Site}
    (h0 : (0 : Site) ∈ cube M) (hx : x ∈ cube M)
    (rc : RandomCurrentModel
      (boxSubFiniteGraph M (fun _ => max β 0) (fun _ => le_max_right _ _)))
    {α : Type*} [AddCommMonoid α] (f : Finset Site → ℝ → α) :
    (∑ D : Finset (cube M), f (D.map ⟨Subtype.val, Subtype.val_injective⟩)
      (rc.compWeight ⟨0, h0⟩ ⟨x, hx⟩ D)) =
      ∑ C ∈ (cube M).powerset, f C (pairWeight β M h0 hx C) := by
  simp_rw [rc_compWeight_eq_pairWeight M β h0 hx rc]
  exact sum_finset_cube_eq_powerset M (fun C => f C (pairWeight β M h0 hx C))

/-- Pull a component in lattice coordinates back to the box vertices. -/
lemma subtype_map_cube {M : ℕ} (D : Finset (cube M)) :
    (D.map (⟨Subtype.val, Subtype.val_injective⟩ : cube M ↪ Site)).subtype (· ∈ cube M) = D := by
  ext v
  simp

/-- Reindex a sum whose test uses the graph after deleting the component. -/
theorem sum_compWeight_subtype (M : ℕ) (β : ℝ) {x : Site}
    (h0 : (0 : Site) ∈ cube M) (hx : x ∈ cube M)
    (rc : RandomCurrentModel
      (boxSubFiniteGraph M (fun _ => max β 0) (fun _ => le_max_right _ _)))
    {α : Type*} [AddCommMonoid α] (f : Finset (cube M) → ℝ → α) :
    (∑ D : Finset (cube M), f D (rc.compWeight ⟨0, h0⟩ ⟨x, hx⟩ D)) =
      ∑ C ∈ (cube M).powerset, f (C.subtype (· ∈ cube M)) (pairWeight β M h0 hx C) := by
  simpa only [subtype_map_cube] using
    sum_compWeight_eq_pairWeight M β h0 hx rc (fun C => f (C.subtype (· ∈ cube M)))

open IsingOrderedGap.AppAFull in
/-- Two-copy switching for the concrete marked law, for arbitrary real tests. -/
theorem pairWeight_switching_two_copy (M : ℕ) (β : ℝ) {x : Site}
    (h0 : (0 : Site) ∈ cube M) (hx : x ∈ cube M) (f : (cube M → ℝ) → ℝ) :
    let F := boxSubFiniteGraph M (fun _ => max β 0) (fun _ => le_max_right _ _)
    2 * twoCopyMean F.J 0 (fun p =>
        pqQ p.1 p.2 ⟨0, h0⟩ * pqQ p.1 p.2 ⟨x, hx⟩ * f (pqP p.1 p.2)) =
      ∑ C ∈ (cube M).powerset, pairWeight β M h0 hx C *
        (let D := C.subtype (· ∈ cube M)
         twoCopyMean (F.deleteVertices D).J 0 (fun p => f (pqPDeleted D p.1 p.2))) := by
  intro F
  let _ := boxOrder M
  rw [← sum_finset_cube_eq_powerset M]
  simp only [subtype_map_cube, ← compWeightEdge_eq_pairWeight]
  exact compWeightEdge_switching_two_copy F ⟨0, h0⟩ ⟨x, hx⟩ f

end IsingOrderedGap.AppBB10
