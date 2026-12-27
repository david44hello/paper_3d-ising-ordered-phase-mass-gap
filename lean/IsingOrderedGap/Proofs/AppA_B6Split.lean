-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B6Fourier

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators Classical

namespace IsingOrderedGap.AppAB6

open IsingOrderedGap.AppAFull
open IsingOrderedGap.RandomCurrentMeet
open IsingOrderedGap.AppBB3Collapsed

section TwoCurrentModel

variable {V : Type} [Fintype V] [DecidableEq V] [LinearOrder V]

/-! Exposing a full component closes every cut edge. The two remaining currents
can be summed independently, even with a specified event on exterior clusters. -/

abbrev B6Config (V : Type) [LinearOrder V] := CurrentConfig (FgEdge V)
abbrev B6Graph (V : Type) [Fintype V] [DecidableEq V] [LinearOrder V] :=
  EdgeGraph V (FgEdge V)

abbrev onEdges {E : Type} [DecidableEq E] (S : Finset E) (n : CurrentConfig E) : Prop :=
  ∀ e ∉ S, n e = .closed

private lemma sum_merge {E : Type} [Fintype E] [DecidableEq E] (I O : Finset E) (hd : Disjoint I O)
    (f : CurrentConfig E → CurrentConfig E → ℝ)
    (hzero : ∀ n m, f n m ≠ 0 → onEdges (I ∪ O) n ∧ onEdges (I ∪ O) m) :
    (∑ n, ∑ m, f n m) =
    ∑ a, ∑ b, ∑ c, ∑ d,
      if (onEdges I a ∧ onEdges O b) ∧ (onEdges I c ∧ onEdges O d)
      then f (mergeOn I a b) (mergeOn I c d) else 0 := by
  have hs : ∀ (φ : CurrentConfig E → ℝ),
      (∑ n, if onEdges (I ∪ O) n then φ n else 0) =
        ∑ a, ∑ b, if onEdges I a ∧ onEdges O b then φ (mergeOn I a b) else 0 :=
    fun φ => sum_supported_union_disjoint EdgeState.closed hd φ
  have h : (∑ n, ∑ m, f n m) =
      ∑ n, if onEdges (I ∪ O) n then (∑ m, if onEdges (I ∪ O) m then f n m else 0) else 0 := by
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hn : onEdges (I ∪ O) n
    · rw [ite_eq_left hn]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hm : onEdges (I ∪ O) m
      · rw [ite_eq_left hm]
      · rw [ite_eq_right hm]
        exact of_not_not fun hne => hm (hzero n m hne).2
    · rw [ite_eq_right hn]
      exact Finset.sum_eq_zero fun m _ => of_not_not fun hne => hn (hzero n m hne).1
  rw [h, hs]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hs]
  by_cases ha : onEdges I a ∧ onEdges O b
  · rw [ite_eq_left ha]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    by_cases hc : onEdges I c ∧ onEdges O d
    · rw [ite_eq_left hc, ite_eq_left ⟨ha,hc⟩]
    · rw [ite_eq_right hc, ite_eq_right (fun h' => hc h'.2)]
  · rw [ite_eq_right ha]
    symm
    refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => ?_
    rw [ite_eq_right (fun h' => ha h'.1)]

lemma mem_cluster_single (G : B6Graph V) (S : Finset (FgEdge V)) (a b : V)
    (n m : B6Config V) :
    b ∈ clusterIn G S {a} n m ↔ G.connectedIn S n m a b := by
  simp only [clusterIn, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton, exists_eq_left]

lemma mem_cluster_self (G : B6Graph V) (S : Finset (FgEdge V)) (a : V)
    (n m : B6Config V) : a ∈ clusterIn G S {a} n m :=
  (mem_cluster_single G S a a n m).mpr Relation.ReflTransGen.refl

private lemma edge_same_side (G : B6Graph V) (x : V) (n m : B6Config V)
    {D : Finset V} (hD : clusterIn G Finset.univ {x} n m = D)
    (e : FgEdge V) (hop : (n e).isOpen = true ∨ (m e).isOpen = true) :
    G.u e ∈ D ↔ G.v e ∈ D := by
  rw [← hD, mem_cluster_single, mem_cluster_single]
  exact ⟨fun h => h.tail ⟨e, Finset.mem_univ _, hop, Or.inl ⟨rfl, rfl⟩⟩,
    fun h => h.tail ⟨e, Finset.mem_univ _, hop, Or.inr ⟨rfl, rfl⟩⟩⟩

lemma sources_mem_cluster (G : B6Graph V) (x y : V) (n m : B6Config V)
    {D : Finset V} (hn : hasExactSources G Finset.univ n x y)
    (hD : clusterIn G Finset.univ {x} n m = D) : x ∈ D ∧ y ∈ D := by
  have hx : x ∈ D := hD ▸ mem_cluster_self G Finset.univ x n m
  refine ⟨hx, ?_⟩
  by_contra hy
  have hxy : x ≠ y := fun e => hy (e ▸ hx)
  have hev : Even (∑ v ∈ D, G.degOdd Finset.univ n v) := by
    apply G.even_sum_degBool_of_closed_cut
    intro e _ ho
    apply edge_same_side G x n m hD e
    left
    cases he : n e <;> simp [he, EdgeState.isOdd, EdgeState.isOpen] at ho ⊢
  apply Nat.not_odd_iff_even.mpr hev
  rw [← Finset.add_sum_erase _ _ hx]
  have hxo := hn.2 x
  simp [hxy] at hxo
  refine Odd.add_even hxo (Finset.even_sum _ ?_)
  intro v hv
  obtain ⟨hvx,hvD⟩ := Finset.mem_erase.mp hv
  have hvy : v ≠ y := fun h => hy (h ▸ hvD)
  have hvo := hn.2 v
  simp [hvx, hvy] at hvo
  exact hvo

private lemma cluster_support (G : B6Graph V) (x : V) (n m : B6Config V)
    {D : Finset V} (hD : clusterIn G Finset.univ {x} n m = D) :
    let J := edgesIn G Finset.univ D ∪ edgesOut G Finset.univ D
    onEdges J n ∧ onEdges J m := by
  have hzero : ∀ e ∉ edgesIn G Finset.univ D ∪ edgesOut G Finset.univ D,
      n e = .closed ∧ m e = .closed := by
    intro e he
    have hnot : ¬ ((n e).isOpen = true ∨ (m e).isOpen = true) := by
      intro hop
      have h := edge_same_side G x n m hD e hop
      by_cases hu : G.u e ∈ D
      · exact he (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, h.mp hu⟩))
      · exact he (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, h.not.mp hu⟩))
    cases hn : n e <;> cases hm : m e <;> simp [hn, hm, EdgeState.isOpen] at hnot ⊢
  exact ⟨fun e he => (hzero e he).1, fun e he => (hzero e he).2⟩


private lemma edge_disjoint (G : B6Graph V) (D : Finset V) :
    Disjoint (edgesIn G Finset.univ D) (edgesOut G Finset.univ D) :=
  Finset.disjoint_left.mpr fun _ hi ho =>
    (Finset.mem_filter.mp ho).2.1 (Finset.mem_filter.mp hi).2.1

private lemma merge_specs (G : B6Graph V) (D : Finset V) (a b : B6Config V)
    (hb : onEdges (edgesOut G Finset.univ D) b) :
    let I := edgesIn G Finset.univ D
    let O := edgesOut G Finset.univ D
    let n := mergeOn I a b
    (∀ e ∈ I, n e = a e) ∧ (∀ e ∈ O, n e = b e) ∧ onEdges (I ∪ O) n ∧
    G.currWeight Finset.univ n = G.currWeight I a * G.currWeight O b ∧
    (∀ v, G.degOdd Finset.univ n v = if v ∈ D then G.degOdd I a v else G.degOdd O b v) ∧
    (∀ v ∉ D, G.degOdd I a v = 0) ∧ (∀ v ∈ D, G.degOdd O b v = 0) := by
  intro Sin Sout n
  have hdisj : Disjoint Sin Sout := edge_disjoint G D
  have hi : ∀ e ∈ Sin, n e = a e := fun e he => by simp [n, mergeOn, he]
  have ho : ∀ e ∈ Sout, n e = b e := fun e he => by
    simp [n, mergeOn, Finset.disjoint_right.mp hdisj he]
  have hz : onEdges (Sin ∪ Sout) n := fun e he => by
    simp [n, mergeOn, show e ∉ Sin from fun h => he (Finset.mem_union_left _ h),
      hb e (fun h => he (Finset.mem_union_right _ h))]
  have hdeg_split : ∀ (m m_in m_out : CurrentConfig (FgEdge V)),
      (∀ e ∈ Sin, m e = m_in e) → (∀ e ∈ Sout, m e = m_out e) →
      (∀ e ∉ Sin ∪ Sout, m e = .closed) →
      ∀ v : V, G.degOdd Finset.univ m v =
        if v ∈ D then G.degOdd Sin m_in v else G.degOdd Sout m_out v := by
    intro m m_in m_out hmi hmo hmz v
    unfold EdgeGraph.degOdd; simp_rw [degBool_eq_sum]
    have hsub : (∑ e : FgEdge V, if (m e).isOdd = true then
        (if G.u e = v then 1 else 0) + (if G.v e = v then 1 else 0) else 0) =
        ∑ e ∈ Sin ∪ Sout, if (m e).isOdd = true then
          (if G.u e = v then 1 else 0) + (if G.v e = v then 1 else 0) else 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ (Sin ∪ Sout))]
      intro e _ he; rw [hmz e he]; simp [EdgeState.isOdd]
    rw [hsub, Finset.sum_union hdisj]
    by_cases hv : v ∈ D
    · rw [ite_eq_left hv]
      have h0 : (∑ e ∈ Sout, if (m e).isOdd = true then
          (if G.u e = v then 1 else 0) + (if G.v e = v then 1 else 0) else 0) = 0 :=
        Finset.sum_eq_zero fun e he => by
          have hmem := (Finset.mem_filter.mp he).2
          have hu : G.u e ≠ v := fun h => hmem.1 (h ▸ hv)
          have hv' : G.v e ≠ v := fun h => hmem.2 (h ▸ hv)
          simp [hu, hv']
      rw [h0, add_zero]
      exact Finset.sum_congr rfl fun e he => by rw [hmi e he]
    · rw [ite_eq_right hv]
      have h0 : (∑ e ∈ Sin, if (m e).isOdd = true then
          (if G.u e = v then 1 else 0) + (if G.v e = v then 1 else 0) else 0) = 0 :=
        Finset.sum_eq_zero fun e he => by
          have hmem := (Finset.mem_filter.mp he).2
          have hu : G.u e ≠ v := fun h => hv (h ▸ hmem.1)
          have hv' : G.v e ≠ v := fun h => hv (h ▸ hmem.2)
          simp [hu, hv']
      rw [h0, zero_add]
      exact Finset.sum_congr rfl fun e he => by rw [hmo e he]
  have hdeg_zero_out : ∀ (m_in : CurrentConfig (FgEdge V)) (v : V), v ∉ D →
      G.degOdd Sin m_in v = 0 := fun m_in v hv => by
    unfold EdgeGraph.degOdd; simp_rw [degBool_eq_sum]
    exact Finset.sum_eq_zero fun e he => by
      have hmem := (Finset.mem_filter.mp he).2
      simp [show G.u e ≠ v from fun h => hv (h ▸ hmem.1),
            show G.v e ≠ v from fun h => hv (h ▸ hmem.2)]
  have hdeg_zero_in : ∀ (m_out : CurrentConfig (FgEdge V)) (v : V), v ∈ D →
      G.degOdd Sout m_out v = 0 := fun m_out v hv => by
    unfold EdgeGraph.degOdd; simp_rw [degBool_eq_sum]
    exact Finset.sum_eq_zero fun e he => by
      have hmem := (Finset.mem_filter.mp he).2
      simp [show G.u e ≠ v from fun h => hmem.1 (h ▸ hv),
            show G.v e ≠ v from fun h => hmem.2 (h ▸ hv)]

  have hwt_split : ∀ (m m_in m_out : CurrentConfig (FgEdge V)),
      (∀ e ∈ Sin, m e = m_in e) → (∀ e ∈ Sout, m e = m_out e) →
      (∀ e ∉ Sin ∪ Sout, m e = .closed) →
      G.currWeight Finset.univ m = G.currWeight Sin m_in * G.currWeight Sout m_out := by
    intro m m_in m_out hmi hmo hmz
    unfold EdgeGraph.currWeight
    have h1 : (∏ e : FgEdge V, (m e).weight (G.K e)) = ∏ e ∈ Sin ∪ Sout, (m e).weight (G.K e) := by
      rw [← Finset.prod_subset (Finset.subset_univ (Sin ∪ Sout))]
      intro e _ he; rw [hmz e he]; rfl
    rw [h1, Finset.prod_union hdisj]
    congr 1
    · exact Finset.prod_congr rfl fun e he => by rw [hmi e he]
    · exact Finset.prod_congr rfl fun e he => by rw [hmo e he]

  exact ⟨hi, ho, hz, hwt_split n a b hi ho hz, hdeg_split n a b hi ho hz,
    hdeg_zero_out a, hdeg_zero_in b⟩

def parityAt (x y v : V) : Bool := xor (decide (v = x)) (decide (v = y))

private lemma merge_sources (G : B6Graph V) (D : Finset V) (a b : B6Config V)
    (ha : onEdges (edgesIn G Finset.univ D) a) (hb : onEdges (edgesOut G Finset.univ D) b)
    (x y i j p q : V)
    (hi : ∀ v, parityAt i j v = if v ∈ D then parityAt x y v else false)
    (ho : ∀ v, parityAt p q v = if v ∈ D then false else parityAt x y v) :
    let I := edgesIn G Finset.univ D
    let O := edgesOut G Finset.univ D
    hasExactSources G Finset.univ (mergeOn I a b) x y ↔
      hasExactSources G I a i j ∧ hasExactSources G O b p q := by
  intro I O
  obtain ⟨_, _, _, _, hdeg, hzeroI, hzeroO⟩ := merge_specs G D a b hb
  unfold parityAt at hi ho
  constructor
  · intro h
    refine ⟨⟨ha, fun v => ?_⟩, ⟨hb, fun v => ?_⟩⟩
    · rw [hi v]
      by_cases hv : v ∈ D
      · rw [ite_eq_left hv, ← h.2 v, hdeg v, ite_eq_left hv]
      · rw [ite_eq_right hv, hzeroI v hv]
        simp
    · rw [ho v]
      by_cases hv : v ∈ D
      · rw [ite_eq_left hv, hzeroO v hv]
        simp
      · rw [ite_eq_right hv, ← h.2 v, hdeg v, ite_eq_right hv]
  · rintro ⟨hi', ho'⟩
    refine ⟨fun e he => absurd (Finset.mem_univ e) he, fun v => ?_⟩
    rw [hdeg v]
    by_cases hv : v ∈ D
    · rw [ite_eq_left hv, hi'.2 v, hi v, ite_eq_left hv]
    · rw [ite_eq_right hv, ho'.2 v, ho v, ite_eq_right hv]

lemma parity_self (x v : V) : parityAt x x v = false := by simp [parityAt]

lemma parity_away {x y v : V} (hx : v ≠ x) (hy : v ≠ y) :
    parityAt x y v = false := by simp [parityAt, hx, hy]

private lemma merge_sourceless (G : B6Graph V) (D : Finset V) (a b : B6Config V)
    (ha : onEdges (edgesIn G Finset.univ D) a) (hb : onEdges (edgesOut G Finset.univ D) b)
    (i : V) :
    let I := edgesIn G Finset.univ D
    let O := edgesOut G Finset.univ D
    isSourceless G Finset.univ (mergeOn I a b) ↔ isSourceless G I a ∧ isSourceless G O b := by
  simpa only [hasExactSources_self_iff] using merge_sources G D a b ha hb i i i i i i
    (fun v => by simp [parity_self]) (fun v => by simp [parity_self])

/-- Weighted ordered pair of currents. Only the first carries sources. -/
noncomputable def eventMass (G : B6Graph V) (S : Finset (FgEdge V)) (x y : V)
    (Q : B6Config V → B6Config V → Prop) : ℝ :=
  ∑ n, ∑ m, if hasExactSources G S n x y ∧ isSourceless G S m ∧ Q n m
    then G.currWeight S n * G.currWeight S m else 0

private lemma event_product (P T : Prop) [Decidable P] [Decidable T]
    (A B : ℝ) :
    (if P ∧ T then A * B else 0) = (if P then A else 0) * (if T then B else 0) := by
  by_cases h : P <;> simp [h]

private lemma merge_clusters (G : B6Graph V) (D : Finset V)
    (a b c d : B6Config V)
    (hb : onEdges (edgesOut G Finset.univ D) b) (hd : onEdges (edgesOut G Finset.univ D) d) :
    let I := edgesIn G Finset.univ D
    let O := edgesOut G Finset.univ D
    let n := mergeOn I a b
    let m := mergeOn I c d
    (∀ i ∈ D, clusterIn G Finset.univ {i} n m = clusterIn G I {i} a c) ∧
    (∀ g ∉ D, ∀ z, G.connectedIn Finset.univ n m g z ↔ z ∉ D ∧ G.connectedIn O b d g z) := by
  intro I O n m
  obtain ⟨hai, hbo, hn, _⟩ := merge_specs G D a b hb
  obtain ⟨hci, hdo, hm, _⟩ := merge_specs G D c d hd
  have hst := connectedIn_stays_of_no_cut G Finset.univ D (n₁ := n) (n₂ := m)
    (fun e _ he => ⟨hn e he, hm e he⟩)
  constructor
  · intro i hi
    ext z
    rw [mem_cluster_single, mem_cluster_single, ← connectedIn_congr G I hai hci i z]
    exact ⟨fun h => ((hst.1 i hi z).mp h).2, connectedIn_mono G (Finset.subset_univ I) n m⟩
  · intro g hg z
    rw [hst.2 g hg z, connectedIn_congr G O hbo hdo g z]

set_option maxHeartbeats 700000 in
/-- Split a weighted event along the cluster of i. The predicates on parity
say which sources lie in each region. The exterior event can test all
connections starting outside the exposed cluster. -/
lemma expose_cluster (F : FiniteGraph V) (D : Finset V) (x y i j p q : V)
    (hiD : i ∈ D)
    (hi : ∀ v, parityAt i j v = if v ∈ D then parityAt x y v else false)
    (ho : ∀ v, parityAt p q v = if v ∈ D then false else parityAt x y v)
    (Q T : B6Config V → B6Config V → Prop)
    (hQ : ∀ n m b d : B6Config V,
      (∀ g ∉ D, ∀ z, (fgEdgeGraph F).connectedIn Finset.univ n m g z ↔
        z ∉ D ∧ (fgEdgeGraph F).connectedIn (edgesOut (fgEdgeGraph F) Finset.univ D) b d g z) →
      (Q n m ↔ T b d)) :
    let G := fgEdgeGraph F
    eventMass G Finset.univ x y (fun n m => clusterIn G Finset.univ {i} n m = D ∧ Q n m) =
      Ψ_pair F i j D * eventMass G (edgesOut G Finset.univ D) p q T := by
  intro G
  let I := edgesIn G Finset.univ D
  let O := edgesOut G Finset.univ D
  let A (a c : B6Config V) := hasExactSources G I a i j ∧ isSourceless G I c ∧ clusterIn G I {i} a c = D
  let B (b d : B6Config V) := hasExactSources G O b p q ∧ isSourceless G O d ∧ T b d
  let f (n m : B6Config V) : ℝ :=
    if hasExactSources G Finset.univ n x y ∧ isSourceless G Finset.univ m ∧
        clusterIn G Finset.univ {i} n m = D ∧ Q n m
    then G.currWeight Finset.univ n * G.currWeight Finset.univ m else 0
  have hz : ∀ n m, f n m ≠ 0 → onEdges (I ∪ O) n ∧ onEdges (I ∪ O) m := by
    intro n m h
    unfold f at h
    split_ifs at h with hP
    · exact cluster_support G i n m hP.2.2.1
    · exact absurd rfl h
  have hf : eventMass G Finset.univ x y
      (fun n m => clusterIn G Finset.univ {i} n m = D ∧ Q n m) = ∑ n, ∑ m, f n m := by
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
    unfold f
    split_ifs <;> rfl
  rw [hf, sum_merge I O (edge_disjoint G D) f hz]
  unfold Ψ_pair eventMass
  dsimp only
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  let n := mergeOn I a b
  let m := mergeOn I c d
  have hAB : (A a c ∧ B b d) → ((onEdges I a ∧ onEdges O b) ∧ (onEdges I c ∧ onEdges O d)) :=
    fun h => ⟨⟨h.1.1.1, h.2.1.1⟩, h.1.2.1.1, h.2.2.1.1⟩
  rw [← event_product]
  by_cases hs : (onEdges I a ∧ onEdges O b) ∧ (onEdges I c ∧ onEdges O d)
  · rw [ite_eq_left hs]
    obtain ⟨⟨ha,hb⟩,hc,hd⟩ := hs
    have h1 := merge_sources G D a b ha hb x y i j p q hi ho
    have h2 := merge_sourceless G D c d hc hd i
    dsimp only at h1 h2
    obtain ⟨hcl,hout⟩ := merge_clusters G D a b c d hb hd
    have hiff : (hasExactSources G Finset.univ n x y ∧ isSourceless G Finset.univ m ∧
        clusterIn G Finset.univ {i} n m = D ∧ Q n m) ↔ A a c ∧ B b d := by
      rw [h1, h2, hcl i hiD, hQ n m b d hout]
      exact ⟨fun h => ⟨⟨h.1.1, h.2.1.1, h.2.2.1⟩, h.1.2, h.2.1.2, h.2.2.2⟩,
        fun h => ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2.1, h.2.2.1⟩, h.1.2.2, h.2.2.2⟩⟩
    unfold f
    by_cases hab : A a c ∧ B b d
    · rw [ite_eq_left (hiff.mpr hab), ite_eq_left hab,
        (merge_specs G D a b hb).2.2.2.1, (merge_specs G D c d hd).2.2.2.1]
      exact mul_mul_mul_comm _ _ _ _
    · rw [ite_eq_right (mt hiff.mp hab), ite_eq_right hab]
  · rw [ite_eq_right hs, ite_eq_right (mt hAB hs)]

end TwoCurrentModel
end IsingOrderedGap.AppAB6
