-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B6Fiber
public import IsingOrderedGap.Proofs.AppA_B6Factor

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators Classical

namespace IsingOrderedGap.AppAB6

open IsingOrderedGap.AppAFull
open IsingOrderedGap.RandomCurrentMeet
open IsingOrderedGap.AppBB3Collapsed

section TwoCurrentModel

variable {V : Type} [Fintype V] [DecidableEq V] [LinearOrder V]

namespace TwoCopy

private abbrev inside (G : EdgeGraph V (FgEdge V)) (U : Finset V) :=
  edgesIn G Finset.univ U

private lemma mem_inside {G : EdgeGraph V (FgEdge V)} {U : Finset V} {e : FgEdge V} :
    e ∈ inside G U ↔ G.u e ∈ U ∧ G.v e ∈ U := by
  simp only [inside, edgesIn, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma inside_mono (G : EdgeGraph V (FgEdge V)) {D U : Finset V} (h : D ⊆ U) :
    inside G D ⊆ inside G U := by
  intro e he
  exact mem_inside.mpr ⟨h (mem_inside.mp he).1, h (mem_inside.mp he).2⟩

private lemma cluster_subset (G : EdgeGraph V (FgEdge V)) {U : Finset V} {i : V}
    (hi : i ∈ U) (m : CurrentConfig (FgEdge V)) :
    singleClusterIn G (inside G U) i m ⊆ U := by
  intro v hv
  rcases Relation.ReflTransGen.cases_tail (Finset.mem_filter.mp hv).2 with rfl | ⟨_, _, e, he, _, h⟩
  · exact hi
  · rcases h with ⟨_, hv⟩ | ⟨hv, _⟩
    · exact hv ▸ (mem_inside.mp he).2
    · exact hv ▸ (mem_inside.mp he).1

private lemma cluster_cut (G : EdgeGraph V (FgEdge V)) (S : Finset (FgEdge V))
    (m : CurrentConfig (FgEdge V)) (i : V) (e : FgEdge V) (he : e ∈ S)
    (hop : (m e).isOpen = true) :
    G.u e ∈ singleClusterIn G S i m ↔ G.v e ∈ singleClusterIn G S i m := by
  simp only [singleClusterIn, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => h.tail ⟨e, he, hop, Or.inl ⟨rfl, rfl⟩⟩,
    fun h => h.tail ⟨e, he, hop, Or.inr ⟨rfl, rfl⟩⟩⟩

-- A component containing just one of two distinct sources would have odd total degree.
private lemma cluster_sources (G : EdgeGraph V (FgEdge V)) (S : Finset (FgEdge V))
    {m : CurrentConfig (FgEdge V)} {i j : V} {D : Finset V}
    (hm : hasExactSources G S m i j) (hc : singleClusterIn G S i m = D) :
    i ∈ D ∧ j ∈ D := by
  have hi : i ∈ D := by
    rw [← hc]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
  refine ⟨hi, ?_⟩
  by_contra hj
  have hij : i ≠ j := fun h => hj (h ▸ hi)
  have heven : Even (∑ v ∈ D, G.degOdd S m v) := by
    refine G.even_sum_degBool_of_closed_cut S (fun e => (m e).isOdd) D ?_
    intro e he hodd
    rw [← hc]
    apply cluster_cut G S m i e he
    cases h : m e <;> simp [h, EdgeState.isOdd, EdgeState.isOpen] at hodd ⊢
  have hrest : Even (∑ v ∈ D.erase i, G.degOdd S m v) := by
    refine Finset.even_sum _ fun v hv => Nat.not_odd_iff_even.mp ?_
    obtain ⟨hvi, hvD⟩ := Finset.mem_erase.mp hv
    have hvj : v ≠ j := fun h => hj (h ▸ hvD)
    simpa [hvi, hvj] using hm.2 v
  have hodd : Odd (G.degOdd S m i) := by simpa [hij] using hm.2 i
  rw [← Finset.sum_erase_add _ _ hi] at heven
  exact Nat.not_odd_iff_even.mpr heven (hrest.add_odd hodd)

private lemma cluster_support (G : EdgeGraph V (FgEdge V)) {U D : Finset V} {i j : V}
    {m : CurrentConfig (FgEdge V)} (hm : hasExactSources G (inside G U) m i j)
    (hc : singleClusterIn G (inside G U) i m = D) :
    ∀ e ∉ inside G D ∪ inside G (U \ D), m e = .closed := by
  intro e he
  by_cases heU : e ∈ inside G U
  · by_contra hne
    have hop : (m e).isOpen = true := by
      cases h : m e <;> simp [h, EdgeState.isOpen] at hne ⊢
    have hcut := cluster_cut G _ m i e heU hop
    rw [hc] at hcut
    obtain ⟨hu, hv⟩ := mem_inside.mp heU
    apply he
    by_cases h : G.u e ∈ D
    · exact Finset.mem_union_left _ (mem_inside.mpr ⟨h, hcut.mp h⟩)
    · exact Finset.mem_union_right _ (mem_inside.mpr
        ⟨Finset.mem_sdiff.mpr ⟨hu, h⟩, Finset.mem_sdiff.mpr ⟨hv, mt hcut.mpr h⟩⟩)
  · exact hm.1 e heU

private lemma degree_outside (G : EdgeGraph V (FgEdge V)) (m : CurrentConfig (FgEdge V))
    {D : Finset V} {v : V} (hv : v ∉ D) : G.degOdd (inside G D) m v = 0 := by
  rw [EdgeGraph.degOdd, degBool_eq_sum]
  refine Finset.sum_eq_zero fun e he => ?_
  obtain ⟨hu, hw⟩ := mem_inside.mp he
  have h₁ : G.u e ≠ v := fun h => hv (h ▸ hu)
  have h₂ : G.v e ≠ v := fun h => hv (h ▸ hw)
  simp [h₁, h₂]

-- On a supported merge the two induced subgraphs contribute separately to the
-- degree, and the component of i is already determined by the first subgraph.
private lemma split_degree (G : EdgeGraph V (FgEdge V)) {S A B : Finset (FgEdge V)}
    (hsub : A ∪ B ⊆ S) (hdisj : Disjoint A B) {m a b : CurrentConfig (FgEdge V)}
    (hzero : ∀ e ∉ A ∪ B, m e = .closed) (ha : ∀ e ∈ A, m e = a e)
    (hb : ∀ e ∈ B, m e = b e) (v : V) :
    G.degOdd S m v = G.degOdd A a v + G.degOdd B b v := by
  have h : G.degOdd S m v = G.degOdd (A ∪ B) m v := by
    simp only [EdgeGraph.degOdd, degBool_eq_sum]
    exact (Finset.sum_subset hsub fun e _ he => by simp [hzero e he, EdgeState.isOdd]).symm
  rw [h, EdgeGraph.degOdd, G.degBool_union_disjoint hdisj]
  exact congrArg₂ (· + ·) (G.degBool_congr A (fun e he => congrArg EdgeState.isOdd (ha e he)) v)
    (G.degBool_congr B (fun e he => congrArg EdgeState.isOdd (hb e he)) v)

private lemma split_cluster (G : EdgeGraph V (FgEdge V)) {U D : Finset V} {i : V}
    (hDU : D ⊆ U) (hi : i ∈ D) {m a : CurrentConfig (FgEdge V)}
    (hzero : ∀ e ∉ inside G D ∪ inside G (U \ D), m e = .closed)
    (ha : ∀ e ∈ inside G D, m e = a e) :
    singleClusterIn G (inside G U) i m = singleClusterIn G (inside G D) i a := by
  ext v
  simp only [singleClusterIn, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | @tail w z _ hadj ih =>
      have hw : w ∈ D := cluster_subset G hi a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ih⟩)
      obtain ⟨e, _, hop, hends⟩ := hadj
      have he : e ∈ inside G D := by
        by_contra hnot
        have hR : e ∉ inside G (U \ D) := by
          intro hR
          obtain ⟨hu, hv⟩ := mem_inside.mp hR
          rcases hends with ⟨hu', _⟩ | ⟨_, hv'⟩
          · exact (Finset.mem_sdiff.mp hu).2 (hu'.symm ▸ hw)
          · exact (Finset.mem_sdiff.mp hv).2 (hv'.symm ▸ hw)
        rw [hzero e (fun h => (Finset.mem_union.mp h).elim hnot hR)] at hop
        exact Bool.false_ne_true hop
      rw [ha e he] at hop
      exact ih.tail ⟨e, he, hop, hends⟩
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hadj ih =>
      obtain ⟨e, he, hop, hends⟩ := hadj
      exact ih.tail ⟨e, inside_mono G hDU he, by rw [ha e he]; exact hop, hends⟩

private lemma split_sources (G : EdgeGraph V (FgEdge V)) {U D : Finset V} {i j : V}
    (hi : i ∈ D) (hj : j ∈ D) {m a b : CurrentConfig (FgEdge V)}
    (hm : ∀ e ∉ inside G U, m e = .closed) (ha : ∀ e ∉ inside G D, a e = .closed)
    (hb : ∀ e ∉ inside G (U \ D), b e = .closed)
    (hdeg : ∀ v, G.degOdd (inside G U) m v =
      G.degOdd (inside G D) a v + G.degOdd (inside G (U \ D)) b v) :
    hasExactSources G (inside G U) m i j ↔
      hasExactSources G (inside G D) a i j ∧ isSourceless G (inside G (U \ D)) b := by
  have h0 : ∀ v ∈ D, G.degOdd (inside G (U \ D)) b v = 0 :=
    fun _ hv => degree_outside G b (fun h => (Finset.mem_sdiff.mp h).2 hv)
  constructor
  · intro h
    refine ⟨⟨ha, fun v => ?_⟩, ⟨hb, fun v => ?_⟩⟩
    · by_cases hv : v ∈ D
      · simpa only [hdeg v, h0 v hv, add_zero] using h.2 v
      · have hvi : v ≠ i := fun h => hv (h.symm ▸ hi)
        have hvj : v ≠ j := fun h => hv (h.symm ▸ hj)
        simp [degree_outside G a hv, hvi, hvj]
    · by_cases hv : v ∈ D
      · rw [h0 v hv]
        exact Nat.not_odd_zero
      · have hvi : v ≠ i := fun h => hv (h.symm ▸ hi)
        have hvj : v ≠ j := fun h => hv (h.symm ▸ hj)
        simpa [hdeg v, degree_outside G a hv, hvi, hvj] using h.2 v
  · rintro ⟨h₁, h₂⟩
    refine ⟨hm, fun v => ?_⟩
    rw [hdeg v]
    by_cases hv : v ∈ D
    · rw [h0 v hv, add_zero]
      exact h₁.2 v
    · have hvi : v ≠ i := fun h => hv (h.symm ▸ hi)
      have hvj : v ≠ j := fun h => hv (h.symm ▸ hj)
      simp [degree_outside G a hv, h₂.2 v, hvi, hvj]

private lemma split_weight (G : EdgeGraph V (FgEdge V)) {S A B : Finset (FgEdge V)}
    (hsub : A ∪ B ⊆ S) (hdisj : Disjoint A B) {m a b : CurrentConfig (FgEdge V)}
    (hzero : ∀ e ∉ A ∪ B, m e = .closed) (ha : ∀ e ∈ A, m e = a e)
    (hb : ∀ e ∈ B, m e = b e) :
    G.currWeight S m = G.currWeight A a * G.currWeight B b := by
  have h : G.currWeight S m = G.currWeight (A ∪ B) m := by
    unfold EdgeGraph.currWeight
    exact (Finset.prod_subset hsub fun e _ he => by rw [hzero e he]; rfl).symm
  rw [h, G.currWeight_union_disjoint hdisj, G.currWeight_congr A ha, G.currWeight_congr B hb]

private noncomputable def sourcelessSum (G : EdgeGraph V (FgEdge V)) (U : Finset V) : ℝ :=
  ∑ m : CurrentConfig (FgEdge V), if isSourceless G (inside G U) m
    then (doubleEdgeGraph G).currWeight (inside G U) m else 0

private noncomputable def clusterSum (G : EdgeGraph V (FgEdge V)) (U : Finset V)
    (i j : V) (D : Finset V) : ℝ :=
  ∑ m : CurrentConfig (FgEdge V),
    if hasExactSources G (inside G U) m i j ∧ singleClusterIn G (inside G U) i m = D
    then (doubleEdgeGraph G).currWeight (inside G U) m else 0

private lemma cluster_factor (G : EdgeGraph V (FgEdge V)) {U D : Finset V} {i j : V}
    (hDU : D ⊆ U) (hi : i ∈ D) (hj : j ∈ D) :
    clusterSum G U i j D = clusterSum G D i j D * sourcelessSum G (U \ D) := by
  let S := inside G U
  let A := inside G D
  let B := inside G (U \ D)
  let G₂ := doubleEdgeGraph G
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun _ h₁ h₂ =>
    (Finset.mem_sdiff.mp (mem_inside.mp h₂).1).2 (mem_inside.mp h₁).1
  have hsub : A ∪ B ⊆ S :=
    Finset.union_subset (inside_mono G hDU) (inside_mono G Finset.sdiff_subset)
  have hsupp : clusterSum G U i j D =
      ∑ m : CurrentConfig (FgEdge V), if ∀ e ∉ A ∪ B, m e = .closed then
        (if hasExactSources G S m i j ∧ singleClusterIn G S i m = D
          then G₂.currWeight S m else 0) else 0 := by
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases h : hasExactSources G S m i j ∧ singleClusterIn G S i m = D
    · rw [ite_eq_left (cluster_support G h.1 h.2)]
    · change (if hasExactSources G S m i j ∧ singleClusterIn G S i m = D
        then G₂.currWeight S m else 0) = _
      simp only [ite_eq_right h, ite_self]
  rw [hsupp, sum_supported_union_disjoint EdgeState.closed hdisj]
  unfold clusterSum sourcelessSum
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases hs : (∀ e ∉ A, a e = .closed) ∧ (∀ e ∉ B, b e = .closed)
  · rw [ite_eq_left hs]
    let m := mergeOn A a b
    have ha : ∀ e ∈ A, m e = a e := fun e he => ite_eq_left he
    have hb : ∀ e ∈ B, m e = b e := fun e he => ite_eq_right (Finset.disjoint_right.mp hdisj he)
    have hz : ∀ e ∉ A ∪ B, m e = .closed := by
      intro e he
      have heA : e ∉ A := fun h => he (Finset.mem_union_left _ h)
      have heB : e ∉ B := fun h => he (Finset.mem_union_right _ h)
      exact (ite_eq_right heA).trans (hs.2 e heB)
    have hm : ∀ e ∉ S, m e = .closed := fun e he => hz e (mt (@hsub e) he)
    have hsrc := split_sources G hi hj hm hs.1 hs.2 (split_degree G hsub hdisj hz ha hb)
    have hcl := split_cluster G hDU hi hz ha
    have hwt := split_weight G₂ hsub hdisj hz ha hb
    change (if hasExactSources G S m i j ∧ singleClusterIn G S i m = D
      then G₂.currWeight S m else 0) = _
    rw [hsrc, hcl, hwt]
    by_cases h : isSourceless G (inside G (U \ D)) b <;>
      simp only [h, and_true, and_false, false_and, ↓reduceIte, ite_mul, zero_mul, mul_zero,
        G₂, A, B]
  · rw [ite_eq_right hs]
    split_ifs with h₁ h₂
    · exact (hs ⟨h₁.1.1, h₂.1⟩).elim
    · rw [mul_zero]
    · rw [zero_mul]
    · rw [zero_mul]

private noncomputable def pairCoefficient (F : FiniteGraph V) (i j : V) (D : Finset V) : ℝ :=
  if i ∈ D ∧ j ∈ D then Ψ_pair F i j D else 0

-- Partition by the component of i.  Its connected double-current factor is
-- 2^(|D|-1) times the two-current weight, and the leading 2 supplies the last bit.
private lemma currents_by_cluster (F : FiniteGraph V) (i j : V) (U : Finset V) (hi : i ∈ U) :
    let G := fgEdgeGraph F
    2 * (∑ m : CurrentConfig (FgEdge V), if hasExactSources G (inside G U) m i j
      then (doubleEdgeGraph G).currWeight (inside G U) m else 0) =
    ∑ D ∈ U.powerset, pairCoefficient F i j D * (2 : ℝ) ^ D.card *
      sourcelessSum G (U \ D) := by
  intro G
  have hpart : (∑ m : CurrentConfig (FgEdge V), if hasExactSources G (inside G U) m i j
      then (doubleEdgeGraph G).currWeight (inside G U) m else 0) =
      ∑ D ∈ U.powerset, clusterSum G U i j D := by
    unfold clusterSum
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases h : hasExactSources G (inside G U) m i j
    · simp only [h, true_and, ↓reduceIte, Finset.sum_ite_eq,
        Finset.mem_powerset.mpr (cluster_subset G hi m)]
    · simp [h]
  rw [hpart, Finset.mul_sum]
  refine Finset.sum_congr rfl fun D hD => ?_
  unfold pairCoefficient
  by_cases hij : i ∈ D ∧ j ∈ D
  · have hc : clusterSum G D i j D = (2 : ℝ) ^ (D.card - 1) * Ψ_pair F i j D :=
      sum_double_conn_eq_two_pow_Ψ_pair F i j D hij.1 hij.2
    have hpos : 0 < D.card := Finset.card_pos.mpr ⟨i, hij.1⟩
    have hp : (2 : ℝ) ^ D.card = (2 : ℝ) ^ (D.card - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel hpos]
    rw [ite_eq_left hij, cluster_factor G (Finset.mem_powerset.mp hD) hij.1 hij.2, hc, hp]
    ring
  · have hz : clusterSum G U i j D = 0 :=
      Finset.sum_eq_zero fun _ _ => ite_eq_right fun h => hij (cluster_sources G _ h.1 h.2)
    rw [ite_eq_right hij, hz, mul_zero, zero_mul, zero_mul]

-- For functions of disjoint sets of spins, sum their product by exchanging
-- the spins outside U between two copies of the full configuration space.
omit [LinearOrder V] in
private lemma independent_sum (U : Finset V) (a b : (V → Bool) → ℝ)
    (ha : ∀ σ τ, (∀ v ∈ U, σ v = τ v) → a σ = a τ)
    (hb : ∀ σ τ, (∀ v ∉ U, σ v = τ v) → b σ = b τ) :
    (∑ σ, a σ * b σ) =
      ((2 : ℝ) ^ (-(Fintype.card V : ℤ)) * ∑ σ, a σ) * ∑ τ, b τ := by
  let swap : (V → Bool) × (V → Bool) → (V → Bool) × (V → Bool) :=
    fun p => (mergeOn U p.1 p.2, mergeOn U p.2 p.1)
  have hswap : Function.Involutive swap := by
    intro p
    apply Prod.ext <;> funext v <;> by_cases hv : v ∈ U <;> simp [swap, mergeOn, hv]
  let e := hswap.toPerm swap
  have h (p : (V → Bool) × (V → Bool)) :
      a (e p).1 * b (e p).2 = a p.1 * b p.1 := by
    exact congrArg₂ (· * ·) (ha _ _ (fun _ hv => ite_eq_left hv))
      (hb _ _ (fun _ hv => ite_eq_right hv))
  have ht := Equiv.sum_comp e (fun p => a p.1 * b p.2)
  simp_rw [h] at ht
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, ← Finset.sum_mul_sum,
    Finset.sum_comm] at ht
  dsimp only at ht
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat] at ht
  rw [mul_assoc, ← ht, ← mul_assoc, zpow_neg_nat_mul_pow, one_mul]

private noncomputable def insideWeight (G : EdgeGraph V (FgEdge V)) (U : Finset V)
    (σ : V → Bool) : ℝ :=
  Real.exp ((doubleEdgeGraph G).hamOn (inside G U) σ)

private noncomputable def outsideWeight (G : EdgeGraph V (FgEdge V)) (U : Finset V)
    (f : (V → ℝ) → ℝ) (σ : V → Bool) : ℝ :=
  Real.exp ((doubleEdgeGraph G).hamOn (edgesOut G Finset.univ U) σ) *
    f (fun v => if v ∈ U then 0 else spin (σ v))

private lemma inside_congr (G : EdgeGraph V (FgEdge V)) (U : Finset V)
    (σ τ : V → Bool) (h : ∀ v ∈ U, σ v = τ v) :
    insideWeight G U σ = insideWeight G U τ := by
  apply congrArg Real.exp
  refine Finset.sum_congr rfl fun e he => ?_
  obtain ⟨hu, hv⟩ := mem_inside.mp he
  simp only [EdgeGraph.edgeSpin, doubleEdgeGraph, h _ hu, h _ hv]

private lemma outside_congr (G : EdgeGraph V (FgEdge V)) (U : Finset V)
    (f : (V → ℝ) → ℝ) (σ τ : V → Bool) (h : ∀ v ∉ U, σ v = τ v) :
    outsideWeight G U f σ = outsideWeight G U f τ := by
  unfold outsideWeight
  refine congrArg₂ (· * ·) (congrArg Real.exp ?_) (congrArg f ?_)
  · refine Finset.sum_congr rfl fun e he => ?_
    obtain ⟨hu, hv⟩ := (Finset.mem_filter.mp he).2
    simp only [EdgeGraph.edgeSpin, doubleEdgeGraph, h _ hu, h _ hv]
  · funext v
    by_cases hv : v ∈ U
    · simp [hv]
    · rw [h v hv]

private noncomputable def remainingSum (G : EdgeGraph V (FgEdge V)) (f : (V → ℝ) → ℝ)
    (D U : Finset V) : ℝ :=
  ∑ σ, insideWeight G (U \ D) σ * outsideWeight G U f σ

private lemma remaining_eq (G : EdgeGraph V (FgEdge V)) (f : (V → ℝ) → ℝ)
    (D U : Finset V) :
    remainingSum G f D U = sourcelessSum G (U \ D) * ∑ τ, outsideWeight G U f τ := by
  unfold remainingSum
  rw [independent_sum U _ _ (fun σ τ h =>
    inside_congr G (U \ D) σ τ (fun v hv => h v (Finset.mem_sdiff.mp hv).1))
    (outside_congr G U f)]
  exact congrArg (· * ∑ τ, outsideWeight G U f τ)
    (sum_currWeight_sourceless_eq (doubleEdgeGraph G) (inside G (U \ D))).symm

private lemma spin_sum_by_cluster (F : FiniteGraph V) (i j : V) (f : (V → ℝ) → ℝ)
    (U : Finset V) :
    let G := fgEdgeGraph F
    2 * (∑ σ, (insideWeight G U σ * (if i ∈ U ∧ j ∈ U then spin (σ i) * spin (σ j) else 0)) *
      outsideWeight G U f σ) =
      ∑ D ∈ U.powerset, pairCoefficient F i j D * (2 : ℝ) ^ D.card * remainingSum G f D U := by
  intro G
  by_cases hij : i ∈ U ∧ j ∈ U
  · simp only [ite_eq_left hij]
    have hin : ∀ σ τ : V → Bool, (∀ v ∈ U, σ v = τ v) →
        insideWeight G U σ * (spin (σ i) * spin (σ j)) =
        insideWeight G U τ * (spin (τ i) * spin (τ j)) := by
      intro σ τ h
      rw [inside_congr G U σ τ h, h i hij.1, h j hij.2]
    rw [independent_sum U _ _ hin (outside_congr G U f)]
    have hfourier : (2 : ℝ) ^ (-(Fintype.card V : ℤ)) *
        (∑ σ, insideWeight G U σ * (spin (σ i) * spin (σ j))) =
        ∑ m : CurrentConfig (FgEdge V), if hasExactSources G (inside G U) m i j
          then (doubleEdgeGraph G).currWeight (inside G U) m else 0 :=
      (sum_currWeight_exactSources_eq (doubleEdgeGraph G) (inside G U) i j).symm
    rw [hfourier, ← mul_assoc, currents_by_cluster F i j U hij.1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun D _ => ?_
    rw [remaining_eq, mul_assoc (pairCoefficient F i j D * _)]
  · simp only [ite_eq_right hij, mul_zero, zero_mul, Finset.sum_const_zero]
    symm
    refine Finset.sum_eq_zero fun D hD => ?_
    have hsub := Finset.mem_powerset.mp hD
    have h : ¬ (i ∈ D ∧ j ∈ D) := fun h => hij ⟨hsub h.1, hsub h.2⟩
    simp [pairCoefficient, h]

-- Parametrize a pair of configurations by its disagreement set and first spin.
private def flipOn (U : Finset V) (σ : V → Bool) (v : V) : Bool :=
  if v ∈ U then !σ v else σ v

private def disagreement : ((V → Bool) × (V → Bool)) ≃ (Finset V × (V → Bool)) where
  toFun p := (Finset.univ.filter fun v => p.1 v ≠ p.2 v, p.1)
  invFun q := (q.2, flipOn q.1 q.2)
  left_inv p := Prod.ext rfl (funext fun v => by
    simp only [flipOn, Finset.mem_filter, Finset.mem_univ, true_and]
    cases p.1 v <;> cases p.2 v <;> decide)
  right_inv q := Prod.ext (by
    ext v
    by_cases hv : v ∈ q.1 <;> simp [flipOn, hv]) rfl

omit [LinearOrder V] in
private lemma sum_disagreement (g : (V → Bool) × (V → Bool) → ℝ) :
    (∑ p, g p) = ∑ U : Finset V, ∑ σ, g (σ, flipOn U σ) := by
  rw [← Equiv.sum_comp disagreement.symm g, Fintype.sum_prod_type]
  rfl

omit [Fintype V] [LinearOrder V] in
private lemma spin_mean (U : Finset V) (σ : V → Bool) (v : V) :
    (spin (σ v) + spin (flipOn U σ v)) / 2 = if v ∈ U then 0 else spin (σ v) := by
  by_cases hv : v ∈ U <;> simp [flipOn, hv, spin_not]

omit [Fintype V] [LinearOrder V] in
private lemma spin_difference (U : Finset V) (σ : V → Bool) (i j : V) :
    ((spin (σ i) - spin (flipOn U σ i)) / 2) * ((spin (σ j) - spin (flipOn U σ j)) / 2) =
      if i ∈ U ∧ j ∈ U then spin (σ i) * spin (σ j) else 0 := by
  by_cases hi : i ∈ U <;> by_cases hj : j ∈ U <;> simp [flipOn, hi, hj, spin_not]

-- Couplings across the disagreement cut cancel. All others double.
private lemma flip_weight (G : EdgeGraph V (FgEdge V)) (S : Finset (FgEdge V))
    (U : Finset V) (σ : V → Bool) :
    Real.exp (G.hamOn S σ) * Real.exp (G.hamOn S (flipOn U σ)) =
    Real.exp ((doubleEdgeGraph G).hamOn (edgesIn G S U) σ) *
      Real.exp ((doubleEdgeGraph G).hamOn (edgesOut G S U) σ) := by
  rw [← Real.exp_add, ← Real.exp_add]
  apply congrArg Real.exp
  unfold EdgeGraph.hamOn edgesIn edgesOut
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hu : G.u e ∈ U <;> by_cases hv : G.v e ∈ U <;>
    simp [EdgeGraph.edgeSpin, flipOn, doubleEdgeGraph, hu, hv, spin_not] <;> ring

private lemma delete_flip_weight (F : FiniteGraph V) (D U : Finset V) (σ : V → Bool) :
    let G := fgEdgeGraph F
    weight (F.deleteVertices D).J 0 σ * weight (F.deleteVertices D).J 0 (flipOn U σ) =
      insideWeight G ((D ∪ U) \ D) σ *
        Real.exp ((doubleEdgeGraph G).hamOn (edgesOut G Finset.univ (D ∪ U)) σ) := by
  intro G
  have h₁ : edgesIn G (edgesOut G Finset.univ D) U = inside G ((D ∪ U) \ D) := by
    ext e
    simp only [edgesIn, edgesOut, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_sdiff, Finset.mem_union]
    tauto
  have h₂ : edgesOut G (edgesOut G Finset.univ D) U = edgesOut G Finset.univ (D ∪ U) := by
    ext e
    simp only [edgesOut, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    tauto
  rw [fgEdgeGraph_weight_deleteVertices_eq, fgEdgeGraph_weight_deleteVertices_eq,
    flip_weight, h₁, h₂]
  rfl

-- There are 2^|D| choices for W ∩ D at fixed U = D ∪ W.
omit [LinearOrder V] in
private lemma sum_union_fibers (D : Finset V) (g : Finset V → ℝ) :
    (∑ W : Finset V, g (D ∪ W)) =
      ∑ U : Finset V with D ⊆ U, (2 : ℝ) ^ D.card * g U := by
  have hmap : ∀ W ∈ (Finset.univ : Finset (Finset V)),
      D ∪ W ∈ Finset.univ.filter (fun U => D ⊆ U) :=
    fun _ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left⟩
  rw [← Finset.sum_fiberwise_of_maps_to' (g := fun W => D ∪ W) hmap g]
  refine Finset.sum_congr rfl fun U hU => ?_
  have hDU := (Finset.mem_filter.mp hU).2
  calc
    _ = ∑ _K ∈ D.powerset, g U := by
      refine Finset.sum_bij' (fun W _ => W ∩ D) (fun K _ => K ∪ (U \ D))
        (fun _ _ => Finset.mem_powerset.mpr Finset.inter_subset_right) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro K hK
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [← Finset.union_assoc, Finset.union_eq_left.mpr (Finset.mem_powerset.mp hK),
          Finset.union_sdiff_of_subset hDU]
      · intro W hW
        have h := (Finset.mem_filter.mp hW).2
        rw [← h]
        ext v
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        tauto
      · intro K hK
        ext v
        have h : v ∈ K → v ∈ D := fun hv => Finset.mem_powerset.mp hK hv
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        tauto
    _ = _ := by
      rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

private noncomputable def deletedSum (F : FiniteGraph V) (f : (V → ℝ) → ℝ) (D : Finset V) : ℝ :=
  ∑ p : (V → Bool) × (V → Bool),
    weight (F.deleteVertices D).J 0 p.1 * weight (F.deleteVertices D).J 0 p.2 *
      f (fun v => if v ∈ D then 0 else (spin (p.1 v) + spin (p.2 v)) / 2)

private lemma deleted_eq (F : FiniteGraph V) (f : (V → ℝ) → ℝ) (D : Finset V) :
    deletedSum F f D =
      ∑ U : Finset V with D ⊆ U, (2 : ℝ) ^ D.card * remainingSum (fgEdgeGraph F) f D U := by
  rw [← sum_union_fibers D (remainingSum (fgEdgeGraph F) f D)]
  unfold deletedSum
  rw [sum_disagreement]
  refine Finset.sum_congr rfl fun U _ => Finset.sum_congr rfl fun σ _ => ?_
  dsimp only
  rw [delete_flip_weight, mul_assoc]
  unfold outsideWeight
  have hf : (fun v => if v ∈ D then 0 else (spin (σ v) + spin (flipOn U σ v)) / 2) =
      (fun v => if v ∈ D ∪ U then 0 else spin (σ v)) := by
    funext v
    by_cases hv : v ∈ D <;> simp [hv, spin_mean]
  rw [hf]

private lemma numerator_eq (F : FiniteGraph V) (i j : V) (f : (V → ℝ) → ℝ) :
    2 * (∑ p : (V → Bool) × (V → Bool),
      weight F.J 0 p.1 * weight F.J 0 p.2 *
        (((spin (p.1 i) - spin (p.2 i)) / 2) * ((spin (p.1 j) - spin (p.2 j)) / 2) *
          f (fun v => (spin (p.1 v) + spin (p.2 v)) / 2))) =
      ∑ D : Finset V, pairCoefficient F i j D * deletedSum F f D := by
  rw [sum_disagreement, Finset.mul_sum]
  calc
    _ = ∑ U : Finset V, ∑ D ∈ U.powerset, pairCoefficient F i j D * (2 : ℝ) ^ D.card *
          remainingSum (fgEdgeGraph F) f D U := by
      refine Finset.sum_congr rfl fun U _ => ?_
      rw [← spin_sum_by_cluster F i j f U]
      apply congrArg (2 * ·)
      refine Finset.sum_congr rfl fun σ _ => ?_
      dsimp only
      rw [fgEdgeGraph_weight_eq, fgEdgeGraph_weight_eq, flip_weight, spin_difference]
      simp only [spin_mean, insideWeight, outsideWeight, inside]
      ring
    _ = _ := by
      rw [Finset.sum_comm' (t' := Finset.univ)
        (s' := fun D => Finset.univ.filter (fun U : Finset V => D ⊆ U)) (by simp)]
      refine Finset.sum_congr rfl fun D _ => ?_
      rw [deleted_eq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun U _ => mul_assoc _ _ _

end TwoCopy

open TwoCopy in
/-- Two-copy switching (A.5) for the canonical component weights. -/
lemma compWeightEdge_switching_two_copy (F : FiniteGraph V) (i j : V) (f : (V → ℝ) → ℝ) :
    let avg (J : V → V → ℝ) (g : (V → Bool) × (V → Bool) → ℝ) : ℝ :=
      (∑ p : (V → Bool) × (V → Bool),
        weight J (fun _ => 0) p.1 * weight J (fun _ => 0) p.2 * g p) /
        (partitionFn J (fun _ => 0) * partitionFn J (fun _ => 0))
    2 * avg F.J (fun p =>
      ((spin (p.1 i) - spin (p.2 i)) / 2) * ((spin (p.1 j) - spin (p.2 j)) / 2) *
        f (fun v => (spin (p.1 v) + spin (p.2 v)) / 2)) =
      ∑ D : Finset V, compWeightEdge F i j D *
        avg (F.deleteVertices D).J (fun p =>
          f (fun v => if v ∈ D then 0 else (spin (p.1 v) + spin (p.2 v)) / 2)) := by
  intro avg
  dsimp only [avg]
  rw [show (fun _ : V => (0 : ℝ)) = 0 from rfl, ← mul_div_assoc, numerator_eq F i j f, Finset.sum_div]
  refine Finset.sum_congr rfl fun D _ => ?_
  change pairCoefficient F i j D * deletedSum F f D /
      (partitionFn F.J 0 * partitionFn F.J 0) =
    compWeightEdge F i j D *
      (deletedSum F f D /
        (partitionFn (F.deleteVertices D).J 0 * partitionFn (F.deleteVertices D).J 0))
  rw [compWeightEdge_eq_Ψ_pair]
  unfold pairCoefficient
  by_cases hij : i ∈ D ∧ j ∈ D
  · rw [ite_eq_left hij, ite_eq_left hij]
    have hF := (partitionFn_pos F.J 0).ne'
    have hD := (partitionFn_pos (F.deleteVertices D).J 0).ne'
    have h₂ : (2 : ℝ) ^ (-(Fintype.card V : ℤ)) ≠ 0 := by positivity
    field_simp
  · simp [hij]

end TwoCurrentModel
end IsingOrderedGap.AppAB6
