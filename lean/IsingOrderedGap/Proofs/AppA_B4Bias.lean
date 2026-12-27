-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B4Components

@[expose] public section

open scoped Classical

namespace IsingOrderedGap.AppAB4

open Finset IsingOrderedGap.RandomCurrentMeet IsingOrderedGap.AppAB6
  IsingOrderedGap.AppBB3Collapsed

/-!
Two vacuum currents between disjoint sets. Expose the union of the components
meeting Y on the event that they avoid X. Collapsing X leaves the exposed weight
unchanged and can only decrease the ratio of exterior to total partition functions.
-/

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The full zero-field weight with X fixed to plus and Y fixed to b. -/
noncomputable def twoPinWeight (F : FiniteGraph V) (X Y : Finset V) (b : Bool) : ℝ :=
  ∑ σ : V → Bool, if (∀ x ∈ X, σ x = true) ∧ (∀ y ∈ Y, σ y = b)
    then weight F.J 0 σ else 0

section EdgeComparison

variable {E : Type} [Fintype E] [DecidableEq E] (G : EdgeGraph V E)

-- Average the fixed-boundary partition function over the boundary spins.
private lemma partFn_free_avg (S : Finset E) (I : Finset V) :
    G.partFnOn S univ (fun _ => true) =
      (2 : ℝ) ^ (-(I.card : ℤ)) * ∑ σ : V → Bool, G.partFnOn S I σ := by
  have h := sum_mul_avg_on I (fun _ => 1) (fun σ => Real.exp (G.hamOn S σ))
    (fun _ _ _ => rfl)
  simp only [one_mul] at h
  refine Eq.trans ?_ h
  unfold EdgeGraph.partFnOn
  exact Fintype.sum_equiv
    ((Equiv.subtypeUnivEquiv (Finset.mem_univ : ∀ x : V, x ∈ (univ : Finset V))).arrowCongr
      (Equiv.refl Bool)) _ _ fun τ => by
        congr 2
        funext x
        simp [Equiv.arrowCongr, Equiv.subtypeUnivEquiv]

private lemma partFn_ratio_le_free (S : Finset E) (I : Finset V) :
    G.partFnOn S I (fun _ => true) / G.partFnOn univ I (fun _ => true) ≤
    G.partFnOn S univ (fun _ => true) / G.partFnOn univ univ (fun _ => true) := by
  rw [partFn_free_avg G S I, partFn_free_avg G univ I,
    mul_div_mul_left _ _ (zpow_pos (by norm_num : (0 : ℝ) < 2) _).ne']
  rw [le_div_iff₀ (Finset.sum_pos (fun σ _ => G.partFnOn_pos univ I σ) univ_nonempty),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun σ _ => ?_
  have h := G.partFnOn_ratio_ge_plus univ (univ \ S) sdiff_subset I σ
  rw [Finset.sdiff_sdiff_eq_self (subset_univ _)] at h
  exact (le_div_iff₀ (G.partFnOn_pos univ I σ)).mp h

-- Edges inside the pinned set contribute the same factor for either sign.
private lemma partFn_split_pin {X D I : Finset V} (hD : D ⊆ univ \ X)
    (hI : I ⊆ univ \ X) (σ : V → Bool) (b : Bool) (hσ : ∀ x ∈ X, σ x = b) :
    G.partFnOn (edgesOut G univ D) I σ =
      Real.exp (∑ e ∈ edgesIn G univ X, G.K e) *
        G.partFnOn (edgesOut G (G.interiorEdges univ X) D) I σ := by
  have hsub : edgesIn G univ X ⊆ edgesOut G univ D := by
    intro e he
    obtain ⟨hu, hv⟩ := (mem_filter.mp he).2
    exact mem_filter.mpr ⟨mem_univ _, fun h => (mem_sdiff.mp (hD h)).2 hu,
      fun h => (mem_sdiff.mp (hD h)).2 hv⟩
  have hrest : edgesOut G univ D \ edgesIn G univ X =
      edgesOut G (G.interiorEdges univ X) D := by
    ext e
    simp only [edgesOut, edgesIn, EdgeGraph.interiorEdges, mem_sdiff, mem_filter, mem_univ,
      true_and]
    tauto
  unfold EdgeGraph.partFnOn
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← Real.exp_add]
  congr 1
  let ρ := fun x => if hx : x ∈ I then τ ⟨x, hx⟩ else σ x
  have hρ (x : V) (hx : x ∈ X) : ρ x = b := by
    have hn : x ∉ I := fun h => (mem_sdiff.mp (hI h)).2 hx
    simp [ρ, hn, hσ x hx]
  have hin : G.hamOn (edgesIn G univ X) ρ = ∑ e ∈ edgesIn G univ X, G.K e := by
    refine Finset.sum_congr rfl fun e he => ?_
    obtain ⟨hu, hv⟩ := (mem_filter.mp he).2
    rw [EdgeGraph.edgeSpin, hρ _ hu, hρ _ hv]
    cases b <;> simp [spin]
  rw [← hin, ← hrest, add_comm]
  exact (Finset.sum_sdiff hsub).symm

private lemma edgesOut_empty (S : Finset E) : edgesOut G S ∅ = S := by
  simp [edgesOut]

private lemma partFn_pin {X I : Finset V} (hI : I ⊆ univ \ X)
    (σ : V → Bool) (b : Bool) (hσ : ∀ x ∈ X, σ x = b) :
    G.partFnOn univ I σ = Real.exp (∑ e ∈ edgesIn G univ X, G.K e) *
      G.partFnOn (G.interiorEdges univ X) I σ := by
  simpa only [edgesOut_empty] using partFn_split_pin G (empty_subset _) hI σ b hσ

private lemma exterior_ratio_le_free {X D : Finset V} (hD : D ⊆ univ \ X) :
    let S := G.interiorEdges univ X
    Z_local G univ X (edgesOut G S D) (fun _ => true) / Z_local G univ X S (fun _ => true) ≤
    Z_local G univ ∅ (edgesOut G univ D) (fun _ => true) / Z_local G univ ∅ univ (fun _ => true) := by
  intro S
  unfold Z_local
  rw [sdiff_empty, mul_div_mul_left _ _ (zpow_pos (by norm_num : (0 : ℝ) < 2) _).ne',
    mul_div_mul_left _ _ (zpow_pos (by norm_num : (0 : ℝ) < 2) _).ne']
  have h := partFn_ratio_le_free G (edgesOut G univ D) (univ \ X)
  rw [partFn_split_pin G hD (Subset.refl _) _ true (fun _ _ => rfl),
    partFn_pin G (Subset.refl (univ \ X)) _ true (fun _ _ => rfl),
    mul_div_mul_left _ _ (Real.exp_pos _).ne'] at h
  exact h

-- Use the same sum for the free graph (L empty) and for the graph with L collapsed.
private noncomputable def pairMass (S : Finset E) (L : Finset V)
    (Q : CurrentConfig E → CurrentConfig E → Prop) : ℝ :=
  ∑ n : CurrentConfig E, ∑ m : CurrentConfig E,
    if validCurr G S (univ \ L) n ∧ validCurr G S (univ \ L) m ∧ Q n m
    then G.currWeight S n * G.currWeight S m else 0

private lemma extSign_plus (I : Finset V) (S : Finset E) (n : CurrentConfig E) :
    extSign G I S n (fun _ => true) = 1 :=
  Finset.prod_eq_one fun _ _ => by simp [spin]

private lemma pairMass_total (S : Finset E) (L : Finset V) :
    pairMass G S L (fun _ _ => True) = Z_local G univ L S (fun _ => true) ^ 2 := by
  unfold pairMass Z_local
  rw [G.partFnOn_eq_sum_curr, sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
  simp only [extSign_plus, and_true, mul_one]
  by_cases hn : validCurr G S (univ \ L) n <;>
    by_cases hm : validCurr G S (univ \ L) m <;> simp [hn, hm]

private lemma pairMass_compl (S : Finset E) (L : Finset V)
    (Q : CurrentConfig E → CurrentConfig E → Prop) :
    pairMass G S L Q + pairMass G S L (fun n m => ¬ Q n m) =
      Z_local G univ L S (fun _ => true) ^ 2 := by
  rw [← pairMass_total]
  unfold pairMass
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases h : Q n m <;> simp [h]

-- The merged currents have no open edge across the cut of D. Thus avoiding X
-- can be read off from D alone, even when Y meets several components.
private lemma merge_avoid_iff {S : Finset E} {X Y D : Finset V} (hYD : Y ⊆ D)
    (a b c d : CurrentConfig E)
    (hc : ∀ e ∉ edgesOut G S D, c e = .closed)
    (hd : ∀ e ∉ edgesOut G S D, d e = .closed)
    (hD : ∀ x : V, (∃ y ∈ Y, G.connectedIn (edgesIn G S D) a b y x) ↔ x ∈ D) :
    ¬ G.setsConnectedIn S (mergeOn (edgesIn G S D) a c) (mergeOn (edgesIn G S D) b d) Y X ↔
      D ⊆ univ \ X := by
  let n := mergeOn (edgesIn G S D) a c
  let m := mergeOn (edgesIn G S D) b d
  have hcut (e : E) (_ : e ∈ S) (he : e ∉ edgesIn G S D ∪ edgesOut G S D) :
      n e = .closed ∧ m e = .closed := by
    rw [mem_union, not_or] at he
    simp [n, m, mergeOn, he.1, hc e he.2, hd e he.2]
  constructor
  · intro h x hx
    refine mem_sdiff.mpr ⟨mem_univ _, fun hxX => ?_⟩
    obtain ⟨y, hy, hyx⟩ := (hD x).mpr hx
    have heq := connectedIn_congr G (edgesIn G S D) (n₁ := a) (n₂ := b) (m₁ := n) (m₂ := m)
      (fun e he => by simp [n, mergeOn, he]) (fun e he => by simp [m, mergeOn, he]) y x
    exact h ⟨y, hy, x, hxX, connectedIn_mono G (filter_subset _ _) n m (heq.mp hyx)⟩
  · rintro h ⟨y, hy, x, hx, hyx⟩
    have hxD := ((connectedIn_stays_of_no_cut G S D hcut).1 y (hYD hy) x).mp hyx
    exact (mem_sdiff.mp (h hxD.1)).2 hx

private lemma cluster_weight_eq {L D : Finset V} (hD : D ⊆ univ \ L) (Y : Finset V) :
    Ψ_cluster G (G.interiorEdges univ L) Y D = Ψ_cluster G univ Y D := by
  have heq : edgesIn G (G.interiorEdges univ L) D = edgesIn G univ D := by
    ext e
    simp only [edgesIn, EdgeGraph.interiorEdges, mem_filter, mem_univ, true_and]
    exact ⟨And.right, fun h => ⟨Or.inl (mem_sdiff.mp (hD h.1)).2, h⟩⟩
  unfold Ψ_cluster
  rw [heq]

private lemma pairMass_avoid {X Y L : Finset V} (hL : L ⊆ X) (hY : Y ⊆ univ \ X) :
    let S := G.interiorEdges univ L
    pairMass G S L (fun n m => ¬ G.setsConnectedIn S n m Y X) =
      ∑ D ∈ (univ \ X).powerset.filter (fun D => Y ⊆ D),
        Ψ_cluster G univ Y D * Z_local G univ L (edgesOut G S D) (fun _ => true) ^ 2 := by
  intro S
  have hsub : univ \ X ⊆ univ \ L := fun _ hx =>
    mem_sdiff.mpr ⟨mem_univ _, fun hl => (mem_sdiff.mp hx).2 (hL hl)⟩
  have hcl := cluster_decomp_not_connected G (Finset.Subset.refl S) (hY.trans hsub)
    (fun _ => true) (fun _ => true) (fun n m => ¬ G.setsConnectedIn S n m Y X)
    (fun D _ _ => D ⊆ univ \ X)
    (fun _ _ hYD a b c d _ _ hc hd hD => merge_avoid_iff G hYD a b c d hc hd hD)
  have havoid (n m : CurrentConfig E) :
      (¬ G.setsConnectedIn S n m Y L ∧ ¬ G.setsConnectedIn S n m Y X) ↔
        ¬ G.setsConnectedIn S n m Y X := by
    refine ⟨And.right, fun h => ⟨?_, h⟩⟩
    rintro ⟨y, hy, x, hx, hyx⟩
    exact h ⟨y, hy, x, hL hx, hyx⟩
  simp only [havoid, extSign_plus, mul_one] at hcl
  refine Eq.trans ?_ (hcl.trans ?_)
  · unfold pairMass
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
    split_ifs <;> rfl
  have hf : (univ \ X).powerset.filter (fun D => Y ⊆ D) =
      ((univ \ L).powerset.filter (fun D => Y ⊆ D)).filter (fun D => D ⊆ univ \ X) := by
    ext D
    simp only [mem_filter, mem_powerset]
    exact ⟨fun h => ⟨⟨h.1.trans hsub, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
  conv_rhs => rw [hf, Finset.sum_filter]
  refine Finset.sum_congr rfl fun D _ => ?_
  by_cases h : D ⊆ univ \ X
  · rw [ite_eq_left h, ← pairMass_total, ← cluster_weight_eq G (h.trans hsub) Y]
    simp only [pairMass, h, and_true, S]
  · simp [h]

private lemma pairMass_connect_ratio {X Y L : Finset V} (hL : L ⊆ X) (hY : Y ⊆ univ \ X) :
    let S := G.interiorEdges univ L
    let Z := Z_local G univ L S (fun _ => true)
    pairMass G S L (fun n m => G.setsConnectedIn S n m Y X) / Z ^ 2 =
      1 - ∑ D ∈ (univ \ X).powerset.filter (fun D => Y ⊆ D),
        Ψ_cluster G univ Y D * (Z_local G univ L (edgesOut G S D) (fun _ => true) / Z) ^ 2 := by
  intro S Z
  have h := pairMass_compl G S L (fun n m => G.setsConnectedIn S n m Y X)
  rw [pairMass_avoid G hL hY] at h
  have hZ : Z ^ 2 ≠ 0 := (sq_pos_of_pos (Z_local_pos G univ L S _)).ne'
  rw [eq_sub_of_add_eq h, sub_div, div_self hZ, Finset.sum_div]
  simp only [div_pow, mul_div_assoc, S]

private lemma free_mass (X Y : Finset V) :
    G.twoCurrentEventWeight ∅ (fun n m => G.setsConnectedIn univ n m X Y) =
      pairMass G univ ∅ (fun n m => G.setsConnectedIn univ n m Y X) := by
  have hvalid (n : CurrentConfig E) :
      validCurr G univ (univ \ ∅) n ↔ G.hasSources univ n ∅ := by
    simp [validCurr, EdgeGraph.hasSources, EdgeGraph.degOdd, EdgeGraph.degBool]
  have hsymm (n m : CurrentConfig E) :
      G.setsConnectedIn univ n m Y X ↔ G.setsConnectedIn univ n m X Y := by
    constructor <;> rintro ⟨a, ha, b, hb, hab⟩ <;>
      exact ⟨b, hb, a, ha, G.connectedIn_symm univ n m hab⟩
  unfold EdgeGraph.twoCurrentEventWeight pairMass
  simp only [hvalid, hsymm]

private lemma free_connect_le_collapsed {X Y : Finset V} (hY : Y ⊆ univ \ X) :
    G.twoCurrentEventWeight ∅ (fun n m => G.setsConnectedIn univ n m X Y) /
      Z_local G univ ∅ univ (fun _ => true) ^ 2 ≤ G.collapsedConnectProb univ X Y := by
  have hS : G.interiorEdges univ ∅ = univ := by ext e; simp [EdgeGraph.interiorEdges]
  have hfree := pairMass_connect_ratio G (empty_subset X) hY
  dsimp only at hfree
  rw [hS] at hfree
  have hcol : G.collapsedConnectProb univ X Y =
      pairMass G (G.interiorEdges univ X) X
        (fun n m => G.setsConnectedIn (G.interiorEdges univ X) n m Y X) /
        Z_local G univ X (G.interiorEdges univ X) (fun _ => true) ^ 2 := by
    rw [collapsedConnectProb_eq]
    simp only [M_local, pairMass, extSign_plus, mul_one]
  rw [free_mass, hfree, hcol, pairMass_connect_ratio G (Finset.Subset.refl X) hY]
  refine sub_le_sub_left (Finset.sum_le_sum fun D hD => ?_) 1
  have hDX := mem_powerset.mp (mem_filter.mp hD).1
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (div_nonneg (Z_local_pos G _ _ _ _).le (Z_local_pos G _ _ _ _).le)
      (exterior_ratio_le_free G hDX) 2)
    (Ψ_cluster_nonneg G univ Y D)

end EdgeComparison

-- For b = false the switching estimate fixes X to minus and Y to plus.
-- Flip the entire spin configuration to put the plus pin on X.
private lemma twoPinWeight_eq [LinearOrder V] (F : FiniteGraph V) {X Y : Finset V}
    (hXY : Disjoint X Y) (b : Bool) :
    let G := fgEdgeGraph F
    twoPinWeight F X Y b = Real.exp (∑ e ∈ edgesIn G univ X, G.K e) *
      G.partFnOn (G.interiorEdges univ X) ((univ \ X) \ Y)
        (fun x => if x ∈ Y then true else b) := by
  intro G
  let I := (univ \ X) \ Y
  let η := fun x => if x ∈ Y then true else b
  have hη (x : V) (hx : x ∈ X) : η x = b :=
    ite_eq_right (Finset.disjoint_left.mp hXY hx)
  rw [← partFn_pin G (show I ⊆ univ \ X from sdiff_subset) η b hη]
  let ext := fun (τ : I → Bool) x => if h : x ∈ I then τ ⟨x, h⟩ else η x
  let orient := fun a : Bool => b == a
  have hinv : Function.Involutive orient := by
    intro a
    cases b <;> cases a <;> rfl
  have hb : orient b = true := by simp [orient]
  have ht : orient true = b := by simp [orient]
  let lift := fun (τ : I → Bool) x => orient (ext τ x)
  have hxpin (τ : I → Bool) (x : V) (hx : x ∈ X) : lift τ x = true := by
    have hn : x ∉ I := fun h => (mem_sdiff.mp (mem_sdiff.mp h).1).2 hx
    simp only [lift, ext, dite_eq_right hn, hη x hx, hb]
  have hypin (τ : I → Bool) (y : V) (hy : y ∈ Y) : lift τ y = b := by
    have hn : y ∉ I := fun h => (mem_sdiff.mp h).2 hy
    simp only [lift, ext, dite_eq_right hn, η, ite_eq_left hy, ht]
  unfold twoPinWeight EdgeGraph.partFnOn
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun τ _ => lift τ)
    (fun τ _ => mem_filter.mpr ⟨mem_univ _, hxpin τ, hypin τ⟩) ?_ ?_ ?_
  · intro τ _ τ' _ he
    funext x
    have h := hinv.injective (show orient (ext τ x) = orient (ext τ' x) from congrFun he x)
    simpa only [ext, dite_eq_left x.property] using h
  · intro σ hσ
    obtain ⟨hX, hY⟩ := (mem_filter.mp hσ).2
    let τ : I → Bool := fun x => orient (σ x)
    refine ⟨τ, mem_univ _, funext fun x => ?_⟩
    by_cases hx : x ∈ I
    · simp only [lift, ext, dite_eq_left hx, τ, hinv (σ x)]
    by_cases hy : x ∈ Y
    · exact (hypin τ x hy).trans (hY x hy).symm
    have h : x ∈ X := by
      by_contra hn
      exact hx (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hn⟩, hy⟩)
    exact (hxpin τ x h).trans (hX x h).symm
  · intro τ _
    rw [fgEdgeGraph_weight_eq]
    change Real.exp (G.hamOn univ (ext τ)) = Real.exp (G.hamOn univ (lift τ))
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    have hspin (a c : Bool) : spin a * spin c = spin (orient a) * spin (orient c) := by
      cases b <;> cases a <;> cases c <;> norm_num [orient, spin]
    exact congrArg (G.K e * ·) (hspin _ _)

private lemma collapsed_le_sq_bias [LinearOrder V] (F : FiniteGraph V) {X Y : Finset V}
    (hXY : Disjoint X Y) :
    (fgEdgeGraph F).collapsedConnectProb univ X Y ≤
      ((twoPinWeight F X Y true - twoPinWeight F X Y false) /
        (twoPinWeight F X Y true + twoPinWeight F X Y false)) ^ 2 := by
  have hY : Y ⊆ univ \ X := fun _ hy =>
    mem_sdiff.mpr ⟨mem_univ _, Finset.disjoint_left.mp hXY.symm hy⟩
  rw [twoPinWeight_eq F hXY true, twoPinWeight_eq F hXY false,
    ← mul_sub, ← mul_add, mul_div_mul_left _ _ (Real.exp_pos _).ne']
  simpa only [ite_self] using
    edgeGraph_collapsedConnectProb_le_sq_bias (fgEdgeGraph F) (subset_univ X) hY

/-- The probability that the union of two independent vacuum currents connects
X to Y is bounded by the squared bias of the two constant pin assignments. -/
theorem twoVacuum_connect_le_sq_bias [LinearOrder V] (F : FiniteGraph V) (X Y : Finset V)
    (hXY : Disjoint X Y) :
    (fgEdgeGraph F).twoCurrentEventWeight ∅
        (fun n m => (fgEdgeGraph F).setsConnectedIn univ n m X Y) / currentZ F ^ 2 ≤
      ((twoPinWeight F X Y true - twoPinWeight F X Y false) /
        (twoPinWeight F X Y true + twoPinWeight F X Y false)) ^ 2 := by
  have hY : Y ⊆ univ \ X := fun _ hy =>
    mem_sdiff.mpr ⟨mem_univ _, Finset.disjoint_left.mp hXY.symm hy⟩
  have hZ : Z_local (fgEdgeGraph F) univ ∅ univ (fun _ => true) = currentZ F := by
    unfold Z_local currentZ partitionFn
    rw [sdiff_empty, card_univ, AppBFull.partFnOn_univ_eq]
    congr 1
    exact Finset.sum_congr rfl fun σ _ => (fgEdgeGraph_weight_eq F σ).symm
  rw [← hZ]
  exact (free_connect_le_collapsed (fgEdgeGraph F) hY).trans (collapsed_le_sq_bias F hXY)

end IsingOrderedGap.AppAB4
