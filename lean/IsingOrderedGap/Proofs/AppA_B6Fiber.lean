-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B6CurrentDefs

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators Classical

namespace IsingOrderedGap.AppAB6

open IsingOrderedGap.AppAFull
open IsingOrderedGap.RandomCurrentMeet
open IsingOrderedGap.AppBB3Collapsed

section TwoCurrentModel

variable {V : Type} [Fintype V] [DecidableEq V] [LinearOrder V]

lemma doubleEdgeGraph_currWeight_eq_fiber (G : EdgeGraph V (FgEdge V)) (S : Finset (FgEdge V))
    (m : CurrentConfig (FgEdge V)) (hm : ∀ e ∉ S, m e = .closed) :
    (doubleEdgeGraph G).currWeight S m =
      (∏ e ∈ S, (m e).combinedWeight (G.K e)) *
      (∑ b₁ : FgEdge V → Bool, if ∀ e : FgEdge V, m e = .closed → b₁ e = false then (1 : ℝ) else 0) := by
  have hcount : (∑ b₁ : FgEdge V → Bool, if ∀ e : FgEdge V, m e = .closed → b₁ e = false then (1 : ℝ) else 0) =
      ∏ e ∈ S, (if m e = .closed then (1 : ℝ) else 2) := by
    have hfull : (∑ b₁ : FgEdge V → Bool, if ∀ e : FgEdge V, m e = .closed → b₁ e = false then (1 : ℝ) else 0) =
        ∏ e : FgEdge V, ∑ b : Bool, if m e = .closed → b = false then (1 : ℝ) else 0 := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun b₁ _ => ?_
      by_cases h : ∀ e : FgEdge V, m e = .closed → b₁ e = false
      · rw [ite_eq_left h]
        exact (Finset.prod_eq_one fun e _ => ite_eq_left (h e)).symm
      · rw [ite_eq_right h]
        push Not at h; obtain ⟨e₀, he₀, hb₀⟩ := h
        exact (Finset.prod_eq_zero (Finset.mem_univ e₀) (by simp [he₀, hb₀])).symm
    rw [hfull]
    have hsplit : (∏ e : FgEdge V, ∑ b : Bool, if m e = .closed → b = false then (1 : ℝ) else 0) =
        ∏ e ∈ S, ∑ b : Bool, if m e = .closed → b = false then (1 : ℝ) else 0 := by
      rw [← Finset.prod_subset (Finset.subset_univ S)]
      intro e _ heS
      rw [hm e heS, Fintype.sum_bool]; simp
    rw [hsplit]
    refine Finset.prod_congr rfl fun e _ => ?_
    rw [Fintype.sum_bool]; cases m e <;> norm_num
  rw [hcount, ← Finset.prod_mul_distrib]
  unfold EdgeGraph.currWeight doubleEdgeGraph
  refine Finset.prod_congr rfl fun e _ => ?_
  cases m e with
  | closed => simp [EdgeState.weight, EdgeState.combinedWeight]
  | openEven =>
    simp only [EdgeState.weight, EdgeState.combinedWeight, reduceCtorEq, ↓reduceIte]
    rw [Real.cosh_two_mul]; nlinarith [Real.cosh_sq_sub_sinh_sq (G.K e)]
  | openOdd =>
    simp only [EdgeState.weight, EdgeState.combinedWeight, reduceCtorEq, ↓reduceIte]
    rw [Real.sinh_two_mul]; ring

lemma singleOpenAdj_combine_iff (G : EdgeGraph V (FgEdge V)) (S : Finset (FgEdge V))
    (n₁ n₂ : CurrentConfig (FgEdge V)) (u v : V) :
    G.singleOpenAdj S (fun e => EdgeState.combine (n₁ e) (n₂ e)) u v ↔ G.openAdj S n₁ n₂ u v := by
  unfold EdgeGraph.singleOpenAdj EdgeGraph.openAdj
  refine exists_congr fun e => and_congr_right fun _ => and_congr_left fun _ => ?_
  rw [EdgeState.combine_isOpen]; simp

lemma singleClusterIn_combine_eq (G : EdgeGraph V (FgEdge V)) (S : Finset (FgEdge V))
    (x : V) (n₁ n₂ : CurrentConfig (FgEdge V)) :
    singleClusterIn G S x (fun e => EdgeState.combine (n₁ e) (n₂ e)) =
      clusterIn G S {x} n₁ n₂ := by
  ext y; simp only [singleClusterIn, clusterIn, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton, exists_eq_left]
  have heq : G.singleOpenAdj S (fun e => EdgeState.combine (n₁ e) (n₂ e)) = G.openAdj S n₁ n₂ :=
    funext fun u => funext fun v => propext (singleOpenAdj_combine_iff G S n₁ n₂ u v)
  rw [heq]; rfl

/-- Flipping the edges of `P` toggles degree parity precisely at its odd vertices. -/
private lemma degBool_flip_parity (G : EdgeGraph V (FgEdge V)) {P S : Finset (FgEdge V)}
    (hPS : P ⊆ S) (b : FgEdge V → Bool) (v : V) :
    decide (Odd (G.degBool S (fun e => if e ∈ P then !b e else b e) v)) =
      xor (decide (Odd (G.degBool S b v))) (decide (Odd (G.degSet P v))) := by
  obtain ⟨k, hk⟩ := G.degBool_flip_add hPS b v
  have hp : Odd (G.degBool S (fun e => if e ∈ P then !b e else b e) v) ↔
      (Odd (G.degBool S b v) ↔ ¬ Odd (G.degSet P v)) := by
    simp only [Nat.odd_iff]
    omega
  rw [Bool.eq_iff_iff, decide_eq_true_eq, hp]
  by_cases hb : Odd (G.degBool S b v) <;> by_cases hP : Odd (G.degSet P v) <;>
    simp [hb, hP]

private lemma degBool_xor_parity (G : EdgeGraph V (FgEdge V)) (S : Finset (FgEdge V))
    (b c : FgEdge V → Bool) (v : V) :
    decide (Odd (G.degBool S (fun e => xor (b e) (c e)) v)) =
      xor (decide (Odd (G.degBool S b v))) (decide (Odd (G.degBool S c v))) := by
  let P := S.filter fun e => c e = true
  have heq : G.degBool S (fun e => xor (b e) (c e)) v =
      G.degBool S (fun e => if e ∈ P then !b e else b e) v :=
    G.degBool_congr S (fun e he => by cases hc : c e <;> simp [P, he, hc]) v
  have hPS : P ⊆ S := Finset.filter_subset _ _
  rw [heq, degBool_flip_parity G hPS, show G.degSet P v = G.degBool S c v from
    degSet_filter_eq_degBool G S c v]

/-- Every even subset of a connected cluster is realized as the odd vertices of a
subgraph of its open edges. -/
private lemma exists_b_with_odd_set (G : EdgeGraph V (FgEdge V)) (D : Finset V) (x : V)
    (m : CurrentConfig (FgEdge V))
    (hspan : ∀ v : V, Relation.ReflTransGen (G.singleOpenAdj (edgesIn G Finset.univ D) m) x v ↔ v ∈ D)
    (A : Finset V) (hAD : A ⊆ D) (hAeven : Even A.card) :
    ∃ b : FgEdge V → Bool, (∀ e : FgEdge V, m e = .closed → b e = false) ∧
      ∀ v : V, decide (Odd (G.degBool (edgesIn G Finset.univ D) b v)) = decide (v ∈ A) := by
  set Sin := edgesIn G Finset.univ D
  -- Pair off two vertices at a time.
  suffices h : ∀ (k : ℕ) (B : Finset V), B ⊆ D → B.card = 2 * k →
      ∃ b : FgEdge V → Bool, (∀ e : FgEdge V, m e = .closed → b e = false) ∧
        ∀ v : V, decide (Odd (G.degBool Sin b v)) = decide (v ∈ B) by
    obtain ⟨k, hk⟩ := hAeven
    exact h k A hAD (by omega)
  intro k
  induction k with
  | zero =>
    intro B _ hB0
    have hBe : B = ∅ := Finset.card_eq_zero.mp hB0
    subst hBe
    refine ⟨fun _ => false, fun _ _ => rfl, fun v => ?_⟩
    simp [EdgeGraph.degBool]
  | succ k ih =>
    intro B hBD hBcard
    have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨u, huB⟩ := hBne
    have hB1ne : (B.erase u).Nonempty := Finset.card_pos.mp (by
      have := Finset.card_erase_of_mem huB; omega)
    obtain ⟨w, hwB1⟩ := hB1ne
    have hwu : w ≠ u := (Finset.mem_erase.mp hwB1).1
    have hwB : w ∈ B := (Finset.mem_erase.mp hwB1).2
    let B' := (B.erase u).erase w
    have hB'D : B' ⊆ D := (Finset.erase_subset _ _).trans ((Finset.erase_subset _ _).trans hBD)
    have hB'card : B'.card = 2 * k := by
      dsimp [B']
      rw [Finset.card_erase_of_mem hwB1, Finset.card_erase_of_mem huB]
      omega
    obtain ⟨b₀, hb₀_supp, hb₀_odd⟩ := ih B' hB'D hB'card
    -- Connect `u` to `w` through `x` and flip the edges of this path.
    have hsym : ∀ a c : V, Relation.ReflTransGen (G.singleOpenAdj Sin m) a c →
        Relation.ReflTransGen (G.singleOpenAdj Sin m) c a := by
      intro a c h; induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hadj ih' =>
        rcases hadj with ⟨e, he, hop, h1 | h2⟩
        · exact (Relation.ReflTransGen.single ⟨e, he, hop, Or.inr h1⟩).trans ih'
        · exact (Relation.ReflTransGen.single ⟨e, he, hop, Or.inl h2⟩).trans ih'
    have huw : Relation.ReflTransGen (G.singleOpenAdj Sin m) u w :=
      (hsym x u ((hspan u).mpr (hBD huB))).trans ((hspan w).mpr (hBD hwB))
    obtain ⟨P, hPS, hPopen, hPodd⟩ := G.exists_odd_path_subset Sin m huw
    let b : FgEdge V → Bool := fun e => if e ∈ P then !b₀ e else b₀ e
    refine ⟨b, fun e hm0 => ?_, fun v => ?_⟩
    · dsimp [b]
      have h1 := hb₀_supp e hm0
      have h2 : e ∉ P := fun heP => by
        have := hPopen e heP; rw [hm0] at this; simp [EdgeState.isOpen] at this
      simp [h1, h2]
    · dsimp only [b]
      rw [degBool_flip_parity G hPS, hb₀_odd v, hPodd v]
      by_cases hvu : v = u
      · subst hvu
        have hnotB' : v ∉ B' := by simp [B']
        simp [huB, hnotB', hwu.symm]
      · by_cases hvw : v = w
        · subst hvw
          have hnotB' : v ∉ B' := by simp [B']
          simp [hwB, hnotB', hwu]
        · have hmem : v ∈ B' ↔ v ∈ B := by simp [B', hvu, hvw]
          simp [hvu, hvw, hmem]

omit [Fintype V] [LinearOrder V] in
/-- Erasing any fixed vertex of `D` identifies the even subsets with all subsets
of the remaining vertices. -/
private lemma even_subsets_card (D : Finset V) (x : V) (hxD : x ∈ D) :
    (D.powerset.filter fun A => Even A.card).card = 2 ^ (D.card - 1) := by
  let EvSub := D.powerset.filter fun A => Even A.card
  let D' := D.erase x
  have hbij : EvSub.card = D'.powerset.card := by
    refine Finset.card_bij (fun A _ => A.erase x) ?_ ?_ ?_
    · intro A hA
      have hAD := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
      exact Finset.mem_powerset.mpr (Finset.erase_subset_erase x hAD)
    · intro A₁ hA₁ A₂ hA₂ heq
      have he1 := (Finset.mem_filter.mp hA₁).2
      have he2 := (Finset.mem_filter.mp hA₂).2
      by_cases hx1 : x ∈ A₁ <;> by_cases hx2 : x ∈ A₂
      · rw [← Finset.insert_erase hx1, ← Finset.insert_erase hx2, heq]
      · have h1 := Finset.card_erase_add_one hx1
        have h2 : A₂.erase x = A₂ := Finset.erase_eq_of_notMem hx2
        rw [heq, h2] at h1
        rcases he1 with ⟨k1, hk1⟩; rcases he2 with ⟨k2, hk2⟩; omega
      · have h2 := Finset.card_erase_add_one hx2
        have h1 : A₁.erase x = A₁ := Finset.erase_eq_of_notMem hx1
        rw [← heq, h1] at h2
        rcases he1 with ⟨k1, hk1⟩; rcases he2 with ⟨k2, hk2⟩; omega
      · rw [← Finset.erase_eq_of_notMem hx1, ← Finset.erase_eq_of_notMem hx2, heq]
    · intro B hB
      have hBD' := Finset.mem_powerset.mp hB
      have hxB : x ∉ B := fun h => (Finset.mem_erase.mp (hBD' h)).1 rfl
      by_cases hBe : Even B.card
      · refine ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
          (hBD'.trans (Finset.erase_subset x D)), hBe⟩, Finset.erase_eq_of_notMem hxB⟩
      · refine ⟨insert x B, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
          (Finset.insert_subset_iff.mpr ⟨hxD, hBD'.trans (Finset.erase_subset x D)⟩), ?_⟩,
          Finset.erase_insert hxB⟩
        rw [Finset.card_insert_of_notMem hxB]
        obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hBe
        exact ⟨k + 1, by omega⟩
  rw [hbij, Finset.card_powerset, Finset.card_erase_of_mem hxD]

private lemma even_card_odd_degrees (G : EdgeGraph V (FgEdge V)) (S : Finset (FgEdge V))
    (b : FgEdge V → Bool) :
    Even (Finset.univ.filter fun v => Odd (G.degBool S b v)).card := by
  have hsum := Nat.even_iff.mp (degBool_sum_even G S b)
  rw [Finset.sum_nat_mod] at hsum
  have hcard : (Finset.univ.filter fun v => Odd (G.degBool S b v)).card =
      ∑ v : V, G.degBool S b v % 2 := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases ho : Odd (G.degBool S b v)
    · rw [ite_eq_left ho, Nat.odd_iff.mp ho]
    · rw [ite_eq_right ho, Nat.even_iff.mp (Nat.not_odd_iff_even.mp ho)]
  rw [hcard]
  exact Nat.even_iff.mpr hsum

/-- XOR with a witness of parity `p` bijects its fiber with the all-even fiber. -/
private lemma parity_fiber_eq_even (G : EdgeGraph V (FgEdge V)) (S : Finset (FgEdge V))
    (m : CurrentConfig (FgEdge V)) (p : V → Bool) (c : FgEdge V → Bool)
    (hc : ∀ e, m e = .closed → c e = false)
    (hp : ∀ v, decide (Odd (G.degBool S c v)) = p v) :
    (∑ b : FgEdge V → Bool, if (∀ e, m e = .closed → b e = false) ∧
        (∀ v, decide (Odd (G.degBool S b v)) = p v) then (1 : ℝ) else 0) =
    (∑ b : FgEdge V → Bool, if (∀ e, m e = .closed → b e = false) ∧
        (∀ v, decide (Odd (G.degBool S b v)) = false) then (1 : ℝ) else 0) := by
  let shift := fun (b : FgEdge V → Bool) e => xor (b e) (c e)
  have hinv : Function.Involutive shift := fun b => funext fun e => by
    simp [shift]
  rw [← Equiv.sum_comp hinv.toPerm, Function.Involutive.coe_toPerm]
  refine Finset.sum_congr rfl fun b _ => ?_
  refine if_congr (and_congr ?_ ?_) rfl rfl
  · exact forall_congr' fun e => forall_congr' fun h => by simp [shift, hc e h]
  · refine forall_congr' fun v => ?_
    dsimp only [shift]
    rw [degBool_xor_parity, hp]
    simpa only [Bool.false_xor] using
      (Bool.xor_left_inj (x := decide (Odd (G.degBool S b v))) (y := false) (z := p v))

/-- On a spanning cluster there are `2 ^ (D.card - 1)` possible parity patterns.
Each occurs as often as the pair-source pattern, including when `x = y`. -/
private lemma fiber_count_eq_two_pow (G : EdgeGraph V (FgEdge V)) (D : Finset V) (x y : V)
    (hxD : x ∈ D) (hyD : y ∈ D) (m : CurrentConfig (FgEdge V))
    (hspan : ∀ v : V, Relation.ReflTransGen (G.singleOpenAdj (edgesIn G Finset.univ D) m) x v ↔ v ∈ D) :
    (∑ b₁ : FgEdge V → Bool, if ∀ e : FgEdge V, m e = .closed → b₁ e = false then (1 : ℝ) else 0) =
    (2 : ℝ) ^ (D.card - 1) *
      (∑ b₁ : FgEdge V → Bool,
        if (∀ e : FgEdge V, m e = .closed → b₁ e = false) ∧
           (∀ v : V, decide (Odd (G.degBool (edgesIn G Finset.univ D) b₁ v)) =
             xor (decide (v = x)) (decide (v = y)))
        then (1 : ℝ) else 0) := by
  set Sin := edgesIn G Finset.univ D
  let EvSub : Finset (Finset V) := D.powerset.filter fun A => Even A.card
  let oddSet (b₁ : FgEdge V → Bool) : Finset V :=
    Finset.univ.filter fun v => Odd (G.degBool Sin b₁ v)
  have hodd_mem : ∀ b₁ : FgEdge V → Bool, oddSet b₁ ∈ EvSub := by
    intro b₁
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun v hv => ?_, ?_⟩
    · have hodd := (Finset.mem_filter.mp hv).2
      by_contra hvD
      have h0 : G.degBool Sin b₁ v = 0 := by
        rw [degBool_eq_sum]
        refine Finset.sum_eq_zero fun e he => ?_
        have hmem := (Finset.mem_filter.mp he).2
        have hu : G.u e ≠ v := fun h => hvD (h ▸ hmem.1)
        have hv' : G.v e ≠ v := fun h => hvD (h ▸ hmem.2)
        simp [hu, hv']
      rw [h0] at hodd; exact Nat.not_odd_zero hodd
    · exact even_card_odd_degrees G Sin b₁
  -- Count all supported assignments by their odd-degree sets.
  have hpart := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := EvSub)
    (g := oddSet) (fun b _ => hodd_mem b)
    (fun b => if ∀ e, m e = .closed → b e = false then (1 : ℝ) else 0)
  have hfiber : ∀ A ∈ EvSub,
      (∑ b : FgEdge V → Bool with oddSet b = A,
        if ∀ e, m e = .closed → b e = false then (1 : ℝ) else 0) =
      (∑ b : FgEdge V → Bool, if (∀ e, m e = .closed → b e = false) ∧
        (∀ v, decide (Odd (G.degBool Sin b v)) = false) then (1 : ℝ) else 0) := by
    intro A hA
    obtain ⟨hAD, hEven⟩ := Finset.mem_filter.mp hA
    obtain ⟨c, hc, hp⟩ := exists_b_with_odd_set G D x m hspan A
      (Finset.mem_powerset.mp hAD) hEven
    rw [← parity_fiber_eq_even G Sin m (fun v => decide (v ∈ A)) c hc hp, Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hiff : oddSet b = A ↔ ∀ v, decide (Odd (G.degBool Sin b v)) = decide (v ∈ A) := by
      rw [Finset.ext_iff]
      exact forall_congr' fun v => by simp [oddSet]
    rw [← ite_and]
    exact if_congr ((and_congr hiff Iff.rfl).trans and_comm) rfl rfl
  -- The open path from x to y supplies a witness for the requested fiber.
  obtain ⟨P, hPS, hopen, hodd⟩ := G.exists_odd_path_subset Sin m ((hspan y).mpr hyD)
  let c : FgEdge V → Bool := fun e => decide (e ∈ P)
  have hc : ∀ e, m e = .closed → c e = false := by
    intro e he
    apply decide_eq_false
    intro heP
    have ho := hopen e heP
    rw [he] at ho
    contradiction
  have hp : ∀ v, decide (Odd (G.degBool Sin c v)) = xor (decide (v = x)) (decide (v = y)) := by
    intro v
    have heq : (Sin.filter fun e => c e = true) = P := by
      simp only [c, decide_eq_true_eq, Finset.filter_mem_eq_of_subset hPS]
    rw [← degSet_filter_eq_degBool, heq, hodd]
  have hEvCard : EvSub.card = 2 ^ (D.card - 1) := even_subsets_card D x hxD
  rw [← hpart, Finset.sum_congr rfl hfiber, Finset.sum_const, nsmul_eq_mul, hEvCard,
    Nat.cast_pow, Nat.cast_ofNat, parity_fiber_eq_even G Sin m
      (fun v => xor (decide (v = x)) (decide (v = y))) c hc hp]

lemma Ψ_pair_nonneg (F : FiniteGraph V) (x y : V) (D : Finset V) : 0 ≤ Ψ_pair F x y D :=
  Finset.sum_nonneg fun n₁ _ => Finset.sum_nonneg fun n₂ _ => by
    split_ifs
    · exact mul_nonneg ((fgEdgeGraph F).currWeight_nonneg _ n₁) ((fgEdgeGraph F).currWeight_nonneg _ n₂)
    · exact le_rfl

/-- The second assignment is sourceless exactly when the first assignment
and the combined current have equal degree parities. -/
private lemma xor_sourceless_iff (G : EdgeGraph V (FgEdge V)) (S : Finset (FgEdge V))
    (b : FgEdge V → Bool) (m : CurrentConfig (FgEdge V)) :
    (∀ v, ¬ Odd (G.degBool S (fun e => xor (b e) (m e).isOdd) v)) ↔
    (∀ v, decide (Odd (G.degBool S b v)) = decide (Odd (G.degOdd S m v))) := by
  refine forall_congr' fun v => ?_
  rw [← decide_eq_false_iff_not, degBool_xor_parity]
  have hxor (a c : Bool) : xor a c = false ↔ a = c := by
    rw [← Bool.xor_self c, Bool.xor_left_inj]
  exact hxor _ _

/-- Regroup the two-current sum by the combined current and the first parity assignment. -/
private lemma Ψ_pair_eq_fiber (F : FiniteGraph V) (x y : V) (D : Finset V) :
    let G := fgEdgeGraph F
    let Sin := edgesIn G Finset.univ D
    Ψ_pair F x y D =
      ∑ m : CurrentConfig (FgEdge V), ∑ b : FgEdge V → Bool,
        if (hasExactSources G Sin m x y ∧ singleClusterIn G Sin x m = D) ∧
           ((∀ e, m e = .closed → b e = false) ∧
            (∀ v, decide (Odd (G.degBool Sin b v)) = xor (decide (v = x)) (decide (v = y))))
        then ∏ e ∈ Sin, (m e).combinedWeight (G.K e)
        else 0 := by
  intro G Sin
  have hfib := G.sum_curr_pair_fiber Sin (fun m b₁ b₂ =>
    if (∀ v : V, decide (Odd (G.degBool Sin b₁ v)) = xor (decide (v = x)) (decide (v = y))) ∧
       (∀ v : V, ¬ Odd (G.degBool Sin b₂ v)) ∧
       singleClusterIn G Sin x m = D
    then (1 : ℝ) else 0)
  refine Eq.trans ?_ (hfib.trans ?_)
  · unfold Ψ_pair
    refine Finset.sum_congr rfl fun n₁ _ => Finset.sum_congr rfl fun n₂ _ => ?_
    rw [singleClusterIn_combine_eq G Sin x n₁ n₂, mul_boole, ← ite_and]
    refine if_congr ?_ rfl rfl
    constructor
    · rintro ⟨⟨h₁, hp₁⟩, ⟨h₂, hp₂⟩, hD⟩
      exact ⟨⟨h₁, h₂⟩, hp₁, hp₂, hD⟩
    · rintro ⟨⟨h₁, h₂⟩, hp₁, hp₂, hD⟩
      exact ⟨⟨h₁, hp₁⟩, ⟨h₂, hp₂⟩, hD⟩
  · refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun b _ => ?_
    rw [mul_boole, ← ite_and]
    refine if_congr ?_ rfl rfl
    rw [xor_sourceless_iff G Sin b m]
    constructor
    · rintro ⟨⟨hm, hb⟩, hp, heq, hD⟩
      exact ⟨⟨⟨hm, fun v => (heq v).symm.trans (hp v)⟩, hD⟩, hb, hp⟩
    · rintro ⟨⟨⟨hm, hmpar⟩, hD⟩, hb, hp⟩
      exact ⟨⟨hm, hb⟩, hp, fun v => (hp v).trans (hmpar v).symm, hD⟩

/-- The connected single-current weight at `2K` is `2 ^ (D.card - 1)` times
the connected two-current weight at `K`. -/
lemma sum_double_conn_eq_two_pow_Ψ_pair (F : FiniteGraph V) (x y : V) (D : Finset V)
    (hxD : x ∈ D) (hyD : y ∈ D) :
    let G := fgEdgeGraph F
    let Sin := edgesIn G Finset.univ D
    (∑ m : CurrentConfig (FgEdge V),
      if hasExactSources G Sin m x y ∧ singleClusterIn G Sin x m = D
      then (doubleEdgeGraph G).currWeight Sin m else 0) =
    (2 : ℝ) ^ (D.card - 1) * Ψ_pair F x y D := by
  intro G Sin
  rw [Ψ_pair_eq_fiber F x y D, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hm : hasExactSources G Sin m x y ∧ singleClusterIn G Sin x m = D
  · have hspan : ∀ v, Relation.ReflTransGen (G.singleOpenAdj Sin m) x v ↔ v ∈ D := by
      intro v
      have hv : v ∈ singleClusterIn G Sin x m ↔ v ∈ D := by rw [hm.2]
      simpa [singleClusterIn] using hv
    rw [ite_eq_left hm, doubleEdgeGraph_currWeight_eq_fiber G Sin m hm.1.1,
      fiber_count_eq_two_pow G D x y hxD hyD m hspan, mul_left_comm]
    refine congrArg ((2 : ℝ) ^ (D.card - 1) * ·) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [mul_boole]
    exact if_congr ⟨fun h => ⟨hm, h⟩, And.right⟩ rfl rfl
  · rw [ite_eq_right hm]
    symm
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun b _ => ?_)
    exact ite_eq_right fun h => hm h.1

end TwoCurrentModel
end IsingOrderedGap.AppAB6
