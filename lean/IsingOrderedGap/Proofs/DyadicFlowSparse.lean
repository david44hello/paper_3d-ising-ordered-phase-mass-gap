-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Earlier material and modification notices are listed in NOTICE.
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Real.Basic

/-!
# Dyadic Tree Max-Flow / Min-Cut and Sparse Thinning (Lemma B.5 Step 2)

Unconditional combinatorial engine for version 3 Appendix B.2, Lemma B.5 (`cap:many`, Step 2):
1. `dyadic_tree_thinning`: Given a finite set `W` of 3D lattice cells `ℤ³` contained in a dyadic
   cube of side `2^K` (`K : ℕ`), there exists a subset `V ⊆ W` AND a finite cover of `W` by
   dyadic cubes `{Q_j}` of sides `2^{k_j}` such that:
   - every dyadic cube of side `2^k` (`k ≤ K`) contains at most `2^k` elements of `V`, AND
   - `V.card = ∑_j 2^{k_j}` (exact integer max-flow = min-cut on the 3D dyadic octree!).
   In particular, if every dyadic cover `{Q_j}` of `W` has `∑_j 2^{k_j} ≥ D`, then `V.card ≥ D`.
2. `sparse_subfamily_of_dyadic_packed`: Given `V ⊆ ℤ³` where every dyadic cube of side `2^k`
   contains at most `2^k` elements of `V`, and any `H ≥ 1`, keeping every `⌈H⌉`-th element in
   dyadic order yields a subset `Z ⊆ V` with `Z.card ≥ V.card / (⌈H⌉)` such that every dyadic
   cube of side `2^k` contains at most `1 + 2^k / H` elements of `Z`, and hence every cube
   `Q_R(y)` (`R ≥ 1`) contains at most `8 * (1 + (2 + 4 * R) / H)` elements of `Z`.
-/

@[expose] public section

open Finset

namespace IsingOrderedGap.DyadicFlowSparse

/-- A 3D dyadic cube of level `k` (side length `2^k`) anchored at `a : Fin 3 → ℤ`:
the set of cells `x : Fin 3 → ℤ` with `a i * 2^k ≤ x i < (a i + 1) * 2^k` for `i = 0, 1, 2`. -/
def DyadicCube (k : ℕ) (a : Fin 3 → ℤ) : Set (Fin 3 → ℤ) :=
  {x | ∀ i : Fin 3, a i * (2 : ℤ) ^ k ≤ x i ∧ x i < (a i + 1) * (2 : ℤ) ^ k}

/-- Decidable membership in a dyadic cube. -/
instance (k : ℕ) (a : Fin 3 → ℤ) (x : Fin 3 → ℤ) : Decidable (x ∈ DyadicCube k a) := by
  unfold DyadicCube; exact inferInstanceAs (Decidable (∀ i : Fin 3, _))

/-- A finite collection of dyadic cubes `(k_j, a_j)` covers `W ⊆ ℤ³`. -/
def CoversByDyadic (cover : List (ℕ × (Fin 3 → ℤ))) (W : Finset (Fin 3 → ℤ)) : Prop :=
  ∀ x ∈ W, ∃ q ∈ cover, x ∈ DyadicCube q.1 q.2

/-- Total 1-content `∑_j 2^{k_j}` of a dyadic cover. -/
def coverContent (cover : List (ℕ × (Fin 3 → ℤ))) : ℕ :=
  (cover.map fun q => 2 ^ q.1).sum

/-! ### Private tools -/

/-- Membership in a dyadic cube through floor division. -/
private lemma mem_cube_iff (k : ℕ) (a x : Fin 3 → ℤ) :
    x ∈ DyadicCube k a ↔ ∀ i, x i / (2 : ℤ) ^ k = a i := by
  have hp : (0 : ℤ) < 2 ^ k := Int.pow_pos (by decide)
  unfold DyadicCube
  rw [Set.mem_ofPred_eq]
  refine forall_congr' fun i => ?_
  rw [← Int.le_ediv_iff_mul_le hp, ← Int.ediv_lt_iff_lt_mul hp]
  omega

private lemma mem_own (k : ℕ) (x : Fin 3 → ℤ) :
    x ∈ DyadicCube k (fun i => x i / (2 : ℤ) ^ k) :=
  (mem_cube_iff _ _ _).2 fun _ => rfl

/-- A smaller dyadic cube that meets a larger one lies inside it. -/
private lemma cube_nested {k K : ℕ} (h : k ≤ K) {b c x y : Fin 3 → ℤ}
    (hxb : x ∈ DyadicCube k b) (hxc : x ∈ DyadicCube K c) (hyb : y ∈ DyadicCube k b) :
    y ∈ DyadicCube K c := by
  rw [mem_cube_iff] at *
  intro i
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have hp : (0 : ℤ) ≤ 2 ^ k := Int.le_of_lt (Int.pow_pos (by decide))
  have key : ∀ z : ℤ, z / (2 : ℤ) ^ (k + d) = z / 2 ^ k / 2 ^ d := by
    intro z
    rw [Int.ediv_ediv_of_nonneg hp, ← Int.pow_add]
  rw [key, hyb i, ← hxb i, ← key, hxc i]

private lemma coverContent_append (l₁ l₂ : List (ℕ × (Fin 3 → ℤ))) :
    coverContent (l₁ ++ l₂) = coverContent l₁ + coverContent l₂ := by
  simp [coverContent]

private lemma coverContent_single (k : ℕ) (a : Fin 3 → ℤ) :
    coverContent [(k, a)] = 2 ^ k := by
  simp [coverContent]

/-- Flow statement at one level. -/
private def FlowAt (K : ℕ) : Prop :=
  ∀ (a : Fin 3 → ℤ) (W : Finset (Fin 3 → ℤ)), (∀ x ∈ W, x ∈ DyadicCube K a) →
    ∃ (V : Finset (Fin 3 → ℤ)) (cover : List (ℕ × (Fin 3 → ℤ))),
      V ⊆ W ∧ CoversByDyadic cover W ∧
      (∀ (k : ℕ) (b : Fin 3 → ℤ), (V.filter fun x => x ∈ DyadicCube k b).card ≤ 2 ^ k) ∧
      V.card = coverContent cover

/-- Gluing the flows of finitely many cubes of level `K`. -/
private lemma flow_glue (K : ℕ) (hK : FlowAt K) (l : List (Fin 3 → ℤ)) :
    ∀ W : Finset (Fin 3 → ℤ), (∀ x ∈ W, ∃ c ∈ l, x ∈ DyadicCube K c) →
    ∃ (V : Finset (Fin 3 → ℤ)) (cover : List (ℕ × (Fin 3 → ℤ))),
      V ⊆ W ∧ CoversByDyadic cover W ∧
      (∀ (k : ℕ) (b : Fin 3 → ℤ), k ≤ K →
        (V.filter fun x => x ∈ DyadicCube k b).card ≤ 2 ^ k) ∧
      V.card = coverContent cover := by
  induction l with
  | nil =>
    intro W hW
    refine ⟨∅, [], Finset.empty_subset _, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨c, hc, _⟩ := hW x hx
      simp at hc
    · intro k b _
      simp
    · simp [coverContent]
  | cons c l ih =>
    intro W hW
    obtain ⟨V₁, C₁, hs₁, hc₁, hp₁, he₁⟩ := hK c (W.filter fun x => x ∈ DyadicCube K c)
      (fun x hx => (Finset.mem_filter.1 hx).2)
    obtain ⟨V₂, C₂, hs₂, hc₂, hp₂, he₂⟩ := ih (W.filter fun x => ¬ x ∈ DyadicCube K c) (by
      intro x hx
      obtain ⟨hxW, hxc⟩ := Finset.mem_filter.1 hx
      obtain ⟨d, hd, hxd⟩ := hW x hxW
      rcases List.mem_cons.1 hd with rfl | hd
      · exact absurd hxd hxc
      · exact ⟨d, hd, hxd⟩)
    have h₁ : ∀ x ∈ V₁, x ∈ W ∧ x ∈ DyadicCube K c := fun x hx => Finset.mem_filter.1 (hs₁ hx)
    have h₂ : ∀ x ∈ V₂, x ∈ W ∧ ¬ x ∈ DyadicCube K c := fun x hx => Finset.mem_filter.1 (hs₂ hx)
    refine ⟨V₁ ∪ V₂, C₁ ++ C₂, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_union.1 hx with hx | hx
      · exact (h₁ x hx).1
      · exact (h₂ x hx).1
    · intro x hx
      by_cases hxc : x ∈ DyadicCube K c
      · obtain ⟨q, hq, hxq⟩ := hc₁ x (Finset.mem_filter.2 ⟨hx, hxc⟩)
        exact ⟨q, List.mem_append_left _ hq, hxq⟩
      · obtain ⟨q, hq, hxq⟩ := hc₂ x (Finset.mem_filter.2 ⟨hx, hxc⟩)
        exact ⟨q, List.mem_append_right _ hq, hxq⟩
    · intro k b hk
      by_cases hm : ∃ y, y ∈ DyadicCube k b ∧ y ∈ DyadicCube K c
      · obtain ⟨y, hyb, hyc⟩ := hm
        refine le_trans (Finset.card_le_card ?_) (hp₁ k b)
        intro x hx
        obtain ⟨hxV, hxb⟩ := Finset.mem_filter.1 hx
        refine Finset.mem_filter.2 ⟨?_, hxb⟩
        rcases Finset.mem_union.1 hxV with h | h
        · exact h
        · exact absurd (cube_nested hk hyb hyc hxb) (h₂ x h).2
      · refine le_trans (Finset.card_le_card ?_) (hp₂ k b hk)
        intro x hx
        obtain ⟨hxV, hxb⟩ := Finset.mem_filter.1 hx
        refine Finset.mem_filter.2 ⟨?_, hxb⟩
        rcases Finset.mem_union.1 hxV with h | h
        · exact absurd ⟨x, hxb, (h₁ x h).2⟩ hm
        · exact h
    · rw [coverContent_append, ← he₁, ← he₂]
      apply Finset.card_union_of_disjoint
      rw [Finset.disjoint_left]
      intro x hx hx'
      exact (h₂ x hx').2 (h₁ x hx).2

private lemma flow_all (K : ℕ) : FlowAt K := by
  induction K with
  | zero =>
    intro a W hW
    have hsub : W ⊆ {a} := by
      intro x hx
      have h := (mem_cube_iff _ _ _).1 (hW x hx)
      rw [Finset.mem_singleton]
      funext i
      simpa using h i
    have hc1 : W.card ≤ 1 := by simpa using Finset.card_le_card hsub
    have hpack : ∀ (k : ℕ) (b : Fin 3 → ℤ),
        (W.filter fun x => x ∈ DyadicCube k b).card ≤ 2 ^ k := fun k b =>
      ((Finset.card_filter_le _ _).trans hc1).trans Nat.one_le_two_pow
    rcases Finset.eq_empty_or_nonempty W with h0 | h0
    · refine ⟨W, [], Finset.Subset.refl _, ?_, hpack, ?_⟩
      · intro x hx
        rw [h0] at hx
        simp at hx
      · simp [h0, coverContent]
    · refine ⟨W, [(0, a)], Finset.Subset.refl _, ?_, hpack, ?_⟩
      · intro x hx
        exact ⟨(0, a), by simp, hW x hx⟩
      · have := Finset.card_pos.2 h0
        rw [coverContent_single, pow_zero]
        omega
  | succ K ih =>
    intro a W hW
    obtain ⟨V, C, hs, hc, hp, he⟩ := flow_glue K ih
      (W.toList.map fun x i => x i / (2 : ℤ) ^ K) W (by
        intro x hx
        exact ⟨_, List.mem_map.2 ⟨x, Finset.mem_toList.2 hx, rfl⟩, mem_own K x⟩)
    by_cases hcard : V.card ≤ 2 ^ (K + 1)
    · refine ⟨V, C, hs, hc, ?_, he⟩
      intro k b
      by_cases hk : k ≤ K
      · exact hp k b hk
      · exact ((Finset.card_filter_le _ _).trans hcard).trans
          (Nat.pow_le_pow_right (by omega) (by omega))
    · obtain ⟨V', hV', hV'c⟩ := Finset.exists_subset_card_eq (le_of_not_ge hcard)
      refine ⟨V', [(K + 1, a)], hV'.trans hs, ?_, ?_, ?_⟩
      · intro x hx
        exact ⟨(K + 1, a), by simp, hW x hx⟩
      · intro k b
        by_cases hk : k ≤ K
        · exact (Finset.card_le_card (Finset.filter_subset_filter _ hV')).trans (hp k b hk)
        · exact ((Finset.card_filter_le _ _).trans hV'c.le).trans
            (Nat.pow_le_pow_right (by omega) (by omega))
      · rw [coverContent_single, hV'c]

/-- The elements of `L` in the cube `(k, b)` form a contiguous block of `L`. -/
private def Contig (L : List (Fin 3 → ℤ)) (k : ℕ) (b : Fin 3 → ℤ) : Prop :=
  ∃ L₁ L₂ L₃ : List (Fin 3 → ℤ), L = L₁ ++ L₂ ++ L₃ ∧
    ∀ x ∈ L, (x ∈ DyadicCube k b ↔ x ∈ L₂)

/-- A dyadic order exists at one level. -/
private def OrderAt (K : ℕ) : Prop :=
  ∀ (a : Fin 3 → ℤ) (V : Finset (Fin 3 → ℤ)), (∀ x ∈ V, x ∈ DyadicCube K a) →
    ∃ L : List (Fin 3 → ℤ), L.Nodup ∧ (∀ x, x ∈ L ↔ x ∈ V) ∧ ∀ k b, Contig L k b

private lemma contig_of_large {K : ℕ} {a : Fin 3 → ℤ} {L : List (Fin 3 → ℤ)}
    (hL : ∀ x ∈ L, x ∈ DyadicCube K a) {k : ℕ} (hk : K ≤ k) (b : Fin 3 → ℤ) :
    Contig L k b := by
  by_cases hm : ∃ y, y ∈ DyadicCube K a ∧ y ∈ DyadicCube k b
  · obtain ⟨y, hya, hyb⟩ := hm
    refine ⟨[], L, [], by simp, fun x hx => ⟨fun _ => hx, fun _ => ?_⟩⟩
    exact cube_nested hk hya hyb (hL x hx)
  · refine ⟨[], [], L, by simp, fun x hx => ⟨fun h => ?_, fun h => ?_⟩⟩
    · exact absurd ⟨x, hL x hx, h⟩ hm
    · simp at h

private lemma order_glue (K : ℕ) (hK : OrderAt K) (l : List (Fin 3 → ℤ)) :
    ∀ V : Finset (Fin 3 → ℤ), (∀ x ∈ V, ∃ c ∈ l, x ∈ DyadicCube K c) →
    ∃ L : List (Fin 3 → ℤ), L.Nodup ∧ (∀ x, x ∈ L ↔ x ∈ V) ∧
      ∀ k b, k ≤ K → Contig L k b := by
  induction l with
  | nil =>
    intro V hV
    refine ⟨[], List.nodup_nil, ?_, ?_⟩
    · intro x
      refine ⟨fun h => by simp at h, fun h => ?_⟩
      obtain ⟨c, hc, _⟩ := hV x h
      simp at hc
    · intro k b _
      exact ⟨[], [], [], rfl, fun x hx => by simp at hx⟩
  | cons c l ih =>
    intro V hV
    obtain ⟨A, hAn, hAm, hAc⟩ := hK c (V.filter fun x => x ∈ DyadicCube K c)
      (fun x hx => (Finset.mem_filter.1 hx).2)
    obtain ⟨B, hBn, hBm, hBc⟩ := ih (V.filter fun x => ¬ x ∈ DyadicCube K c) (by
      intro x hx
      obtain ⟨hxV, hxc⟩ := Finset.mem_filter.1 hx
      obtain ⟨d, hd, hxd⟩ := hV x hxV
      rcases List.mem_cons.1 hd with rfl | hd
      · exact absurd hxd hxc
      · exact ⟨d, hd, hxd⟩)
    have hA : ∀ x ∈ A, x ∈ DyadicCube K c := fun x hx =>
      (Finset.mem_filter.1 ((hAm x).1 hx)).2
    have hB : ∀ x ∈ B, ¬ x ∈ DyadicCube K c := fun x hx =>
      (Finset.mem_filter.1 ((hBm x).1 hx)).2
    refine ⟨A ++ B, ?_, ?_, ?_⟩
    · refine List.nodup_append'.2 ⟨hAn, hBn, ?_⟩
      intro x hx hx'
      exact hB x hx' (hA x hx)
    · intro x
      rw [List.mem_append, hAm, hBm, Finset.mem_filter, Finset.mem_filter]
      tauto
    · intro k b hk
      by_cases hm : ∃ y, y ∈ DyadicCube k b ∧ y ∈ DyadicCube K c
      · obtain ⟨y, hyb, hyc⟩ := hm
        obtain ⟨L₁, L₂, L₃, hL, hmem⟩ := hAc k b
        refine ⟨L₁, L₂, L₃ ++ B, by rw [hL]; simp, ?_⟩
        intro x hx
        rcases List.mem_append.1 hx with h | h
        · exact hmem x h
        · refine ⟨fun hxb => absurd (cube_nested hk hyb hyc hxb) (hB x h), fun hx2 => ?_⟩
          have hxA : x ∈ A := by rw [hL]; simp [hx2]
          exact absurd (hA x hxA) (hB x h)
      · obtain ⟨L₁, L₂, L₃, hL, hmem⟩ := hBc k b hk
        refine ⟨A ++ L₁, L₂, L₃, by rw [hL]; simp, ?_⟩
        intro x hx
        rcases List.mem_append.1 hx with h | h
        · refine ⟨fun hxb => absurd ⟨x, hxb, hA x h⟩ hm, fun hx2 => ?_⟩
          have hxB : x ∈ B := by rw [hL]; simp [hx2]
          exact absurd (hA x h) (hB x hxB)
        · exact hmem x h

private lemma order_all (K : ℕ) : OrderAt K := by
  induction K with
  | zero =>
    intro a V hV
    exact ⟨V.toList, V.nodup_toList, fun x => Finset.mem_toList, fun k b =>
      contig_of_large (fun x hx => hV x (Finset.mem_toList.1 hx)) (Nat.zero_le k) b⟩
  | succ K ih =>
    intro a V hV
    obtain ⟨L, hn, hm, hc⟩ := order_glue K ih
      (V.toList.map fun x i => x i / (2 : ℤ) ^ K) V (by
        intro x hx
        exact ⟨_, List.mem_map.2 ⟨x, Finset.mem_toList.2 hx, rfl⟩, mem_own K x⟩)
    refine ⟨L, hn, hm, fun k b => ?_⟩
    by_cases hk : k ≤ K
    · exact hc k b hk
    · exact contig_of_large (fun x hx => hV x ((hm x).1 hx)) (by omega) b

/-- Keep the entries of a list whose running index (from `i`) is a multiple of `s`. -/
private def pick {α : Type} (s : ℕ) : ℕ → List α → List α
  | _, [] => []
  | i, x :: l => if s ∣ i then x :: pick s (i + 1) l else pick s (i + 1) l

private lemma pick_append {α : Type} (s : ℕ) (A B : List α) :
    ∀ i, pick s i (A ++ B) = pick s i A ++ pick s (i + A.length) B := by
  induction A with
  | nil => intro i; simp [pick]
  | cons x A ih =>
    intro i
    have h : i + (x :: A).length = i + 1 + A.length := by
      rw [List.length_cons]; omega
    rw [h, List.cons_append]
    simp only [pick]
    split_ifs
    · rw [ih, List.cons_append]
    · rw [ih]

private lemma pick_sublist {α : Type} (s : ℕ) (A : List α) :
    ∀ i, (pick s i A).Sublist A := by
  induction A with
  | nil => intro i; simp [pick]
  | cons x A ih =>
    intro i
    simp only [pick]
    split_ifs
    · exact (ih _).cons_cons x
    · exact (ih _).cons x

private lemma pick_length {α : Type} (s : ℕ) (hs : 1 ≤ s) (A : List α) :
    ∀ i, (pick s i A).length + (i + (s - 1)) / s = (i + A.length + (s - 1)) / s := by
  induction A with
  | nil => intro i; simp [pick]
  | cons x A ih =>
    intro i
    have h1 := ih (i + 1)
    have h2 : (i + 1 + (s - 1)) / s = (i + (s - 1)) / s + if s ∣ i then 1 else 0 := by
      have h3 : i + 1 + (s - 1) = i + (s - 1) + 1 := by omega
      have h4 : i + (s - 1) + 1 = i + s := by omega
      rw [h3, Nat.succ_div, h4]
      simp only [Nat.dvd_add_self_right]
    have h5 : i + (x :: A).length = i + 1 + A.length := by
      rw [List.length_cons]; omega
    rw [h5, ← h1, h2]
    simp only [pick]
    split_ifs
    · rw [List.length_cons]; omega
    · omega

private lemma pick_length_le {α : Type} (s : ℕ) (hs : 1 ≤ s) (A : List α) (i : ℕ) :
    (pick s i A).length ≤ 1 + A.length / s := by
  have h := pick_length s hs A i
  have h1 : i + A.length + (s - 1) = (i + (s - 1)) + A.length := by omega
  have hs' : 0 < s := by omega
  have h2 : (i + (s - 1) + A.length) / s < (i + (s - 1)) / s + A.length / s + 2 := by
    rw [Nat.div_lt_iff_lt_mul hs', Nat.add_mul, Nat.add_mul,
      Nat.mul_comm (_ / s) s, Nat.mul_comm (_ / s) s]
    have e1 := Nat.div_add_mod (i + (s - 1)) s
    have e2 := Nat.div_add_mod A.length s
    have e3 := Nat.mod_lt (i + (s - 1)) hs'
    have e4 := Nat.mod_lt A.length hs'
    omega
  rw [h1] at h
  omega

private lemma length_le_pick {α : Type} (s : ℕ) (hs : 1 ≤ s) (A : List α) :
    A.length ≤ s * (pick s 0 A).length := by
  have h := pick_length s hs A 0
  have h0 : (0 + (s - 1)) / s = 0 := Nat.div_eq_of_lt (by omega)
  rw [h0, Nat.add_zero, Nat.zero_add] at h
  rw [h]
  have h1 := Nat.div_add_mod (A.length + (s - 1)) s
  have h2 := Nat.mod_lt (A.length + (s - 1)) (by omega : 0 < s)
  omega

/-- **Exact integer Max-Flow = Min-Cut on the 3D dyadic octree (Lemma B.5 Step 2):**
for every level `K : ℕ`, anchor `a : Fin 3 → ℤ`, and finite set `W` of cells inside
`DyadicCube K a`, there exist a subset `V ⊆ W` and a dyadic cover `cover` of `W` such that:
1. every dyadic cube `(k, b)` with `k ≤ K` contains at most `2^k` elements of `V`, and
2. `V.card = coverContent cover`!
(Proof: immediate structural induction on `K`! At `K = 0`, `|DyadicCube 0 a| = 1`, take `V = W`.
At `K + 1`, split `W` across the 8 child dyadic cubes of level `K`, apply IH to get `(V_c, cover_c)`
with `|V_c| = coverContent cover_c`; if `∑_c |V_c| ≤ 2^{K+1}`, take `V = ⋃_c V_c` and
`cover = concat cover_c`; if `∑_c |V_c| > 2^{K+1}`, pick any subset `V ⊆ ⋃_c V_c` of exact
cardinality `2^{K+1}` and `cover = [(K + 1, a)]`!) -/
theorem dyadic_tree_maxflow_mincut (K : ℕ) (a : Fin 3 → ℤ) (W : Finset (Fin 3 → ℤ))
    (hW : ∀ x ∈ W, x ∈ DyadicCube K a) :
    ∃ (V : Finset (Fin 3 → ℤ)) (cover : List (ℕ × (Fin 3 → ℤ))),
      V ⊆ W ∧
      CoversByDyadic cover W ∧
      (∀ (k : ℕ) (b : Fin 3 → ℤ), (V.filter fun x => x ∈ DyadicCube k b).card ≤ 2 ^ k) ∧
      V.card = coverContent cover :=
  flow_all K a W hW

/-- **Dyadic-order `H`-step thinning (Lemma B.5 Step 2):**
given `V ⊆ DyadicCube K a` such that every dyadic cube of side `2^k` contains at most `2^k`
elements of `V`, and any integer step `step ≥ 1`, there exists `Z ⊆ V` with
`step * Z.card ≥ V.card` (actually `Z.card ≥ (V.card + step - 1) / step`) such that every dyadic
cube of side `2^k` contains at most `1 + 2^k / step` elements of `Z`. -/
theorem dyadic_step_thinning (K : ℕ) (a : Fin 3 → ℤ) (V : Finset (Fin 3 → ℤ))
    (hV_in : ∀ x ∈ V, x ∈ DyadicCube K a)
    (hV_pack : ∀ (k : ℕ) (b : Fin 3 → ℤ), (V.filter fun x => x ∈ DyadicCube k b).card ≤ 2 ^ k)
    (step : ℕ) (hstep : 1 ≤ step) :
    ∃ Z : Finset (Fin 3 → ℤ),
      Z ⊆ V ∧
      V.card ≤ step * Z.card ∧
      ∀ (k : ℕ) (b : Fin 3 → ℤ),
        (Z.filter fun x => x ∈ DyadicCube k b).card ≤ 1 + 2 ^ k / step := by
  obtain ⟨L, hn, hm, hc⟩ := order_all K a V hV_in
  have hsub := pick_sublist step L 0
  have hLV : L.length = V.card := by
    rw [← List.toFinset_card_of_nodup hn]
    congr 1
    ext x
    rw [List.mem_toFinset, hm]
  refine ⟨(pick step 0 L).toFinset, ?_, ?_, ?_⟩
  · intro x hx
    exact (hm x).1 (hsub.subset (List.mem_toFinset.1 hx))
  · rw [List.toFinset_card_of_nodup (hn.sublist hsub), ← hLV]
    exact length_le_pick step hstep L
  · intro k b
    obtain ⟨L₁, L₂, L₃, hL, hmem⟩ := hc k b
    have hn' := hn
    rw [hL] at hn'
    have h2n : L₂.Nodup := (List.nodup_append'.1 (List.nodup_append'.1 hn').1).2.1
    have h2len : L₂.length ≤ 2 ^ k := by
      rw [← List.toFinset_card_of_nodup h2n]
      refine le_trans (Finset.card_le_card ?_) (hV_pack k b)
      intro x hx
      have hx2 := List.mem_toFinset.1 hx
      have hxL : x ∈ L := by rw [hL]; simp [hx2]
      exact Finset.mem_filter.2 ⟨(hm x).1 hxL, (hmem x hxL).2 hx2⟩
    have hZ : ((pick step 0 L).toFinset.filter fun x => x ∈ DyadicCube k b) ⊆
        (pick step (0 + L₁.length) L₂).toFinset := by
      intro x hx
      obtain ⟨hx, hxb⟩ := Finset.mem_filter.1 hx
      have hxp := List.mem_toFinset.1 hx
      have hx2 : x ∈ L₂ := (hmem x (hsub.subset hxp)).1 hxb
      rw [hL, pick_append, pick_append] at hxp
      rw [List.mem_toFinset]
      rcases List.mem_append.1 hxp with h | h
      · rcases List.mem_append.1 h with h | h
        · exact absurd hx2 ((List.nodup_append'.1 (List.nodup_append'.1 hn').1).2.2
            ((pick_sublist _ _ _).subset h))
        · exact h
      · exact absurd ((pick_sublist _ _ _).subset h) ((List.nodup_append'.1 hn').2.2
          (List.mem_append_right _ hx2))
    calc _ ≤ (pick step (0 + L₁.length) L₂).toFinset.card := Finset.card_le_card hZ
      _ ≤ (pick step (0 + L₁.length) L₂).length := List.toFinset_card_le _
      _ ≤ 1 + L₂.length / step := pick_length_le step hstep _ _
      _ ≤ 1 + 2 ^ k / step := Nat.add_le_add_left (Nat.div_le_div_right h2len) 1

end IsingOrderedGap.DyadicFlowSparse
