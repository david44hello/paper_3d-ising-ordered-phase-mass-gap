-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Earlier material and modification notices are listed in NOTICE.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Real.Basic

/-!
# Discrete Relative Isoperimetric Inequality and Coarea Bound in a 3D Cube

Unconditional discrete geometry engine for version 3 Appendix A.2,
Proposition A.12 (`order:block`, Step 5: "The surface"):
1. `cube3d_relative_isoperimetry`: for any subset `E ⊆ (Fin 3 → Fin N)` (`N ≥ 1`),
   the number of axis-aligned adjacent pairs `(x, y)` with `x ∈ E` and `y ∉ E` is at least
   `c_iso * min (E.card) (N^3 - E.card) ^ (2/3)` (specifically with explicit constant `c_iso = 1/6`
   via the elementary Loomis–Whitney / coordinate-line projection proof!).
2. `cube3d_discrete_coarea`: for any function `ρ : (Fin 3 → Fin N) → ℝ`, `a < b`, and `M > 0`,
   if `#{z | ρ z ≤ a} ≥ M` and `#{z | ρ z ≥ b} ≥ M`, then
   `∑_{x ~ y in cube} |ρ x - ρ y| ≥ (1 / 6) * (b - a) * M ^ (2/3)`.
-/

@[expose] public section

open Finset

namespace IsingOrderedGap.DiscreteIsoperimetry

/-- Two cells `x, y : Fin 3 → Fin N` are adjacent if they differ in exactly one coordinate by `1`. -/
def CubeAdj {N : ℕ} (x y : Fin 3 → Fin N) : Prop :=
  ∃ i : Fin 3, (∀ j : Fin 3, j ≠ i → x j = y j) ∧ ((x i).val + 1 = (y i).val ∨ (y i).val + 1 = (x i).val)

instance {N : ℕ} (x y : Fin 3 → Fin N) : Decidable (CubeAdj x y) := by
  unfold CubeAdj; infer_instance

/-- Directed boundary edge count `|∂E|` in `(Fin 3 → Fin N)`: pairs `(x, y)` with `CubeAdj x y`,
`x ∈ E`, and `y ∉ E`. -/
def boundaryCard {N : ℕ} (E : Finset (Fin 3 → Fin N)) : ℕ :=
  (Finset.univ.filter fun p : (Fin 3 → Fin N) × (Fin 3 → Fin N) =>
    CubeAdj p.1 p.2 ∧ p.1 ∈ E ∧ p.2 ∉ E).card

/-! ### Elementary counting lemmas -/

private lemma flip_exists {N : ℕ} (A : Fin N → Prop) {u v : Fin N} (hu : A u) (hv : ¬ A v) :
    ∃ p q : Fin N, A p ∧ ¬ A q ∧ (p.val + 1 = q.val ∨ q.val + 1 = p.val) := by
  by_contra hne
  have key : ∀ p q : Fin N, (p.val + 1 = q.val ∨ q.val + 1 = p.val) → A p → A q :=
    fun p q h hp => by_contra fun hq => hne ⟨p, q, hp, hq, h⟩
  have h0 : 0 < N := lt_of_le_of_lt (Nat.zero_le _) u.2
  have all : ∀ (n : ℕ) (h : n < N), (A ⟨n, h⟩ ↔ A ⟨0, h0⟩) := by
    intro n
    induction n with
    | zero => intro h; exact Iff.rfl
    | succ k ih =>
      intro h
      have hk := ih (by omega)
      constructor
      · intro h1
        exact hk.1 (key _ _ (Or.inr rfl) h1)
      · intro h1
        exact key _ _ (Or.inl rfl) (hk.2 h1)
  exact hv ((all v.1 v.2).2 ((all u.1 u.2).1 hu))

/-- Mixed rows of a planar set. -/
private def rowsM {N : ℕ} (S : Finset (Fin N × Fin N)) : Finset (Fin N) :=
  Finset.univ.filter fun y => (∃ z, (y, z) ∈ S) ∧ ∃ z, (y, z) ∉ S

/-- Mixed columns of a planar set. -/
private def colsM {N : ℕ} (S : Finset (Fin N × Fin N)) : Finset (Fin N) :=
  Finset.univ.filter fun z => (∃ y, (y, z) ∈ S) ∧ ∃ y, (y, z) ∉ S

private lemma mem_rowsM {N : ℕ} (S : Finset (Fin N × Fin N)) (y : Fin N) :
    y ∈ rowsM S ↔ (∃ z, (y, z) ∈ S) ∧ ∃ z, (y, z) ∉ S := by
  unfold rowsM
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

private lemma mem_colsM {N : ℕ} (S : Finset (Fin N × Fin N)) (z : Fin N) :
    z ∈ colsM S ↔ (∃ y, (y, z) ∈ S) ∧ ∃ y, (y, z) ∉ S := by
  unfold colsM
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

private lemma card_planar_le {N : ℕ} (S : Finset (Fin N × Fin N)) : S.card ≤ N * N := by
  have h := Finset.card_le_univ S
  rwa [Fintype.card_prod, Fintype.card_fin] at h

private lemma two_d_one {N : ℕ} (S : Finset (Fin N × Fin N))
    (h : ¬ ∃ y, ∀ z, (y, z) ∈ S) :
    S.card ≤ ((rowsM S).card + (colsM S).card) ^ 2 := by
  by_cases hc : ∃ z, ∀ y, (y, z) ∈ S
  · obtain ⟨z0, hz0⟩ := hc
    have hall : rowsM S = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro y
      rw [mem_rowsM]
      refine ⟨⟨z0, hz0 y⟩, ?_⟩
      by_contra hno
      exact h ⟨y, fun z => by_contra fun hz => hno ⟨z, hz⟩⟩
    have hR : (rowsM S).card = N := by rw [hall, Finset.card_univ, Fintype.card_fin]
    have hS := card_planar_le S
    rw [hR]
    nlinarith [Nat.zero_le (N * (colsM S).card), Nat.zero_le ((colsM S).card ^ 2)]
  · have hsub : S ⊆ rowsM S ×ˢ colsM S := by
      rintro ⟨y, z⟩ hyz
      rw [Finset.mem_product]
      refine ⟨(mem_rowsM S y).2 ⟨⟨z, hyz⟩, ?_⟩, (mem_colsM S z).2 ⟨⟨y, hyz⟩, ?_⟩⟩
      · by_contra hno
        exact h ⟨y, fun z => by_contra fun hz => hno ⟨z, hz⟩⟩
      · by_contra hno
        exact hc ⟨z, fun y => by_contra fun hy => hno ⟨y, hy⟩⟩
    have hS := Finset.card_le_card hsub
    rw [Finset.card_product] at hS
    nlinarith [Nat.zero_le ((rowsM S).card * (colsM S).card),
      Nat.zero_le ((rowsM S).card ^ 2), Nat.zero_le ((colsM S).card ^ 2)]

private lemma two_d {N : ℕ} (S : Finset (Fin N × Fin N)) :
    S.card ≤ ((rowsM S).card + (colsM S).card) ^ 2 ∨
      N * N ≤ S.card + ((rowsM S).card + (colsM S).card) ^ 2 := by
  by_cases h1 : ∃ y, ∀ z, (y, z) ∈ S
  · by_cases h2 : ∃ y, ∀ z, (y, z) ∉ S
    · left
      obtain ⟨y1, hy1⟩ := h1
      obtain ⟨y2, hy2⟩ := h2
      have hall : colsM S = Finset.univ := by
        apply Finset.eq_univ_of_forall
        intro z
        exact (mem_colsM S z).2 ⟨⟨y1, hy1 z⟩, ⟨y2, hy2 z⟩⟩
      have hC : (colsM S).card = N := by rw [hall, Finset.card_univ, Fintype.card_fin]
      have hS := card_planar_le S
      rw [hC]
      nlinarith [Nat.zero_le (N * (rowsM S).card), Nat.zero_le ((rowsM S).card ^ 2)]
    · right
      have h := two_d_one Sᶜ (by
        rintro ⟨y, hy⟩
        exact h2 ⟨y, fun z => Finset.mem_compl.1 (hy z)⟩)
      have hr : rowsM Sᶜ = rowsM S := by
        ext y
        rw [mem_rowsM, mem_rowsM]
        simp only [Finset.mem_compl, not_not]
        exact and_comm
      have hc : colsM Sᶜ = colsM S := by
        ext z
        rw [mem_colsM, mem_colsM]
        simp only [Finset.mem_compl, not_not]
        exact and_comm
      rw [hr, hc, Finset.card_compl, Fintype.card_prod, Fintype.card_fin] at h
      omega
  · exact Or.inl (two_d_one S h1)

/-- The slice `x₀ = t`. -/
private def slice {N : ℕ} (E : Finset (Fin 3 → Fin N)) (t : Fin N) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun q => ![t, q.1, q.2] ∈ E

/-- Mixed lines in direction `0`. -/
private def mix0 {N : ℕ} (E : Finset (Fin 3 → Fin N)) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun q => (∃ x, ![x, q.1, q.2] ∈ E) ∧ ∃ x, ![x, q.1, q.2] ∉ E

/-- Boundary pairs in direction `i`. -/
private def bdry {N : ℕ} (E : Finset (Fin 3 → Fin N)) (i : Fin 3) :
    Finset ((Fin 3 → Fin N) × (Fin 3 → Fin N)) :=
  Finset.univ.filter fun p => (CubeAdj p.1 p.2 ∧ p.1 ∈ E ∧ p.2 ∉ E) ∧ p.1 i ≠ p.2 i

private lemma mem_slice {N : ℕ} (E : Finset (Fin 3 → Fin N)) (t y z : Fin N) :
    (y, z) ∈ slice E t ↔ ![t, y, z] ∈ E := by
  unfold slice
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

private lemma mem_mix0 {N : ℕ} (E : Finset (Fin 3 → Fin N)) (y z : Fin N) :
    (y, z) ∈ mix0 E ↔ (∃ x, ![x, y, z] ∈ E) ∧ ∃ x, ![x, y, z] ∉ E := by
  unfold mix0
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

private lemma mem_bdry {N : ℕ} (E : Finset (Fin 3 → Fin N)) (i : Fin 3)
    (x y : Fin 3 → Fin N) :
    (x, y) ∈ bdry E i ↔ (CubeAdj x y ∧ x ∈ E ∧ y ∉ E) ∧ x i ≠ y i := by
  unfold bdry
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

private lemma vec_eta {N : ℕ} (p : Fin 3 → Fin N) : ![p 0, p 1, p 2] = p := by
  funext j
  fin_cases j <;> rfl

private lemma adj_uniq {N : ℕ} {x y : Fin 3 → Fin N} (h : CubeAdj x y) {i j : Fin 3}
    (hi : x i ≠ y i) (hj : x j ≠ y j) : i = j := by
  obtain ⟨k, hk, -⟩ := h
  have h1 : i = k := by_contra fun h => hi (hk i h)
  have h2 : j = k := by_contra fun h => hj (hk j h)
  rw [h1, h2]

private lemma bdry_disjoint {N : ℕ} (E : Finset (Fin 3 → Fin N)) {i j : Fin 3} (hij : i ≠ j) :
    Disjoint (bdry E i) (bdry E j) := by
  rw [Finset.disjoint_left]
  rintro ⟨x, y⟩ h1 h2
  rw [mem_bdry] at h1 h2
  exact hij (adj_uniq h1.1.1 h1.2 h2.2)

private lemma bdry_sum_le {N : ℕ} (E : Finset (Fin 3 → Fin N)) :
    (bdry E 0).card + (bdry E 1).card + (bdry E 2).card ≤ boundaryCard E := by
  have h01 : Disjoint (bdry E 0) (bdry E 1) := bdry_disjoint E (by decide)
  have h02 : Disjoint (bdry E 0 ∪ bdry E 1) (bdry E 2) := by
    rw [Finset.disjoint_union_left]
    exact ⟨bdry_disjoint E (by decide), bdry_disjoint E (by decide)⟩
  rw [← Finset.card_union_of_disjoint h01, ← Finset.card_union_of_disjoint h02]
  unfold boundaryCard
  apply Finset.card_le_card
  rintro ⟨x, y⟩ h
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  rw [Finset.mem_union, Finset.mem_union, mem_bdry, mem_bdry, mem_bdry] at h
  rcases h with (h | h) | h
  · exact h.1
  · exact h.1
  · exact h.1

private lemma fin_ne {N : ℕ} {u v : Fin N} (h : u.val + 1 = v.val ∨ v.val + 1 = u.val) :
    u ≠ v := by
  intro huv
  rw [huv] at h
  omega

private lemma adj0 {N : ℕ} {u v : Fin N} (y z : Fin N)
    (h : u.val + 1 = v.val ∨ v.val + 1 = u.val) : CubeAdj ![u, y, z] ![v, y, z] := by
  refine ⟨0, ?_, h⟩
  intro j hj
  fin_cases j
  · exact absurd rfl hj
  · rfl
  · rfl

private lemma adj1 {N : ℕ} {u v : Fin N} (x z : Fin N)
    (h : u.val + 1 = v.val ∨ v.val + 1 = u.val) : CubeAdj ![x, u, z] ![x, v, z] := by
  refine ⟨1, ?_, h⟩
  intro j hj
  fin_cases j
  · rfl
  · exact absurd rfl hj
  · rfl

private lemma adj2 {N : ℕ} {u v : Fin N} (x y : Fin N)
    (h : u.val + 1 = v.val ∨ v.val + 1 = u.val) : CubeAdj ![x, y, u] ![x, y, v] := by
  refine ⟨2, ?_, h⟩
  intro j hj
  fin_cases j
  · rfl
  · rfl
  · exact absurd rfl hj

private lemma mix0_le {N : ℕ} (E : Finset (Fin 3 → Fin N)) :
    (mix0 E).card ≤ (bdry E 0).card := by
  apply Finset.card_le_card_of_surjOn (fun p => (p.1 1, p.1 2))
  rintro ⟨y, z⟩ hq
  have hq' := (mem_mix0 E y z).1 (Finset.mem_coe.1 hq)
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := hq'
  obtain ⟨p, q, hp, hq, hpq⟩ := flip_exists (fun x => ![x, y, z] ∈ E) hu hv
  refine ⟨(![p, y, z], ![q, y, z]), ?_, rfl⟩
  exact Finset.mem_coe.2 ((mem_bdry E 0 _ _).2 ⟨⟨adj0 y z hpq, hp, hq⟩, fin_ne hpq⟩)

private lemma cols_le {N : ℕ} (E : Finset (Fin 3 → Fin N)) :
    ∑ t, (colsM (slice E t)).card ≤ (bdry E 1).card := by
  rw [← Finset.card_sigma]
  apply Finset.card_le_card_of_surjOn (fun p => (⟨p.1 0, p.1 2⟩ : (_ : Fin N) × Fin N))
  rintro ⟨t, z⟩ hq
  have hq' := (mem_colsM _ _).1 (Finset.mem_sigma.1 (Finset.mem_coe.1 hq)).2
  simp only [mem_slice] at hq'
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := hq'
  obtain ⟨p, q, hp, hq, hpq⟩ := flip_exists (fun x => ![t, x, z] ∈ E) hu hv
  refine ⟨(![t, p, z], ![t, q, z]), ?_, rfl⟩
  exact Finset.mem_coe.2 ((mem_bdry E 1 _ _).2 ⟨⟨adj1 t z hpq, hp, hq⟩, fin_ne hpq⟩)

private lemma rows_le {N : ℕ} (E : Finset (Fin 3 → Fin N)) :
    ∑ t, (rowsM (slice E t)).card ≤ (bdry E 2).card := by
  rw [← Finset.card_sigma]
  apply Finset.card_le_card_of_surjOn (fun p => (⟨p.1 0, p.1 1⟩ : (_ : Fin N) × Fin N))
  rintro ⟨t, y⟩ hq
  have hq' := (mem_rowsM _ _).1 (Finset.mem_sigma.1 (Finset.mem_coe.1 hq)).2
  simp only [mem_slice] at hq'
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := hq'
  obtain ⟨p, q, hp, hq, hpq⟩ := flip_exists (fun x => ![t, y, x] ∈ E) hu hv
  refine ⟨(![t, y, p], ![t, y, q]), ?_, rfl⟩
  exact Finset.mem_coe.2 ((mem_bdry E 2 _ _).2 ⟨⟨adj2 t y hpq, hp, hq⟩, fin_ne hpq⟩)

private lemma boundary_ge {N : ℕ} (E : Finset (Fin 3 → Fin N)) :
    (mix0 E).card + ∑ t, ((rowsM (slice E t)).card + (colsM (slice E t)).card) ≤
      boundaryCard E := by
  rw [Finset.sum_add_distrib]
  have h0 := mix0_le E
  have h1 := cols_le E
  have h2 := rows_le E
  have h3 := bdry_sum_le E
  omega

private lemma slice_diff {N : ℕ} (E : Finset (Fin 3 → Fin N)) (t t' : Fin N) :
    (slice E t).card ≤ (slice E t').card + (mix0 E).card := by
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le (slice E t') (mix0 E))
  rintro ⟨y, z⟩ h
  rw [Finset.mem_union]
  by_cases h' : (y, z) ∈ slice E t'
  · exact Or.inl h'
  · right
    rw [mem_slice] at h h'
    exact (mem_mix0 E y z).2 ⟨⟨t, h⟩, ⟨t', h'⟩⟩

private lemma slice_sum {N : ℕ} (E : Finset (Fin 3 → Fin N)) :
    ∑ t, (slice E t).card = E.card := by
  rw [← Finset.card_sigma]
  symm
  apply Finset.card_bij
    (fun (p : Fin 3 → Fin N) _ => (⟨p 0, (p 1, p 2)⟩ : (_ : Fin N) × (Fin N × Fin N)))
  · intro p hp
    rw [Finset.mem_sigma]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [mem_slice, vec_eta]
    exact hp
  · intro p _ q _ h
    have h0 : p 0 = q 0 := congrArg (fun w => w.1) h
    have h1 : p 1 = q 1 := congrArg (fun w => w.2.1) h
    have h2 : p 2 = q 2 := congrArg (fun w => w.2.2) h
    rw [← vec_eta p, ← vec_eta q, h0, h1, h2]
  · rintro ⟨t, y, z⟩ h
    exact ⟨![t, y, z], (mem_slice E t y z).1 (Finset.mem_sigma.1 h).2, rfl⟩
/-! ### The numerical core -/

private lemma num_core {N : ℕ} (hN : 1 ≤ N) (s b : Fin N → ℝ) (D r : ℝ)
    (hs : ∀ t, 0 ≤ s t) (hb : ∀ t, 0 ≤ b t)
    (h2 : ∀ t, s t ≤ b t ^ 2 ∨ (N : ℝ) ^ 2 ≤ s t + b t ^ 2)
    (hD : ∀ t t', s t - s t' ≤ D) (hr : 0 ≤ r)
    (hsum : ∑ t, s t = r ^ 3) (hhalf : 2 * r ^ 3 ≤ (N : ℝ) ^ 3) :
    r ^ 2 ≤ 6 * (D + ∑ t, b t) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hr3 : 0 ≤ r ^ 3 := pow_nonneg hr 3
  have hrN : r ≤ (N : ℝ) := by
    by_contra hlt
    have hlt' : (N : ℝ) < r := lt_of_not_ge hlt
    have h3 : (N : ℝ) ^ 3 < r ^ 3 := pow_lt_pow_left₀ hlt' (by linarith) (by norm_num)
    linarith
  have hrN2 : r ^ 2 ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ hr hrN 2
  have hD0 : 0 ≤ D := by
    have h := hD ⟨0, hN⟩ ⟨0, hN⟩
    linarith
  have hB0 : 0 ≤ ∑ t, b t := Finset.sum_nonneg fun t _ => hb t
  by_cases hsmall : ∀ t, s t ≤ r ^ 2 ∧ s t ≤ (N : ℝ) ^ 2 / 2
  · have hterm : ∀ t, s t ≤ r * b t := by
      intro t
      obtain ⟨h1, h3⟩ := hsmall t
      have h4 : s t ≤ b t ^ 2 := by
        rcases h2 t with h | h
        · exact h
        · linarith
      have h5 : s t ^ 2 ≤ (r * b t) ^ 2 := by
        have h6 : s t * s t ≤ r ^ 2 * b t ^ 2 :=
          mul_le_mul h1 h4 (hs t) (sq_nonneg r)
        calc s t ^ 2 = s t * s t := by ring
          _ ≤ r ^ 2 * b t ^ 2 := h6
          _ = (r * b t) ^ 2 := by ring
      exact le_of_sq_le_sq h5 (mul_nonneg hr (hb t))
    have h7 : r ^ 3 ≤ r * ∑ t, b t := by
      rw [← hsum, Finset.mul_sum]
      exact Finset.sum_le_sum fun t _ => hterm t
    rcases eq_or_lt_of_le hr with h0 | h0
    · rw [← h0]
      nlinarith
    · have h8 : r * r ^ 2 ≤ r * ∑ t, b t := by
        calc r * r ^ 2 = r ^ 3 := by ring
          _ ≤ _ := h7
      have h9 : r ^ 2 ≤ ∑ t, b t := le_of_mul_le_mul_left h8 h0
      linarith
  · have hbig : ∃ t, r ^ 2 / 2 ≤ s t := by
      by_contra hno
      apply hsmall
      intro t
      have h : s t < r ^ 2 / 2 := lt_of_not_ge fun h => hno ⟨t, h⟩
      have h' : 0 ≤ r ^ 2 := sq_nonneg r
      constructor <;> linarith
    obtain ⟨t1, ht1⟩ := hbig
    by_cases hlow : ∃ t, s t ≤ r ^ 2 / 4
    · obtain ⟨t0, ht0⟩ := hlow
      have h := hD t1 t0
      linarith
    · have hlow' : ∀ t, r ^ 2 / 4 ≤ s t := fun t =>
        le_of_lt (lt_of_not_ge fun h => hlow ⟨t, h⟩)
      have hmin : ∃ t, s t ≤ (N : ℝ) ^ 2 / 2 := by
        by_contra hno
        have hgt : ∀ t, (N : ℝ) ^ 2 / 2 < s t := fun t =>
          lt_of_not_ge fun h => hno ⟨t, h⟩
        have hlt : ∑ _t : Fin N, (N : ℝ) ^ 2 / 2 < ∑ t, s t :=
          Finset.sum_lt_sum_of_nonempty ⟨⟨0, hN⟩, Finset.mem_univ _⟩ fun t _ => hgt t
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum] at hlt
        have h' : (N : ℝ) * ((N : ℝ) ^ 2 / 2) = (N : ℝ) ^ 3 / 2 := by ring
        rw [h'] at hlt
        linarith
      obtain ⟨t0, ht0⟩ := hmin
      by_cases hhigh : ∃ t, 3 / 4 * (N : ℝ) ^ 2 ≤ s t
      · obtain ⟨t2, ht2⟩ := hhigh
        have h := hD t2 t0
        linarith
      · have hhigh' : ∀ t, s t < 3 / 4 * (N : ℝ) ^ 2 := fun t =>
          lt_of_not_ge fun h => hhigh ⟨t, h⟩
        have hbt : ∀ t, r / 2 ≤ b t := by
          intro t
          have h3 : (r / 2) ^ 2 ≤ b t ^ 2 := by
            have h4 : (r / 2) ^ 2 = r ^ 2 / 4 := by ring
            have h5 := hlow' t
            have h6 := hhigh' t
            rw [h4]
            rcases h2 t with h | h <;> linarith
          exact le_of_sq_le_sq h3 (hb t)
        have h7 : ∑ _t : Fin N, r / 2 ≤ ∑ t, b t := Finset.sum_le_sum fun t _ => hbt t
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h7
        have h8 : r * r ≤ (N : ℝ) * r := mul_le_mul_of_nonneg_right hrN hr
        nlinarith

private lemma iso_core {N : ℕ} (hN : 1 ≤ N) (E : Finset (Fin 3 → Fin N)) (r : ℝ) (hr : 0 ≤ r)
    (hr3 : r ^ 3 = ((min E.card (N ^ 3 - E.card) : ℕ) : ℝ)) :
    r ^ 2 ≤ 6 * (boundaryCard E : ℝ) := by
  have hsumN := slice_sum E
  have hcard : E.card ≤ N ^ 3 := by
    have h := Finset.card_le_univ E
    rwa [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h
  set s : Fin N → ℝ := fun t => ((slice E t).card : ℝ) with hsdef
  set b : Fin N → ℝ :=
    fun t => (((rowsM (slice E t)).card + (colsM (slice E t)).card : ℕ) : ℝ) with hbdef
  have hsumR : ∑ t, s t = (E.card : ℝ) := by
    rw [← hsumN, Nat.cast_sum]
  have hs : ∀ t, 0 ≤ s t := fun t => Nat.cast_nonneg _
  have hb : ∀ t, 0 ≤ b t := fun t => Nat.cast_nonneg _
  have hsN : ∀ t, s t ≤ (N : ℝ) ^ 2 := by
    intro t
    have h : (slice E t).card ≤ N ^ 2 := by
      rw [sq]
      exact card_planar_le _
    have h' : ((slice E t).card : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast h
    exact h'
  have h2 : ∀ t, s t ≤ b t ^ 2 ∨ (N : ℝ) ^ 2 ≤ s t + b t ^ 2 := by
    intro t
    rcases two_d (slice E t) with h | h
    · left
      have h' : ((slice E t).card : ℝ) ≤
          (((rowsM (slice E t)).card + (colsM (slice E t)).card : ℕ) : ℝ) ^ 2 := by
        exact_mod_cast h
      exact h'
    · right
      rw [← sq] at h
      have h' : (N : ℝ) ^ 2 ≤ ((slice E t).card : ℝ) +
          (((rowsM (slice E t)).card + (colsM (slice E t)).card : ℕ) : ℝ) ^ 2 := by
        exact_mod_cast h
      exact h'
  have hD : ∀ t t', s t - s t' ≤ ((mix0 E).card : ℝ) := by
    intro t t'
    have h : ((slice E t).card : ℝ) ≤ ((slice E t').card : ℝ) + ((mix0 E).card : ℝ) := by
      exact_mod_cast slice_diff E t t'
    have h' : s t ≤ s t' + ((mix0 E).card : ℝ) := h
    linarith
  have hB : ((mix0 E).card : ℝ) + ∑ t, b t ≤ (boundaryCard E : ℝ) := by
    have h := boundary_ge E
    have h' : (((mix0 E).card +
        ∑ t, ((rowsM (slice E t)).card + (colsM (slice E t)).card) : ℕ) : ℝ) ≤
        (boundaryCard E : ℝ) := Nat.cast_le.2 h
    rw [Nat.cast_add, Nat.cast_sum] at h'
    exact h'
  rcases le_total E.card (N ^ 3 - E.card) with hle | hle
  · rw [min_eq_left hle] at hr3
    have hhalf : 2 * r ^ 3 ≤ (N : ℝ) ^ 3 := by
      rw [hr3]
      have h : 2 * E.card ≤ N ^ 3 := by omega
      exact_mod_cast h
    have h := num_core hN s b _ r hs hb h2 hD hr (by rw [hsumR, hr3]) hhalf
    linarith
  · rw [min_eq_right hle, Nat.cast_sub hcard, Nat.cast_pow] at hr3
    have hhalf : 2 * r ^ 3 ≤ (N : ℝ) ^ 3 := by
      rw [hr3]
      have h : N ^ 3 ≤ 2 * E.card := by omega
      have h' : (N : ℝ) ^ 3 ≤ 2 * (E.card : ℝ) := by exact_mod_cast h
      linarith
    have h := num_core hN (fun t => (N : ℝ) ^ 2 - s t) b ((mix0 E).card : ℝ) r
      (fun t => sub_nonneg.2 (hsN t)) hb
      (fun t => by
        rcases h2 t with h | h
        · right
          show (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 - s t + b t ^ 2
          linarith
        · left
          show (N : ℝ) ^ 2 - s t ≤ b t ^ 2
          linarith)
      (fun t t' => by
        have h := hD t' t
        show (N : ℝ) ^ 2 - s t - ((N : ℝ) ^ 2 - s t') ≤ _
        linarith)
      hr
      (by
        rw [Finset.sum_sub_distrib, hsumR, hr3, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        ring)
      hhalf
    linarith

/-- **Discrete relative isoperimetric inequality in a 3D grid cube `(Fin 3 → Fin N)`:**
for every `N ≥ 1` and every `E ⊆ (Fin 3 → Fin N)`,
  `(1 / 6 : ℝ) * (min E.card (N ^ 3 - E.card) : ℝ) ^ ((2 : ℝ) / 3) ≤ (boundaryCard E : ℝ)`.
(Proved by the elementary Bollobás–Leader / Loomis–Whitney coordinate-line argument:
partition into bad lines containing both `E` and `Eᶜ` vs full/empty lines; either many lines are
mixed, each contributing `≥ 1` boundary edge, or the full-line projections in all three directions
have `≥ |E|/2` full lines, contradicting the `Eᶜ` lower bound via Loomis–Whitney!) -/
theorem cube3d_relative_isoperimetry {N : ℕ} (hN : 1 ≤ N) (E : Finset (Fin 3 → Fin N)) :
    (1 / 6 : ℝ) * ((min E.card (N ^ 3 - E.card) : ℕ) : ℝ) ^ ((2 : ℝ) / 3) ≤
      (boundaryCard E : ℝ) := by
  have hm : (0 : ℝ) ≤ ((min E.card (N ^ 3 - E.card) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hr3 : ((((min E.card (N ^ 3 - E.card) : ℕ) : ℝ)) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) =
      ((min E.card (N ^ 3 - E.card) : ℕ) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm]
    norm_num
  have hr2 : ((((min E.card (N ^ 3 - E.card) : ℕ) : ℝ)) ^ ((1 : ℝ) / 3)) ^ (2 : ℕ) =
      ((min E.card (N ^ 3 - E.card) : ℕ) : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm]
    congr 1
    norm_num
  have h := iso_core hN E _ (Real.rpow_nonneg hm ((1 : ℝ) / 3)) hr3
  rw [hr2] at h
  linarith

/-! ### The coarea step -/

/-- Truncated positive increments, summed over adjacent pairs. -/
private noncomputable def trunc {N : ℕ} (ρ : (Fin 3 → Fin N) → ℝ) (t : ℝ) : ℝ :=
  ∑ p ∈ Finset.univ.filter (fun p : (Fin 3 → Fin N) × (Fin 3 → Fin N) => CubeAdj p.1 p.2),
    max (min (ρ p.2) t - ρ p.1) 0

private lemma trunc_nonneg {N : ℕ} (ρ : (Fin 3 → Fin N) → ℝ) (t : ℝ) : 0 ≤ trunc ρ t :=
  Finset.sum_nonneg fun _ _ => le_max_right _ _

private lemma trunc_le {N : ℕ} (ρ : (Fin 3 → Fin N) → ℝ) (t : ℝ) :
    trunc ρ t ≤
      ∑ p ∈ Finset.univ.filter (fun p : (Fin 3 → Fin N) × (Fin 3 → Fin N) => CubeAdj p.1 p.2),
        |ρ p.1 - ρ p.2| := by
  apply Finset.sum_le_sum
  intro p _
  apply max_le _ (abs_nonneg _)
  have h1 := min_le_left (ρ p.2) t
  have h2 := neg_abs_le (ρ p.1 - ρ p.2)
  linarith

private lemma trunc_step {N : ℕ} (ρ : (Fin 3 → Fin N) → ℝ) {t' t : ℝ} (htt : t' ≤ t)
    (hgap : ∀ z, t' < ρ z → t ≤ ρ z) :
    trunc ρ t' +
      (t - t') * (boundaryCard (Finset.univ.filter fun z : Fin 3 → Fin N => ρ z ≤ t') : ℝ) ≤
      trunc ρ t := by
  have hcard : (t - t') *
      (boundaryCard (Finset.univ.filter fun z : Fin 3 → Fin N => ρ z ≤ t') : ℝ) =
      ∑ p ∈ Finset.univ.filter (fun p : (Fin 3 → Fin N) × (Fin 3 → Fin N) => CubeAdj p.1 p.2),
        if ρ p.1 ≤ t' ∧ t' < ρ p.2 then (t - t') else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, Finset.filter_filter]
    unfold boundaryCard
    congr 3
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
  rw [hcard]
  unfold trunc
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p _
  by_cases h : ρ p.1 ≤ t' ∧ t' < ρ p.2
  · rw [ite_eq_left h, min_eq_right h.2.le, min_eq_right (hgap _ h.2),
      max_eq_left (by linarith [h.1]), max_eq_left (by linarith [h.1])]
    linarith
  · rw [ite_eq_right h, add_zero]
    exact max_le_max (sub_le_sub_right (min_le_min le_rfl htt) _) le_rfl

private lemma trunc_ge {N : ℕ} (ρ : (Fin 3 → Fin N) → ℝ) {a b c : ℝ}
    (hc : ∀ t, a ≤ t → t < b →
      c ≤ (boundaryCard (Finset.univ.filter fun z : Fin 3 → Fin N => ρ z ≤ t) : ℝ))
    (V : Finset ℝ) (haV : a ∈ V) (hV : ∀ z, ρ z ∈ V) :
    ∀ (n : ℕ) (t : ℝ), t ∈ V → a ≤ t → t ≤ b → (V.filter fun v => v < t).card ≤ n →
      (t - a) * c ≤ trunc ρ t := by
  intro n
  induction n with
  | zero =>
    intro t _ hat _ hn
    have hta : t = a := by
      rcases eq_or_lt_of_le hat with h | h
      · exact h.symm
      · exfalso
        have hmem : a ∈ V.filter fun v => v < t := Finset.mem_filter.2 ⟨haV, h⟩
        have := Finset.card_pos.2 ⟨a, hmem⟩
        omega
    rw [hta, sub_self, zero_mul]
    exact trunc_nonneg ρ a
  | succ n ih =>
    intro t htV hat htb hn
    rcases eq_or_lt_of_le hat with h | h
    · rw [← h, sub_self, zero_mul]
      exact trunc_nonneg ρ a
    · have hmem : a ∈ V.filter fun v => v < t := Finset.mem_filter.2 ⟨haV, h⟩
      obtain ⟨t', ht', hmax⟩ :=
        Finset.exists_max_image (V.filter fun v => v < t) (fun v => v) ⟨a, hmem⟩
      have ht'V := (Finset.mem_filter.1 ht').1
      have ht't : t' < t := (Finset.mem_filter.1 ht').2
      have hat' : a ≤ t' := hmax a hmem
      have hlt : (V.filter fun v => v < t').card < (V.filter fun v => v < t).card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨t', ht', fun h' => lt_irrefl _ (Finset.mem_filter.1 h').2⟩
        · intro v hv
          have hv' := Finset.mem_filter.1 hv
          exact Finset.mem_filter.2 ⟨hv'.1, lt_trans hv'.2 ht't⟩
      have h1 := ih t' ht'V hat' (le_trans ht't.le htb) (by omega)
      have h2 := trunc_step ρ ht't.le (fun z hz => by
        by_contra hno
        have hzt : ρ z < t := lt_of_not_ge hno
        have h3 : ρ z ≤ t' := hmax (ρ z) (Finset.mem_filter.2 ⟨hV z, hzt⟩)
        linarith)
      have h3 := mul_le_mul_of_nonneg_left (hc t' hat' (lt_of_lt_of_le ht't htb))
        (sub_nonneg.2 ht't.le)
      have h4 : (t - a) * c = (t' - a) * c + (t - t') * c := by ring
      linarith

private lemma level_card {N : ℕ} (ρ : (Fin 3 → Fin N) → ℝ) {a b : ℝ} {M : ℕ}
    (hlow : M ≤ (Finset.univ.filter fun z : Fin 3 → Fin N => ρ z ≤ a).card)
    (hhigh : M ≤ (Finset.univ.filter fun z : Fin 3 → Fin N => b ≤ ρ z).card)
    {t : ℝ} (hat : a ≤ t) (htb : t < b) :
    M ≤ min (Finset.univ.filter fun z : Fin 3 → Fin N => ρ z ≤ t).card
      (N ^ 3 - (Finset.univ.filter fun z : Fin 3 → Fin N => ρ z ≤ t).card) := by
  apply le_min
  · refine le_trans hlow (Finset.card_le_card ?_)
    intro z hz
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, le_trans (Finset.mem_filter.1 hz).2 hat⟩
  · have hdis : Disjoint (Finset.univ.filter fun z : Fin 3 → Fin N => ρ z ≤ t)
        (Finset.univ.filter fun z : Fin 3 → Fin N => b ≤ ρ z) := by
      rw [Finset.disjoint_left]
      intro z h1 h2
      have h1' := (Finset.mem_filter.1 h1).2
      have h2' := (Finset.mem_filter.1 h2).2
      linarith
    have h := Finset.card_le_univ ((Finset.univ.filter fun z : Fin 3 → Fin N => ρ z ≤ t) ∪
        (Finset.univ.filter fun z : Fin 3 → Fin N => b ≤ ρ z))
    rw [Finset.card_union_of_disjoint hdis, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin] at h
    omega

/-- **Discrete coarea lower bound on `(Fin 3 → Fin N)` (Proposition A.12 Step 5):**
if `a < b` and `ρ : (Fin 3 → Fin N) → ℝ` satisfies `#{z | ρ z ≤ a} ≥ M` and `#{z | ρ z ≥ b} ≥ M`,
then the sum of `|ρ x - ρ y|` over all adjacent cell pairs `(x, y)` in the cube is at least
`(1 / 6) * (b - a) * M ^ (2/3)`. -/
theorem cube3d_discrete_coarea {N : ℕ} (hN : 1 ≤ N) (ρ : (Fin 3 → Fin N) → ℝ)
    {a b : ℝ} (hab : a < b) {M : ℕ}
    (hlow : M ≤ (Finset.univ.filter fun z : Fin 3 → Fin N => ρ z ≤ a).card)
    (hhigh : M ≤ (Finset.univ.filter fun z : Fin 3 → Fin N => b ≤ ρ z).card) :
    (1 / 6 : ℝ) * (b - a) * (M : ℝ) ^ ((2 : ℝ) / 3) ≤
      ∑ p ∈ Finset.univ.filter (fun p : (Fin 3 → Fin N) × (Fin 3 → Fin N) => CubeAdj p.1 p.2),
        |ρ p.1 - ρ p.2| := by
  have hc : ∀ t, a ≤ t → t < b → (1 / 6 : ℝ) * (M : ℝ) ^ ((2 : ℝ) / 3) ≤
      (boundaryCard (Finset.univ.filter fun z : Fin 3 → Fin N => ρ z ≤ t) : ℝ) := by
    intro t hat htb
    have h1 := cube3d_relative_isoperimetry hN
      (Finset.univ.filter fun z : Fin 3 → Fin N => ρ z ≤ t)
    have h2 := Real.rpow_le_rpow (Nat.cast_nonneg M)
      (Nat.cast_le (α := ℝ).2 (level_card ρ hlow hhigh hat htb))
      (by norm_num : (0 : ℝ) ≤ (2 : ℝ) / 3)
    linarith
  have h := trunc_ge ρ hc (insert a (insert b (Finset.univ.image ρ)))
    (Finset.mem_insert_self _ _)
    (fun z => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem ρ (Finset.mem_univ z))))
    _ b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hab.le le_rfl le_rfl
  have h' := trunc_le ρ b
  have h'' : (1 / 6 : ℝ) * (b - a) * (M : ℝ) ^ ((2 : ℝ) / 3) =
      (b - a) * ((1 / 6 : ℝ) * (M : ℝ) ^ ((2 : ℝ) / 3)) := by ring
  rw [h'']
  exact le_trans h h'

end IsingOrderedGap.DiscreteIsoperimetry
