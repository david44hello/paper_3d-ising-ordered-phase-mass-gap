-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppB_CapacityChain
public import IsingOrderedGap.Proofs.AppB_B10Joint

/-!
# Appendix B.2 — Marked components on the terminal subgraph

The couplings may vanish on deleted bonds. The component is recorded in lattice
coordinates so that the visit test is the same before and after deletion.
-/

@[expose] public section

open scoped Classical
open IsingOrderedGap.AppBFull IsingOrderedGap.RandomCurrentMeet

namespace IsingOrderedGap.AppBB10

/-- Two-current weight of the origin component on the subgraph with couplings `K`. -/
noncomputable def subWeight {M : ℕ} {x : Site}
    (h0 : (0 : Site) ∈ cube M) (hx : x ∈ cube M)
    (K : BoxEdge M → ℝ) (hK : ∀ e, 0 ≤ K e) (C : Finset Site) : ℝ :=
  let G := boxSubEdgeGraph M K hK
  let v₀ : cube M := ⟨0, h0⟩
  let vx : cube M := ⟨x, hx⟩
  let A : Finset (cube M) := if v₀ = vx then ∅ else {v₀, vx}
  G.twoCurrentEventWeight A (fun n m =>
      (clusterIn G Finset.univ {v₀} n m).map ⟨Subtype.val, Subtype.val_injective⟩ = C) /
    ((2 : ℝ) ^ (-(2 * Fintype.card (cube M) : ℤ)) *
      G.partFnOn Finset.univ Finset.univ (fun _ => true) ^ 2)

theorem subWeight_full (β : ℝ) (M : ℕ) {x : Site}
    (h0 : (0 : Site) ∈ cube M) (hx : x ∈ cube M) (C : Finset Site) :
    subWeight h0 hx (fun _ => max β 0) (fun _ => le_max_right _ _) C =
      pairWeight β M h0 hx C := by
  rfl

section EventWeights

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : EdgeGraph V E) (A : Finset V)

private lemma pair_event_nonneg (ev : CurrentConfig E → CurrentConfig E → Prop) :
    0 ≤ G.twoCurrentEventWeight A ev := by
  unfold EdgeGraph.twoCurrentEventWeight
  refine Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun m _ => ?_
  split
  · exact mul_nonneg (G.currWeight_nonneg _ n) (G.currWeight_nonneg _ m)
  · exact le_rfl

/-- A pair contributes once exactly when its recorded value belongs to `S`. -/
private lemma sum_by_value {α : Type*} [DecidableEq α] (S : Finset α) (Z : ℝ)
    (f : CurrentConfig E → CurrentConfig E → α)
    (ev : CurrentConfig E → CurrentConfig E → Prop) (he : ∀ n m, f n m ∈ S ↔ ev n m) :
    (∑ i ∈ S, G.twoCurrentEventWeight A (fun n m => f n m = i) / Z) =
      G.twoCurrentEventWeight A ev / Z := by
  rw [← Finset.sum_div]
  apply congrArg (· / Z)
  unfold EdgeGraph.twoCurrentEventWeight
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hn : G.hasSources Finset.univ n A <;>
    by_cases hm : G.hasSources Finset.univ m ∅ <;>
    simp [hn, hm, Finset.sum_ite_eq, he]

/-- Summing out the vacuum leaves a spin product of absolute value one in the
remaining current's spin expansion. This also covers the empty source set. -/
private lemma total_pair_le_one :
    G.twoCurrentEventWeight A (fun _ _ => True) /
      ((2 : ℝ) ^ (-(2 * Fintype.card V : ℤ)) *
        G.partFnOn Finset.univ Finset.univ (fun _ => true) ^ 2) ≤ 1 := by
  let Z := (2 : ℝ) ^ (-(Fintype.card V : ℤ)) *
    G.partFnOn Finset.univ Finset.univ (fun _ => true)
  have hZ : 0 < Z := mul_pos (by positivity) (G.partFnOn_pos _ _ _)
  have hvac : (∑ m : CurrentConfig E, if G.hasSources Finset.univ m ∅
      then G.currWeight Finset.univ m else 0) = Z := by
    unfold Z
    rw [sum_currWeight_hasSources_eq, partFnOn_univ_eq]
    simp
  have hden : (2 : ℝ) ^ (-(2 * Fintype.card V : ℤ)) *
      G.partFnOn Finset.univ Finset.univ (fun _ => true) ^ 2 = Z * Z := by
    rw [← sq]
    unfold Z
    rw [mul_pow, sq ((2 : ℝ) ^ _), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      two_mul, neg_add]
  have hnum : G.twoCurrentEventWeight A (fun _ _ => True) =
      (∑ n : CurrentConfig E, if G.hasSources Finset.univ n A
        then G.currWeight Finset.univ n else 0) * Z := by
    rw [← hvac, Finset.sum_mul]
    unfold EdgeGraph.twoCurrentEventWeight
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hn : G.hasSources Finset.univ n A <;>
      by_cases hm : G.hasSources Finset.univ m ∅ <;> simp [hn, hm]
  rw [hnum, hden, mul_div_mul_right _ _ hZ.ne', div_le_one hZ]
  unfold Z
  rw [sum_currWeight_hasSources_eq, partFnOn_univ_eq]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => ?_) (by positivity)
  refine mul_le_of_le_one_right (Real.exp_pos _).le ((le_abs_self _).trans ?_)
  rw [Finset.abs_prod]
  refine le_of_eq (Finset.prod_eq_one fun v _ => ?_)
  cases σ v <;> norm_num [spin]

end EventWeights

theorem subWeight_nonneg {M : ℕ} {x : Site}
    (h0 : (0 : Site) ∈ cube M) (hx : x ∈ cube M)
    (K : BoxEdge M → ℝ) (hK : ∀ e, 0 ≤ K e) (C : Finset Site) :
    0 ≤ subWeight h0 hx K hK C := by
  unfold subWeight
  dsimp only
  exact div_nonneg (pair_event_nonneg _ _ _) (mul_nonneg (by positivity) (sq_nonneg _))

private lemma map_subset_box {M : ℕ} (S : Finset (cube M)) :
    S.map (⟨Subtype.val, Subtype.val_injective⟩ : cube M ↪ Site) ∈ (cube M).powerset := by
  apply Finset.mem_powerset.mpr
  intro z hz
  obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hz
  exact w.2

theorem subWeight_bound {M : ℕ} {x : Site}
    (h0 : (0 : Site) ∈ cube M) (hx : x ∈ cube M)
    (K : BoxEdge M → ℝ) (hK : ∀ e, 0 ≤ K e) :
    (∑ C ∈ (cube M).powerset, subWeight h0 hx K hK C) ≤ 1 := by
  unfold subWeight
  dsimp only
  refine (sum_by_value _ _ _ _ _ (fun _ _ => True) ?_).le.trans (total_pair_le_one _ _)
  exact fun _ _ => iff_true_intro (map_subset_box _)

/-- The visit event on the terminal subgraph with the normalization of B.3. -/
theorem subWeight_visit {M : ℕ} {x : Site}
    (h0 : (0 : Site) ∈ cube M) (hx : x ∈ cube M)
    (K : BoxEdge M → ℝ) (hK : ∀ e, 0 ≤ K e) {k : ℕ} (y : Fin k → Site) (ρ : ℕ) :
    (∑ C ∈ (cube M).powerset,
      if ∀ i, (C ∩ closedCube (y i) ρ).Nonempty then subWeight h0 hx K hK C else 0) =
    let G := boxSubEdgeGraph M K hK
    let v₀ : cube M := ⟨0, h0⟩
    let vx : cube M := ⟨x, hx⟩
    let A : Finset (cube M) := if v₀ = vx then ∅ else {v₀, vx}
    let B_sub (i : Fin k) := boxSubCube M (y i) ρ
    G.twoCurrentEventWeight A
        (fun n m => ∀ i : Fin k, ∃ b ∈ B_sub i, G.connectedIn Finset.univ n m v₀ b) /
      ((2 : ℝ) ^ (-(2 * Fintype.card (cube M) : ℤ)) *
        G.partFnOn Finset.univ Finset.univ (fun _ => true) ^ 2) := by
  rw [← Finset.sum_filter]
  unfold subWeight
  dsimp only
  refine sum_by_value _ _ _ _ _ _ ?_
  intro n m
  rw [Finset.mem_filter, and_iff_right (map_subset_box _)]
  refine forall_congr' fun i => ?_
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨hzC, hzy⟩ := Finset.mem_inter.mp hz
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hzC
    exact ⟨b, mem_boxSubCube_iff.mpr hzy, by simpa [clusterIn] using hb⟩
  · rintro ⟨b, hb, hconn⟩
    exact ⟨b.1, Finset.mem_inter.mpr
      ⟨Finset.mem_map.mpr ⟨b, by simpa [clusterIn] using hconn, rfl⟩, mem_boxSubCube_iff.mp hb⟩⟩

end IsingOrderedGap.AppBB10
