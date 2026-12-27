-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppB_CapacityChain
public import IsingOrderedGap.Proofs.AppB_Full

/-!
# Appendix B.2 — Adding an independent sourceless current

The two coordinates record the component of the origin before and after adding
the second current. Both marginals retain the two-point function as total mass.
-/

@[expose] public section

open scoped Classical
open IsingOrderedGap.AppBFull IsingOrderedGap.RandomCurrentMeet

namespace IsingOrderedGap.AppBB10

/-- The component in the union of the two currents, in lattice coordinates. -/
noncomputable def pairCompSite (β : ℝ) (M : ℕ) (n m : CurrentConfig (BoxEdge M))
    (v₀ : cube M) : Finset Site :=
  (clusterIn (boxEdgeGraph β M) Finset.univ {v₀} n m).map
    ⟨Subtype.val, Subtype.val_injective⟩

/-- Joint weight of the first-current component `D` and the union component `C`. -/
noncomputable def jointWeight (β : ℝ) (M : ℕ) {x : Site}
    (h0 : (0 : Site) ∈ cube M) (hx : x ∈ cube M) (D C : Finset Site) : ℝ :=
  let G := boxEdgeGraph β M
  let v₀ : cube M := ⟨0, h0⟩
  let vx : cube M := ⟨x, hx⟩
  let A : Finset (cube M) := if v₀ = vx then ∅ else {v₀, vx}
  G.twoCurrentEventWeight A
      (fun n m => singleCompSite M n v₀ = D ∧ pairCompSite β M n m v₀ = C) /
    ((2 : ℝ) ^ (-(2 * Fintype.card (cube M) : ℤ)) *
      G.partFnOn Finset.univ Finset.univ (fun _ => true) ^ 2)

/-- Weight of the component of the origin in the union of the two currents. -/
noncomputable def pairWeight (β : ℝ) (M : ℕ) {x : Site}
    (h0 : (0 : Site) ∈ cube M) (hx : x ∈ cube M) (C : Finset Site) : ℝ :=
  let G := boxEdgeGraph β M
  let v₀ : cube M := ⟨0, h0⟩
  let vx : cube M := ⟨x, hx⟩
  let A : Finset (cube M) := if v₀ = vx then ∅ else {v₀, vx}
  G.twoCurrentEventWeight A (fun n m => pairCompSite β M n m v₀ = C) /
    ((2 : ℝ) ^ (-(2 * Fintype.card (cube M) : ℤ)) *
      G.partFnOn Finset.univ Finset.univ (fun _ => true) ^ 2)

section EventWeights

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : EdgeGraph V E) (A : Finset V)

private lemma event_nonneg (ev : CurrentConfig E → CurrentConfig E → Prop) :
    0 ≤ G.twoCurrentEventWeight A ev := by
  unfold EdgeGraph.twoCurrentEventWeight
  refine Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun m _ => ?_
  split
  · exact mul_nonneg (G.currWeight_nonneg _ n) (G.currWeight_nonneg _ m)
  · exact le_rfl

/-- Partition an event by a finite-valued function of the two currents. -/
private lemma sum_partition {α : Type*} (S : Finset α) (Z : ℝ)
    (f : CurrentConfig E → CurrentConfig E → α) (hf : ∀ n m, f n m ∈ S)
    (ev : α → CurrentConfig E → CurrentConfig E → Prop)
    (target : CurrentConfig E → CurrentConfig E → Prop)
    (hev : ∀ i n m, ev i n m ↔ f n m = i ∧ target n m) :
    (∑ i ∈ S, G.twoCurrentEventWeight A (ev i) / Z) =
      G.twoCurrentEventWeight A target / Z := by
  rw [← Finset.sum_div]
  apply congrArg (· / Z)
  unfold EdgeGraph.twoCurrentEventWeight
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_eq_single_of_mem (f n m) (hf n m)]
  · have h : ev (f n m) n m ↔ target n m := by rw [hev, and_iff_right rfl]
    exact if_congr (and_congr_right' (and_congr_right' h)) rfl rfl
  · intro i _ hi
    exact ite_eq_right fun h => hi ((hev i n m).mp h.2.2).1.symm

private lemma restrict_event (p : Prop) [Decidable p]
    (ev : CurrentConfig E → CurrentConfig E → Prop) (Z : ℝ) :
    (if p then G.twoCurrentEventWeight A ev / Z else 0) =
      G.twoCurrentEventWeight A (fun n m => p ∧ ev n m) / Z := by
  by_cases hp : p
  · simp only [hp, ite_true, true_and]
  · simp [hp, EdgeGraph.twoCurrentEventWeight]

/-- The sourceless sum cancels one of the two partition factors. -/
private lemma first_current (P : CurrentConfig E → Prop) [DecidablePred P] :
    G.twoCurrentEventWeight A (fun n _ => P n) /
        ((2 : ℝ) ^ (-(2 * Fintype.card V : ℤ)) *
          G.partFnOn Finset.univ Finset.univ (fun _ => true) ^ 2) =
      (∑ n : CurrentConfig E, if G.hasSources Finset.univ n A ∧ P n
        then G.currWeight Finset.univ n else 0) /
        ((2 : ℝ) ^ (-(Fintype.card V : ℤ)) *
          G.partFnOn Finset.univ Finset.univ (fun _ => true)) := by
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
    rw [mul_pow, sq ((2 : ℝ) ^ _), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    rw [two_mul, neg_add]
  have hnum : G.twoCurrentEventWeight A (fun n _ => P n) =
      (∑ n : CurrentConfig E, if G.hasSources Finset.univ n A ∧ P n
        then G.currWeight Finset.univ n else 0) * Z := by
    rw [← hvac, Finset.sum_mul]
    unfold EdgeGraph.twoCurrentEventWeight
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hn : G.hasSources Finset.univ n A <;>
      by_cases hm : G.hasSources Finset.univ m ∅ <;>
      by_cases hp : P n <;> simp [hn, hm, hp]
  rw [hnum, hden, mul_div_mul_right _ _ hZ.ne']

end EventWeights

private lemma map_mem_powerset {M : ℕ} (S : Finset (cube M)) :
    S.map (⟨Subtype.val, Subtype.val_injective⟩ : cube M ↪ Site) ∈ (cube M).powerset := by
  apply Finset.mem_powerset.mpr
  intro z hz
  obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hz
  exact w.2

theorem jointWeight_nonneg (β : ℝ) (M : ℕ) {x : Site}
    (h0 : (0 : Site) ∈ cube M) (hx : x ∈ cube M) (D C : Finset Site) :
    0 ≤ jointWeight β M h0 hx D C := by
  unfold jointWeight
  dsimp only
  exact div_nonneg (event_nonneg _ _ _) (mul_nonneg (by positivity) (sq_nonneg _))

theorem jointWeight_sum_right (β : ℝ) (M : ℕ) {x : Site}
    (h0 : (0 : Site) ∈ cube M) (hx : x ∈ cube M) (D : Finset Site) :
    (∑ C ∈ (cube M).powerset, jointWeight β M h0 hx D C) =
      singleCurrentCompWeight β M h0 hx D := by
  unfold jointWeight singleCurrentCompWeight
  dsimp only
  refine Eq.trans ?_ (first_current (boxEdgeGraph β M) _
    (fun n => singleCompSite M n ⟨0, h0⟩ = D))
  refine sum_partition _ _ _ _ (fun n m => pairCompSite β M n m ⟨0, h0⟩)
    (fun _ _ => map_mem_powerset _) _ _ ?_
  exact fun _ _ _ => and_comm

theorem jointWeight_sum_left (β : ℝ) (M : ℕ) {x : Site}
    (h0 : (0 : Site) ∈ cube M) (hx : x ∈ cube M) (C : Finset Site) :
    (∑ D ∈ (cube M).powerset, jointWeight β M h0 hx D C) =
      pairWeight β M h0 hx C := by
  unfold jointWeight pairWeight
  dsimp only
  exact sum_partition _ _ _ _ (fun n _ => singleCompSite M n ⟨0, h0⟩)
    (fun _ _ => map_mem_powerset _) _ _ (fun _ _ _ => Iff.rfl)

private lemma mem_cluster_singleton {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] {G : EdgeGraph V E} {n m : CurrentConfig E} {v w : V} :
    w ∈ clusterIn G Finset.univ {v} n m ↔ G.connectedIn Finset.univ n m v w := by
  simp [clusterIn]

/-- Every first-current path is still open in the union. -/
lemma singleCompSite_subset_pairCompSite (β : ℝ) (M : ℕ) (n m : CurrentConfig (BoxEdge M))
    (v₀ : cube M) : singleCompSite M n v₀ ⊆ pairCompSite β M n m v₀ := by
  have hadj : ∀ u v, singleOpenAdj (boxEdgeGraph 0 M) n u v →
      (boxEdgeGraph β M).openAdj Finset.univ n m u v :=
    fun _ _ ⟨e, he, huv⟩ => ⟨e, Finset.mem_univ e, Or.inl he, huv⟩
  intro z hz
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hz
  exact Finset.mem_map.mpr ⟨w, mem_cluster_singleton.mpr
    (Relation.ReflTransGen.mono hadj _ _ (Finset.mem_filter.mp hw).2), rfl⟩

theorem jointWeight_subset (β : ℝ) (M : ℕ) {x : Site}
    (h0 : (0 : Site) ∈ cube M) (hx : x ∈ cube M) (D C : Finset Site)
    (h : 0 < jointWeight β M h0 hx D C) : D ⊆ C := by
  by_contra hnot
  have hz : jointWeight β M h0 hx D C = 0 := by
    unfold jointWeight
    dsimp only
    apply div_eq_zero_iff.mpr
    left
    unfold EdgeGraph.twoCurrentEventWeight
    refine Finset.sum_eq_zero fun n _ => Finset.sum_eq_zero fun m _ => ?_
    refine ite_eq_right fun hs => hnot ?_
    rw [← hs.2.2.1, ← hs.2.2.2]
    exact singleCompSite_subset_pairCompSite β M n m _
  exact h.ne' hz

private lemma pairCompSite_visit_iff (β : ℝ) (M : ℕ) (n m : CurrentConfig (BoxEdge M))
    (v₀ : cube M) (y : Site) (ρ : ℕ) :
    (pairCompSite β M n m v₀ ∩ closedCube y ρ).Nonempty ↔
      ∃ b ∈ boxSubCube M y ρ, (boxEdgeGraph β M).connectedIn Finset.univ n m v₀ b := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨hzC, hzy⟩ := Finset.mem_inter.mp hz
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hzC
    exact ⟨b, mem_boxSubCube_iff.mpr hzy, mem_cluster_singleton.mp hb⟩
  · rintro ⟨b, hb, hconn⟩
    exact ⟨b.1, Finset.mem_inter.mpr
      ⟨Finset.mem_map.mpr ⟨b, mem_cluster_singleton.mpr hconn, rfl⟩, mem_boxSubCube_iff.mp hb⟩⟩

/-- Visiting each marked cube is an event of the union component alone. -/
theorem pairWeight_visit (β : ℝ) (M : ℕ) {x : Site}
    (h0 : (0 : Site) ∈ cube M) (hx : x ∈ cube M) {k : ℕ} (y : Fin k → Site) (ρ : ℕ) :
    (∑ C ∈ (cube M).powerset,
      if ∀ i, (C ∩ closedCube (y i) ρ).Nonempty then pairWeight β M h0 hx C else 0) =
    let G := boxEdgeGraph β M
    let v₀ : cube M := ⟨0, h0⟩
    let vx : cube M := ⟨x, hx⟩
    let A : Finset (cube M) := if v₀ = vx then ∅ else {v₀, vx}
    let B_sub (i : Fin k) := boxSubCube M (y i) ρ
    G.twoCurrentEventWeight A
        (fun n m => ∀ i : Fin k, ∃ b ∈ B_sub i, G.connectedIn Finset.univ n m v₀ b) /
      ((2 : ℝ) ^ (-(2 * Fintype.card (cube M) : ℤ)) *
        G.partFnOn Finset.univ Finset.univ (fun _ => true) ^ 2) := by
  simp only [pairWeight, restrict_event]
  refine sum_partition _ _ _ _ (fun n m => pairCompSite β M n m ⟨0, h0⟩)
    (fun _ _ => map_mem_powerset _) _ _ ?_
  intro C n m
  rw [and_comm]
  exact and_congr_right fun h => by
    rw [← h]
    exact forall_congr' fun i => pairCompSite_visit_iff β M n m _ (y i) ρ

end IsingOrderedGap.AppBB10
