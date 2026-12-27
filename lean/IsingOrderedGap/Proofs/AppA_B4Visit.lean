-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B4Components
import all IsingOrderedGap.Proofs.AppA_B6Split
import all IsingOrderedGap.Proofs.AppB_B10Match

/-!
# Conditional visit bound for the two-source component

Adapted from Lemma B.1 in RandomCurrentMeet.lean
(Copyright (C) Dave Goel 2026--now, Apache License 2.0).

At fixed spins, split the pair of currents across one region and its complement.
After averaging the two interior spin configurations, the local connection event
can be replaced by a boundary function times the unconstrained local weight.
Iterating this equality preserves the source sign throughout.
-/

@[expose] public section

open Finset
open scoped Classical

namespace IsingOrderedGap.AppAB4

open IsingOrderedGap.RandomCurrentMeet IsingOrderedGap.AppAB6 IsingOrderedGap.AppBB10

noncomputable section

variable {V E ι : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype ι]

/-- Conditional probability factor contributed by a single region. -/
def visitFactor (G : EdgeGraph V E) (U L B : Finset V) (σ τ : V → Bool) : ℝ :=
  let S := G.interiorEdges U L
  M_local G U L B S σ τ / (Z_local G U L S σ * Z_local G U L S τ)

/-- Joint boundary factor for all visits, independent of the choice of sources. -/
def visitG (G : EdgeGraph V E) (U L B : ι → Finset V) (σ τ : V → Bool) : ℝ :=
  ∏ i, visitFactor G (U i) (L i) (B i) σ τ

/-- The full ratio of local connection sums to the two local partition products. -/
theorem visitG_eq (G : EdgeGraph V E) (U L B : ι → Finset V) (σ τ : V → Bool) :
    let S := fun i => G.interiorEdges (U i) (L i)
    visitG G U L B σ τ =
      (∏ i, M_local G (U i) (L i) (B i) (S i) σ τ) /
        ((∏ i, Z_local G (U i) (L i) (S i) σ) * (∏ i, Z_local G (U i) (L i) (S i) τ)) := by
  simp only [visitG, visitFactor, prod_div_distrib, prod_mul_distrib]

/-- Pointwise bounds before conditioning either source. -/
theorem visitG_bounds (G : EdgeGraph V E) (U L B : ι → Finset V)
    (hB : ∀ i, B i ⊆ U i \ L i) (σ τ : V → Bool) :
    0 ≤ visitG G U L B σ τ ∧
      visitG G U L B σ τ ≤ ∏ i, G.collapsedConnectProb (U i) (L i) (B i) := by
  have hn : ∀ i, 0 ≤ visitFactor G (U i) (L i) (B i) σ τ := fun i =>
    div_nonneg (M_local_bounds G (hB i) σ τ).1
      (mul_pos (Z_local_pos _ _ _ _ _) (Z_local_pos _ _ _ _ _)).le
  exact ⟨prod_nonneg fun i _ => hn i, prod_le_prod₀ (fun i _ => hn i) fun i _ =>
    (div_le_iff₀ (mul_pos (Z_local_pos _ _ _ _ _) (Z_local_pos _ _ _ _ _))).mpr
      (M_local_bounds G (hB i) σ τ).2⟩

namespace Visit

variable (G : EdgeGraph V E)

/-- One term of the spin expansion on an edge set. -/
private def term (S : Finset E) (n : CurrentConfig E) (σ : V → Bool) : ℝ :=
  G.currWeight S n * ∏ e ∈ S, if (n e).isOdd then G.edgeSpin e σ else 1

private def series (S : Finset E) (P : CurrentConfig E → CurrentConfig E → Prop)
    (σ τ : V → Bool) : ℝ :=
  ∑ n, ∑ m, if onEdges S n ∧ onEdges S m ∧ P n m
    then term G S n σ * term G S m τ else 0

private lemma term_union {S T : Finset E} (hd : Disjoint S T)
    (a b : CurrentConfig E) (σ : V → Bool) :
    term G (S ∪ T) (mergeOn S a b) σ = term G S a σ * term G T b σ := by
  have hS : ∀ e ∈ S, mergeOn S a b e = a e := fun e he => ite_eq_left he
  have hT : ∀ e ∈ T, mergeOn S a b e = b e :=
    fun e he => ite_eq_right (disjoint_right.mp hd he)
  unfold term EdgeGraph.currWeight
  rw [prod_union hd, prod_union hd, mul_mul_mul_comm]
  congr 1 <;> congr 1 <;> apply prod_congr rfl <;> intro e he <;>
    first | rw [hS e he] | rw [hT e he]

/-- Split a pair of spin expansions when the event separates on the two edge sets. -/
private lemma series_split (S : Finset E)
    (P Q R : CurrentConfig E → CurrentConfig E → Prop)
    (h : ∀ a b c d, P (mergeOn S a b) (mergeOn S c d) ↔ Q a c ∧ R b d)
    (σ τ : V → Bool) :
    series G univ P σ τ =
      series G S Q σ τ * series G (univ \ S) R σ τ := by
  let T := univ \ S
  have hd : Disjoint S T := disjoint_sdiff
  have hu : S ∪ T = univ := union_sdiff_of_subset (subset_univ _)
  have ht : ∀ n : CurrentConfig E, onEdges (S ∪ T) n :=
    fun _ e he => (he (hu.symm ▸ mem_univ e)).elim
  conv => lhs; rw [← hu]
  unfold series
  rw [AppAB6.sum_merge S T hd _ (fun n m _ => ⟨ht n, ht m⟩), sum_mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [sum_mul_sum]
  refine sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
  rw [← AppAB6.event_product]
  simp only [h, term_union G hd]
  rw [mul_mul_mul_comm (term G S a σ) (term G T b σ)]
  rw [← ite_and]
  congr 1
  exact propext (by tauto)

private lemma series_free (S : Finset E) (σ τ : V → Bool) :
    series G S (fun _ _ => True) σ τ =
      Real.exp (G.hamOn S σ) * Real.exp (G.hamOn S τ) := by
  rw [G.exp_hamOn_eq_sum_curr, G.exp_hamOn_eq_sum_curr, sum_mul_sum]
  refine sum_congr rfl fun n _ => sum_congr rfl fun m _ => ?_
  rw [← AppAB6.event_product]
  simp only [term, G.prod_ite_isOdd_edgeSpin, and_true, onEdges]

private lemma series_fourier (A : Finset V) (P : CurrentConfig E → CurrentConfig E → Prop) :
    G.twoCurrentEventWeight A P =
      ((2 : ℝ) ^ (-(Fintype.card V : ℤ))) ^ 2 *
        ∑ σ : V → Bool, ∑ τ : V → Bool, (∏ x ∈ A, spin (σ x)) * series G univ P σ τ := by
  unfold series EdgeGraph.twoCurrentEventWeight
  simp_rw [mul_sum]
  rw [sum_comm_22]
  refine sum_congr rfl fun n _ => sum_congr rfl fun m _ => ?_
  by_cases hp : P n m
  · have hs : ∀ a : CurrentConfig E, onEdges univ a :=
      fun _ e he => (he (mem_univ e)).elim
    have hrew :
        (if G.hasSources univ n A ∧ G.hasSources univ m ∅ ∧ P n m
          then G.currWeight univ n * G.currWeight univ m else 0) =
        (if G.hasSources univ n A then (1 : ℝ) else 0) *
        (if G.hasSources univ m ∅ then (1 : ℝ) else 0) *
        (G.currWeight univ n * G.currWeight univ m) := by
      by_cases hn : G.hasSources univ n A <;> by_cases hm : G.hasSources univ m ∅ <;>
        simp [hn, hm, hp]
    rw [hrew, G.hasSources_fourier, G.hasSources_fourier]
    simp only [ite_eq_left (show onEdges univ n ∧ onEdges univ m ∧ P n m from
      ⟨hs n, hs m, hp⟩), prod_empty, one_mul]
    rw [mul_mul_mul_comm ((2 : ℝ) ^ (-(Fintype.card V : ℤ))) _ _ _, sum_mul_sum]
    simp_rw [mul_sum, sum_mul]
    refine sum_congr rfl fun σ _ => sum_congr rfl fun τ _ => ?_
    unfold term
    ring
  · simp [hp]

private def replaceSpins (I : Finset V) (σ : V → Bool) (s : I → Bool) (x : V) : Bool :=
  if hx : x ∈ I then s ⟨x, hx⟩ else σ x

private def avg (I : Finset V) (f : (V → Bool) → (V → Bool) → ℝ)
    (σ τ : V → Bool) : ℝ :=
  ((2 : ℝ) ^ (-(I.card : ℤ))) ^ 2 * ∑ s : I → Bool, ∑ t : I → Bool,
    f (replaceSpins I σ s) (replaceSpins I τ t)

/-- Averaging a spin expansion keeps exactly the even degrees in the interior. -/
private lemma avg_term (I : Finset V) (S : Finset E) (n : CurrentConfig E) (σ : V → Bool) :
    (2 : ℝ) ^ (-(I.card : ℤ)) * (∑ s, term G S n (replaceSpins I σ s)) =
    if ∀ x ∈ I, ¬ Odd (G.degOdd S n x)
    then G.currWeight S n * extSign G I S n σ else 0 := by
  simp only [term, G.prod_ite_isOdd_edgeSpin, ← mul_sum, replaceSpins]
  rw [sum_spin_pow_on_subset]
  split_ifs
  · unfold extSign
    rw [mul_left_comm, ← mul_assoc ((2 : ℝ) ^ _), zpow_neg_nat_mul_pow, one_mul]
  · simp

private lemma avg_hit (U L B : Finset V) (S : Finset E) (σ τ : V → Bool) :
    avg (U \ L) (series G S (fun n m => G.setsConnectedIn S n m B L)) σ τ =
      M_local G U L B S σ τ := by
  unfold avg series M_local
  dsimp only
  rw [sum_comm_22, mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun m _ => ?_
  by_cases h : onEdges S n ∧ onEdges S m ∧ G.setsConnectedIn S n m B L
  · simp only [ite_eq_left h]
    rw [← sum_mul_sum, sq, mul_mul_mul_comm, avg_term, avg_term, ← AppAB6.event_product]
    congr 1
    unfold validCurr
    exact propext (by unfold onEdges at h; tauto)
  · have h' : ¬ (validCurr G S (U \ L) n ∧ validCurr G S (U \ L) m ∧ G.setsConnectedIn S n m B L) :=
      fun hv => h ⟨hv.1.1, hv.2.1.1, hv.2.2⟩
    simp only [ite_eq_right h, sum_const_zero, mul_zero, ite_eq_right h']

private lemma avg_free (U L : Finset V) (S : Finset E) (σ τ : V → Bool) :
    avg (U \ L) (series G S (fun _ _ => True)) σ τ =
      Z_local G U L S σ * Z_local G U L S τ := by
  simp only [avg, series_free, ← sum_mul_sum]
  rw [sq, mul_mul_mul_comm]
  rfl

/-- A zero coupling forces both states to be closed in every contributing pair. -/
private lemma closed {n : CurrentConfig E} {S : Finset E} (hw : G.currWeight S n ≠ 0)
    {e : E} (he : e ∈ S) (hk : G.K e = 0) : n e = .closed := by
  have hn : (n e).weight (G.K e) ≠ 0 := fun h => hw (prod_eq_zero he h)
  rw [hk] at hn
  cases h : n e <;> simp [h, EdgeState.weight] at hn ⊢

private lemma series_congr {S : Finset E} (P : CurrentConfig E → CurrentConfig E → Prop)
    {D : V → Prop} (hD : ∀ e ∈ S, G.K e ≠ 0 → D (G.u e) ∧ D (G.v e))
    {σ τ σ' τ' : V → Bool} (hσ : ∀ x, D x → σ x = σ' x)
    (hτ : ∀ x, D x → τ x = τ' x) :
    series G S P σ τ = series G S P σ' τ' := by
  have ht : ∀ (n : CurrentConfig E) {ρ ρ' : V → Bool},
      (∀ x, D x → ρ x = ρ' x) → term G S n ρ = term G S n ρ' := by
    intro n ρ ρ' hρ
    unfold term
    by_cases hw : G.currWeight S n = 0
    · simp only [hw, zero_mul]
    refine congrArg (_ * ·) (prod_congr rfl fun e he => ?_)
    by_cases hk : G.K e = 0
    · rw [closed G hw he hk]
      rfl
    obtain ⟨hu,hv⟩ := hD e he hk
    simp only [EdgeGraph.edgeSpin, hρ _ hu, hρ _ hv]
  refine sum_congr rfl fun n _ => sum_congr rfl fun m _ => ?_
  rw [ht n hσ, ht m hτ]

private lemma factor_congr (U L B : Finset V) {σ τ σ' τ' : V → Bool}
    (hσ : ∀ x ∈ L, σ x = σ' x) (hτ : ∀ x ∈ L, τ x = τ' x) :
    visitFactor G U L B σ τ = visitFactor G U L B σ' τ' := by
  let S := G.interiorEdges U L
  have heq (P : CurrentConfig E → CurrentConfig E → Prop) :
      avg (U \ L) (series G S P) σ τ = avg (U \ L) (series G S P) σ' τ' := by
    have hr {ρ ρ' : V → Bool} (hρ : ∀ x ∈ L, ρ x = ρ' x) (s : ↥(U \ L) → Bool) :
        ∀ x ∈ U, replaceSpins (U \ L) ρ s x = replaceSpins (U \ L) ρ' s x := by
      intro x hx
      by_cases h : x ∈ L
      · simp [replaceSpins, h, hρ x h]
      · simp [replaceSpins, hx, h]
    refine congrArg (_ * ·) (sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_)
    exact series_congr G P (D := fun x => x ∈ U)
      (fun e he _ => ⟨(mem_filter.mp he).2.1, (mem_filter.mp he).2.2.1⟩) (hr hσ s) (hr hτ t)
  unfold visitFactor
  dsimp only
  rw [← avg_hit, ← avg_hit, ← avg_free, ← avg_free, heq, heq]

end Visit

/-- Both spin configurations enter only through the union of the boundary layers. -/
theorem visitG_congr (G : EdgeGraph V E) (U L B : ι → Finset V)
    {σ τ σ' τ' : V → Bool} (hσ : ∀ x ∈ univ.biUnion L, σ x = σ' x)
    (hτ : ∀ x ∈ univ.biUnion L, τ x = τ' x) :
    visitG G U L B σ τ = visitG G U L B σ' τ' := by
  exact prod_congr rfl fun i _ => Visit.factor_congr G (U i) (L i) (B i)
    (fun x hx => hσ x (mem_biUnion.mpr ⟨i, mem_univ _, hx⟩))
    (fun x hx => hτ x (mem_biUnion.mpr ⟨i, mem_univ _, hx⟩))

/-- Boundary condition only on bonds with nonzero coupling. -/
def VisitBoundary (G : EdgeGraph V E) (U L : Finset V) : Prop :=
  ∀ e, G.K e ≠ 0 →
    (G.u e ∈ U ∧ G.v e ∉ U → G.u e ∈ L) ∧
    (G.v e ∈ U ∧ G.u e ∉ U → G.v e ∈ L)

namespace Visit

variable (G : EdgeGraph V E)

private lemma incident {U L : Finset V} (hb : VisitBoundary G U L)
    (e : E) (hk : G.K e ≠ 0) (h : G.u e ∈ U \ L ∨ G.v e ∈ U \ L) :
    e ∈ G.interiorEdges U L := by
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  rcases h with hu | hv
  · obtain ⟨hu,hl⟩ := mem_sdiff.mp hu
    exact ⟨hu, Classical.byContradiction fun hn => hl ((hb e hk).1 ⟨hu,hn⟩), Or.inl hl⟩
  · obtain ⟨hv,hl⟩ := mem_sdiff.mp hv
    exact ⟨Classical.byContradiction fun hn => hl ((hb e hk).2 ⟨hv,hn⟩), hv, Or.inr hl⟩

private lemma hits_boundary {U L : Finset V} (hb : VisitBoundary G U L)
    {n m : CurrentConfig E} (hw : G.currWeight univ n * G.currWeight univ m ≠ 0)
    {x z : V} (hconn : G.connectedIn univ n m x z) (hx : x ∈ U \ L) (hz : z ∉ U \ L) :
    ∃ y ∈ L, G.connectedIn (G.interiorEdges U L) n m x y := by
  induction hconn using Relation.ReflTransGen.head_induction_on with
  | refl => exact absurd hx hz
  | @head a w hadj _ ih =>
    obtain ⟨e, he, hop, hends⟩ := hadj
    have hk : G.K e ≠ 0 := by
      intro h0
      rw [closed G (left_ne_zero_of_mul hw) he h0,
        closed G (right_ne_zero_of_mul hw) he h0] at hop
      simp [EdgeState.isOpen] at hop
    have hei : e ∈ G.interiorEdges U L := by
      apply incident G hb e hk
      rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl hx
      · exact Or.inr hx
    have hwU : w ∈ U := by
      rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (mem_filter.mp hei).2.2.1
      · exact (mem_filter.mp hei).2.1
    have hi : G.openAdj (G.interiorEdges U L) n m a w := ⟨e, hei, hop, hends⟩
    by_cases hwL : w ∈ L
    · exact ⟨w, hwL, Relation.ReflTransGen.single hi⟩
    · obtain ⟨y, hyL, hwy⟩ := ih (mem_sdiff.mpr ⟨hwU, hwL⟩)
      exact ⟨y, hyL, Relation.ReflTransGen.head hi hwy⟩

private def Outside (I : Finset V) (Φ : (V → Bool) → (V → Bool) → ℝ) : Prop :=
  ∀ σ τ σ' τ' : V → Bool, (∀ x ∉ I, σ x = σ' x) → (∀ x ∉ I, τ x = τ' x) →
    Φ σ τ = Φ σ' τ'

/-- Average both replicas against an arbitrary exterior observable, of either sign. -/
private lemma sum_avg (I : Finset V) (Φ f : (V → Bool) → (V → Bool) → ℝ)
    (hΦ : Outside I Φ) :
    (∑ σ, ∑ τ, Φ σ τ * f σ τ) = ∑ σ, ∑ τ, Φ σ τ * avg I f σ τ := by
  have ha (σ : V → Bool) := sum_mul_avg_on I (Φ σ) (f σ)
    (fun τ τ' hτ => hΦ σ τ σ τ' (fun _ _ => rfl) hτ)
  simp_rw [ha]
  rw [← mul_sum, sum_comm]
  conv_rhs => rw [sum_comm]
  rw [mul_sum]
  refine sum_congr rfl fun τ _ => ?_
  rw [sum_mul_avg_on I (fun σ => Φ σ τ)
    (fun σ => ∑ t : I → Bool, f σ (fun x => if h : x ∈ I then t ⟨x,h⟩ else τ x))
    (fun σ σ' hσ => hΦ σ τ σ' τ hσ (fun _ _ => rfl))]
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  unfold avg replaceSpins
  ring

private lemma sum_replace (U L B : Finset V) (Φ : (V → Bool) → (V → Bool) → ℝ)
    (hΦ : Outside (U \ L) Φ) :
    let S := G.interiorEdges U L
    (∑ σ, ∑ τ, Φ σ τ * series G S (fun n m => G.setsConnectedIn S n m B L) σ τ) =
    ∑ σ, ∑ τ, Φ σ τ * visitFactor G U L B σ τ * series G S (fun _ _ => True) σ τ := by
  intro S
  have hi : Outside (U \ L) (fun σ τ => Φ σ τ * visitFactor G U L B σ τ) := by
    intro σ τ σ' τ' hσ hτ
    exact congrArg₂ (· * ·) (hΦ _ _ _ _ hσ hτ) (factor_congr G U L B
      (fun x hx => hσ x (fun h => (mem_sdiff.mp h).2 hx))
      (fun x hx => hτ x (fun h => (mem_sdiff.mp h).2 hx)))
  rw [sum_avg _ Φ _ hΦ, sum_avg _ _ _ hi]
  refine sum_congr rfl fun σ _ => sum_congr rfl fun τ _ => ?_
  rw [avg_hit, avg_free G U L, mul_assoc]
  exact congrArg (Φ σ τ * ·) (div_mul_cancel₀ _
    (mul_pos (Z_local_pos G U L S σ) (Z_local_pos G U L S τ)).ne').symm

private def localEvent (U L B : ι → Finset V) (J : Finset ι)
    (n m : CurrentConfig E) : Prop :=
  ∀ i ∈ J, G.setsConnectedIn (G.interiorEdges (U i) (L i)) n m (B i) (L i)

omit [Fintype ι] in
/-- Remove one visit at a time, carrying the already computed boundary factors
in the exterior observable. -/
private lemma sum_visits (U L B : ι → Finset V)
    (hd : ∀ i j, i ≠ j → Disjoint (U i) (U j)) (hl : ∀ i, L i ⊆ U i)
    (hb : ∀ i, VisitBoundary G (U i) (L i)) (J : Finset ι)
    (Φ : (V → Bool) → (V → Bool) → ℝ) (hΦ : ∀ i ∈ J, Outside (U i \ L i) Φ) :
    (∑ σ, ∑ τ, Φ σ τ * series G univ (localEvent G U L B J) σ τ) =
    ∑ σ, ∑ τ, Φ σ τ * (∏ i ∈ J, visitFactor G (U i) (L i) (B i) σ τ) *
      series G univ (fun _ _ => True) σ τ := by
  induction J using Finset.induction_on generalizing Φ with
  | empty =>
    have he : localEvent G U L B ∅ = fun _ _ => True := by
      funext n m
      simp [localEvent]
    simp only [he, prod_empty, mul_one]
  | insert i T hi ih =>
    let S := G.interiorEdges (U i) (L i)
    let Q := fun n m => G.setsConnectedIn S n m (B i) (L i)
    let R := localEvent G U L B T
    have hr (a b c d : CurrentConfig E) :
        R (mergeOn S a b) (mergeOn S c d) ↔ R b d := by
      refine forall_congr' fun j => forall_congr' fun hj => ?_
      have hij : i ≠ j := fun e => hi (e.symm ▸ hj)
      have hm (p q : CurrentConfig E) : ∀ e ∈ G.interiorEdges (U j) (L j),
          mergeOn S p q e = q e := by
        intro e he
        exact ite_eq_right (show e ∉ S from fun h =>
          disjoint_left.mp (hd i j hij) (mem_filter.mp h).2.1 (mem_filter.mp he).2.1)
      exact exists_congr fun x => and_congr_right fun _ =>
        exists_congr fun y => and_congr_right fun _ =>
          connectedIn_congr G _ (hm a b) (hm c d) x y
    have hq (a b c d : CurrentConfig E) :
        localEvent G U L B (insert i T) (mergeOn S a b) (mergeOn S c d) ↔ Q a c ∧ R b d := by
      have hm (p q : CurrentConfig E) : ∀ e ∈ S, mergeOn S p q e = p e :=
        fun _ he => ite_eq_left he
      unfold localEvent
      rw [forall_mem_insert]
      exact and_congr (exists_congr fun x => and_congr_right fun _ =>
        exists_congr fun y => and_congr_right fun _ =>
          connectedIn_congr G S (hm a b) (hm c d) x y) (hr a b c d)
    let Ψ := fun σ τ => Φ σ τ * series G (univ \ S) R σ τ
    have hΨ : Outside (U i \ L i) Ψ := by
      intro σ τ σ' τ' hσ hτ
      refine congrArg₂ (· * ·) (hΦ i (mem_insert_self _ _) _ _ _ _ hσ hτ)
        (series_congr G R (D := fun x => x ∉ U i \ L i) ?_ hσ hτ)
      intro e he hk
      have hn := (mem_sdiff.mp he).2
      exact ⟨fun h => hn (incident G (hb i) e hk (Or.inl h)),
        fun h => hn (incident G (hb i) e hk (Or.inr h))⟩
    let Φ' := fun σ τ => Φ σ τ * visitFactor G (U i) (L i) (B i) σ τ
    have hΦ' : ∀ j ∈ T, Outside (U j \ L j) Φ' := by
      intro j hj σ τ σ' τ' hσ hτ
      have hij : i ≠ j := fun e => hi (e.symm ▸ hj)
      have ho : ∀ x ∈ L i, x ∉ U j \ L j :=
        fun x hx hx' => disjoint_left.mp (hd i j hij) (hl i hx) (sdiff_subset hx')
      exact congrArg₂ (· * ·) (hΦ j (mem_insert_of_mem hj) _ _ _ _ hσ hτ)
        (factor_congr G _ _ _ (fun x hx => hσ x (ho x hx)) (fun x hx => hτ x (ho x hx)))
    calc
      _ = ∑ σ, ∑ τ, Ψ σ τ * series G S Q σ τ := by
        refine sum_congr rfl fun σ _ => sum_congr rfl fun τ _ => ?_
        rw [series_split G S _ Q R hq]
        unfold Ψ
        ring
      _ = ∑ σ, ∑ τ, Ψ σ τ * visitFactor G (U i) (L i) (B i) σ τ *
          series G S (fun _ _ => True) σ τ := sum_replace G (U i) (L i) (B i) Ψ hΨ
      _ = ∑ σ, ∑ τ, Φ' σ τ * series G univ R σ τ := by
        refine sum_congr rfl fun σ _ => sum_congr rfl fun τ _ => ?_
        rw [series_split G S R (fun _ _ => True) R
          (fun a b c d => (hr a b c d).trans (by simp))]
        unfold Ψ Φ'
        ring
      _ = _ := by
        rw [ih Φ' hΦ']
        refine sum_congr rfl fun σ _ => sum_congr rfl fun τ _ => ?_
        rw [prod_insert hi, ← mul_assoc]

end Visit

/-- Exact signed representation for the local connection events. The sources
may be arbitrary as long as the interiors contain none of them. -/
theorem visit_local_spin_eq (G : EdgeGraph V E) (U L B : ι → Finset V)
    (hd : ∀ i j, i ≠ j → Disjoint (U i) (U j)) (hl : ∀ i, L i ⊆ U i)
    (hL_bdry : ∀ i, VisitBoundary G (U i) (L i)) (A : Finset V)
    (hA : ∀ i, Disjoint A (U i \ L i)) :
    G.twoCurrentEventWeight A (fun n m => ∀ i,
      G.setsConnectedIn (G.interiorEdges (U i) (L i)) n m (B i) (L i)) =
    ((2 : ℝ) ^ (-(Fintype.card V : ℤ))) ^ 2 *
      ∑ σ, ∑ τ, Real.exp (G.hamOn univ σ) * Real.exp (G.hamOn univ τ) *
        (∏ x ∈ A, spin (σ x)) * visitG G U L B σ τ := by
  let Φ := fun (σ _ : V → Bool) => ∏ x ∈ A, spin (σ x)
  have hΦ : ∀ i ∈ (univ : Finset ι), Visit.Outside (U i \ L i) Φ := by
    intro i _ σ τ σ' τ' hσ _
    exact prod_congr rfl fun x hx => congrArg spin (hσ x (disjoint_left.mp (hA i) hx))
  have he : (fun n m => ∀ i,
      G.setsConnectedIn (G.interiorEdges (U i) (L i)) n m (B i) (L i)) =
      Visit.localEvent G U L B univ := by
    funext n m
    simp [Visit.localEvent]
  rw [he, Visit.series_fourier, Visit.sum_visits G U L B hd hl hL_bdry univ Φ hΦ]
  refine congrArg (_ * ·) (sum_congr rfl fun σ _ => sum_congr rfl fun τ _ => ?_)
  rw [Visit.series_free]
  unfold Φ visitG
  ring

/-- Visiting every target forces all local crossing events on contributing
currents. The only inequality is this inclusion, before Fourier expansion. -/
theorem visit_weight_le_spin (G : EdgeGraph V E) (U L B : ι → Finset V)
    (hd : ∀ i j, i ≠ j → Disjoint (U i) (U j)) (hl : ∀ i, L i ⊆ U i)
    (hL_bdry : ∀ i, VisitBoundary G (U i) (L i)) (hB : ∀ i, B i ⊆ U i \ L i)
    (A : Finset V) (hA : ∀ i, Disjoint A (U i \ L i))
    (y : V) (hy : ∀ i, y ∉ U i \ L i) :
    G.twoCurrentEventWeight A (fun n m => ∀ i, ∃ z ∈ B i, G.connectedIn univ n m y z) ≤
    ((2 : ℝ) ^ (-(Fintype.card V : ℤ))) ^ 2 *
      ∑ σ, ∑ τ, Real.exp (G.hamOn univ σ) * Real.exp (G.hamOn univ τ) *
        (∏ x ∈ A, spin (σ x)) * visitG G U L B σ τ := by
  rw [← visit_local_spin_eq G U L B hd hl hL_bdry A hA]
  unfold EdgeGraph.twoCurrentEventWeight
  refine sum_le_sum fun n _ => sum_le_sum fun m _ => ?_
  split_ifs with h h'
  · exact le_rfl
  · by_cases hw : G.currWeight univ n * G.currWeight univ m = 0
    · exact hw.le
    apply False.elim
    apply h'
    refine ⟨h.1, h.2.1, fun i => ?_⟩
    obtain ⟨z,hz,hc⟩ := h.2.2 i
    exact ⟨z, hz, Visit.hits_boundary G (hL_bdry i) hw (G.connectedIn_symm univ n m hc)
      (hB i hz) (hy i)⟩
  · exact mul_nonneg (G.currWeight_nonneg _ n) (G.currWeight_nonneg _ m)
  · exact le_rfl

variable [LinearOrder V]

/-- Conditional two-source form of Lemma B.1 on all ordered vertex pairs,
including the pairs with coupling zero. This also covers coincident sources. -/
theorem visit_spin_bound (F : FiniteGraph V) (U L B : ι → Finset V)
    (hd : ∀ i j, i ≠ j → Disjoint (U i) (U j)) (hl : ∀ i, L i ⊆ U i)
    (hL_bdry : ∀ i, VisitBoundary (fgEdgeGraph F) (U i) (L i)) (hB : ∀ i, B i ⊆ U i \ L i)
    (y b : V) (hy : ∀ i, y ∉ U i \ L i) (hb : ∀ i, b ∉ U i \ L i) :
    let G := fgEdgeGraph F
    G.twoCurrentEventWeight (if y = b then ∅ else {y, b})
      (fun n m => ∀ i, ∃ z ∈ B i, G.connectedIn univ n m y z) / currentZ F ^ 2 ≤
    (∑ σ, ∑ τ, weight F.J 0 σ * weight F.J 0 τ *
      (spin (σ y) * spin (σ b)) * visitG G U L B σ τ) / partitionFn F.J 0 ^ 2 := by
  intro G
  let A : Finset V := if y = b then ∅ else {y, b}
  have hA : ∀ i, Disjoint A (U i \ L i) := by
    intro i
    by_cases h : y = b
    · simp [A, h]
    simp [A, h, hy i, hb i]
  have ha (σ : V → Bool) : (∏ x ∈ A, spin (σ x)) = spin (σ y) * spin (σ b) := by
    by_cases h : y = b
    · subst b
      simp [A, spin_mul_self]
    simp [A, h]
  have h := visit_weight_le_spin G U L B hd hl hL_bdry hB A hA y hy
  simp only [ha, G, ← fgEdgeGraph_weight_eq] at h
  refine (div_le_div_of_nonneg_right h (sq_nonneg (currentZ F))).trans_eq ?_
  rw [currentZ, mul_pow, mul_div_mul_left _ _ (by positivity)]

/-- The marked component law and the normalized current event have identical
mass, including on the diagonal. -/
theorem arm_univ_eq_twoCurrentEventWeight (F : FiniteGraph V) (y b : V) (P : Event V) :
    let G := fgEdgeGraph F
    arm (activeW F) univ y b P =
      G.twoCurrentEventWeight (if y = b then ∅ else {y, b})
        (fun n m => P (clusterIn G univ {y} n m)) / currentZ F ^ 2 := by
  intro G
  let Q := fun n m => P (clusterIn G univ {y} n m)
  have he : G.twoCurrentEventWeight (if y = b then ∅ else {y, b}) Q =
      eventMass G univ y b Q := by
    unfold EdgeGraph.twoCurrentEventWeight eventMass
    refine sum_congr rfl fun n _ => sum_congr rfl fun m _ => ?_
    simp only [AppBB10.marks_iff, AppBB10.vacuum_iff]
  have hf : F.deleteVertices ∅ = F := by cases F; simp [FiniteGraph.deleteVertices]
  rw [he, eventMass_partition G y b y Q, sum_div]
  refine sum_congr rfl fun C _ => ?_
  by_cases hc : P C
  · rw [ite_eq_left hc, activeW, ite_eq_left ⟨mem_univ _, mem_univ _⟩,
      Finset.sdiff_self, hf, cluster_mass]
    refine congrArg (· / currentZ F ^ 2) (eventMass_congr G y b fun n m _ => ?_)
    exact ⟨fun h => ⟨h, show P (clusterIn G univ {y} n m) from h.symm ▸ hc⟩, And.left⟩
  · rw [ite_eq_right hc, eventMass_zero G y b
      (Q := fun n m => clusterIn G univ {y} n m = C ∧ Q n m)
      (fun n m _ h => hc (h.1 ▸ show P (clusterIn G univ {y} n m) from h.2)), zero_div]

/-- Direct component-weight version, with the boundary factor ready for
conditioning at the two endpoints. -/
theorem arm_visit_spin_bound (F : FiniteGraph V) (U L B : ι → Finset V)
    (hd : ∀ i j, i ≠ j → Disjoint (U i) (U j)) (hl : ∀ i, L i ⊆ U i)
    (hL_bdry : ∀ i, VisitBoundary (fgEdgeGraph F) (U i) (L i)) (hB : ∀ i, B i ⊆ U i \ L i)
    (y b : V) (hy : ∀ i, y ∉ U i) (hb : ∀ i, b ∉ U i) :
    arm (activeW F) univ y b (fun C => ∀ i, ¬ Disjoint C (B i)) ≤
    (∑ σ, ∑ τ, weight F.J 0 σ * weight F.J 0 τ *
      (spin (σ y) * spin (σ b)) * visitG (fgEdgeGraph F) U L B σ τ) /
      partitionFn F.J 0 ^ 2 := by
  rw [arm_univ_eq_twoCurrentEventWeight]
  refine le_trans (le_of_eq ?_) (visit_spin_bound F U L B hd hl hL_bdry hB y b
    (fun i h => hy i (sdiff_subset h)) (fun i h => hb i (sdiff_subset h)))
  congr 2
  funext n m
  refine propext (forall_congr' fun i => ?_)
  rw [Finset.not_disjoint_iff]
  exact exists_congr fun z => by rw [mem_cluster_single, and_comm]

/-- The conditional visit estimate packaged with both its pointwise bounds
and its dependence on the two boundary spin configurations. -/
theorem exists_visit_spin_bound (F : FiniteGraph V) (U L B : ι → Finset V)
    (hd : ∀ i j, i ≠ j → Disjoint (U i) (U j)) (hl : ∀ i, L i ⊆ U i)
    (hL_bdry : ∀ i, VisitBoundary (fgEdgeGraph F) (U i) (L i)) (hB : ∀ i, B i ⊆ U i \ L i)
    (y b : V) (hy : ∀ i, y ∉ U i) (hb : ∀ i, b ∉ U i) :
    let G := fgEdgeGraph F
    ∃ g : (V → Bool) → (V → Bool) → ℝ,
      (∀ σ τ, 0 ≤ g σ τ ∧ g σ τ ≤ ∏ i, G.collapsedConnectProb (U i) (L i) (B i)) ∧
      (∀ σ τ σ' τ', (∀ x ∈ univ.biUnion L, σ x = σ' x) →
        (∀ x ∈ univ.biUnion L, τ x = τ' x) → g σ τ = g σ' τ') ∧
      G.twoCurrentEventWeight (if y = b then ∅ else {y, b})
        (fun n m => ∀ i, ∃ z ∈ B i, G.connectedIn univ n m y z) / currentZ F ^ 2 ≤
      (∑ σ, ∑ τ, weight F.J 0 σ * weight F.J 0 τ *
        (spin (σ y) * spin (σ b)) * g σ τ) / partitionFn F.J 0 ^ 2 := by
  intro G
  exact ⟨visitG G U L B, visitG_bounds G U L B hB,
    fun _ _ _ _ => visitG_congr G U L B,
    visit_spin_bound F U L B hd hl hL_bdry hB y b
      (fun i h => hy i (sdiff_subset h)) (fun i h => hb i (sdiff_subset h))⟩

end

end IsingOrderedGap.AppAB4
