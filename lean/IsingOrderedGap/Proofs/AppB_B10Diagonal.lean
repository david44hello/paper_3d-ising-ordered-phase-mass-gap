-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppB_CapacityChain
public import IsingOrderedGap.Proofs.AppB_B10Separated
public import IsingOrderedGap.Proofs.AppB_B10Stack
public import IsingOrderedGap.Proofs.AppA_A3Pass
import all IsingOrderedGap.Proofs.AppA_A3BandCut
import all IsingOrderedGap.Proofs.AppB_Full

/-!
# Appendix B.2 — Diagonal tests for offending cubes

The deletion loss counts the sites of the component in the witness.
A single squared-row estimate controls both parameters of the ordered
two-copy bound, uniformly up to the boundary of the free box.
-/

@[expose] public section

open scoped Classical
open Filter Topology IsingOrderedGap.AppAFull

namespace IsingOrderedGap.AppBB10

/-- The witness test with weight one over the volume scale at side b. -/
noncomputable def diagMat (Λ Q : Finset Site) (b : ℕ) (u v : Λ) : ℝ :=
  if u = v ∧ u.val ∈ Q then ((b : ℝ) ^ 3 * criticalA b)⁻¹ else 0

theorem diagMat_support (Λ Q : Finset Site) (b : ℕ) (u v : Λ)
    (h : diagMat Λ Q b u v ≠ 0) : u.val ∈ Q ∧ v.val ∈ Q := by
  obtain ⟨rfl, hu⟩ : u = v ∧ u.val ∈ Q := by
    by_contra hno
    exact h (ite_eq_right hno)
  exact ⟨hu, hu⟩

private def diagSites (Λ Q : Finset Site) : Finset Λ :=
  Finset.univ.filter fun u : Λ => u.val ∈ Q

private lemma sum_diagMat {Λ Q : Finset Site} {b : ℕ} (f : Λ → Λ → ℝ) :
    (∑ u : Λ, ∑ v : Λ, diagMat Λ Q b u v * f u v) =
      ∑ u ∈ diagSites Λ Q, ((b : ℝ) ^ 3 * criticalA b)⁻¹ * f u u := by
  rw [diagSites, Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_eq_single u]
  · by_cases h : u.val ∈ Q <;> simp [diagMat, h]
  · intro v _ hv
    simp [diagMat, Ne.symm hv]
  · simp

/-- The diagonal deletion loss is the normalized witness count, even for
a witness not wholly contained in the finite volume. -/
theorem diagMat_loss {Λ : Finset Site} (F : FiniteGraph Λ) (D : Finset Λ)
    (Q : Finset Site) (b : ℕ) :
    let C := D.map (⟨Subtype.val, Subtype.val_injective⟩ : Λ ↪ Site)
    (∑ u : Λ, ∑ v : Λ, diagMat Λ Q b u v * (F.pair u v - F.pairDeleted D u v)) =
      ((C ∩ Q).card : ℝ) / ((b : ℝ) ^ 3 * criticalA b) := by
  intro C
  let e : Λ ↪ Site := ⟨Subtype.val, Subtype.val_injective⟩
  have hmap : ((diagSites Λ Q).filter fun u => u ∈ D).map e = C ∩ Q := by
    ext y
    simp only [Finset.mem_map, Finset.mem_filter, diagSites, Finset.mem_univ, true_and,
      Finset.mem_inter, C]
    constructor
    · rintro ⟨u, ⟨hu, hd⟩, rfl⟩
      exact ⟨⟨u, hd, rfl⟩, hu⟩
    · rintro ⟨⟨u, hd, rfl⟩, hu⟩
      exact ⟨u, ⟨hu, hd⟩, rfl⟩
  rw [sum_diagMat, ← hmap, Finset.card_map, div_eq_mul_inv, ← nsmul_eq_mul,
    ← Finset.sum_const, Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hu : u ∈ D <;> simp [FiniteGraph.pairDeleted, hu, fg_pair_self]

/-- Uniform free-box pair comparison on the full first-excess scale. -/
theorem stack_pair_upper {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ β : ℝ in 𝓝[>] criticalCoupling,
      ∀ {M k K : ℕ} (st : Stack M k K), st.β = β →
        ∀ u w : cube M, supDist u.val w.val ≤ firstExcessScale β δ →
          st.F.pair u w ≤ C * criticalA (max 1 (supDist u.val w.val)) := by
  obtain ⟨_, C, _, hC, hp⟩ := h.upstream.pair_near_critical
  have hβ₀ : ∀ᶠ β : ℝ in 𝓝[>] criticalCoupling, 0 ≤ β :=
    eventually_mem_nhdsWithin.mono fun _ hβ => criticalCoupling_nonneg.trans hβ.le
  refine ⟨max (1 / criticalA 1) C, hC.trans_le (le_max_right _ _), ?_⟩
  filter_upwards [hβ₀, hp, h.upstream.free_state_exists, h.upstream.pair_eq_free,
    h.upstream.plus_trans_inv] with β hβ hpβ hfree heq htrans
  intro M k K st hst u w hd
  have hA := h.critical.criticalA_pos
  by_cases he : u.val = w.val
  · obtain rfl : u = w := Subtype.ext he
    rw [fg_pair_self, show max 1 (supDist u.val u.val) = 1 by simp [supDist, supNorm]]
    exact (div_le_iff₀ (hA 1)).mp (le_max_left _ _)
  have hJ : ∀ a b : cube M, st.F.J a b = coupling β a.val b.val := by
    subst β
    exact AppBFull.boxSubFiniteGraph_J_eq_coupling hβ M
  rw [AppBFull.abstract_pair_eq_boxExpect _ _ hJ, max_eq_right (supDist_pos_of_ne_bc he)]
  refine (freeBox_le_plusPair_le_plusBox hβ hfree heq (cube M) u.2 w.2).1.trans ?_
  have htr : plusPair β u.val w.val = plusPair β 0 (w.val - u.val) := by
    simpa [sub_eq_add_neg, add_comm] using (htrans u.val w.val (-u.val)).1.symm
  have hn : supNorm (w.val - u.val) = supDist u.val w.val := by
    rw [supDist_symm_bc]
    rfl
  have hbound := (hpβ (w.val - u.val) (sub_ne_zero.mpr (Ne.symm he))).2
  rw [hn, min_eq_left hd] at hbound
  rw [htr]
  exact hbound.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hA _).le)

section Diagonal

variable {Λ Q : Finset Site} {b : ℕ}

private lemma diagMat_quadratic (x : Λ → ℝ) :
    (∑ u : Λ, ∑ v : Λ, x u * diagMat Λ Q b u v * x v) =
      ∑ u ∈ diagSites Λ Q, ((b : ℝ) ^ 3 * criticalA b)⁻¹ * x u ^ 2 := by
  simpa only [sq, mul_left_comm, mul_assoc, mul_comm] using
    (sum_diagMat (Q := Q) (b := b) (fun u v => x u * x v))

private lemma sum_diagMat_twice (f : Λ → Λ → Λ → Λ → ℝ) :
    (∑ u : Λ, ∑ v : Λ, ∑ w : Λ, ∑ q : Λ,
      diagMat Λ Q b u v * (diagMat Λ Q b w q * f u v w q)) =
    ∑ u ∈ diagSites Λ Q, ∑ w ∈ diagSites Λ Q,
      ((b : ℝ) ^ 3 * criticalA b)⁻¹ * (((b : ℝ) ^ 3 * criticalA b)⁻¹ * f u u w w) := by
  simp_rw [← Finset.mul_sum, sum_diagMat]
  simp_rw [Finset.mul_sum]

private lemma diagMat_trace (F : FiniteGraph Λ) :
    (∑ u : Λ, ∑ v : Λ, ∑ w : Λ, ∑ q : Λ,
      diagMat Λ Q b u v * F.pair v w * diagMat Λ Q b w q * F.pair q u) =
    ∑ u ∈ diagSites Λ Q, ∑ w ∈ diagSites Λ Q,
      (((b : ℝ) ^ 3 * criticalA b)⁻¹ * F.pair u w) ^ 2 := by
  refine Eq.trans ?_ ((sum_diagMat_twice (Q := Q) (b := b)
    (fun u v w q => F.pair v w * F.pair q u)).trans ?_)
  · refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
      Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun q _ => ?_
    ring
  · refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
    rw [fg_pair_symm F w u]
    ring

/-- Cauchy–Schwarz on pairs of witness sites controls the operator by the
square root of the same sum of squares used for the trace. -/
private lemma diagMat_operator (F : FiniteGraph Λ) (hA : 0 < criticalA b) {T : ℝ}
    (hT : (∑ u ∈ diagSites Λ Q, ∑ w ∈ diagSites Λ Q,
      (((b : ℝ) ^ 3 * criticalA b)⁻¹ * F.pair u w) ^ 2) ≤ T)
    (x : Λ → ℝ) :
    (∑ u : Λ, ∑ v : Λ, ∑ w : Λ, ∑ q : Λ,
      x u * diagMat Λ Q b u v * F.pair v w * diagMat Λ Q b w q * x q) ≤
      √T * ∑ u : Λ, ∑ v : Λ, x u * diagMat Λ Q b u v * x v := by
  let S := diagSites Λ Q
  let a := ((b : ℝ) ^ 3 * criticalA b)⁻¹
  have ha : 0 ≤ a := by unfold a; positivity
  have hx : 0 ≤ ∑ u ∈ S, a * x u ^ 2 :=
    Finset.sum_nonneg fun _ _ => mul_nonneg ha (sq_nonneg _)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (S ×ˢ S)
    (fun p => a * F.pair p.1 p.2) (fun p => a * x p.1 * x p.2)
  rw [Finset.sum_product, Finset.sum_product, Finset.sum_product] at hcs
  have hprod : (∑ u ∈ S, ∑ w ∈ S, (a * x u * x w) ^ 2) =
      (∑ u ∈ S, a * x u ^ 2) ^ 2 := by
    rw [sq (∑ u ∈ S, a * x u ^ 2), Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ => by ring
  rw [hprod] at hcs
  have hs := Real.sqrt_le_sqrt (hcs.trans (mul_le_mul_of_nonneg_right hT (sq_nonneg _)))
  have hT₀ : 0 ≤ T := le_trans
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hT
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul hT₀, Real.sqrt_sq hx] at hs
  rw [diagMat_quadratic]
  refine le_trans (le_of_eq ?_) ((le_abs_self _).trans hs)
  refine Eq.trans ?_ ((sum_diagMat_twice (Q := Q) (b := b)
    (fun u v w q => x u * F.pair v w * x q)).trans ?_)
  · refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
      Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun q _ => ?_
    ring
  · refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
    unfold a
    ring

end Diagonal

private lemma diagSites_in_cell {Λ Q : Finset Site} {z : Site} {b : ℕ}
    (hb : 1 ≤ b) (hQ : Q ⊆ closedCube z (25 * b)) :
    (diagSites Λ Q).map (⟨Subtype.val, Subtype.val_injective⟩ : Λ ↪ Site) ⊆
      bandCell (fun i => z i - (25 * b : ℕ)) (51 * b) := by
  intro y hy
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hy
  have hmem := hQ (Finset.mem_filter.mp hu).2
  rw [closedCube, Fintype.mem_piFinset] at hmem
  refine mem_bandCell_iff.mpr fun i => ?_
  have hi := Finset.mem_Icc.mp (hmem i)
  change z i - ((25 * b : ℕ) : ℤ) ≤ u.val i ∧
    u.val i < z i - ((25 * b : ℕ) : ℤ) + ((51 * b : ℕ) : ℤ)
  omega

/-- Dominate each row on the finite-volume support by its radial majorant
on the entire half-open cell. -/
private lemma diagSites_pair_sq_sum {Λ Q : Finset Site} (F : FiniteGraph Λ)
    {x : Site} {t : ℕ} {C R : ℝ}
    (hsub : (diagSites Λ Q).map (⟨Subtype.val, Subtype.val_injective⟩ : Λ ↪ Site) ⊆
      bandCell x t)
    (hub : ∀ u w : Λ, supDist u.val w.val < t →
      F.pair u w ≤ C * criticalA (max 1 (supDist u.val w.val)))
    (hrow : ∀ p ∈ bandCell x t,
      ∑ y ∈ bandCell x t, (C * criticalA (max 1 (supDist p y))) ^ 2 ≤ R)
    (hR : 0 ≤ R) :
    ∑ u ∈ diagSites Λ Q, ∑ w ∈ diagSites Λ Q, F.pair u w ^ 2 ≤ (t : ℝ) ^ 3 * R := by
  let e : Λ ↪ Site := ⟨Subtype.val, Subtype.val_injective⟩
  have hin (u : Λ) (hu : u ∈ diagSites Λ Q) : u.val ∈ bandCell x t :=
    hsub (Finset.mem_map.mpr ⟨u, hu, rfl⟩)
  have hcard : ((diagSites Λ Q).card : ℝ) ≤ (t : ℝ) ^ 3 := by
    have hc := Finset.card_le_card hsub
    rw [Finset.card_map, card_bandCell] at hc
    exact_mod_cast hc
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hcard hR)
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun u hu => ?_
  let f (y : Site) := (C * criticalA (max 1 (supDist u.val y))) ^ 2
  calc
    _ ≤ ∑ y ∈ (diagSites Λ Q).map e, f y := by
      rw [Finset.sum_map]
      exact Finset.sum_le_sum fun w hw => pow_le_pow_left₀ (fg_pair_nonneg F u w)
        (hub u w (bandCell_supDist_lt (hin u hu) (hin w hw))) _
    _ ≤ ∑ y ∈ bandCell x t, f y :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
    _ ≤ R := hrow _ (hin u hu)

private lemma diagMat_normalize {Λ Q : Finset Site} (F : FiniteGraph Λ)
    {b : ℕ} (hb : 1 ≤ b) (hA : 0 < criticalA b)
    {R c : ℝ} (hR : 0 ≤ R) (hc : 0 < c)
    (hcomp : c * criticalA (51 * b) ≤ criticalA b)
    (hpos : 0 < criticalA (51 * b))
    (hsum : (∑ u ∈ diagSites Λ Q, ∑ w ∈ diagSites Λ Q, F.pair u w ^ 2) ≤
      ((51 * b : ℕ) : ℝ) ^ 3 * (((51 * b : ℕ) : ℝ) ^ 3 * (R * criticalA (51 * b) ^ 2))) :
    (∑ u ∈ diagSites Λ Q, ∑ w ∈ diagSites Λ Q,
      (((b : ℝ) ^ 3 * criticalA b)⁻¹ * F.pair u w) ^ 2) ≤ 51 ^ 6 * R / c ^ 2 := by
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hsq := pow_le_pow_left₀ hpos.le ((le_div_iff₀' hc).mpr hcomp) 2
  simp_rw [mul_pow, ← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left hsum (sq_nonneg _)).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq hR)
      (by positivity)) (by positivity)) (sq_nonneg _)).trans ?_
  push_cast
  field_simp
  exact le_rfl

/-- A uniform trace bound for diagonal witnesses. The side 51b encloses
the closed cube of radius 25b with room for its two endpoints. -/
private lemma diagMat_sq_bound {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ)
    {C : ℝ} (hC : 0 < C) :
    ∃ T : ℝ, 0 < T ∧ ∀ {Λ : Finset Site} (F : FiniteGraph Λ)
      (z : Site) (Q : Finset Site) (b : ℕ), 1 ≤ b → Q ⊆ closedCube z (25 * b) →
      (∀ u w : Λ, supDist u.val w.val < 51 * b →
        F.pair u w ≤ C * criticalA (max 1 (supDist u.val w.val))) →
      (∑ u ∈ diagSites Λ Q, ∑ w ∈ diagSites Λ Q,
        (((b : ℝ) ^ 3 * criticalA b)⁻¹ * F.pair u w) ^ 2) ≤ T := by
  let p := (1 + 2 * Δ) / 2
  let q := (2 * Δ + 3 / 2) / 2
  have hp : 1 < p := by unfold p; linarith [h.critical.delta_gt]
  have hp' : p < 2 * Δ := by unfold p; linarith [h.critical.delta_gt]
  have hq : 2 * Δ < q := by unfold q; linarith [h.critical.delta_lt]
  have hq' : q < 3 / 2 := by unfold q; linarith [h.critical.delta_lt]
  obtain ⟨c, A, hc, hA, _, hr⟩ := h.critical.critical_pair_bounds p q hp hp' hq hq'
  let R := C ^ 2 * (A ^ 2 + 54 * A ^ 2 * (2 / (3 - 2 * q)))
  have hR : 0 < R := by
    have : 0 < 3 - 2 * q := by linarith
    unfold R
    positivity
  refine ⟨51 ^ 6 * R / c ^ 2, by positivity, ?_⟩
  intro Λ F z Q b hb hQ hub
  let t := 51 * b
  let x : Site := fun i => z i - (25 * b : ℕ)
  have hpos := h.critical.criticalA_pos
  have hbt : b ≤ t := by unfold t; omega
  have ht := hb.trans hbt
  have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hcA : c * criticalA t ≤ criticalA b := by
    have hdiv : 1 ≤ (t : ℝ) / (b : ℝ) :=
      (one_le_div (Nat.cast_pos.mpr hb)).mpr (by exact_mod_cast hbt)
    have hcp := le_mul_of_one_le_right hc.le (Real.one_le_rpow hdiv (by linarith : 0 ≤ p))
    exact (le_div_iff₀ (hpos t)).mp (hcp.trans (hr b t hb hbt).1)
  refine diagMat_normalize F hb (hpos _) hR.le hc hcA (hpos _) ?_
  refine diagSites_pair_sq_sum F (diagSites_in_cell hb hQ) hub ?_ (by positivity)
  intro u hu
  have hrow := bandCell_sq_row_sum_le hp (hp'.trans hq) hq' hc hA hC.le hpos hr
    x u t ht hu (fun y => C * criticalA (max 1 (supDist u y)))
    (fun _ _ => mul_nonneg hC.le (hpos _).le) (fun _ _ => le_rfl)
  rw [zpow_neg, show (t : ℝ) ^ (3 : ℤ) = (t : ℝ) ^ 3 from rfl] at hrow
  exact (inv_mul_le_iff₀ (pow_pos ht' 3)).mp hrow

/-- Single diagonal test for any finite graph with the local pair bound.
Only distances below 51b enter the proof. -/
theorem diagMat_exp_bound {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ)
    (hOrd : OrderedExpQuadMoment) {C : ℝ} (hC : 0 < C) :
    ∃ s L : ℝ, 0 < s ∧ 1 ≤ L ∧
      ∀ {Λ : Finset Site} (F : FiniteGraph Λ) (z : Site) (Q : Finset Site) (b : ℕ),
        1 ≤ b → Q ⊆ closedCube z (25 * b) →
        (∀ u w : Λ, supDist u.val w.val < 51 * b →
          F.pair u w ≤ C * criticalA (max 1 (supDist u.val w.val))) →
        twoCopyMean F.J 0 (fun p =>
          Real.exp (s * ∑ u : Λ, ∑ v : Λ, diagMat Λ Q b u v *
            (F.pair u v - 2 * pqP p.1 p.2 u * pqP p.1 p.2 v))) ≤ Real.exp L := by
  obtain ⟨T, hT, htrace⟩ := diagMat_sq_bound h hC
  obtain ⟨c₀, C₀, hc₀, hC₀, hmom⟩ := hOrd
  let t := c₀ / √T
  have ht : 0 < t := div_pos hc₀ (Real.sqrt_pos.mpr hT)
  have htlam : t * √T ≤ c₀ := (div_mul_cancel₀ _ (Real.sqrt_pos.mpr hT).ne').le
  refine ⟨2 * t, max 1 (Real.log C₀ + C₀ * t ^ 2 * T), mul_pos two_pos ht, le_max_left _ _, ?_⟩
  intro Λ F z Q b hb hQ hub
  have htr := htrace F z Q b hb hQ hub
  have hA := h.critical.criticalA_pos b
  have hnonneg (u v : Λ) : 0 ≤ diagMat Λ Q b u v := by
    unfold diagMat
    split <;> positivity
  have hsymm (u v : Λ) : diagMat Λ Q b u v = diagMat Λ Q b v u := by
    by_cases he : u = v
    · rw [he]
    · simp [diagMat, he, Ne.symm he]
  have hpsd (x : Λ → ℝ) : 0 ≤ ∑ u : Λ, ∑ v : Λ, x u * diagMat Λ Q b u v * x v := by
    rw [diagMat_quadratic]
    exact Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (sq_nonneg _)
  have hbound := hmom F (diagMat Λ Q b) T (√T) t hnonneg hsymm hpsd hT.le
    (Real.sqrt_nonneg _) ht.le htlam ((diagMat_trace F).le.trans htr)
    (diagMat_operator F hA htr)
  have hsquare (a : ℝ) : Real.exp (t * a) ^ 2 = Real.exp (2 * t * a) := by
    rw [sq, ← Real.exp_add, ← two_mul, mul_assoc]
  refine le_trans ?_ (Real.exp_le_exp.mpr (le_max_right _ _))
  rw [Real.exp_add, Real.exp_log (zero_lt_one.trans_le hC₀)]
  simpa only [hsquare, Pi.zero_def] using hbound

/-- One-band moment for a potential-tail witness in a stack. Both constants
in the moment are independent of the box, the band, and the witness depth. -/
theorem one_band_diag_exp_bound {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ)
    (hOrd : OrderedExpQuadMoment) :
    ∃ cstar s L : ℝ, 0 < cstar ∧ 0 < s ∧ 1 ≤ L ∧
      ∀ᶠ β : ℝ in 𝓝[>] criticalCoupling,
        ∀ {M k K : ℕ} (st : Stack M k K), st.β = β →
          ∀ (v b : ℕ) (z : Site) (Q : Finset Site),
            1 ≤ v → 1 ≤ b → b ≤ v → Q ⊆ closedCube z (25 * b) → Q ⊆ cube M →
            (v : ℝ) ≤ cstar * (firstExcessScale β δ : ℝ) →
            twoCopyMean st.F.J 0 (fun p =>
              Real.exp (s * ∑ u : cube M, ∑ w : cube M, diagMat (cube M) Q b u w *
                (st.F.pair u w - 2 * pqP p.1 p.2 u * pqP p.1 p.2 w))) ≤ Real.exp L := by
  obtain ⟨C, hC, hev⟩ := stack_pair_upper h
  obtain ⟨s, L, hs, hL, hband⟩ := diagMat_exp_bound h hOrd hC
  refine ⟨1 / 51, s, L, by norm_num, hs, hL, ?_⟩
  filter_upwards [hev] with β hp
  intro M k K st hst v b z Q _ hb hbv hQ _ hv
  refine hband st.F z Q b hb hQ fun u w hd => hp st hst u w ?_
  have hscale : 51 * v ≤ firstExcessScale β δ := by
    exact_mod_cast (show 51 * (v : ℝ) ≤ (firstExcessScale β δ : ℝ) by linarith)
  omega

end IsingOrderedGap.AppBB10
