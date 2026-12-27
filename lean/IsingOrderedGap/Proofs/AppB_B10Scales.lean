-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppB_CapacityChain
public import IsingOrderedGap.Proofs.AppB_B10Units
public import IsingOrderedGap.Proofs.Sec3_LatticeBridge

/-!
# Appendix B.2 — critical units and first excess scales

Ordered (v5, lines 157–165, 816) divides the critical sum by the cube of
the radius. The paper (lines 117, 181) divides by the number of sites.
We compare the two only at positive integer radii, since the paper extends its
mean to radius zero by the value at one.
-/

@[expose] public section

open scoped Classical
open Filter Topology

namespace IsingOrderedGap.AppBB10

theorem ordA_eq {r : ℕ} (hr : 1 ≤ r) :
    ordA r = ((2 * (r : ℝ) + 1) / (r : ℝ)) ^ 3 * criticalA r := by
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  simp only [ordA, criticalA, max_eq_left hr, card_cube]
  push_cast
  field_simp

theorem ordU_eq {r : ℕ} (hr : 1 ≤ r) :
    ordU r = (2 * (r : ℝ) + 1) ^ 3 * criticalA r := by
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  rw [ordU, ordA_eq hr, div_pow]
  field_simp

theorem ordB_eq {r : ℕ} (hr : 1 ≤ r) :
    ordB r = ((2 * (r : ℝ) + 1) / (r : ℝ)) ^ 6 *
      ((r : ℝ) ^ 3 * criticalA r ^ 2) := by
  rw [ordB, ordA_eq hr, mul_pow, ← pow_mul]
  ring

theorem ordB_eq_mul (r : ℕ) : ordB r = ordA r * ordU r := by
  unfold ordB ordU
  ring

theorem ordA_bounds {r : ℕ} (hr : 1 ≤ r) (hA : 0 < criticalA r) :
    8 * criticalA r ≤ ordA r ∧ ordA r ≤ 27 * criticalA r := by
  have hr1 : 1 ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
  have hr0 := zero_lt_one.trans_le hr1
  have hlo : 2 ≤ (2 * (r : ℝ) + 1) / r := (le_div_iff₀ hr0).mpr (by linarith)
  have hhi : (2 * (r : ℝ) + 1) / r ≤ 3 := (div_le_iff₀ hr0).mpr (by linarith)
  rw [ordA_eq hr]
  constructor
  · apply mul_le_mul_of_nonneg_right _ hA.le
    simpa only [show (2 : ℝ) ^ 3 = 8 by norm_num] using
      pow_le_pow_left₀ (by norm_num) hlo 3
  · apply mul_le_mul_of_nonneg_right _ hA.le
    simpa only [show (3 : ℝ) ^ 3 = 27 by norm_num] using
      pow_le_pow_left₀ (by positivity) hhi 3

theorem ordU_bounds {r : ℕ} (hr : 1 ≤ r) (hA : 0 < criticalA r) :
    8 * ((r : ℝ) ^ 3 * criticalA r) ≤ ordU r ∧
    ordU r ≤ 27 * ((r : ℝ) ^ 3 * criticalA r) := by
  obtain ⟨hlo, hhi⟩ := ordA_bounds hr hA
  rw [ordU, mul_left_comm (8 : ℝ), mul_left_comm (27 : ℝ)]
  exact ⟨mul_le_mul_of_nonneg_left hlo (by positivity),
    mul_le_mul_of_nonneg_left hhi (by positivity)⟩

theorem ordB_bounds {r : ℕ} (hr : 1 ≤ r) (hA : 0 < criticalA r) :
    64 * ((r : ℝ) ^ 3 * criticalA r ^ 2) ≤ ordB r ∧
    ordB r ≤ 729 * ((r : ℝ) ^ 3 * criticalA r ^ 2) := by
  obtain ⟨hlo, hhi⟩ := ordA_bounds hr hA
  have hpos : 0 < ordA r := lt_of_lt_of_le (by positivity) hlo
  rw [ordB, mul_left_comm (64 : ℝ), mul_left_comm (729 : ℝ)]
  constructor
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [mul_pow, show (8 : ℝ) ^ 2 = 64 by norm_num] using
      pow_le_pow_left₀ (by positivity) hlo 2
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [mul_pow, show (27 : ℝ) ^ 2 = 729 by norm_num] using
      pow_le_pow_left₀ hpos.le hhi 2

/-! ## First excess

Both definitions use the free pair, the maximum norm sphere and a weak
inequality (v3 source l. 190, Ordered lines 231–235). Only the unit changes.
The comparison needs a witness for the Ordered threshold. It supplies a
a witness for the scale in this paper at the same radius.
-/

theorem ordFirstExcessScale_spec {β δₒ : ℝ} (hs : (ordExcessRadii β δₒ).Nonempty) :
    ordFirstExcessScale β δₒ ∈ ordExcessRadii β δₒ :=
  Nat.sInf_mem hs

/-- The natural infimum uses zero for the empty set. With support it
selects an actual witnessing radius, necessarily at least one. -/
theorem ordFirstExcessScale_pos_iff {β δₒ : ℝ} :
    1 ≤ ordFirstExcessScale β δₒ ↔ (ordExcessRadii β δₒ).Nonempty := by
  unfold ordFirstExcessScale
  constructor
  · intro h
    rw [Set.nonempty_iff_ne_empty]
    intro he
    rw [he, Nat.sInf_empty] at h
    omega
  · intro h
    exact (Nat.sInf_mem h).1

/-- Any Ordered tolerance at least δ/8 works when it has support. -/
theorem firstExcessScale_le_ord_of_le {β δ δₒ : ℝ}
    (hA : ∀ r : ℕ, 1 ≤ r → 0 < criticalA r)
    (hδₒ : 0 ≤ δₒ) (hδ : δ ≤ 8 * δₒ) (hs : (ordExcessRadii β δₒ).Nonempty) :
    firstExcessScale β δ ≤ ordFirstExcessScale β δₒ := by
  unfold firstExcessScale ordFirstExcessScale
  apply csInf_le_csInf (OrderBot.bddBelow _) hs
  rintro r ⟨hr, x, hx, hex⟩
  refine ⟨hr, x, hx, ?_⟩
  calc
    δ * criticalA r ≤ 8 * δₒ * criticalA r :=
      mul_le_mul_of_nonneg_right hδ (hA r hr).le
    _ = δₒ * (8 * criticalA r) := by ring
    _ ≤ δₒ * ordA r := mul_le_mul_of_nonneg_left (ordA_bounds hr (hA r hr)).1 hδₒ
    _ ≤ _ := hex

theorem firstExcessScale_le_ord {β δ : ℝ}
    (hA : ∀ r : ℕ, 1 ≤ r → 0 < criticalA r)
    (hδ : 0 ≤ δ) (hs : (ordExcessRadii β (δ / 8)).Nonempty) :
    firstExcessScale β δ ≤ ordFirstExcessScale β (δ / 8) :=
  firstExcessScale_le_ord_of_le hA (by positivity) (by linarith) hs

/-- Exact support condition including the zero default. When the paper
scale is positive the comparison is equivalent to Ordered support. -/
theorem firstExcessScale_le_ord_iff {β δ : ℝ}
    (hA : ∀ r : ℕ, 1 ≤ r → 0 < criticalA r) (hδ : 0 ≤ δ) :
    firstExcessScale β δ ≤ ordFirstExcessScale β (δ / 8) ↔
      firstExcessScale β δ = 0 ∨ (ordExcessRadii β (δ / 8)).Nonempty := by
  constructor
  · intro hle
    by_cases hz : firstExcessScale β δ = 0
    · exact Or.inl hz
    · exact Or.inr (ordFirstExcessScale_pos_iff.mp ((Nat.one_le_iff_ne_zero.mpr hz).trans hle))
  · rintro (hz | hs)
    · rw [hz]
      exact Nat.zero_le _
    · exact firstExcessScale_le_ord hA hδ hs

/-- Use only the linear part of the lower power bound, since p₋ > 1.
This controls both the decay needed for support and the rounded clock. -/
private theorem critical_scale_bounds {Δ E : ℝ} (h : CriticalTheoryInputs Δ E) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      (∀ x : Site, x ≠ 0 → criticalPair 0 x ≤ C * criticalA (supNorm x)) ∧
      ∀ u v : ℕ, 1 ≤ u → u ≤ v →
        c * (v : ℝ) * criticalA v ≤ (u : ℝ) * criticalA u := by
  obtain ⟨p, hp, hp'⟩ := exists_between (show 1 < 2 * Δ by linarith only [h.delta_gt])
  obtain ⟨q, hq, hq'⟩ := exists_between (show 2 * Δ < 3 / 2 by linarith only [h.delta_lt])
  obtain ⟨c, C, hc, hC, hpair, hratio⟩ := h.critical_pair_bounds p q hp hp' hq hq'
  refine ⟨c, C, hc, hC, fun x hx => (hpair x hx).2, ?_⟩
  intro u v hu huv
  have hu' : 0 < (u : ℝ) := Nat.cast_pos.mpr hu
  have hbase : 1 ≤ (v : ℝ) / u := (one_le_div hu').mpr (Nat.cast_le.mpr huv)
  have hpow : (v : ℝ) / u ≤ ((v : ℝ) / u) ^ p := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hbase hp.le
  have hlin := (mul_le_mul_of_nonneg_left hpow hc.le).trans (hratio u v hu huv).1
  have hm := (le_div_iff₀ (h.criticalA_pos v)).mp hlin
  rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ hu', mul_comm (criticalA u)] at hm
  exact hm

/-- Ordered source l. 236. A positive uniform lower bound on the free pair
gives support at every nonnegative tolerance, since the critical pair
and both critical units decay along the chosen sequence of sites. -/
theorem ordExcessRadii_nonempty {Δ E β δₒ m : ℝ} (h : CriticalTheoryInputs Δ E)
    (hδₒ : 0 ≤ δₒ) (hm : 0 < m) (hfree : ∀ x : Site, m ≤ stateCorr β 2 ![0, x]) :
    (ordExcessRadii β δₒ).Nonempty := by
  obtain ⟨c, C, hc, hC, hpair, hscale⟩ := critical_scale_bounds h
  have hA1 := h.criticalA_pos 1
  obtain ⟨n, hn⟩ := exists_nat_gt ((C + 27 * δₒ) * criticalA 1 / (c * m))
  have hn0 : 0 < (n : ℝ) := lt_trans (by positivity) hn
  have hn1 : 1 ≤ n := Nat.cast_pos.mp hn0
  have hdecay : c * (n : ℝ) * criticalA n ≤ criticalA 1 := by
    simpa only [Nat.cast_one, one_mul] using hscale 1 n le_rfl hn1
  have hsmall : (C + 27 * δₒ) * criticalA n ≤ m := by
    apply le_of_mul_le_mul_left _ (mul_pos hc hn0)
    calc
      _ = (C + 27 * δₒ) * (c * n * criticalA n) := by ring
      _ ≤ (C + 27 * δₒ) * criticalA 1 := mul_le_mul_of_nonneg_left hdecay (by positivity)
      _ ≤ (n : ℝ) * (c * m) := ((div_lt_iff₀ (mul_pos hc hm)).mp hn).le
      _ = c * n * m := by ring
  let x : Site := fun _ => (n : ℤ)
  have hx : supNorm x = n := by
    apply le_antisymm
    · simp [supNorm, Finset.sup_le_iff, x]
    · simpa [x, supNorm] using
        (Finset.le_sup (f := fun i : Fin 3 => (x i).natAbs) (Finset.mem_univ 0))
  have hx0 : x ≠ 0 := by
    intro he
    have : (n : ℤ) = 0 := congrFun he 0
    omega
  have hGc := hpair x hx0
  rw [hx] at hGc
  have hunit := mul_le_mul_of_nonneg_left (ordA_bounds hn1 (h.criticalA_pos n)).2 hδₒ
  refine ⟨n, hn1, x, hx, ?_⟩
  linarith only [hunit, hGc, hsmall, hfree x]

/-- Near criticality the published inputs supply the support condition
for all tolerances at once. We use m(β)² as the free-pair lower bound. -/
theorem eventually_ordExcessRadii_nonempty {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ) :
    ∀ᶠ β in 𝓝[>] criticalCoupling, ∀ δₒ : ℝ, 0 ≤ δₒ → (ordExcessRadii β δₒ).Nonempty := by
  filter_upwards [h.upstream.firstExcess_atTop.eventually_ge_atTop 1,
    h.upstream.mag_subpower_lower 1 zero_lt_one,
    h.upstream.pair_eq_free, h.upstream.truncPair_nonneg]
    with β hN hmag hpair htr
  have hm : 0 < spontMag β ^ 2 :=
    lt_of_lt_of_le (mul_pos (h.critical.criticalA_pos _)
      (Real.rpow_pos_of_pos (zero_lt_one.trans_le hN) _)) hmag
  intro δₒ hδₒ
  apply ordExcessRadii_nonempty h.critical hδₒ hm
  intro x
  rw [← hpair 0 x]
  exact sub_nonneg.mp (htr 0 x)

theorem eventually_firstExcessScale_le_ord {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ) :
    ∀ᶠ β in 𝓝[>] criticalCoupling, firstExcessScale β δ ≤ ordFirstExcessScale β (δ / 8) := by
  filter_upwards [eventually_ordExcessRadii_nonempty h] with β hs
  exact firstExcessScale_le_ord (fun r _ => h.critical.criticalA_pos r)
    h.delta_tol_pos.le (hs _ (div_nonneg h.delta_tol_pos.le (by norm_num)))

theorem ordFirstExcessScale_atTop {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ) :
    Tendsto (fun β => (ordFirstExcessScale β (δ / 8) : ℝ)) (𝓝[>] criticalCoupling) atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [h.upstream.firstExcess_atTop.eventually_ge_atTop b,
    eventually_firstExcessScale_le_ord h] with β hb hle
  exact hb.trans (Nat.cast_le.mpr hle)

/-! ## Clock radius -/

/-- LowTemp Lemmas 3.11 and 3.18 in the units of the paper. The volume test
uses the mean in this paper at v, while the rate-one clocks of Ordered (A.5)
run up to the reciprocal of the Ordered unit at the rounded radius. -/
theorem clock_units {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ)
    (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ a : ℝ, 0 < a ∧ ∀ v : ℕ, 1 ≤ v → 2 ≤ η * v →
      let t := ⌊η * (v : ℝ)⌋₊
      1 ≤ t ∧ t ≤ v ∧ 0 < ordU t ∧ a * ((v : ℝ) ^ 3 * criticalA v) ≤ ordU t := by
  obtain ⟨c, _, hc, _, _, hscale⟩ := critical_scale_bounds h.critical
  refine ⟨8 * c * (η / 2) ^ 2, by positivity, ?_⟩
  intro v hv hηv t
  have ht : 1 ≤ t := Nat.le_floor (by rw [Nat.cast_one]; linarith)
  have htv : t ≤ v := by
    apply (Nat.cast_le (α := ℝ)).mp
    exact (Nat.floor_le (by positivity : 0 ≤ η * (v : ℝ))).trans
      (mul_le_of_le_one_left (by positivity) hη1)
  have hhalf : η / 2 * (v : ℝ) ≤ (t : ℝ) := by
    have hlt : η * (v : ℝ) < (t : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hvA := h.critical.criticalA_pos v
  have hbound : 8 * c * (η / 2) ^ 2 * ((v : ℝ) ^ 3 * criticalA v) ≤ ordU t := by
    calc
      _ = 8 * ((η / 2 * (v : ℝ)) ^ 2 * (c * v * criticalA v)) := by ring
      _ ≤ 8 * ((t : ℝ) ^ 2 * ((t : ℝ) * criticalA t)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (pow_le_pow_left₀ (by positivity) hhalf 2)
            (hscale t v ht htv) (by positivity) (by positivity)) (by norm_num)
      _ = 8 * ((t : ℝ) ^ 3 * criticalA t) := by ring
      _ ≤ ordU t := (ordU_bounds ht (h.critical.criticalA_pos t)).1
  exact ⟨ht, htv, lt_of_lt_of_le (by positivity) hbound, hbound⟩

end IsingOrderedGap.AppBB10
