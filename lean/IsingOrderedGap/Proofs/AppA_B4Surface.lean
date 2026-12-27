-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B4Components
public import IsingOrderedGap.Proofs.AppA_B4Proj
import all IsingOrderedGap.Proofs.AppA_A5LossMoment
import IsingOrderedGap.Proofs.AppA2_ChiTools

/-!
# Appendix B.4 — Summing the expected loss from erasing components at a tube

LowTemp, lines 1385–1412, and Therm, lines 1343–1389. The retained corners may
be any subset of the grid. We count cells by their volume and charge a layer
at distance `d` using the critical value at `d`. No nesting of the sets of
exceptional corners as `d` varies is needed.
-/

@[expose] public section

open scoped Classical

namespace IsingOrderedGap.AppAB4

open AppAFull

/-- Disjoint grid cells covered by a set of lattice sites use exactly `u³`
sites each. The cover may be chosen separately at each scale. -/
theorem surface_cells_card_le {z : Site} {m u : ℕ} {S L : Finset Site}
    (hS : S ⊆ bandGridCorners z m u) (hL : ∀ x ∈ S, bandCell x u ⊆ L) :
    S.card * u ^ 3 ≤ L.card := by
  have hd : Set.PairwiseDisjoint (S : Set Site) (fun x => bandCell x u) :=
    fun _ hx _ hy hne => bandCell_disjoint_of_corners (hS hx) (hS hy) hne
  have hsub : S.biUnion (fun x => bandCell x u) ⊆ L := by
    intro y hy
    obtain ⟨x, hx, hyx⟩ := Finset.mem_biUnion.mp hy
    exact hL x hx hyx
  have h := Finset.card_le_card hsub
  rw [Finset.card_biUnion hd] at h
  simpa only [card_bandCell, Finset.sum_const, smul_eq_mul] using h

/-- Sites of the band within distance `r` of both the tube and its complement.
For an embedded tube use `T q := ∃ v ∈ tube, ι q = some v`. -/
noncomputable def tubeBoundaryLayer (T : Site → Prop) (z : Site) (m r : ℕ) : Finset Site :=
  (bandSet z m).filter fun y =>
    (∃ t, T t ∧ supDist y t < r) ∧ (∃ q, ¬ T q ∧ supDist y q < r)

/-- If a retained cell fails the far estimate at `d ≥ u`, every site in
it lies within `2d` of both sides of the boundary. -/
theorem surface_exceptional_card_le {z : Site} {m u d : ℕ} {T : Site → Prop}
    {R : Finset Site} {f : Site → ℝ} {a s : ℝ} (hud : u ≤ d)
    (hR : R ⊆ bandGridCorners z m u)
    (hret : ∀ x ∈ R, ¬ ∀ q ∈ bandCell x u, T q)
    (hfar : ∀ x ∈ R, (∀ p ∈ bandCell x u, ∀ t, T t → d ≤ supDist p t) →
      f x ≤ a * criticalA d)
    (hs : ((tubeBoundaryLayer T z m (2 * d)).card : ℝ) ≤ s * (m : ℝ) ^ 2 * (2 * d)) :
    ((R.filter fun x => a * criticalA d < f x).card : ℝ) * (u : ℝ) ^ 3 ≤
      (2 * s) * (m : ℝ) ^ 2 * d := by
  let S := R.filter fun x => a * criticalA d < f x
  have hS : S ⊆ bandGridCorners z m u := (Finset.filter_subset _ _).trans hR
  have hL : ∀ x ∈ S, bandCell x u ⊆ tubeBoundaryLayer T z m (2 * d) := by
    intro x hx y hy
    obtain ⟨hxR, hfx⟩ := Finset.mem_filter.mp hx
    have hnear := mt (hfar x hxR) (not_le.mpr hfx)
    have hout := hret x hxR
    push Not at hnear hout
    obtain ⟨p, hp, t, ht, hpt⟩ := hnear
    obtain ⟨q, hq, hqt⟩ := hout
    refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hS hx)).2.2 hy,
      ⟨t, ht, ?_⟩, ⟨q, hqt, ?_⟩⟩
    · have := bandCell_supDist_lt hy hp
      exact (AppA2OrderPropA14.supDist_triangle y p t).trans_lt (by omega)
    · have := bandCell_supDist_lt hy hq
      omega
  calc
    _ ≤ ((tubeBoundaryLayer T z m (2 * d)).card : ℝ) := by
      exact_mod_cast surface_cells_card_le hS hL
    _ ≤ _ := hs.trans_eq (by ring)

/-- One layer costs a multiple of `(m/u)² (d/u)^(1-pMinus)` after
normalization by `criticalA u`. -/
private lemma surface_layer_sum_le {m u d : ℕ} {S : Finset Site} {f : Site → ℝ}
    {pMinus c a b : ℝ} (hc : 0 < c) (ha : 0 ≤ a) (hu : 1 ≤ u) (hud : u ≤ d)
    (hA : ∀ r, 0 < criticalA r)
    (hpow : c * ((d : ℝ) / u) ^ pMinus ≤ criticalA u / criticalA d)
    (hf : ∀ x ∈ S, f x ≤ a * criticalA d)
    (hcard : (S.card : ℝ) * (u : ℝ) ^ 3 ≤ b * (m : ℝ) ^ 2 * d) :
    (∑ x ∈ S, f x / criticalA u) ≤
      b * a / c * ((m : ℝ) / u) ^ 2 * ((d : ℝ) / u) ^ (1 - pMinus) := by
  have hu' : (0 : ℝ) < u := Nat.cast_pos.mpr hu
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr (hu.trans hud)
  have hratio : a * criticalA d / criticalA u ≤ a / (c * ((d : ℝ) / u) ^ pMinus) := by
    rw [div_le_div_iff₀ (hA u) (by positivity)]
    rw [mul_assoc, mul_comm (criticalA d)]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (hA d)).mp hpow) ha
  calc
    _ ≤ ∑ _x ∈ S, a / (c * ((d : ℝ) / u) ^ pMinus) := Finset.sum_le_sum fun x hx =>
      (div_le_div_of_nonneg_right (hf x hx) (hA u).le).trans hratio
    _ = (S.card : ℝ) * (u : ℝ) ^ 3 *
        (a / (c * ((d : ℝ) / u) ^ pMinus * (u : ℝ) ^ 3)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      field_simp
    _ ≤ b * (m : ℝ) ^ 2 * d * (a / (c * ((d : ℝ) / u) ^ pMinus * (u : ℝ) ^ 3)) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by
      rw [Real.rpow_sub (by positivity : 0 < (d : ℝ) / u), Real.rpow_one]
      field_simp

/-- At one side length the normalized loss has surface order. Split at
`2d` until the next doubling would exceed `m`, then use the whole grid.
The factor `1 / (1 - 2^(1-pMinus))` sums the successive layer costs. -/
theorem surface_loss_one_scale_le {pMinus c a b : ℝ}
    (hp : 1 < pMinus) (hc : 0 < c) (ha : 0 ≤ a)
    (hA : ∀ r, 0 < criticalA r)
    (hpow : ∀ r r' : ℕ, 1 ≤ r → r ≤ r' →
      c * ((r' : ℝ) / r) ^ pMinus ≤ criticalA r / criticalA r')
    {z : Site} {m u : ℕ} (hu : 1 ≤ u) (hum : u ≤ m)
    {R : Finset Site} {f : Site → ℝ} (hR : R ⊆ bandGridCorners z m u)
    (hf : ∀ x ∈ R, f x ≤ a * criticalA u)
    (hcard : ∀ d, u ≤ d → d ≤ m →
      ((R.filter fun x => a * criticalA d < f x).card : ℝ) * (u : ℝ) ^ 3 ≤
        b * (m : ℝ) ^ 2 * d) :
    (∑ x ∈ R, f x / criticalA u) ≤
      2 * max b (13 ^ 3) * a / c / (1 - (2 : ℝ) ^ (1 - pMinus)) * ((m : ℝ) / u) ^ 2 := by
  let B := max b (13 ^ 3)
  let q := (2 : ℝ) ^ (1 - pMinus)
  have hB : 0 ≤ B := le_trans (by norm_num : (0 : ℝ) ≤ 13 ^ 3) (le_max_right _ _)
  have hq : 0 < 1 - q := sub_pos.mpr (by
    simpa [q] using Real.rpow_lt_rpow_of_exponent_lt one_lt_two (sub_neg.mpr hp))
  have hu' : (0 : ℝ) < u := Nat.cast_pos.mpr hu
  let g (d : ℕ) := 2 * B * a / c / (1 - q) * ((m : ℝ) / u) ^ 2 *
    ((d : ℝ) / u) ^ (1 - pMinus)
  have layer (d : ℕ) (hud : u ≤ d) (S : Finset Site)
      (hSd : ∀ x ∈ S, f x ≤ a * criticalA d)
      (hsize : (S.card : ℝ) * (u : ℝ) ^ 3 ≤ 2 * B * (m : ℝ) ^ 2 * d) :
      (∑ x ∈ S, f x / criticalA u) ≤ g d - g (2 * d) := by
    refine (surface_layer_sum_le hc ha hu hud hA (hpow u d hu hud) hSd hsize).trans_eq ?_
    have hdouble : g (2 * d) = g d * q := by
      dsimp [g, q]
      rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc (2 : ℝ) (d : ℝ) (u : ℝ),
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity)]
      ring
    rw [hdouble, ← mul_one_sub]
    dsimp only [g]
    field_simp
  have bound (n : ℕ) : ∀ d, m - d = n → u ≤ d → d ≤ m →
      ∀ S ⊆ R, (∀ x ∈ S, f x ≤ a * criticalA d) →
        (∑ x ∈ S, f x / criticalA u) ≤ g d := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro d hn hud hdm S hS hSd
    by_cases hnext : 2 * d ≤ m
    · let P := fun x => a * criticalA (2 * d) < f x
      have hsize : ((S.filter P).card : ℝ) * (u : ℝ) ^ 3 ≤ 2 * B * (m : ℝ) ^ 2 * d := by
        have hsub := Finset.card_le_card (Finset.filter_subset_filter P hS)
        calc
          _ ≤ ((R.filter P).card : ℝ) * (u : ℝ) ^ 3 :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsub) (by positivity)
          _ ≤ b * (m : ℝ) ^ 2 * ((2 * d : ℕ) : ℝ) := hcard _ (by omega) hnext
          _ ≤ B * (m : ℝ) ^ 2 * ((2 * d : ℕ) : ℝ) := by
            gcongr
            exact le_max_left _ _
          _ = _ := by push_cast; ring
      rw [← Finset.sum_filter_add_sum_filter_not S P]
      refine (add_le_add (layer d hud _ (fun x hx => hSd x (Finset.mem_filter.mp hx).1)
        hsize) (ih (m - 2 * d) (by omega) (2 * d) rfl (by omega) hnext _
          ((Finset.filter_subset _ _).trans hS) ?_)).trans_eq (sub_add_cancel _ _)
      intro x hx
      exact le_of_not_gt (Finset.mem_filter.mp hx).2
    · have hsize : (S.card : ℝ) * (u : ℝ) ^ 3 ≤ 2 * B * (m : ℝ) ^ 2 * d := by
        calc
          _ ≤ ((bandGridCorners z m u).card : ℝ) * (u : ℝ) ^ 3 :=
            mul_le_mul_of_nonneg_right
              (Nat.cast_le.mpr (Finset.card_le_card (hS.trans hR))) (by positivity)
          _ ≤ (13 * (m : ℝ)) ^ 3 := bandGridCorners_card_mul_le z (hu.trans hum)
          _ = 13 ^ 3 * (m : ℝ) ^ 2 * m := by ring
          _ ≤ B * (m : ℝ) ^ 2 * (2 * d) := by
            gcongr
            · exact le_max_right _ _
            · exact_mod_cast (by omega : m ≤ 2 * d)
          _ = _ := by ring
      exact (layer d hud S hSd hsize).trans (sub_le_self _ (by dsimp [g]; positivity))
  simpa only [g, div_self hu'.ne', Real.one_rpow, mul_one] using
    bound (m - u) u rfl le_rfl hum R (Finset.Subset.refl _) hf

/-- Uniform constant for the two geometric sums. Here `a` bounds the pair
loss, `b` bounds exceptional volume and `c` is the critical lower ratio constant. -/
noncomputable def surfaceLossBound (pMinus c a b κ : ℝ) : ℝ :=
  2 * max b (13 ^ 3) * a / c / (1 - (2 : ℝ) ^ (1 - pMinus)) *
    ((2 : ℝ) ^ κ / ((2 : ℝ) ^ κ - 1))

/-- The weighted loss is bounded uniformly in the band and the retained sets.
Only the number of exceptions to the estimate at distance `d` is needed. -/
theorem surface_loss_le {pMinus c a b κ : ℝ}
    (hp : 1 < pMinus) (hc : 0 < c) (ha : 0 ≤ a) (hκ : 0 < κ)
    (hA : ∀ r, 0 < criticalA r)
    (hpow : ∀ r r' : ℕ, 1 ≤ r → r ≤ r' →
      c * ((r' : ℝ) / r) ^ pMinus ≤ criticalA r / criticalA r')
    {z : Site} {m : ℕ} (hm : 1 ≤ m) (R : ℕ → Finset Site) (f : ℕ → Site → ℝ)
    (hR : ∀ u, 1 ≤ u → u ≤ m → R u ⊆ bandGridCorners z m u)
    (hf : ∀ u, 1 ≤ u → u ≤ m → ∀ x ∈ R u, f u x ≤ a * criticalA u)
    (hcard : ∀ u d, 1 ≤ u → u ≤ d → d ≤ m →
      (((R u).filter fun x => a * criticalA d < f u x).card : ℝ) * (u : ℝ) ^ 3 ≤
        b * (m : ℝ) ^ 2 * d) :
    (∑ j ∈ Finset.range (Nat.log 2 m + 1),
      let u : ℕ := 2 ^ j
      ((u : ℝ) / m) ^ (2 + κ) * ∑ x ∈ R u, f u x / criticalA u) ≤
        surfaceLossBound pMinus c a b κ := by
  let K := 2 * max b (13 ^ 3) * a / c / (1 - (2 : ℝ) ^ (1 - pMinus))
  have hq : 0 < 1 - (2 : ℝ) ^ (1 - pMinus) := sub_pos.mpr (by
    simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two (sub_neg.mpr hp))
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (dyadic_rpow_sum_le hκ hm) hK)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  let u : ℕ := 2 ^ j
  have hu : 1 ≤ u := by dsimp [u]; exact Nat.one_le_pow _ _ (by decide)
  have hum : u ≤ m := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).trans (Nat.pow_log_le_self _ (by omega))
  have hu' : (0 : ℝ) < u := Nat.cast_pos.mpr hu
  have hs := surface_loss_one_scale_le hp hc ha hA hpow hu hum (hR u hu hum)
    (hf u hu hum) (hcard u · hu)
  calc
    _ ≤ ((u : ℝ) / m) ^ (2 + κ) * (K * ((m : ℝ) / u) ^ 2) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = K * ((u : ℝ) / m) ^ κ := by
      rw [Real.rpow_add (by positivity : 0 < (u : ℝ) / m), Real.rpow_two]
      field_simp

/-- Choose the ratio constant once from the critical inputs, before the
band, retained sets or losses are specified. -/
theorem exists_surface_loss_bound {Δ E a κ : ℝ} (h : CriticalTheoryInputs Δ E)
    (ha : 0 ≤ a) (hκ : 0 < κ) (b : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (z : Site) (m : ℕ) (R : ℕ → Finset Site) (f : ℕ → Site → ℝ),
      1 ≤ m →
      (∀ u, 1 ≤ u → u ≤ m → R u ⊆ bandGridCorners z m u) →
      (∀ u, 1 ≤ u → u ≤ m → ∀ x ∈ R u, f u x ≤ a * criticalA u) →
      (∀ u d, 1 ≤ u → u ≤ d → d ≤ m →
        (((R u).filter fun x => a * criticalA d < f u x).card : ℝ) * (u : ℝ) ^ 3 ≤
          b * (m : ℝ) ^ 2 * d) →
      (∑ j ∈ Finset.range (Nat.log 2 m + 1),
        let u : ℕ := 2 ^ j
        ((u : ℝ) / m) ^ (2 + κ) * ∑ x ∈ R u, f u x / criticalA u) ≤ C := by
  let pMinus := (1 + 2 * Δ) / 2
  let pPlus := (2 * Δ + 3 / 2) / 2
  have hp : 1 < pMinus := by dsimp [pMinus]; linarith [h.delta_gt]
  obtain ⟨c, _, hc, _, _, hratio⟩ := h.critical_pair_bounds pMinus pPlus hp
    (by dsimp [pMinus]; linarith [h.delta_gt])
    (by dsimp [pPlus]; linarith [h.delta_lt]) (by dsimp [pPlus]; linarith [h.delta_lt])
  refine ⟨max 1 (surfaceLossBound pMinus c a b κ), le_max_left _ _, ?_⟩
  intro z m R f hm hR hf hcard
  exact (surface_loss_le hp hc ha hκ h.criticalA_pos
    (fun r r' hr hrr' => (hratio r r' hr hrr').1) hm R f hR hf hcard).trans (le_max_right _ _)

section Increment

variable {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω]

/-- Expected additional loss of the pair average on the entire cell when
`J` is changed to the random graph `J' ω`. -/
noncomputable def expectedBandCellLoss (J : FiniteGraph V) (J' : Ω → FiniteGraph V)
    (p : Ω → ℝ) (ι : Site → Option V) (u : ℕ) (x : Site) : ℝ :=
  let α := embeddedUniform ι (bandCell x u)
  ∑ ω, p ω * (J.pairMeasure α α - (J' ω).pairMeasure α α)

/-- The common reference cancels before averaging. In particular the identity
does not require normalization of the finite weights. -/
theorem protectedBandLoss_expected_increment_eq (F J : FiniteGraph V)
    (J' : Ω → FiniteGraph V) (p : Ω → ℝ) (ι : Site → Option V) (z : Site)
    (m : ℕ) (T : Finset V) (κ : ℝ) :
    (∑ ω, p ω * (protectedBandLoss F (J' ω) ι z m T κ - protectedBandLoss F J ι z m T κ)) =
      ∑ j ∈ Finset.range (Nat.log 2 m + 1),
        let u : ℕ := 2 ^ j
        ((u : ℝ) / m) ^ (2 + κ) * ∑ x ∈ protectedBandGridCorners ι z m u T,
          expectedBandCellLoss J J' p ι u x / criticalA u := by
  simp only [protectedBandLoss, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib,
    ← mul_sub, ← sub_div, sub_sub_sub_cancel_left]
  simp only [expectedBandCellLoss, Finset.mul_sum, Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun ω _ => ?_
  ring

end Increment

/-- Tube erasure estimate for the actual protected band loss. The site
count is needed only in the band, up to width `2m`. The two local inputs
bound the mean pair loss everywhere and on cells at distance at least `d`,
respectively. One can take `J' ω` to be the graph with the components
meeting `T` erased and `κ` to be `protectedBandExponent Δ`. -/
theorem exists_protectedBandLoss_increment_bound {Δ E a κ : ℝ}
    (h : CriticalTheoryInputs Δ E) (ha : 0 ≤ a) (hκ : 0 < κ) (s : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω]
        (F J : FiniteGraph V) (J' : Ω → FiniteGraph V) (p : Ω → ℝ)
        (ι : Site → Option V) (z : Site) (m : ℕ) (T : Finset V),
      1 ≤ m →
      let U := fun t => ∃ v ∈ T, ι t = some v
      let R := fun u => protectedBandGridCorners ι z m u T
      let f := expectedBandCellLoss J J' p ι
      (∀ r, 1 ≤ r → r ≤ 2 * m →
        ((tubeBoundaryLayer U z m r).card : ℝ) ≤ s * (m : ℝ) ^ 2 * r) →
      (∀ u, 1 ≤ u → u ≤ m → ∀ x ∈ R u, f u x ≤ a * criticalA u) →
      (∀ u d, 1 ≤ u → u ≤ d → d ≤ m → ∀ x ∈ R u,
        (∀ y ∈ bandCell x u, ∀ t, U t → d ≤ supDist y t) → f u x ≤ a * criticalA d) →
      (∑ ω, p ω * (protectedBandLoss F (J' ω) ι z m T κ - protectedBandLoss F J ι z m T κ))
        ≤ C := by
  obtain ⟨C, hC, hbound⟩ := exists_surface_loss_bound h ha hκ (2 * s)
  refine ⟨C, hC, ?_⟩
  intro V Ω _ _ _ F J J' p ι z m T hm U R f hs hf hfar
  have hR (u : ℕ) : R u ⊆ bandGridCorners z m u := Finset.filter_subset _ _
  rw [protectedBandLoss_expected_increment_eq]
  refine hbound z m R f hm (fun u _ _ => hR u) hf ?_
  intro u d hu hud hdm
  have hl := hs (2 * d) (by omega) (by omega)
  rw [Nat.cast_mul, Nat.cast_ofNat] at hl
  exact surface_exceptional_card_le hud (hR u) (fun _ hx => (Finset.mem_filter.mp hx).2)
    (hfar u d hu hud hdm) hl

end IsingOrderedGap.AppAB4
