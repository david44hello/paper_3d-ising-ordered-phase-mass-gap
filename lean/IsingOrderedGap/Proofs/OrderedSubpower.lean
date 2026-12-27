-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Defs.Inputs
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

open Filter Topology

namespace IsingOrderedGap

/-- The lower side of the logarithmic exponent in Ordered v5, Theorem 1.1(i).
The vanishing parameter is the distance to the critical coupling. -/
def OrderedMagLower (Δ E : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ β in 𝓝[>] criticalCoupling,
    (β - criticalCoupling) ^ (Δ / (3 - E) + η) ≤ spontMag β

set_option maxHeartbeats 600000 in
/-- Convert the magnetization exponent to the first-excess scale, without
assuming any subpower relation between magnetization and the local pair. -/
theorem subpower_of_ordered {Δ E δ : ℝ} (h : CriticalTheoryInputs Δ E)
    (hn : Tendsto (fun β => (firstExcessScale β δ : ℝ)) (𝓝[>] criticalCoupling) atTop)
    (hg : NI_261G_Prop41 δ) (hm : OrderedMagLower Δ E) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ β in 𝓝[>] criticalCoupling,
      criticalA (firstExcessScale β δ) * (firstExcessScale β δ : ℝ) ^ (-ε) ≤ spontMag β ^ 2 := by
  intro ε hε
  have hd := h.delta_gt
  have hd' := h.delta_lt
  have hD : 0 < 3 - E := by linarith [h.energy_lt]
  let a := Δ / (3 - E)
  have ha : 0 < a := div_pos (by linarith) hD
  have had : a * (3 - E) = Δ := div_mul_cancel₀ _ hD.ne'
  let L := 6 + 4 * a + 2 * (3 - E)
  have hL : 0 < L := by unfold L; positivity
  let η := min (min 1 ((2 * Δ - 1) / 2)) (ε / L)
  have hη : 0 < η := lt_min (lt_min zero_lt_one (by linarith)) (by positivity)
  have hη1 : η ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hηd : η ≤ (2 * Δ - 1) / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hηL : η * L ≤ ε := (le_div_iff₀ hL).mp (min_le_right _ _)
  obtain ⟨c,_,hc,_,_,hp⟩ := h.critical_pair_bounds (2 * Δ - η)
    ((2 * Δ + 3 / 2) / 2) (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨_,C,_,hC,hb⟩ := h.bondNorm_ratio η hη
  obtain ⟨k,_,hk,_,he⟩ := hg.part_i
  have hpow := (tendsto_rpow_atTop hη).comp hn
  filter_upwards [hn.eventually (eventually_ge_atTop 1),
    hpow.eventually (eventually_ge_atTop (criticalA 1 / c)),
    hpow.eventually (eventually_ge_atTop (C * bondNorm 1 / k)),
    he, hm η hη, self_mem_nhdsWithin] with β hN hp' hb' ht hmβ hβ
  let N := firstExcessScale β δ
  change 1 ≤ (N : ℝ) at hN
  have hN' := zero_lt_one.trans_le hN
  have hNnat : 1 ≤ N := by exact_mod_cast hN
  have hA := h.criticalA_pos N
  have hp1 := (hp 1 N le_rfl hNnat).1
  rw [Nat.cast_one, div_one] at hp1
  have hpair : criticalA N ≤ (N : ℝ) ^ η / (N : ℝ) ^ (2 * Δ - η) := by
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hN' _)]
    apply le_of_mul_le_mul_left _ hc
    have h1 := (le_div_iff₀ hA).mp hp1
    have h2 := (div_le_iff₀ hc).mp (show criticalA 1 / c ≤ (N : ℝ) ^ η from hp')
    nlinarith only [h1,h2]
  have hd1 := (hb 1 N le_rfl hN).2
  rw [div_one] at hd1
  have hd2 := (div_le_iff₀ (h.bondNorm_pos 1 le_rfl)).mp hd1
  have h3 := (div_le_iff₀ hk).mp (show C * bondNorm 1 / k ≤ (N : ℝ) ^ η from hb')
  have hW : energyResponse N ≤ k * (N : ℝ) ^ (3 - E + 2 * η) := by
    unfold energyResponse
    refine (mul_le_mul_of_nonneg_left hd2 (by positivity : 0 ≤ (N : ℝ)^3)).trans ?_
    calc
      _ = (C * bondNorm 1) * ((N : ℝ)^3 * (N : ℝ)^(-E+η)) := by ring
      _ ≤ ((N : ℝ)^η * k) * ((N : ℝ)^3 * (N : ℝ)^(-E+η)) :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = _ := by
        rw [show 3 - E + 2 * η = η + ((3 : ℕ) + (-E + η)) by push_cast; ring,
          Real.rpow_add hN' η, Real.rpow_add hN' ((3 : ℕ) : ℝ), Real.rpow_natCast]
        ring
  have ht0 : 0 < β - criticalCoupling := sub_pos.mpr hβ
  have hlow : (N : ℝ) ^ (-(3 - E + 2 * η)) ≤ β - criticalCoupling := by
    rw [Real.rpow_neg hN'.le, inv_le_iff_one_le_mul₀ (by positivity)]
    apply le_of_mul_le_mul_left _ hk
    have hw := ht.1.trans (mul_le_mul_of_nonneg_left hW ht0.le)
    convert hw using 1 <;> ring
  have hl := (Real.rpow_le_rpow (by positivity) hlow (add_pos ha hη).le).trans hmβ
  refine (mul_le_mul_of_nonneg_right hpair (by positivity : 0 ≤ (N : ℝ) ^ (-ε))).trans ?_
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hl 2)
  rw [← Real.rpow_sub hN', ← Real.rpow_add hN', ← Real.rpow_mul hN'.le,
    ← Real.rpow_natCast, ← Real.rpow_mul hN'.le]
  apply Real.rpow_le_rpow_of_exponent_le hN
  dsimp only [L] at hηL
  push_cast
  nlinarith only [hηL, had, mul_nonneg hη.le (sub_nonneg.mpr hη1)]

end IsingOrderedGap
