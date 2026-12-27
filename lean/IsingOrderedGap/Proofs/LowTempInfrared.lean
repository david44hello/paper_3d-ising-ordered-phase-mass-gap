-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

-- Ordered input fields adapted from Defs/Inputs.lean retain their Apache License 2.0 grant.
public import IsingOrderedGap.Proofs.AppA_A3BandCut
public import IsingOrderedGap.Proofs.OrderedSubpower
import all IsingOrderedGap.Proofs.AppA_A3BandCut
import all IsingOrderedGap.Proofs.AppA_Identities

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped BigOperators

namespace IsingOrderedGap

/-- The axial term alone in LowTemp Lemma 3.1, dropping the nonnegative
variance. The local susceptibility is still a sum, with no evaluation at N. -/
def LowTempInfrared : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ β in 𝓝[>] criticalCoupling, ∀ (r R : ℕ),
    1 ≤ r → r ≤ R → truncPair β 0 (axisPoint R) ≤
      C * (∑ x ∈ closedCube 0 r, truncPair β 0 x) / ((r : ℝ)^2 * R)

/-- Ordered-phase estimates using the infrared bound before summing the near pairs.
The magnetization lower bound is given in temperature units as in Ordered. -/
structure OrderedInfraredInputs (Δ E δ : ℝ) : Prop where
  local_est : LocalOrderedInputs δ
  plus_state_exists : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
    Tendsto (fun n : ℕ => plusBoxLaw β (cube n) 0) atTop (𝓝 (plusState β))
  minus_state_exists : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
    Tendsto (fun n : ℕ => minusBoxLaw β (cube n) 0) atTop (𝓝 (minusState β))
  free_state_exists : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
    Tendsto (fun n : ℕ => boxLaw β (cube n) 0) atTop (𝓝 (fieldState β 0))
  pair_eq_free : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, ∀ x y : Site,
    plusPair β x y = stateCorr β 2 ![x, y]
  plus_trans_inv : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, ∀ x y z : Site,
    plusPair β (x + z) (y + z) = plusPair β x y ∧
    truncPair β (x + z) (y + z) = truncPair β x y
  plus_state_trans_inv : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, ∀ z : Site,
    (plusState β : Measure (Site → Bool)).map (fun σ x => σ (x + z)) =
      (plusState β : Measure (Site → Bool))
  firstExcess_atTop :
    Tendsto (fun β : ℝ => (firstExcessScale β δ : ℝ)) (𝓝[>] criticalCoupling) atTop
  pair_near_critical : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, ∀ x : Site, x ≠ 0 →
      c * criticalA (supNorm x) ≤ plusPair β 0 x ∧
      plusPair β 0 x ≤ C * criticalA (min (supNorm x) (firstExcessScale β δ))
  mag_monotone : MonotoneOn spontMag (Ioi criticalCoupling)
  mag_nonneg : ∀ β : ℝ, criticalCoupling < β → 0 ≤ spontMag β
  mag_upper : ∃ C : ℝ, 0 < C ∧ ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
    spontMag β ^ 2 ≤ C * criticalA (firstExcessScale β δ)
  mag_exponent_lower : OrderedMagLower Δ E
  truncPair_nonneg : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, ∀ x y : Site,
    0 ≤ truncPair β x y
  dcgr_corr_length : ∀ β : ℝ, criticalCoupling < β →
    Tendsto (fun k : ℕ => -Real.log (truncPair β 0 (axisPoint k)) / (k : ℝ))
      atTop (𝓝 (pureCorrLengthInv β)) ∧
    0 < pureCorrLengthInv β
  lowtemp_laplace : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
    (∃ μ₀ : Measure ℝ, IsFiniteMeasure μ₀ ∧
      μ₀ (Icc 0 (Real.exp (-pureCorrLengthInv β)))ᶜ = 0 ∧
      ∀ k : ℕ, 1 ≤ k → truncPair β 0 (axisPoint k) = ∫ v, v ^ k ∂μ₀) ∧
    (∀ x : Site, truncPair β 0 x ≤ truncPair β 0 (axisPoint (supNorm x)))
  lowtemp_ir : LowTempInfrared
  ordered_bondsum : ∀ᶠ (t : ℝ) in 𝓝[>] (0 : ℝ),
    ∀ᵐ β ∂(volume.restrict (Icc (criticalCoupling + t) (criticalCoupling + 2 * t))),
      DifferentiableAt ℝ spontMag β →
      ∀ (e : Site × Fin 3) (S : Finset Site),
        (∑ a ∈ S, ProbabilityTheory.covariance (fun σ : Site → Bool => spin (σ a))
            (edgeSpin e) (plusState β : Measure (Site → Bool))) ≤
          deriv spontMag β

/-- Inputs for the two main theorems, with screening only on lattice boxes. -/
structure Stage1InfraredInputs (Δ E δ : ℝ) : Prop where
  delta_tol_pos : 0 < δ
  critical : CriticalTheoryInputs Δ E
  upstream : OrderedInfraredInputs Δ E δ
  p261G_prop41 : NI_261G_Prop41 δ
  p261G_prop42 : NI_261G_Prop42
  p261G_thm24 : NI_261G_Thm24_Lem32iv
  appA1 : AppA1PublishedInputs δ
  appB : AppBPublishedInputs E δ

namespace OrderedInfraredInputs

variable {Δ E δ : ℝ}

private lemma local_pair_le {β C : ℝ} {r : ℕ}
    (ha : 0 < criticalA 1) (hA : ∀ n, 0 < criticalA n)
    (hnear : ∀ x : Site, x ≠ 0 → plusPair β 0 x ≤ C * criticalA (min (supNorm x) r))
    (x : Site) (hx : x ∈ closedCube 0 r) :
    truncPair β 0 x ≤ max (1 / criticalA 1) C * criticalA (max 1 (supDist 0 x)) := by
  have htr : truncPair β 0 x ≤ plusPair β 0 x := sub_le_self _ (sq_nonneg _)
  apply htr.trans
  by_cases h0 : x = 0
  · subst x
    have hpair : plusPair β 0 0 = 1 := by
      unfold plusPair plusExpect
      have h1 : (fun σ : Site → Bool => spin (σ 0) * spin (σ 0)) = fun _ => (1 : ℝ) :=
        funext fun σ => spin_mul_self (σ 0)
      rw [h1, integral_const, probReal_univ, one_smul]
    rw [hpair, show supDist (0 : Site) 0 = 0 by simp [supDist, supNorm], Nat.max_zero]
    exact (one_div_mul_cancel ha.ne').symm.trans_le
      (mul_le_mul_of_nonneg_right (le_max_left _ _) ha.le)
  have he : supDist 0 x = supNorm x := by
    rw [AppAFull.supDist_symm_bc, supDist, sub_zero]
  have hp := AppAFull.supDist_pos_of_ne_bc (Ne.symm h0)
  have hm := (AppAFull.mem_closedCube_iff_supDist 0 x r).mp hx
  rw [supDist, sub_zero] at hm
  rw [max_eq_right hp, he]
  simpa only [min_eq_left hm] using (hnear x h0).trans
    (mul_le_mul_of_nonneg_right (le_max_right (1 / criticalA 1) C) (hA _).le)

/-- The local sum and the infrared bound allow the actual endpoint r = N.
No conversion from a smaller power of the temperature scale is needed. -/
theorem single_scale (h : OrderedInfraredInputs Δ E δ) (hc : CriticalTheoryInputs Δ E) :
    LowTempSingleScaleInvDist δ := by
  obtain ⟨K,hK,hIR⟩ := h.lowtemp_ir
  obtain ⟨_,C,_,hC,hp⟩ := h.pair_near_critical
  have hd := hc.delta_gt
  have hd' := hc.delta_lt
  obtain ⟨_,A,_,hA,_,hrat⟩ := hc.critical_pair_bounds
    ((1 + 2 * Δ) / 2) ((2 * Δ + 3 / 2) / 2) (by linarith) (by linarith)
    (by linarith) (by linarith)
  let D := max (1 / criticalA 1) C
  have hD : 0 < D := hC.trans_le (le_max_right _ _)
  refine ⟨1, K * D * (28 * A), zero_lt_one, le_rfl, by positivity, ?_⟩
  filter_upwards [hIR, hp, h.lowtemp_laplace, h.firstExcess_atTop.eventually
    (eventually_ge_atTop 1)] with β hir hnear hlap hn
  simp only [one_mul, Nat.floor_natCast]
  let N := firstExcessScale β δ
  have hN : 1 ≤ N := by exact_mod_cast hn
  have hsum : (∑ x ∈ closedCube 0 N, truncPair β 0 x) ≤ D * (28 * A * (N : ℝ)^3 * criticalA N) := by
    have hcube := AppAFull.sum_criticalA_closedCube_le'
      (pPlus := (2 * Δ + 3 / 2) / 2) (by linarith) hA hc.criticalA_pos
      (fun r r' hr hr' => (hrat r r' hr hr').2) 0 N hN
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hcube hD.le)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (local_pair_le (hc.criticalA_pos 1) hc.criticalA_pos
      (fun x hx => (hnear x hx).2))
  intro y hy
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hy' : (0 : ℝ) < supNorm y := Nat.cast_pos.mpr (hN.trans hy)
  refine (hlap.2 y).trans ((hir N (supNorm y) hN hy).trans ?_)
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hK.le)
    (by positivity : 0 ≤ (N : ℝ)^2 * supNorm y)).trans_eq ?_
  change _ = K * D * (28 * A) * (N : ℝ) * criticalA N / (supNorm y : ℝ)
  field_simp

theorem toOrdered (h : OrderedInfraredInputs Δ E δ) (hc : CriticalTheoryInputs Δ E)
    (hg : NI_261G_Prop41 δ) : OrderedUpstreamInputs δ where
  local_est := h.local_est
  plus_state_exists := h.plus_state_exists
  minus_state_exists := h.minus_state_exists
  free_state_exists := h.free_state_exists
  pair_eq_free := h.pair_eq_free
  plus_trans_inv := h.plus_trans_inv
  plus_state_trans_inv := h.plus_state_trans_inv
  firstExcess_atTop := h.firstExcess_atTop
  pair_near_critical := h.pair_near_critical
  mag_monotone := h.mag_monotone
  mag_nonneg := h.mag_nonneg
  mag_upper := h.mag_upper
  mag_subpower_lower := subpower_of_ordered hc h.firstExcess_atTop hg h.mag_exponent_lower
  truncPair_nonneg := h.truncPair_nonneg
  dcgr_corr_length := h.dcgr_corr_length
  lowtemp_laplace := h.lowtemp_laplace
  lowtemp_decay_single_scale := h.single_scale hc
  ordered_bondsum := h.ordered_bondsum

end OrderedInfraredInputs

theorem Stage1InfraredInputs.toStage1 {Δ E δ : ℝ} (h : Stage1InfraredInputs Δ E δ) :
    Stage1PublishedInputs Δ E δ :=
  ⟨h.delta_tol_pos, h.critical, h.upstream.toOrdered h.critical h.p261G_prop41, h.p261G_prop41, h.p261G_prop42,
    h.p261G_thm24, h.appA1, h.appB⟩

end IsingOrderedGap
