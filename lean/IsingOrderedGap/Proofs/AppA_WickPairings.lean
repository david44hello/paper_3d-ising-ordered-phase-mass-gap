-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_WickAverage

@[expose] public section

open Filter Topology MeasureTheory
open scoped BigOperators

namespace IsingOrderedGap.AppAFull

/-- Four-spin case of the zero-field pairing bound used in Part Eight,
Proposition 4.1, step 1. Sites may be repeated. -/
def FourSpinBound : Prop :=
  ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
    let μ : Measure (Site → Bool) := (couplingState (coupling β) : Measure (Site → Bool))
    let G := fun x y : Site => stateCorr β 2 ![x,y]
    ∀ i j k l : Site,
      (∫ σ, spin (σ i) * spin (σ j) * (spin (σ k) * spin (σ l)) ∂μ) ≤
        G i j * G k l + G i k * G j l + G i l * G k j

private lemma wick_four_sum (S T : Finset Site) (ν η : Site → ℝ) (G : Site → Site → ℝ) :
    (∑ i ∈ S, ∑ j ∈ T, ∑ k ∈ S, ∑ l ∈ T,
      (ν i * η j * (ν k * η l)) * (G i j * G k l + G i k * G j l + G i l * G k j)) =
    (∑ i ∈ S, ν i * ∑ k ∈ S, ν k * G i k) * (∑ j ∈ T, η j * ∑ l ∈ T, η l * G j l)
    + 2 * (∑ i ∈ S, ν i * ∑ j ∈ T, η j * G i j) ^ 2 := by
  let H := ∑ i ∈ S, ν i * ∑ j ∈ T, η j * G i j
  have hcross :
      (∑ i ∈ S, ∑ j ∈ T, ∑ k ∈ S, ∑ l ∈ T,
        (ν i * η j * (ν k * η l)) * (G i j * G k l)) = H ^ 2 := by
    dsimp [H]
    rw [sq]
    simp only [Finset.mul_sum, Finset.sum_mul]
    -- Use the same order of the four summation indices on both sides.
    repeat' refine Finset.sum_congr rfl (fun _ _ => ?_)
    ring
  have hother :
      (∑ i ∈ S, ∑ j ∈ T, ∑ k ∈ S, ∑ l ∈ T,
        (ν i * η j * (ν k * η l)) * (G i l * G k j)) = H ^ 2 := by
    refine Eq.trans ?_ hcross
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm, Finset.sum_comm (s := T) (t := S) (f := fun j k =>
      ∑ l ∈ T, (ν i * η j * (ν k * η l)) * (G i j * G k l))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    repeat' refine Finset.sum_congr rfl (fun _ _ => ?_)
    ring
  have hsame :
      (∑ i ∈ S, ∑ j ∈ T, ∑ k ∈ S, ∑ l ∈ T,
        (ν i * η j * (ν k * η l)) * (G i k * G j l)) =
        (∑ i ∈ S, ν i * ∑ k ∈ S, ν k * G i k) * (∑ j ∈ T, η j * ∑ l ∈ T, η l * G j l) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  simp only [mul_add, Finset.sum_add_distrib, hcross, hother, hsame]
  dsimp [H]
  ring

/-- Sum the three pairings with the same finite profiles as in the
covariance estimate. Translation invariance is not needed in this step. -/
theorem heatedWick_of_four {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ)
    (hw : FourSpinBound) : HeatedWick := by
  filter_upwards [hw, h.upstream.pair_eq_free] with β hwβ hG
  intro μ S T ν η hν hη
  let p (i j k l : Site) := ν i * η j * (ν k * η l)
  let X (i j k l : Site) (σ : Site → Bool) :=
    spin (σ i) * spin (σ j) * (spin (σ k) * spin (σ l))
  have hsm (x : Site) : Continuous (fun σ : Site → Bool => spin (σ x)) :=
    (continuous_of_discreteTopology (f := spin)).comp (continuous_apply x)
  have hi (i j k l : Site) : Integrable (fun σ => p i j k l * X i j k l σ) μ := by
    have hc : Continuous (X i j k l) :=
      ((hsm i).mul (hsm j)).mul ((hsm k).mul (hsm l))
    exact (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _
  have he (σ : Site → Bool) : (weightedSpin S ν σ * weightedSpin T η σ)^2 =
      ∑ i ∈ S, ∑ j ∈ T, ∑ k ∈ S, ∑ l ∈ T, p i j k l * X i j k l σ := by
    rw [sq, mul_assoc]
    unfold weightedSpin
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Finset.sum_congr rfl fun l _ => ?_
    dsimp only [p, X]
    ring
  rw [show (fun τ => (weightedSpin S ν τ * weightedSpin T η τ)^2) = _ from funext he]
  refine le_trans ?_ (wick_four_sum S T ν η (plusPair β)).le
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hi i j k l]
  refine Finset.sum_le_sum fun i hiS => ?_
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
    integrable_finsetSum _ fun l _ => hi i j k l]
  refine Finset.sum_le_sum fun j hjT => ?_
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hi i j k l]
  refine Finset.sum_le_sum fun k hkS => ?_
  rw [integral_finsetSum _ fun l _ => hi i j k l]
  refine Finset.sum_le_sum fun l hlT => ?_
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg (hν i hiS) (hη j hjT))
    (mul_nonneg (hν k hkS) (hη l hlT)))
  simp only [hG]
  exact hwβ i j k l

end IsingOrderedGap.AppAFull
