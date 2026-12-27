-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Earlier material and modification notices are listed in NOTICE.
module

public import IsingOrderedGap.Proofs.AppA2_Contrast
public import Mathlib.Algebra.QuadraticDiscriminant

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators ENNReal

namespace IsingOrderedGap

namespace AppA2OrderPropA14


private lemma triangle_of_contrast {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hq : ∀ t : ℝ, 0 ≤ A * (t * t) + (A + B - C) * t + B) :
    √C ≤ √A + √B := by
  have hd := discrim_le_zero hq
  unfold discrim at hd
  have hp : (2 * √A * √B) ^ 2 = 4 * A * B := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB]; ring
  have hle : C - (A + B) ≤ 2 * √A * √B := by
    by_contra! hn
    have hh := pow_lt_pow_left₀ hn (by positivity) (by decide : 2 ≠ 0)
    nlinarith only [hd, hp, hh]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by
    rw [add_sq, Real.sq_sqrt hA, Real.sq_sqrt hB]; linarith only [hle]⟩

/-- The zero-sum three-spin contrasts give the quadratic form required
for the triangle inequality, including when some sites coincide. -/
private lemma H_cov_quadratic {β : ℝ} (hβ : 0 ≤ β)
    (hplus : Tendsto (fun n : ℕ => plusBoxLaw β (cube n) 0) atTop (𝓝 (plusState β)))
    (htrans : ∀ z : Site,
      (plusState β : Measure (Site → Bool)).map (fun σ y => σ (y + z)) =
        (plusState β : Measure (Site → Bool)))
    (a x y z : Site) (t : ℝ) :
    0 ≤ H_cov β a x y * (t * t) +
      (H_cov β a x y + H_cov β a y z - H_cov β a x z) * t + H_cov β a y z := by
  let X := fun σ : Site → Bool => spin (σ a)
  let P (u v : Site) := fun σ : Site → Bool => spin (σ u) * spin (σ v)
  let L := fun σ : Site → Bool => t * spin (σ x) - (t + 1) * spin (σ y) + spin (σ z)
  let c := t ^ 2 + (t + 1) ^ 2 + 1
  let p := -2 * t * (t + 1)
  let q := 2 * t
  let r := -2 * (t + 1)
  let C (G : (Site → Bool) → ℝ) :=
    plusExpect β (fun σ => X σ * G σ) - spontMag β * plusExpect β G
  have hC (u v : Site) : C (P u v) = H_cov β a u v :=
    ((H_cov_properties hβ hplus htrans).1 a u v).symm
  have hcX : Continuous X := continuous_spin_at a
  have hcP (u v : Site) : Continuous (P u v) := (continuous_spin_at u).mul (continuous_spin_at v)
  have hc : C (fun _ => c) = 0 := by
    have hmx : plusExpect β X = spontMag β := plusExpect_spin_eq_spontMag htrans a
    unfold C plusExpect
    rw [integral_mul_const, integral_const, probReal_univ, one_smul]
    unfold plusExpect at hmx
    rw [hmx, sub_self]
  have hadd (G K : (Site → Bool) → ℝ) (d : ℝ) (hG : Continuous G) (hK : Continuous K) :
      C (fun σ => G σ + d * K σ) = C G + d * C K := by
    let μ := (plusState β : Measure (Site → Bool))
    have hi {F : (Site → Bool) → ℝ} (hf : Continuous F) : Integrable F μ :=
      hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have he : (fun σ => X σ * (G σ + d * K σ)) =
        (fun σ => X σ * G σ + d * (X σ * K σ)) := funext fun σ => by ring
    unfold C plusExpect
    have hiXG := hi (F := fun σ => X σ * G σ) (hcX.mul hG)
    have hiXK := hi (F := fun σ => X σ * K σ) (hcX.mul hK)
    rw [he, integral_add hiXG (hiXK.const_mul d), integral_add (hi hG) ((hi hK).const_mul d),
      integral_const_mul, integral_const_mul]
    ring
  have hs : (fun σ => L σ * L σ) =
      (fun σ => c + p * P x y σ + q * P x z σ + r * P y z σ) := by
    funext σ
    have hsq (u : Site) : spin (σ u) ^ 2 = 1 := by rw [sq, spin_mul_self]
    unfold L c p q r P
    linear_combination t^2 * hsq x + (t+1)^2 * hsq y + hsq z
  have hn : C (fun σ => L σ * L σ) ≤ 0 := plus_contrast_nonpos hβ hplus htrans a x y z t
  have hg : Continuous (fun σ => c + p * P x y σ) :=
    continuous_const.add (continuous_const.mul (hcP x y))
  rw [hs, hadd (fun σ => c + p * P x y σ + q * P x z σ) (P y z) r
      (hg.add (continuous_const.mul (hcP x z))) (hcP y z),
    hadd (fun σ => c + p * P x y σ) (P x z) q hg (hcP x z),
    hadd (fun _ => c) (P x y) p continuous_const (hcP x y),
    hc, hC x y, hC x z, hC y z] at hn
  dsimp only [p, q, r] at hn
  linarith only [hn]

/-- A.13. Infinite-volume triangle inequality from finite-field comparison
and translation invariance of the limiting law. -/
theorem H_cov_triangle_eventually {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ) :
    ∀ᶠ β : ℝ in 𝓝[>] criticalCoupling, ∀ a x y z : Site,
      0 ≤ H_cov β a x y ∧
      √(H_cov β a x z) ≤ √(H_cov β a x y) + √(H_cov β a y z) := by
  filter_upwards [h.upstream.plus_state_exists, h.upstream.plus_state_trans_inv,
    self_mem_nhdsWithin] with β hp ht hβ
  have hq := H_cov_quadratic (criticalCoupling_nonneg.trans (le_of_lt hβ)) hp ht
  have hn (a u v : Site) : 0 ≤ H_cov β a u v := by simpa using hq a u u v 0
  exact fun a x y z => ⟨hn a x y, triangle_of_contrast (hn a x y) (hn a y z) (hq a x y z)⟩

end AppA2OrderPropA14

end IsingOrderedGap
