-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Earlier material and modification notices are listed in NOTICE.
module

public import IsingOrderedGap.Defs.Core
public import IsingOrderedGap.Defs.Inputs
public import IsingOrderedGap.Proofs.FieldConstruction
public import IsingOrderedGap.Proofs.Sec3_ThreeLawsCore
public import IsingOrderedGap.Proofs.Sec3_ThreeLawsComparison
public import IsingOrderedGap.Proofs.Sec3_Step4_And_Cor33_Full
public import IsingOrderedGap.Proofs.Sec3_LatticeBridge
public import IsingOrderedGap.Proofs.Sec3_Assembly

/-!
# Section 1 and Section 3 (`Thm 1.1`, `Thm 1.2`, `Thm 3.1`, `Cor 3.3`, `Cor 3.4`)

Connects `Sec3_ThreeLawsComparison` (Steps 1–3), `Sec3_Step4_And_Cor33_Full` (Step 4 & Cor 3.3),
`Sec3_LatticeBridge` (Step 5), and `Sec3_Assembly` (Cor B.13,
Cor 3.4, Thm 1.1, Thm 1.2) to derive the five listed results from
`Stage1PublishedInputs`, `Thm A.8`, `Thm B.8`, and `Thm B.9` with no additional
axioms.
-/

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped SchwartzMap BigOperators InnerProductSpace

namespace IsingOrderedGap.Sec3PureLimit

/-! ### 1. Euclidean Translation Invariance of 1D Schwartz Moments -/

private theorem decayWeight_le_mul_of_norm_sub {x y : Space} {M : ℝ}
    (hM : 0 ≤ M) (hxy : ‖y - x‖ ≤ M) :
    decayWeight y ≤ (1 + M) ^ (4 : ℝ) * decayWeight x := by
  unfold decayWeight
  have hx1 : 0 < 1 + ‖x‖ := by positivity
  have hy1 : 0 < 1 + ‖y‖ := by positivity
  have h1M : 0 < 1 + M := by positivity
  have htri : ‖x‖ ≤ ‖y‖ + M := by
    have := norm_sub_le y (y - x)
    rw [sub_sub_cancel] at this
    linarith
  have hbound : 1 + ‖x‖ ≤ (1 + M) * (1 + ‖y‖) := by
    nlinarith [norm_nonneg y]
  have hinv : (1 + ‖y‖)⁻¹ ≤ (1 + M) * (1 + ‖x‖)⁻¹ := by
    rw [inv_le_iff_one_le_mul₀ hy1]
    have h1 : (1 + M) * (1 + ‖x‖)⁻¹ * (1 + ‖y‖) = ((1 + M) * (1 + ‖y‖)) / (1 + ‖x‖) := by ring
    rw [h1, one_le_div hx1]
    exact hbound
  have hpow := Real.rpow_le_rpow (inv_nonneg.mpr hy1.le) hinv (by norm_num : (0 : ℝ) ≤ 4)
  rw [Real.mul_rpow h1M.le (inv_nonneg.mpr hx1.le)] at hpow
  simpa only [Real.rpow_neg hx1.le, Real.rpow_neg hy1.le, Real.inv_rpow hx1.le,
    Real.inv_rpow hy1.le] using hpow

private theorem schwartz_fderiv_decayWeight (h : 𝓢(Space, ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : Space, ‖fderiv ℝ h y‖ ≤ C * decayWeight y := by
  obtain ⟨C₀, hC₀⟩ := h.decay' 0 1
  obtain ⟨C₄, hC₄⟩ := h.decay' 4 1
  let C : ℝ := 16 * (max C₀ 0 + max C₄ 0)
  have hC_nn : 0 ≤ C := by positivity
  refine ⟨C, hC_nn, fun y => ?_⟩
  have h0 : ‖fderiv ℝ h y‖ ≤ max C₀ 0 := by
    have h1 := hC₀ y
    rw [pow_zero, one_mul, norm_iteratedFDeriv_one] at h1
    exact h1.trans (le_max_left _ _)
  have h4 : ‖y‖ ^ 4 * ‖fderiv ℝ h y‖ ≤ max C₄ 0 := by
    have h1 := hC₄ y
    rw [norm_iteratedFDeriv_one] at h1
    exact h1.trans (le_max_left _ _)
  have hy1 : 0 < 1 + ‖y‖ := by positivity
  have hpow4 : (1 + ‖y‖) ^ (4 : ℕ) ≤ 16 * (1 + ‖y‖ ^ 4) := by
    have hnn : 0 ≤ ‖y‖ := norm_nonneg y
    by_cases hle : ‖y‖ ≤ 1
    · have h1 : 1 + ‖y‖ ≤ 2 := by linarith
      have h2 : (1 + ‖y‖) ^ (4 : ℕ) ≤ 2 ^ (4 : ℕ) := pow_le_pow_left₀ hy1.le h1 4
      have h3 : 0 ≤ ‖y‖ ^ 4 := by positivity
      linarith [show (2 : ℝ) ^ (4 : ℕ) = 16 by norm_num]
    · push Not at hle
      have h1 : 1 + ‖y‖ ≤ 2 * ‖y‖ := by linarith
      have h2 : (1 + ‖y‖) ^ (4 : ℕ) ≤ (2 * ‖y‖) ^ (4 : ℕ) := pow_le_pow_left₀ hy1.le h1 4
      have h3 : (2 * ‖y‖) ^ (4 : ℕ) = 16 * ‖y‖ ^ 4 := by ring
      linarith
  have hmul : (1 + ‖y‖) ^ (4 : ℕ) * ‖fderiv ℝ h y‖ ≤ C := by
    calc (1 + ‖y‖) ^ (4 : ℕ) * ‖fderiv ℝ h y‖
        ≤ (16 * (1 + ‖y‖ ^ 4)) * ‖fderiv ℝ h y‖ :=
          mul_le_mul_of_nonneg_right hpow4 (norm_nonneg _)
      _ = 16 * (‖fderiv ℝ h y‖ + ‖y‖ ^ 4 * ‖fderiv ℝ h y‖) := by ring
      _ ≤ 16 * (max C₀ 0 + max C₄ 0) :=
          mul_le_mul_of_nonneg_left (add_le_add h0 h4) (by norm_num)
      _ = C := rfl
  unfold decayWeight
  rw [Real.rpow_neg hy1.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hy1 4)]
  rw [show (1 + ‖y‖) ^ (4 : ℝ) = (1 + ‖y‖) ^ (4 : ℕ) by norm_cast]
  rwa [mul_comm]

private theorem schwartz_translate_diff_decayWeight (h : 𝓢(Space, ℝ)) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x v : Space, ‖v‖ ≤ M →
      |h (x + v) - h x| ≤ C * ‖v‖ * decayWeight x := by
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := schwartz_fderiv_decayWeight h
  refine ⟨C₀ * (1 + M) ^ (4 : ℝ), by positivity, fun x v hv => ?_⟩
  have hbound : ∀ y ∈ segment ℝ x (x + v),
      ‖fderiv ℝ h y‖ ≤ C₀ * (1 + M) ^ (4 : ℝ) * decayWeight x := by
    intro y hy
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hy
    have hsub : (a • x + b • (x + v)) - x = b • v := by
      rw [smul_add, ← add_assoc, ← add_smul, hab, one_smul, add_sub_cancel_left]
    have hny : ‖(a • x + b • (x + v)) - x‖ ≤ M := by
      rw [hsub, norm_smul, Real.norm_of_nonneg hb]
      have hb1 : b ≤ 1 := by linarith
      calc b * ‖v‖ ≤ 1 * M := mul_le_mul hb1 hv (norm_nonneg v) zero_le_one
        _ = M := one_mul M
    calc ‖fderiv ℝ h (a • x + b • (x + v))‖
        ≤ C₀ * decayWeight (a • x + b • (x + v)) := hC₀ _
      _ ≤ C₀ * ((1 + M) ^ (4 : ℝ) * decayWeight x) :=
          mul_le_mul_of_nonneg_left (decayWeight_le_mul_of_norm_sub hM hny) hC₀_nn
      _ = C₀ * (1 + M) ^ (4 : ℝ) * decayWeight x := by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
    (s := segment ℝ x (x + v)) (f := (h : Space → ℝ))
    (fun y _ => h.differentiableAt) hbound (convex_segment x (x + v))
    (left_mem_segment ℝ x (x + v)) (right_mem_segment ℝ x (x + v))
  rw [add_sub_cancel_left, Real.norm_eq_abs] at hmvt
  calc |h (x + v) - h x|
      ≤ C₀ * (1 + M) ^ (4 : ℝ) * decayWeight x * ‖v‖ := hmvt
    _ = C₀ * (1 + M) ^ (4 : ℝ) * ‖v‖ * decayWeight x := by ring

private theorem schwartz_shift_decayWeight_bound (h : 𝓢(Space, ℝ)) {M : ℝ} (hM : 0 ≤ M) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ v : Space, ‖v‖ ≤ M → ∀ x : Space,
      |h (x + v)| ≤ B * decayWeight x := by
  obtain ⟨C₀, hC₀⟩ := h.decay' 0 0
  obtain ⟨C₄, hC₄⟩ := h.decay' 4 0
  let B₀ : ℝ := 16 * (max C₀ 0 + max C₄ 0)
  have hB₀_nn : 0 ≤ B₀ := by positivity
  have hB₀ : ∀ y : Space, |h y| ≤ B₀ * decayWeight y := by
    intro y
    have h0 : |h y| ≤ max C₀ 0 := by
      have h1 := hC₀ y
      rw [pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1
      exact h1.trans (le_max_left _ _)
    have h4 : ‖y‖ ^ 4 * |h y| ≤ max C₄ 0 := by
      have h1 := hC₄ y
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1
      exact h1.trans (le_max_left _ _)
    have hy1 : 0 < 1 + ‖y‖ := by positivity
    have hpow4 : (1 + ‖y‖) ^ (4 : ℕ) ≤ 16 * (1 + ‖y‖ ^ 4) := by
      have hnn : 0 ≤ ‖y‖ := norm_nonneg y
      by_cases hle : ‖y‖ ≤ 1
      · have h1 : 1 + ‖y‖ ≤ 2 := by linarith
        have h2 : (1 + ‖y‖) ^ (4 : ℕ) ≤ 2 ^ (4 : ℕ) := pow_le_pow_left₀ hy1.le h1 4
        have h3 : 0 ≤ ‖y‖ ^ 4 := by positivity
        linarith [show (2 : ℝ) ^ (4 : ℕ) = 16 by norm_num]
      · push Not at hle
        have h1 : 1 + ‖y‖ ≤ 2 * ‖y‖ := by linarith
        have h2 : (1 + ‖y‖) ^ (4 : ℕ) ≤ (2 * ‖y‖) ^ (4 : ℕ) := pow_le_pow_left₀ hy1.le h1 4
        have h3 : (2 * ‖y‖) ^ (4 : ℕ) = 16 * ‖y‖ ^ 4 := by ring
        linarith
    have hmul : (1 + ‖y‖) ^ (4 : ℕ) * |h y| ≤ B₀ := by
      calc (1 + ‖y‖) ^ (4 : ℕ) * |h y|
          ≤ (16 * (1 + ‖y‖ ^ 4)) * |h y| := mul_le_mul_of_nonneg_right hpow4 (abs_nonneg _)
        _ = 16 * (|h y| + ‖y‖ ^ 4 * |h y|) := by ring
        _ ≤ 16 * (max C₀ 0 + max C₄ 0) :=
            mul_le_mul_of_nonneg_left (add_le_add h0 h4) (by norm_num)
        _ = B₀ := rfl
    unfold decayWeight
    rw [Real.rpow_neg hy1.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hy1 4)]
    rw [show (1 + ‖y‖) ^ (4 : ℝ) = (1 + ‖y‖) ^ (4 : ℕ) by norm_cast]
    rwa [mul_comm]
  refine ⟨B₀ * (1 + M) ^ (4 : ℝ), by positivity, fun v hv x => ?_⟩
  have hsub : ‖(x + v) - x‖ ≤ M := by simpa using hv
  calc |h (x + v)|
      ≤ B₀ * decayWeight (x + v) := hB₀ (x + v)
    _ ≤ B₀ * ((1 + M) ^ (4 : ℝ) * decayWeight x) :=
        mul_le_mul_of_nonneg_left (decayWeight_le_mul_of_norm_sub hM hsub) hB₀_nn
    _ = B₀ * (1 + M) ^ (4 : ℝ) * decayWeight x := by ring

private theorem smearBounded_shift_eq {R : ℝ} (hR : 1 ≤ R) (h : 𝓢(Space, ℝ))
    (z : Site) (σ : Site → Bool) :
    smearBounded R (fun x : Space => h (x + scaled R z)) σ =
      smearBounded R (fun x : Space => h x) (fun y : Site => σ (y - z)) := by
  unfold smearBounded
  congr 1
  have hR_ne : R ≠ 0 := (lt_of_lt_of_le zero_lt_one hR).ne'
  let e : Site ≃ Site := Equiv.addRight z
  rw [← e.tsum_eq (fun y : Site => h (scaled R y) * spin (σ (y - z)))]
  refine tsum_congr fun x => ?_
  have hsc : scaled R (x + z) = scaled R x + scaled R z := by
    ext i
    simp [scaled, add_div]
  have hsub : x + z - z = x := add_sub_cancel_right x z
  simp only [e, Equiv.coe_addRight, hsc, hsub]

private theorem smearBounded_sub_of_decayWeight {R : ℝ} (hR : 1 ≤ R)
    (f g : Space → ℝ) {Bf Bg : ℝ} (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg)
    (hf : ∀ x, |f x| ≤ Bf * decayWeight x) (hg : ∀ x, |g x| ≤ Bg * decayWeight x)
    (σ : Site → Bool) :
    smearBounded R f σ - smearBounded R g σ = smearBounded R (fun x => f x - g x) σ := by
  have hsf : Summable fun x : Site => f (scaled R x) * spin (σ x) := by
    refine Summable.of_norm_bounded (g := fun x => Bf * decayWeight (scaled R x))
      ((summable_decayWeight hR).mul_left Bf) fun x => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_spin, mul_one]
    exact hf (scaled R x)
  have hsg : Summable fun x : Site => g (scaled R x) * spin (σ x) := by
    refine Summable.of_norm_bounded (g := fun x => Bg * decayWeight (scaled R x))
      ((summable_decayWeight hR).mul_left Bg) fun x => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_spin, mul_one]
    exact hg (scaled R x)
  unfold smearBounded
  rw [← mul_sub, ← hsf.tsum_sub hsg]
  congr 1
  exact tsum_congr fun x => by ring

private theorem smearBounded_bounded_of_decayWeight {R : ℝ} (hR : 1 ≤ R)
    (f : Space → ℝ) {Bf : ℝ} (hBf : 0 ≤ Bf) (hf : ∀ x, |f x| ≤ Bf * decayWeight x) :
    ∃ M : ℝ, ∀ σ : Site → Bool, |smearBounded R f σ| ≤ M := by
  refine ⟨|(criticalScale R)⁻¹| * (Bf * ∑' x : Site, decayWeight (scaled R x)), fun σ => ?_⟩
  unfold smearBounded
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hsum_bd : Summable fun x : Site => Bf * decayWeight (scaled R x) :=
    (summable_decayWeight hR).mul_left Bf
  have hsum_f : Summable fun x : Site => f (scaled R x) * spin (σ x) := by
    refine Summable.of_norm_bounded hsum_bd fun x => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_spin, mul_one]
    exact hf (scaled R x)
  calc |∑' x : Site, f (scaled R x) * spin (σ x)|
      ≤ ∑' x : Site, |f (scaled R x) * spin (σ x)| := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_f.norm
    _ ≤ ∑' x : Site, Bf * decayWeight (scaled R x) :=
        hsum_f.abs.tsum_le_tsum (fun x => by
          rw [abs_mul, abs_spin, mul_one]; exact hf (scaled R x)) hsum_bd
    _ = Bf * ∑' x : Site, decayWeight (scaled R x) := tsum_mul_left

private theorem measurable_smearBounded_of_decayWeight {R : ℝ} (hR : 1 ≤ R)
    (f : Space → ℝ) {Bf : ℝ} (hBf : 0 ≤ Bf) (hf : ∀ x, |f x| ≤ Bf * decayWeight x) :
    Measurable (smearBounded R f) := by
  have hcont : Continuous (smearBounded R f) := by
    unfold smearBounded
    refine continuous_const.mul ?_
    refine continuous_tsum
      (fun x => continuous_const.mul
        ((continuous_of_discreteTopology (f := spin)).comp (continuous_apply x)))
      ((summable_decayWeight hR).mul_left Bf)
      fun x σ => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_spin, mul_one]
    exact hf (scaled R x)
  exact hcont.measurable

private theorem tendsto_translate_moment_sub_zero {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ)
    (f : 𝓢(Space, ℝ)) (w : Space) (k : ℕ) :
    Tendsto (fun β : ℝ =>
        (∫ σ : Site → Bool,
            (smearBounded (lengthScale β : ℝ) (fun x : Space => f (x + w)) σ) ^ k
            ∂(plusState β : Measure (Site → Bool))) -
        (∫ σ : Site → Bool,
            (smearBounded (lengthScale β : ℝ) (fun x : Space => f x) σ) ^ k
            ∂(plusState β : Measure (Site → Bool))))
      (𝓝[>] criticalCoupling) (𝓝 0) := by
  by_cases hk0 : k = 0
  · subst hk0
    simp only [pow_zero, sub_self]
    exact tendsto_const_nhds
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
  obtain ⟨C₀, hC₀_pos, hmom⟩ := Sec3ThreeLawsComparison.decayWeight_moments_le h
  let M_w : ℝ := ‖w‖ + 3
  have hMw_nn : 0 ≤ M_w := by positivity
  obtain ⟨B_sh, hBsh_nn, hBsh⟩ := schwartz_shift_decayWeight_bound f hMw_nn
  obtain ⟨C_lip, hClip_nn, hClip⟩ := schwartz_translate_diff_decayWeight f (M := 3) (by norm_num)
  let M_pow : ℝ := max 1 (((((2 * k).factorial : ℝ) * (2 * Real.exp (2 * C₀))) ^
      ((1 : ℝ) / ((2 * k : ℕ) : ℝ))) * B_sh)
  have hMpow_ge1 : 1 ≤ M_pow := le_max_left _ _
  have h2k_pos : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by positivity
  have hMpow_2k : ((2 * k).factorial : ℝ) * (2 * Real.exp (2 * C₀)) * B_sh ^ (2 * k) ≤
      M_pow ^ (2 * k) := by
    have hbase : ((((2 * k).factorial : ℝ) * (2 * Real.exp (2 * C₀))) ^
        ((1 : ℝ) / ((2 * k : ℕ) : ℝ))) * B_sh ≤ M_pow := le_max_right _ _
    have hnn : 0 ≤ ((((2 * k).factorial : ℝ) * (2 * Real.exp (2 * C₀))) ^
        ((1 : ℝ) / ((2 * k : ℕ) : ℝ))) * B_sh := by positivity
    have hpow_fac :
        ((((2 * k).factorial : ℝ) * (2 * Real.exp (2 * C₀))) ^
          ((1 : ℝ) / ((2 * k : ℕ) : ℝ))) ^ (2 * k) =
        ((2 * k).factorial : ℝ) * (2 * Real.exp (2 * C₀)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      have h1 : (1 : ℝ) / ((2 * k : ℕ) : ℝ) * ((2 * k : ℕ) : ℝ) = 1 :=
        one_div_mul_cancel h2k_pos.ne'
      rw [h1, Real.rpow_one]
    calc ((2 * k).factorial : ℝ) * (2 * Real.exp (2 * C₀)) * B_sh ^ (2 * k)
        = (((((2 * k).factorial : ℝ) * (2 * Real.exp (2 * C₀))) ^
            ((1 : ℝ) / ((2 * k : ℕ) : ℝ))) * B_sh) ^ (2 * k) := by
          rw [mul_pow, hpow_fac]
      _ ≤ M_pow ^ (2 * k) := pow_le_pow_left₀ hnn hbase (2 * k)
  let K_err : ℝ := 2 * (k : ℝ) * M_pow ^ k *
    √(√(4 * Real.exp (2 * C₀)) * (C_lip * (1 + M_w) ^ (4 : ℝ) * 3))
  have hR_top : Tendsto (fun β : ℝ => (lengthScale β : ℝ)) (𝓝[>] criticalCoupling) atTop :=
    tendsto_lengthScale_atTop h
  have hR_ge1 : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, (1 : ℝ) ≤ (lengthScale β : ℝ) :=
    hR_top.eventually (eventually_ge_atTop 1)
  have herr_zero : Tendsto (fun β : ℝ => K_err / √(lengthScale β : ℝ))
      (𝓝[>] criticalCoupling) (𝓝 0) := by
    have hsqrt_top : Tendsto (fun β : ℝ => √(lengthScale β : ℝ))
        (𝓝[>] criticalCoupling) atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hR_top |>.congr
        fun β => (Real.sqrt_eq_rpow _).symm
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hsqrt_top).const_mul K_err
  refine squeeze_zero_norm' ?_ herr_zero
  filter_upwards [hmom, h.upstream.plus_state_trans_inv, hR_ge1] with β hmomβ htransβ hR1
  rw [Real.norm_eq_abs]
  set R : ℝ := (lengthScale β : ℝ)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  let zR : Site := fun i => ⌊R * w i⌋
  let δR : Space := w - scaled R zR
  have hδR_norm : ‖δR‖ ≤ 3 / R := by
    have hcoord : ∀ i : Fin 3, ‖δR i‖ ≤ 1 / R := by
      intro i
      rw [Real.norm_eq_abs]
      have hfl : (zR i : ℝ) ≤ R * w i ∧ R * w i < (zR i : ℝ) + 1 :=
        ⟨Int.floor_le (R * w i), Int.lt_floor_add_one (R * w i)⟩
      have hsub : δR i = (R * w i - (zR i : ℝ)) / R := by
        simp only [δR, PiLp.sub_apply, scaled]
        field_simp [hR_pos.ne']
      rw [hsub, abs_div, abs_of_pos hR_pos, abs_of_nonneg (by linarith)]
      exact div_le_div_of_nonneg_right (by linarith) hR_pos.le
    rw [EuclideanSpace.norm_eq]
    have hsum_sq : ∑ i : Fin 3, ‖δR i‖ ^ 2 ≤ (3 / R) ^ 2 := by
      calc ∑ i : Fin 3, ‖δR i‖ ^ 2
          ≤ ∑ _i : Fin 3, (1 / R) ^ 2 := Finset.sum_le_sum fun i _ =>
            pow_le_pow_left₀ (norm_nonneg _) (hcoord i) 2
        _ = 3 * (1 / R) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (3 / R) ^ 2 := by
            have : (3 / R) ^ 2 - 3 * (1 / R) ^ 2 = 6 / R ^ 2 := by ring
            have hnn : 0 ≤ 6 / R ^ 2 := by positivity
            linarith
    exact (Real.sqrt_le_sqrt hsum_sq).trans_eq (Real.sqrt_sq (by positivity))
  have hδR_le3 : ‖δR‖ ≤ 3 := hδR_norm.trans ((div_le_iff₀ hR_pos).mpr (by linarith))
  have hzR_le : ‖scaled R zR‖ ≤ M_w := by
    have h1 : scaled R zR = w - δR := by simp [δR]
    rw [h1]
    calc ‖w - δR‖ ≤ ‖w‖ + ‖δR‖ := norm_sub_le w δR
      _ ≤ ‖w‖ + 3 := by linarith
      _ = M_w := rfl
  have hw_le : ‖w‖ ≤ M_w := by dsimp [M_w]; linarith
  -- Step 1: exact invariance under shifting by `scaled R zR`.
  have hshift_int :
      (∫ σ : Site → Bool,
          (smearBounded R (fun x : Space => f (x + scaled R zR)) σ) ^ k
          ∂(plusState β : Measure (Site → Bool))) =
      (∫ σ : Site → Bool,
          (smearBounded R (fun x : Space => f x) σ) ^ k
          ∂(plusState β : Measure (Site → Bool))) := by
    have hfun : (fun σ : Site → Bool =>
        (smearBounded R (fun x : Space => f (x + scaled R zR)) σ) ^ k) =
        (fun σ : Site → Bool =>
          (smearBounded R (fun x : Space => f x) (fun y : Site => σ (y + (-zR)))) ^ k) := by
      funext σ
      rw [smearBounded_shift_eq hR1 f zR σ]
      simp [sub_eq_add_neg]
    rw [hfun]
    have hmeas_shift : Measurable (fun (σ : Site → Bool) (y : Site) => σ (y + (-zR))) :=
      (continuous_pi fun y => continuous_apply (y + (-zR))).measurable
    have hmeas_g : Measurable (fun σ : Site → Bool =>
        (smearBounded R (fun x : Space => f x) σ) ^ k) :=
      (measurable_smearBounded_of_decayWeight hR1 (fun x => f x) hBsh_nn
        (fun x => by simpa using hBsh 0 (by simpa using hMw_nn) x)).pow_const k
    have hmap := htransβ (-zR)
    conv_rhs => rw [← hmap]
    exact (integral_map hmeas_shift.aemeasurable hmeas_g.aestronglyMeasurable).symm
  rw [← hshift_int]
  -- Step 2: apply `Sec3ThreeLawsCore.sec3_step2_product_interp` to `X_i = smear(f(· + w))` and
  -- `Y_i = smear(f(· + scaled R zR))`.
  let f1 : Space → ℝ := fun x => f (x + w)
  let f2 : Space → ℝ := fun x => f (x + scaled R zR)
  have hf1_bd : ∀ x, |f1 x| ≤ B_sh * decayWeight x := hBsh w hw_le
  have hf2_bd : ∀ x, |f2 x| ≤ B_sh * decayWeight x := hBsh (scaled R zR) hzR_le
  have hdiff_bd : ∀ x, |f1 x - f2 x| ≤ (C_lip * (1 + M_w) ^ (4 : ℝ) * 3 / R) * decayWeight x := by
    intro x
    have hxw : x + w = (x + scaled R zR) + δR := by simp [δR, add_assoc]
    calc |f1 x - f2 x|
        = |f ((x + scaled R zR) + δR) - f (x + scaled R zR)| := by simp only [f1, f2, hxw]
      _ ≤ C_lip * ‖δR‖ * decayWeight (x + scaled R zR) := hClip (x + scaled R zR) δR hδR_le3
      _ ≤ C_lip * (3 / R) * ((1 + M_w) ^ (4 : ℝ) * decayWeight x) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hδR_norm hClip_nn)
            (decayWeight_le_mul_of_norm_sub hMw_nn (by simpa using hzR_le))
            (decayWeight_pos _).le (by positivity)
      _ = (C_lip * (1 + M_w) ^ (4 : ℝ) * 3 / R) * decayWeight x := by ring
  let δ_L1 : ℝ := √(4 * Real.exp (2 * C₀)) * (C_lip * (1 + M_w) ^ (4 : ℝ) * 3 / R)
  have hδL1_nn : 0 ≤ δ_L1 := by positivity
  have hX_meas := measurable_smearBounded_of_decayWeight hR1 f1 hBsh_nn hf1_bd
  have hY_meas := measurable_smearBounded_of_decayWeight hR1 f2 hBsh_nn hf2_bd
  have hX_bdd := smearBounded_bounded_of_decayWeight hR1 f1 hBsh_nn hf1_bd
  have hY_bdd := smearBounded_bounded_of_decayWeight hR1 f2 hBsh_nn hf2_bd
  have hX_mom : ∫ σ, |smearBounded R f1 σ| ^ (2 * k) ∂(plusState β : Measure _) ≤ M_pow ^ (2 * k) :=
    ((hmomβ B_sh f1 hBsh_nn hf1_bd).1 k).2.trans hMpow_2k
  have hY_mom : ∫ σ, |smearBounded R f2 σ| ^ (2 * k) ∂(plusState β : Measure _) ≤ M_pow ^ (2 * k) :=
    ((hmomβ B_sh f2 hBsh_nn hf2_bd).1 k).2.trans hMpow_2k
  have hL1 : ∫ σ, |smearBounded R f1 σ - smearBounded R f2 σ| ∂(plusState β : Measure _) ≤ δ_L1 := by
    have hfn : (fun σ => |smearBounded R f1 σ - smearBounded R f2 σ|) =
        (fun σ => |smearBounded R (fun x => f1 x - f2 x) σ|) :=
      funext fun σ => by rw [smearBounded_sub_of_decayWeight hR1 f1 f2 hBsh_nn hBsh_nn hf1_bd hf2_bd σ]
    rw [hfn]
    exact (hmomβ (C_lip * (1 + M_w) ^ (4 : ℝ) * 3 / R) (fun x => f1 x - f2 x)
      (by positivity) hdiff_bd).2.2
  have hinterp := Sec3ThreeLawsCore.sec3_step2_product_interp
    (μ := (plusState β : Measure (Site → Bool))) (ℓ := k) hk1
    (fun _ : Fin k => smearBounded R f1) (fun _ : Fin k => smearBounded R f2)
    hMpow_ge1 hδL1_nn
    (fun _ => hX_meas) (fun _ => hY_meas) (fun _ => hX_bdd) (fun _ => hY_bdd)
    (fun _ => hL1) (fun _ => hX_mom) (fun _ => hY_mom)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hinterp
  refine hinterp.trans (le_of_eq ?_)
  dsimp [K_err, δ_L1]
  rw [show √(4 * Real.exp (2 * C₀)) * (C_lip * (1 + M_w) ^ (4 : ℝ) * 3 / R) =
      (√(4 * Real.exp (2 * C₀)) * (C_lip * (1 + M_w) ^ (4 : ℝ) * 3)) / R by ring,
    Real.sqrt_div (by positivity)]
  ring

private theorem euclid_1d_moments_sub_tendsto_zero {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ)
    (hOrder : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        c * criticalA (firstExcessScale β δ) ≤ spontMag β ^ 2 ∧
        spontMag β ^ 2 ≤ C * criticalA (firstExcessScale β δ))
    (hGap : ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 ∧
      ∀ (δ' : ℝ), 0 < δ' → δ' ≤ 1 / 2 →
        ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
          ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
            IsGoodTemp δ' β →
            ∀ x : Site, ⌊c₁ * (firstExcessScale β δ : ℝ)⌋₊ ≤ supNorm x →
              0 ≤ truncPair β 0 x ∧
              truncPair β 0 x ≤
                C * criticalA (firstExcessScale β δ) *
                  Real.exp (-(c * (supNorm x : ℝ) / (firstExcessScale β δ : ℝ))))
    (hGoodAll : ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 / 2 ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, IsGoodTemp δ₀ β)
    (g : Space ≃ᵃⁱ[ℝ] Space) (f : 𝓢(Space, ℝ)) (k : ℕ) :
    Tendsto (fun β : ℝ =>
        (∫ T : TemperedField, (T (pullTest g f)) ^ k ∂(orderedLaw β : Measure TemperedField)) -
        (∫ T : TemperedField, (T f) ^ k ∂(orderedLaw β : Measure TemperedField)))
      (𝓝[>] criticalCoupling) (𝓝 0) := by
  let U : Space ≃ₗᵢ[ℝ] Space := g.linearIsometryEquiv
  let fU : 𝓢(Space, ℝ) := pullTest U.toAffineIsometryEquiv f
  let w : Space := U.symm (g 0)
  obtain ⟨m_lim, hm_f, hm_U⟩ :=
    Sec3ThreeLawsComparison.thm_3_1_step3_schwartz_1d_moments h hOrder hGap hGoodAll f k
  have hm_fU := hm_U U
  have htr := tendsto_translate_moment_sub_zero h fU w k
  have hR_ge1 : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, (1 : ℝ) ≤ (lengthScale β : ℝ) :=
    (tendsto_lengthScale_atTop h).eventually (eventually_ge_atTop 1)
  have hrewrite : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
      (∫ T : TemperedField, (T (pullTest g f)) ^ k ∂(orderedLaw β : Measure TemperedField)) -
      (∫ T : TemperedField, (T fU) ^ k ∂(orderedLaw β : Measure TemperedField)) =
      (∫ σ : Site → Bool,
          (smearBounded (lengthScale β : ℝ) (fun x : Space => fU (x + w)) σ) ^ k
          ∂(plusState β : Measure (Site → Bool))) -
      (∫ σ : Site → Bool,
          (smearBounded (lengthScale β : ℝ) (fun x : Space => fU x) σ) ^ k
          ∂(plusState β : Measure (Site → Bool))) := by
    filter_upwards [hR_ge1] with β hR1
    have hint_eq : ∀ φ : 𝓢(Space, ℝ),
        (∫ T : TemperedField, (T φ) ^ k ∂(orderedLaw β : Measure TemperedField)) =
        (∫ σ : Site → Bool,
          (smearBounded (lengthScale β : ℝ) (fun x : Space => φ x) σ) ^ k
          ∂(plusState β : Measure (Site → Bool))) := by
      intro φ
      have hmeas_bf := measurable_blockField (criticalScale (lengthScale β : ℝ)) hR1
      have hcont_eval : Continuous fun T : TemperedField => (T φ) ^ k :=
        ((continuous_apply φ).comp
          (PointwiseConvergenceCLM.isEmbedding_coeFn (RingHom.id ℝ) 𝓢(Space, ℝ) ℝ).continuous).pow k
      change ∫ T, (T φ) ^ k ∂((plusState β : Measure (Site → Bool)).map
          (blockField (criticalScale (lengthScale β : ℝ)) (lengthScale β : ℝ))) = _
      rw [integral_map hmeas_bf.aemeasurable hcont_eval.aestronglyMeasurable]
      refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
      dsimp only
      rw [blockField_apply (criticalScale (lengthScale β : ℝ)) hR1 σ φ]
      rfl
    rw [hint_eq (pullTest g f), hint_eq fU]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
    dsimp only
    congr 1
    unfold smearBounded
    congr 1
    refine tsum_congr fun x => ?_
    congr 1
    change f (g (scaled (lengthScale β : ℝ) x)) = f (U (scaled (lengthScale β : ℝ) x + w))
    congr 1
    have hg_eq : g (scaled (lengthScale β : ℝ) x) =
        U (scaled (lengthScale β : ℝ) x) + g 0 := by
      have h1 := g.map_vadd (0 : Space) (scaled (lengthScale β : ℝ) x)
      simpa only [vadd_eq_add, add_zero, add_comm] using h1
    rw [hg_eq, map_add, LinearIsometryEquiv.apply_symm_apply]
  have htr' : Tendsto (fun β : ℝ =>
      (∫ T : TemperedField, (T (pullTest g f)) ^ k ∂(orderedLaw β : Measure TemperedField)) -
      (∫ T : TemperedField, (T fU) ^ k ∂(orderedLaw β : Measure TemperedField)))
      (𝓝[>] criticalCoupling) (𝓝 0) :=
    htr.congr' (hrewrite.mono fun _ h => h.symm)
  have hrot : Tendsto (fun β : ℝ =>
      (∫ T : TemperedField, (T fU) ^ k ∂(orderedLaw β : Measure TemperedField)) -
      (∫ T : TemperedField, (T f) ^ k ∂(orderedLaw β : Measure TemperedField)))
      (𝓝[>] criticalCoupling) (𝓝 0) := by
    simpa only [sub_self] using hm_fU.sub hm_f
  simpa only [add_zero, sub_add_sub_cancel] using htr'.add hrot

/-! ### 2. Complete Assembly of Theorems 3.1, 1.1, 1.2 and Corollaries 3.2, 3.3, 3.4 -/

/-- **Theorem 3.1 (`pure:limit`)** assembled completely from Theorem A.8 and Theorem B.8. -/
theorem theorem_3_1_of_A8_B8 {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ)
    (hOrder : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        c * criticalA (firstExcessScale β δ) ≤ spontMag β ^ 2 ∧
        spontMag β ^ 2 ≤ C * criticalA (firstExcessScale β δ))
    (hGap : ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 ∧
      ∀ (δ' : ℝ), 0 < δ' → δ' ≤ 1 / 2 →
        ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
          ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
            IsGoodTemp δ' β →
            ∀ x : Site, ⌊c₁ * (firstExcessScale β δ : ℝ)⌋₊ ≤ supNorm x →
              0 ≤ truncPair β 0 x ∧
              truncPair β 0 x ≤
                C * criticalA (firstExcessScale β δ) *
                  Real.exp (-(c * (supNorm x : ℝ) / (firstExcessScale β δ : ℝ)))) :
    ∃ (X : ProbabilityMeasure TemperedField) (M c C : ℝ),
      0 < c ∧ 0 < C ∧
      IsOrderedScalingLimit X M ∧
      Tendsto (fun β : ℝ => spontMag β * spinNorm (lengthScale β : ℝ))
        (𝓝[>] criticalCoupling) (𝓝 M) ∧
      IsRegularlyVaryingAtZero (fun t : ℝ => spontMag (criticalCoupling + t)) (Δ / (3 - E)) ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, ∀ x y : Site,
        0 ≤ truncPair β x y ∧
        (supDist x y ≤ lengthScale β →
          truncPair β x y ≤ C * criticalA (max (supDist x y) 1)) ∧
        (lengthScale β ≤ supDist x y →
          truncPair β x y ≤
            C * criticalA (lengthScale β) *
              Real.exp (-(c * (supDist x y : ℝ) / (lengthScale β : ℝ)))) := by
  have hDense : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ δ' : ℝ, 0 < δ' ∧ δ' ≤ 1 / 2 ∧
      ∀ᶠ (t₀ : ℝ) in 𝓝[>] (0 : ℝ),
        ∃ t ∈ Icc t₀ ((1 + ε) * t₀), IsGoodTemp δ' (criticalCoupling + t) :=
    fun ε hε0 hε1 => Sec3Assembly.cor_B_13_of_thm_A_8 h hOrder ε hε0 hε1
  obtain ⟨M, hM_pos, hGoodLim⟩ :=
    Sec3ThreeLawsComparison.thm_3_1_step3_good_temp_mag_limit h hOrder hGap
  obtain ⟨hmag_lim, hmag_rv, hGoodAll⟩ :=
    thm_3_1_step4_mag_limit_and_regVar h hDense hM_pos hGoodLim
  obtain ⟨c, C, hc, hC, hdecay⟩ :=
    Sec3ThreeLawsComparison.thm_3_1_unconditional_truncPair_decay h hGap hGoodAll
  obtain ⟨X, hlim⟩ := isOrderedScalingLimit_of_moments_and_lattice_decay
    h hM_pos hc hC hmag_lim hdecay
    (fun f k =>
      let ⟨m_lim, hm, _⟩ :=
        Sec3ThreeLawsComparison.thm_3_1_step3_schwartz_1d_moments h hOrder hGap hGoodAll f k
      ⟨m_lim, hm⟩)
    (fun g f k => euclid_1d_moments_sub_tendsto_zero h hOrder hGap hGoodAll g f k)
  exact ⟨X, M, c, C, hc, hC, hlim, hmag_lim, hmag_rv, hdecay⟩

/-- **Corollary 3.3 (`pure:numbers`)** assembled from Theorem 3.1. -/
theorem corollary_3_3_of_A8_B8 {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ)
    (hOrder : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        c * criticalA (firstExcessScale β δ) ≤ spontMag β ^ 2 ∧
        spontMag β ^ 2 ≤ C * criticalA (firstExcessScale β δ))
    (hGap : ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 ∧
      ∀ (δ' : ℝ), 0 < δ' → δ' ≤ 1 / 2 →
        ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
          ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
            IsGoodTemp δ' β →
            ∀ x : Site, ⌊c₁ * (firstExcessScale β δ : ℝ)⌋₊ ≤ supNorm x →
              0 ≤ truncPair β 0 x ∧
              truncPair β 0 x ≤
                C * criticalA (firstExcessScale β δ) *
                  Real.exp (-(c * (supNorm x : ℝ) / (firstExcessScale β δ : ℝ)))) :
    ∃ chiHat c C : ℝ, 0 < chiHat ∧ 0 < c ∧ 0 < C ∧
      (∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, Summable fun x : Site => truncPair β 0 x) ∧
      Tendsto (fun β : ℝ =>
          spinNorm (lengthScale β : ℝ) ^ 2 / (lengthScale β : ℝ) ^ 3 * pureChi β)
        (𝓝[>] criticalCoupling) (𝓝 chiHat) ∧
      (∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        Tendsto (fun k : ℕ => -Real.log (truncPair β 0 (axisPoint k)) / (k : ℝ))
          atTop (𝓝 (pureCorrLengthInv β)) ∧
        0 < pureCorrLengthInv β ∧
        c * (lengthScale β : ℝ) ≤ 1 / pureCorrLengthInv β ∧
        1 / pureCorrLengthInv β ≤ C * (lengthScale β : ℝ)) ∧
      IsRegularlyVaryingAtZero (fun t : ℝ => pureChi (criticalCoupling + t))
        (-(3 - 2 * Δ) / (3 - E)) :=
  cor_3_3_of_thm_3_1 h (theorem_3_1_of_A8_B8 h hOrder hGap)

/-- **Corollary 3.4 (`pure:good-all`)** assembled from Theorem 3.1 and Theorem B.9. -/
theorem corollary_3_4_of_A8_B8_B9 {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ)
    (hOrder : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        c * criticalA (firstExcessScale β δ) ≤ spontMag β ^ 2 ∧
        spontMag β ^ 2 ≤ C * criticalA (firstExcessScale β δ))
    (hGap : ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 ∧
      ∀ (δ' : ℝ), 0 < δ' → δ' ≤ 1 / 2 →
        ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
          ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
            IsGoodTemp δ' β →
            ∀ x : Site, ⌊c₁ * (firstExcessScale β δ : ℝ)⌋₊ ≤ supNorm x →
              0 ≤ truncPair β 0 x ∧
              truncPair β 0 x ≤
                C * criticalA (firstExcessScale β δ) *
                  Real.exp (-(c * (supNorm x : ℝ) / (firstExcessScale β δ : ℝ))))
    (hMany : ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 ∧
      ∀ (δ' a C₃ C₄ : ℝ), 0 < δ' → δ' ≤ 1 / 2 → 1 ≤ a → a < 2 → 1 ≤ C₃ → 1 ≤ C₄ →
        ∃ c u₀ : ℝ, 0 < c ∧ 0 < u₀ ∧
          ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
            spontMag β ≤ (11 / 10 : ℝ) * spontMag (β - δ' * (β - criticalCoupling)) →
            let r := ⌊c₁ * (firstExcessScale β δ : ℝ)⌋₊
            let u := u₀ * (criticalA r) ^ (-(1 / 2 : ℝ))
            ∀ (n : ℕ) (z : Fin n → Site) (π : Fin n → Site → ℝ),
              IsGrowthPatchFamily β r a C₃ C₄ z π →
              (plusState β : Measure (Site → Bool)).real
                {σ : Site → Bool | patchSpinSum r z π σ ≤ (1 / 2 : ℝ) * (n : ℝ) * spontMag β} ≤
                Real.exp (-(c * (n : ℝ))) ∧
              (∫ σ : Site → Bool, Real.exp (-(u * patchSpinSum r z π σ))
                ∂(plusState β : Measure (Site → Bool))) ≤ Real.exp (-(c * (n : ℝ)))) :
    (∀ η : ℝ, 0 < η → ∃ δ' : ℝ, 0 < δ' ∧ δ' < 1 ∧
      ∀ᶠ (t : ℝ) in 𝓝[>] (0 : ℝ),
        spontMag (criticalCoupling + t) ≤
          (1 + η) * spontMag (criticalCoupling + (1 - δ') * t)) ∧
    (∃ δ' : ℝ, 0 < δ' ∧ δ' ≤ 1 / 2 ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, IsGoodTemp δ' β) ∧
    (∃ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 ∧
      ∀ (a C₃ C₄ : ℝ), 1 ≤ a → a < 2 → 1 ≤ C₃ → 1 ≤ C₄ →
        ∃ c u₀ : ℝ, 0 < c ∧ 0 < u₀ ∧
          ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
            let r := ⌊c₁ * (firstExcessScale β δ : ℝ)⌋₊
            let u := u₀ * (criticalA r) ^ (-(1 / 2 : ℝ))
            ∀ (n : ℕ) (z : Fin n → Site) (π : Fin n → Site → ℝ),
              IsGrowthPatchFamily β r a C₃ C₄ z π →
              (plusState β : Measure (Site → Bool)).real
                {σ : Site → Bool | patchSpinSum r z π σ ≤ (1 / 2 : ℝ) * (n : ℝ) * spontMag β} ≤
                Real.exp (-(c * (n : ℝ))) ∧
              (∫ σ : Site → Bool, Real.exp (-(u * patchSpinSum r z π σ))
                ∂(plusState β : Measure (Site → Bool))) ≤ Real.exp (-(c * (n : ℝ)))) := by
  obtain ⟨_, _, _, _, _, _, _, _, hmag_rv, _⟩ := theorem_3_1_of_A8_B8 h hOrder hGap
  exact Sec3Assembly.cor_3_4_full hmag_rv hMany

/-- **Theorem 1.1 (`thm:limit`)** assembled from Theorem 3.1. -/
theorem theorem_1_1_of_A8_B8 {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ)
    (hOrder : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        c * criticalA (firstExcessScale β δ) ≤ spontMag β ^ 2 ∧
        spontMag β ^ 2 ≤ C * criticalA (firstExcessScale β δ))
    (hGap : ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 ∧
      ∀ (δ' : ℝ), 0 < δ' → δ' ≤ 1 / 2 →
        ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
          ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
            IsGoodTemp δ' β →
            ∀ x : Site, ⌊c₁ * (firstExcessScale β δ : ℝ)⌋₊ ≤ supNorm x →
              0 ≤ truncPair β 0 x ∧
              truncPair β 0 x ≤
                C * criticalA (firstExcessScale β δ) *
                  Real.exp (-(c * (supNorm x : ℝ) / (firstExcessScale β δ : ℝ)))) :
    ∃ (X : ProbabilityMeasure TemperedField) (M : ℝ), IsOrderedScalingLimit X M :=
  Sec3Assembly.thm_1_1_of_thm_3_1 (theorem_3_1_of_A8_B8 h hOrder hGap)

/-- **Theorem 1.2 (`thm:lattice`)** assembled from Theorem 3.1, Corollary 3.3, and minus-phase
spin-flip symmetry (`FieldConstruction.minusTruncPair_eq_truncPair`). -/
theorem theorem_1_2_of_A8_B8 {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ)
    (hOrder : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        c * criticalA (firstExcessScale β δ) ≤ spontMag β ^ 2 ∧
        spontMag β ^ 2 ≤ C * criticalA (firstExcessScale β δ))
    (hGap : ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 ∧
      ∀ (δ' : ℝ), 0 < δ' → δ' ≤ 1 / 2 →
        ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
          ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
            IsGoodTemp δ' β →
            ∀ x : Site, ⌊c₁ * (firstExcessScale β δ : ℝ)⌋₊ ≤ supNorm x →
              0 ≤ truncPair β 0 x ∧
              truncPair β 0 x ≤
                C * criticalA (firstExcessScale β δ) *
                  Real.exp (-(c * (supNorm x : ℝ) / (firstExcessScale β δ : ℝ)))) :
    ∃ (X : ProbabilityMeasure TemperedField) (M : ℝ),
      IsOrderedScalingLimit X M ∧ PurePhaseLatticeBounds Δ E M := by
  have h31 := theorem_3_1_of_A8_B8 h hOrder hGap
  have h33 := cor_3_3_of_thm_3_1 h h31
  have hminus : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, ∀ x y : Site,
      minusTruncPair β x y = truncPair β x y := by
    filter_upwards [h.upstream.plus_state_exists, h.upstream.minus_state_exists] with β hp hm x y
    exact minusTruncPair_eq_truncPair hp hm x y
  obtain ⟨chiHat, c, C, hchi, hc, hC, hsum, hchi_lim, hxi_full, hchi_rv⟩ := h33
  exact Sec3Assembly.thm_1_2_of_thm_3_1_and_cor_3_3 h h31 hminus
    ⟨chiHat, c, C, hchi, hc, hC, hsum, hchi_lim,
      hxi_full.mono fun _ hxi => ⟨hxi.2.2.1, hxi.2.2.2⟩, hchi_rv⟩

end IsingOrderedGap.Sec3PureLimit
