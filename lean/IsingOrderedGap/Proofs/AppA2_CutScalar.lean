-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Earlier material and modification notices are listed in NOTICE.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Asymptotics.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

open Filter

namespace IsingOrderedGap.AppA2OrderPropA14


set_option maxHeartbeats 2400000 in
/-- Scalar conclusion of Proposition A.14 from the cut and join inequalities.
All scale variables are real, so the floor estimates enter only through
the three inequalities controlling `s` and `L`. -/
theorem prop_A_14_cut_scalar
    {Ccl Ctail Cd Cb K P CY Cjoin CA : ℝ}
    (hCcl : 0 < Ccl) (hCtail : 0 < Ctail) (hCd : 0 < Cd)
    (hCb : 0 < Cb) (hK : 0 < K) (_hP : 0 < P)
    (_hCY : 0 < CY) (hCjoin : 0 < Cjoin) (hCA : 0 < CA) :
    ∃ c H₀ : ℝ, 0 < c ∧ 0 < H₀ ∧
      ∀ H r s L m m' A As d Y : ℝ,
        H₀ ≤ H →
        0 < s → 0 < L → 0 < r → 0 < A → 0 < As →
        0 < d → 0 < m → 0 ≤ m' → 0 ≤ Y →
        s ≤ r →
        (1 / 2 : ℝ) * (H ^ (-(1 : ℝ) / 200) * r) ≤ s →
        (1 / 2 : ℝ) * (H ^ (8 : ℝ) * r) ≤ L →
        L ≤ H ^ (8 : ℝ) * r →
        A ≤ CA * As →
        H = A / m ^ 2 →
        2 ≤ H → 1 ≤ Real.log H →
        m ≤ Ccl * (m ^ 2 / As) * m +
          Ccl * (m / As) * (s / L) *
            (15 ^ 3 * (s ^ 3)⁻¹ * (H ^ 7 * r ^ 3 * A)) +
          Ccl * (m / As) *
            ((Ccl * (L / s) ^ 3) ^ 2 *
                (Ctail * H ^ (-(200 : ℝ)) * ((Cd + 4) * As)) +
              (Cb ^ 2 * ((K * Real.log H) ^ P) ^ 2 * (2 * m) / As) *
                (((51 : ℝ) ^ 3 * 5 ^ 3 * 61 ^ 6) * (s ^ 3)⁻¹ * Y)) →
        Y ≤ CY * r ^ 3 * A * m + Cjoin * (A / d) * m' →
        c * (r ^ 3 * d) * A * H ^ (-(1 / 4 : ℝ)) ≤ m * m' := by
  let G : ℝ := (51 : ℝ) ^ 3 * 5 ^ 3 * 61 ^ 6
  let B : ℝ := 2 * Ccl * Cb ^ 2 * G
  let D : ℝ :=
    Ccl * CA + Ccl * 15 ^ 3 * CA * 16 +
      Ccl ^ 3 * Ctail * (Cd + 4) * 64
  have hB : 0 < B := by
    dsimp only [B, G]
    positivity

  -- Reserve H^(3/200) for the volume ratio and H^(47/200)
  -- for the logarithmic loss, including its fixed coefficient.
  have hlog_ev :=
    ((isLittleO_log_rpow_rpow_atTop (P + P)
      (show (0 : ℝ) < 47 / 200 by norm_num)).const_mul_left
        (8 * (B * CA ^ 2) * (K ^ P) ^ 2)).eventuallyLE
  have hpow_ev :=
    (tendsto_rpow_atTop
      (show (0 : ℝ) < 3 / 4 by norm_num)).eventually_ge_atTop
        (2 * (D + CY))
  obtain ⟨H₁, hH₁⟩ := eventually_atTop.mp (hlog_ev.and hpow_ev)
  refine ⟨1 / (2 * Cjoin), max 1 H₁, by positivity,
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro H r s L m m' A As d Y hH₀ hs hL hr hA hAs hd hm _hm' hY
    hsr hslo hLlo hLhi hcomp hdef hH2 hlog hcut hYub

  have hH1 : 1 ≤ H := by linarith only [hH2]
  have hH : 0 < H := lt_of_lt_of_le zero_lt_one hH1
  have hlogpos : 0 < Real.log H := lt_of_lt_of_le zero_lt_one hlog
  obtain ⟨hloss, hlarge⟩ := hH₁ H ((le_max_right _ _).trans hH₀)
  change ‖8 * (B * CA ^ 2) * (K ^ P) ^ 2 * Real.log H ^ (P + P)‖ ≤
    ‖H ^ (47 / 200 : ℝ)‖ at hloss
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hH.le (47 / 200)),
    Real.norm_eq_abs] at hloss
  change 2 * (D + CY) ≤ H ^ (3 / 4 : ℝ) at hlarge

  let T : ℝ := H ^ (1 / 4 : ℝ)
  let Z : ℝ := m * Y / (r ^ 3 * A ^ 2)
  let X : ℝ := m * m' / (r ^ 3 * d * A)
  have hT : 0 < T := Real.rpow_pos_of_pos hH _
  have hT1 : 1 ≤ T :=
    Real.one_le_rpow hH1 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
  have hZ : 0 ≤ Z := by
    dsimp only [Z]
    positivity
  have hratio : A / As ≤ CA := (div_le_iff₀ hAs).2 hcomp
  have hratio2 : (A / As) ^ 2 ≤ CA ^ 2 :=
    pow_le_pow_left₀ (div_pos hA hAs).le hratio 2

  -- The three scale estimates needed in the cut.
  have hrs : r / s ≤ 2 * H ^ (1 / 200 : ℝ) := by
    rw [neg_div, Real.rpow_neg hH.le] at hslo
    rw [div_le_iff₀ hs]
    have hp : 0 < H ^ (1 / 200 : ℝ) := Real.rpow_pos_of_pos hH _
    calc
      r = (H ^ (1 / 200 : ℝ) * (H ^ (1 / 200 : ℝ))⁻¹) * r := by
        rw [mul_inv_cancel₀ hp.ne', one_mul]
      _ = 2 * H ^ (1 / 200 : ℝ) *
          (1 / 2 * ((H ^ (1 / 200 : ℝ))⁻¹ * r)) := by ring
      _ ≤ 2 * H ^ (1 / 200 : ℝ) * s :=
        mul_le_mul_of_nonneg_left hslo (by positivity)
  have hvol : (r / s) ^ 3 ≤ 8 * H ^ (3 / 200 : ℝ) := by
    calc
      (r / s) ^ 3 ≤ (2 * H ^ (1 / 200 : ℝ)) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hrs 3
      _ = 8 * H ^ (3 / 200 : ℝ) := by
        rw [mul_pow, ← Real.rpow_mul_natCast hH.le,
          show (1 : ℝ) / 200 * ((3 : ℕ) : ℝ) = 3 / 200 by norm_num,
          show (2 : ℝ) ^ 3 = 8 by norm_num]
  have hvol' : (r / s) ^ 3 ≤ 8 * T :=
    hvol.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hH1
        (show (3 : ℝ) / 200 ≤ 1 / 4 by norm_num))
      (by norm_num))
  have hboundary_scale : s / L * H ^ 7 ≤ 2 / H := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hL hH]
    calc
      s * H ^ 7 * H = H ^ (8 : ℝ) * s := by
        rw [Real.rpow_ofNat H 8]
        ring
      _ ≤ H ^ (8 : ℝ) * r :=
        mul_le_mul_of_nonneg_left hsr (by positivity)
      _ ≤ 2 * L := by linarith only [hLlo]
  have hgrid_side : L / s ≤ 2 * H ^ (8 + 1 / 200 : ℝ) := by
    calc
      L / s ≤ H ^ (8 : ℝ) * r / s :=
        div_le_div_of_nonneg_right hLhi hs.le
      _ = H ^ (8 : ℝ) * (r / s) := mul_div_assoc _ _ _
      _ ≤ H ^ (8 : ℝ) * (2 * H ^ (1 / 200 : ℝ)) :=
        mul_le_mul_of_nonneg_left hrs (by positivity)
      _ = 2 * H ^ (8 + 1 / 200 : ℝ) := by
        rw [Real.rpow_add hH]
        ring
  have hgrid :
      (L / s) ^ 6 * H ^ (-(200 : ℝ)) ≤ 64 * (T / H) := by
    calc
      (L / s) ^ 6 * H ^ (-(200 : ℝ))
          ≤ (2 * H ^ (8 + 1 / 200 : ℝ)) ^ 6 * H ^ (-(200 : ℝ)) :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) hgrid_side 6)
          (Real.rpow_nonneg hH.le _)
      _ = 64 * H ^ ((8 + 1 / 200 : ℝ) * ((6 : ℕ) : ℝ) + -(200 : ℝ)) := by
        rw [mul_pow, ← Real.rpow_mul_natCast hH.le,
          mul_assoc, ← Real.rpow_add hH,
          show (2 : ℝ) ^ 6 = 64 by norm_num]
      _ ≤ 64 * H ^ ((1 : ℝ) / 4 - 1) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hH1 (by norm_num))
          (by norm_num)
      _ = 64 * (T / H) := by
        rw [Real.rpow_sub hH, Real.rpow_one]

  -- Bound the coefficient of the normalized covariance Z by T.
  have hweighted :
      B * (A / As) ^ 2 * ((K * Real.log H) ^ P) ^ 2 *
        (r / s) ^ 3 ≤ T := by
    calc
      B * (A / As) ^ 2 * ((K * Real.log H) ^ P) ^ 2 * (r / s) ^ 3
          ≤ B * CA ^ 2 * ((K * Real.log H) ^ P) ^ 2 *
            (8 * H ^ (3 / 200 : ℝ)) :=
        mul_le_mul
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hratio2 hB.le) (sq_nonneg _))
          hvol (by positivity) (by positivity)
      _ = (8 * (B * CA ^ 2) * (K ^ P) ^ 2 *
            Real.log H ^ (P + P)) * H ^ (3 / 200 : ℝ) := by
        rw [Real.mul_rpow hK.le hlogpos.le, Real.rpow_add hlogpos]
        ring
      _ ≤ H ^ (47 / 200 : ℝ) * H ^ (3 / 200 : ℝ) :=
        mul_le_mul_of_nonneg_right
          ((le_abs_self _).trans hloss) (Real.rpow_nonneg hH.le _)
      _ = T := by
        rw [← Real.rpow_add hH,
          show (47 : ℝ) / 200 + 3 / 200 = 1 / 4 by norm_num]

  -- Estimate each of the four contributions before cancelling m.
  have hfirst :
      Ccl * (m ^ 2 / As) * m ≤ m * (Ccl * CA * (T / H)) := by
    calc
      Ccl * (m ^ 2 / As) * m
          = m * (Ccl * (A / As) * (1 / H)) := by
        rw [hdef]
        field_simp <;> ring
      _ ≤ m * (Ccl * CA * (T / H)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul
            (mul_le_mul_of_nonneg_left hratio hCcl.le)
            (div_le_div_of_nonneg_right hT1 hH.le)
            (by positivity) (by positivity)) hm.le
  have hboundary :
      Ccl * (m / As) * (s / L) *
        (15 ^ 3 * (s ^ 3)⁻¹ * (H ^ 7 * r ^ 3 * A)) ≤
      m * (Ccl * 15 ^ 3 * CA * 16 * (T / H)) := by
    calc
      Ccl * (m / As) * (s / L) *
          (15 ^ 3 * (s ^ 3)⁻¹ * (H ^ 7 * r ^ 3 * A))
          = m * (Ccl * 15 ^ 3 * (A / As) *
            ((r / s) ^ 3 * (s / L * H ^ 7))) := by
        field_simp <;> ring
      _ ≤ m * (Ccl * 15 ^ 3 * CA * ((8 * T) * (2 / H))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul
            (mul_le_mul_of_nonneg_left hratio (by positivity))
            (mul_le_mul hvol' hboundary_scale (by positivity) (by positivity))
            (by positivity) (by positivity)) hm.le
      _ = m * (Ccl * 15 ^ 3 * CA * 16 * (T / H)) := by ring
  have htail :
      Ccl * (m / As) *
        ((Ccl * (L / s) ^ 3) ^ 2 *
          (Ctail * H ^ (-(200 : ℝ)) * ((Cd + 4) * As))) ≤
      m * (Ccl ^ 3 * Ctail * (Cd + 4) * 64 * (T / H)) := by
    calc
      Ccl * (m / As) *
          ((Ccl * (L / s) ^ 3) ^ 2 *
            (Ctail * H ^ (-(200 : ℝ)) * ((Cd + 4) * As)))
          = m * (Ccl ^ 3 * Ctail * (Cd + 4) *
            ((L / s) ^ 6 * H ^ (-(200 : ℝ)))) := by
        field_simp <;> ring
      _ ≤ m * (Ccl ^ 3 * Ctail * (Cd + 4) * (64 * (T / H))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hgrid (by positivity)) hm.le
      _ = m * (Ccl ^ 3 * Ctail * (Cd + 4) * 64 * (T / H)) := by ring
  have hcov :
      Ccl * (m / As) *
        ((Cb ^ 2 * ((K * Real.log H) ^ P) ^ 2 * (2 * m) / As) *
          (G * (s ^ 3)⁻¹ * Y)) ≤ m * (T * Z) := by
    calc
      Ccl * (m / As) *
          ((Cb ^ 2 * ((K * Real.log H) ^ P) ^ 2 * (2 * m) / As) *
            (G * (s ^ 3)⁻¹ * Y))
          = m * (B * (A / As) ^ 2 * ((K * Real.log H) ^ P) ^ 2 *
            (r / s) ^ 3 * Z) := by
        dsimp only [B, Z]
        field_simp <;> ring
      _ ≤ m * (T * Z) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hweighted hZ) hm.le

  have hnorm : 1 ≤ D * (T / H) + T * Z := by
    rw [mul_add (Ccl * (m / As))] at hcut
    have h := hcut.trans
      (add_le_add (add_le_add hfirst hboundary) (add_le_add htail hcov))
    apply le_of_mul_le_mul_left _ hm
    rw [mul_one]
    refine h.trans (le_of_eq ?_)
    dsimp only [D]
    ring

  -- The join estimate in normalized variables.
  have hZub : Z ≤ CY / H + Cjoin * X := by
    calc
      Z ≤ m * (CY * r ^ 3 * A * m + Cjoin * (A / d) * m') /
          (r ^ 3 * A ^ 2) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hYub hm.le) (by positivity)
      _ = CY / H + Cjoin * X := by
        dsimp only [X]
        rw [hdef]
        field_simp <;> ring

  -- All errors together cost at most one half.
  have hsmall : (D + CY) * (T / H) ≤ 1 / 2 := by
    have hprod : 2 * (D + CY) * T ≤ H := by
      calc
        2 * (D + CY) * T
            ≤ H ^ (3 / 4 : ℝ) * H ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right hlarge hT.le
        _ = H := by
          rw [← Real.rpow_add hH,
            show (3 : ℝ) / 4 + 1 / 4 = 1 by norm_num, Real.rpow_one]
    rw [← mul_div_assoc, div_le_iff₀ hH]
    linarith only [hprod]
  have hmain : 1 / 2 ≤ T * (Cjoin * X) := by
    have h : (1 : ℝ) ≤ 1 / 2 + T * (Cjoin * X) := by
      calc
        (1 : ℝ) ≤ D * (T / H) + T * Z := hnorm
        _ ≤ D * (T / H) + T * (CY / H + Cjoin * X) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hZub hT.le)
        _ = (D + CY) * (T / H) + T * (Cjoin * X) := by ring
        _ ≤ 1 / 2 + T * (Cjoin * X) := add_le_add hsmall le_rfl
    linarith only [h]

  -- Undo the normalization with c = 1 / (2 * Cjoin).
  calc
    1 / (2 * Cjoin) * (r ^ 3 * d) * A * H ^ (-(1 / 4 : ℝ))
        = (1 / 2 : ℝ) * ((r ^ 3 * d * A) / (T * Cjoin)) := by
      rw [Real.rpow_neg hH.le]
      dsimp only [T]
      field_simp <;> ring
    _ ≤ T * (Cjoin * X) * ((r ^ 3 * d * A) / (T * Cjoin)) :=
      mul_le_mul_of_nonneg_right hmain (by positivity)
    _ = m * m' := by
      dsimp only [X]
      field_simp <;> ring

end IsingOrderedGap.AppA2OrderPropA14
