-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B4Components

@[expose] public section

open scoped Classical

namespace IsingOrderedGap.AppAB4

/-! Mass floors for the two families in the common regular band argument. -/

/-- The lower bound for the chosen inner pairing, expressed in units of
`criticalA r ^ 2`. The scale separation in the bond estimate gives `s ≤ r`
without any hypotheses on the family of bands. -/
lemma hI_pow_lb {Δ E : ℝ} (hcrit : CriticalTheoryInputs Δ E)
    {pMinus c_A c_d c_b c_I ratio_min H D_star b I : ℝ} {s r : ℕ}
    (hpM1 : 1 < pMinus) (hc_A : 0 < c_A) (hc_d : 0 < c_d)
    (hc_b : 0 < c_b) (hc_I : 0 < c_I)
    (hA_ratio : ∀ u v : ℕ, 1 ≤ u → u ≤ v →
      c_A * ((v : ℝ) / (u : ℝ)) ^ pMinus ≤ criticalA u / criticalA v)
    (hd_ratio : ∀ u v : ℝ, 1 ≤ u → u ≤ v →
      c_d * (v / u) ^ (-E - 1) ≤ bondNorm v / bondNorm u)
    (hs1 : 1 ≤ s) (hrat_16 : 16 ≤ ratio_min) (hrat_sr : ratio_min * (s : ℝ) ≤ r)
    (hH_pos : 0 < H) (hrs_ub : (r : ℝ) / (s : ℝ) ≤ 2 * H ^ D_star)
    (hb_lo : c_b * (criticalA s / bondNorm (s : ℝ)) ≤ b)
    (hI_lb : (c_I / 2) * b * bondNorm (r : ℝ) * criticalA r ≤ I) :
    (c_I / 2) * c_b * c_A * c_d * (2 : ℝ) ^ (-(E + 1)) *
      H ^ (-(D_star * (E + 1))) * criticalA r ^ 2 ≤ I := by
  have hs : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have hsr : (s : ℝ) ≤ r :=
    (le_mul_of_one_le_left (Nat.cast_nonneg s) (by linarith only [hrat_16])).trans hrat_sr
  have hAr := hcrit.criticalA_pos r
  have hAs : c_A * criticalA r ≤ criticalA s := by
    have hquot := (one_le_div (zero_lt_one.trans_le hs)).mpr hsr
    exact (le_div_iff₀ hAr).mp
      ((le_mul_of_one_le_right hc_A.le
        (Real.one_le_rpow hquot (zero_le_one.trans hpM1.le))).trans
          (hA_ratio s r hs1 (Nat.cast_le.mp hsr)))
  have hd : c_d * (2 : ℝ) ^ (-(E + 1)) * H ^ (-(D_star * (E + 1))) ≤
      bondNorm (r : ℝ) / bondNorm (s : ℝ) := by
    have hpow : (2 * H ^ D_star) ^ (-E - 1) ≤ ((r : ℝ) / (s : ℝ)) ^ (-E - 1) :=
      Real.rpow_le_rpow_of_nonpos
        (div_pos (zero_lt_one.trans_le (hs.trans hsr)) (zero_lt_one.trans_le hs))
        hrs_ub (by linarith only [hcrit.energy_gt])
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left hpow hc_d.le).trans
      (hd_ratio s r hs hsr))
    rw [show -E - 1 = -(E + 1) by ring,
      Real.mul_rpow zero_le_two (Real.rpow_nonneg hH_pos.le _),
      ← Real.rpow_mul hH_pos.le, mul_neg, mul_assoc]
  have hbd : c_b * (c_A * criticalA r) *
      (c_d * (2 : ℝ) ^ (-(E + 1)) * H ^ (-(D_star * (E + 1)))) ≤ b * bondNorm (r : ℝ) := by
    calc
      _ ≤ c_b * criticalA s * (bondNorm (r : ℝ) / bondNorm (s : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hAs hc_b.le) hd (by positivity)
          (mul_nonneg hc_b.le (hcrit.criticalA_pos s).le)
      _ = c_b * (criticalA s / bondNorm (s : ℝ)) * bondNorm (r : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hb_lo (hcrit.bondNorm_pos _ (hs.trans hsr)).le
  calc
    _ = (c_I / 2) * (c_b * (c_A * criticalA r) *
          (c_d * (2 : ℝ) ^ (-(E + 1)) * H ^ (-(D_star * (E + 1))))) * criticalA r := by ring
    _ ≤ (c_I / 2) * (b * bondNorm (r : ℝ)) * criticalA r :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbd (by positivity)) hAr.le
    _ ≤ I := by rw [← mul_assoc]; exact hI_lb

/-- A polynomial upper bound and a mass floor with the same scale factor
`a` give a uniform per-band bound. No division by either mass is needed. -/
theorem exists_pow_mul_of_mass_floor {c : ℝ} (hc : 0 < c) (C P Q B : ℝ) :
    ∃ W : ℝ, 1 ≤ W ∧ ∀ {n : ℕ} {H a b S : ℝ},
      1 ≤ n → 2 ≤ H → Real.log H ≤ B * n → 0 ≤ a →
      c * H ^ (-P) * a ≤ S → b ≤ C * H ^ Q * a → b ≤ W ^ n * S := by
  let K := max 1 (C / c)
  have hK : 1 ≤ K := le_max_left _ _
  let W := K * Real.exp (|B| * |Q + P|)
  have hW : 1 ≤ W := one_le_mul_of_one_le_of_one_le hK (Real.one_le_exp (by positivity))
  refine ⟨W, hW, ?_⟩
  intro n H a b S hn hH hlog ha hfloor hb
  have hH0 := zero_lt_two.trans_le hH
  have hscale : H ^ (Q + P) ≤ Real.exp (|B| * |Q + P|) ^ n := by
    rw [Real.rpow_def_of_pos hH0, ← Real.exp_nat_mul, Real.exp_le_exp]
    calc
      _ ≤ Real.log H * |Q + P| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (Real.log_nonneg (one_le_two.trans hH))
      _ ≤ (|B| * n) * |Q + P| := mul_le_mul_of_nonneg_right
        (hlog.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg n))) (abs_nonneg _)
      _ = _ := by ring
  have hfactor : C / c * H ^ (Q + P) ≤ W ^ n := by
    have hKn : K ≤ K ^ n := by simpa only [pow_one] using pow_le_pow_right₀ hK hn
    unfold W
    rw [mul_pow]
    exact mul_le_mul ((le_max_right _ _).trans hKn) hscale (by positivity)
      (pow_nonneg (zero_le_one.trans hK) _)
  calc
    b ≤ C * H ^ Q * a := hb
    _ = (C / c * c) * (H ^ (Q + P) * H ^ (-P)) * a := by
      rw [div_mul_cancel₀ _ hc.ne', ← Real.rpow_add hH0, add_neg_cancel_right]
    _ = (C / c * H ^ (Q + P)) * (c * H ^ (-P) * a) := by ring
    _ ≤ W ^ n * S := mul_le_mul hfactor hfloor (by positivity) (pow_nonneg (zero_le_one.trans hW) _)

/-- After discarding at most half the bands, squaring the uniform base
absorbs the loss for every admissible offset `d`. -/
theorem exists_pow_sub_mul_of_mass_floor {c : ℝ} (hc : 0 < c) (C P Q B : ℝ) :
    ∃ W : ℝ, 1 ≤ W ∧ ∀ {n d : ℕ} {H a b S : ℝ},
      1 ≤ n → 2 * d ≤ n → 2 ≤ H → Real.log H ≤ B * n → 0 ≤ a →
      c * H ^ (-P) * a ≤ S → b ≤ C * H ^ Q * a → b ≤ W ^ (n - d) * S := by
  obtain ⟨W, hW, hbound⟩ := exists_pow_mul_of_mass_floor hc C P Q B
  refine ⟨W ^ 2, one_le_pow₀ hW, ?_⟩
  intro n d H a b S hn hd hH hlog ha hfloor hb
  have hS : 0 ≤ S := (mul_nonneg (mul_nonneg hc.le
    (Real.rpow_nonneg (zero_le_two.trans hH) _)) ha).trans hfloor
  rw [← pow_mul]
  exact (hbound hn hH hlog ha hfloor hb).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hW (by omega)) hS)

end IsingOrderedGap.AppAB4
