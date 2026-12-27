-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B4Components

@[expose] public section

open scoped Classical

namespace IsingOrderedGap.AppAB4

-- Adapted from the internal proof of `exists_regular_band_radii` in
-- AppA_JoiningTools.lean (Dave Goel, 2026, Apache License 2.0).

/-- Choose regular bands in a geometric progression of ratio `2 ^ 18`.
The threshold for `H` absorbs any prescribed clearance factor `M`. -/
lemma exists_regular_band_radii_progression (M : ℕ)
    {ε D_star : ℝ} {n_min m_min : ℕ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 10) (hD1 : 1 ≤ D_star)
    (_hn_min : 1 ≤ n_min) (hm_min : 1 ≤ m_min) :
    let c_n : ℝ := (8 * Real.log ((2 ^ 18 : ℕ) : ℝ))⁻¹
    0 < c_n ∧
    ∃ H₀_band : ℝ, 2 ≤ H₀_band ∧
      ∀ (H : ℝ) (r : ℕ),
        H₀_band ≤ H → H ^ (D_star + 1) ≤ (r : ℝ) →
        ∃ I_bands : Finset ℕ,
          n_min ≤ I_bands.card ∧
          c_n * ε * Real.log H ≤ (I_bands.card : ℝ) ∧
          (∀ m ∈ I_bands, m_min ≤ m ∧ 200 * m ≤ r) ∧
          (∀ m₁ ∈ I_bands, ∀ m₂ ∈ I_bands, m₁ < m₂ → 2 ^ 18 * m₁ ≤ m₂) ∧
          (∀ m ∈ I_bands,
            ⌊(r : ℝ) * H ^ (-D_star)⌋₊ + 1 ≤ m ∧
            ⌊(r : ℝ) * H ^ (-ε)⌋₊ ≤ m ∧
            (r : ℝ) / (m : ℝ) ≤ 2 * H) ∧
          (∃ m₀ ≥ m_min,
            I_bands = (Finset.range I_bands.card).image (fun i => (2 ^ 18) ^ i * m₀)) ∧
          (∀ m ∈ I_bands, M * m ≤ r) := by
  intro c_n
  let B₀ : ℕ := 2 ^ 18
  have hB₀_gt1 : (1 : ℝ) < (B₀ : ℝ) := by dsimp [B₀]; norm_num
  have hlogB₀ : 0 < Real.log (B₀ : ℝ) := Real.log_pos hB₀_gt1
  have hcn_pos : 0 < c_n := by dsimp [c_n, B₀]; positivity
  refine ⟨hcn_pos, ?_⟩
  let K : ℕ := max 200 M
  let H₀_band : ℝ :=
    max 16 (max (m_min : ℝ)
      (max ((K : ℝ) ^ (2 / ε))
        (Real.exp ((4 * Real.log (B₀ : ℝ) / ε) * max 2 (n_min : ℝ)))))
  refine ⟨H₀_band, le_trans (by norm_num : (2 : ℝ) ≤ 16) (le_max_left 16 _), ?_⟩
  intro H r hH hr_pow
  have hH16 : 16 ≤ H := (le_max_left 16 _).trans hH
  have hH2 : 2 ≤ H := by linarith
  have hH_pos : 0 < H := by linarith
  have hH1 : 1 ≤ H := by linarith
  have hH_mmin : (m_min : ℝ) ≤ H :=
    (le_max_left _ _).trans ((le_max_right 16 _).trans hH)
  have hH_K : (K : ℝ) ^ (2 / ε) ≤ H :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right 16 _).trans hH))
  have hH_exp : Real.exp ((4 * Real.log (B₀ : ℝ) / ε) * max 2 (n_min : ℝ)) ≤ H :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right 16 _).trans hH))
  let m₀ : ℕ := ⌊(r : ℝ) * H ^ (-(3 * ε / 4))⌋₊
  let X_n : ℝ := (ε / (4 * Real.log (B₀ : ℝ))) * Real.log H
  let n_bands : ℕ := ⌊X_n⌋₊
  let I_bands : Finset ℕ := (Finset.range n_bands).image (fun k => B₀ ^ k * m₀)
  -- Lower bounds on `(r : ℝ) * H ^ (-(3 * ε / 4))` and `m₀`
  have hrH_ge_H : H ≤ (r : ℝ) * H ^ (-(3 * ε / 4)) := by
    calc H = H ^ (1 : ℝ) := (Real.rpow_one H).symm
      _ ≤ H ^ (D_star + 1 - 3 * ε / 4) :=
          Real.rpow_le_rpow_of_exponent_le hH1 (by linarith)
      _ = H ^ (D_star + 1) * H ^ (-(3 * ε / 4)) := by
          rw [← Real.rpow_add hH_pos, ← sub_eq_add_neg]
      _ ≤ (r : ℝ) * H ^ (-(3 * ε / 4)) :=
          mul_le_mul_of_nonneg_right hr_pow (Real.rpow_nonneg hH_pos.le _)
  have hm₀_ge_mmin : m_min ≤ m₀ := Nat.le_floor (hH_mmin.trans hrH_ge_H)
  have hm₀_pos : 0 < m₀ := hm_min.trans hm₀_ge_mmin
  -- Lower bounds on `X_n` and `n_bands`
  have hXn_ge : max 2 (n_min : ℝ) ≤ X_n := by
    have hlog := Real.log_le_log (Real.exp_pos _) hH_exp
    rw [Real.log_exp] at hlog
    have hpos_f : 0 < ε / (4 * Real.log (B₀ : ℝ)) := by positivity
    have hm := mul_le_mul_of_nonneg_left hlog hpos_f.le
    dsimp [X_n]
    have hcancel : (ε / (4 * Real.log (B₀ : ℝ))) *
        ((4 * Real.log (B₀ : ℝ) / ε) * max 2 (n_min : ℝ)) = max 2 (n_min : ℝ) := by
      field_simp [hε0.ne', hlogB₀.ne']
    linarith
  have hn_ge_nmin : n_min ≤ n_bands := Nat.le_floor ((le_max_right 2 _).trans hXn_ge)
  have hn_ge_log : c_n * ε * Real.log H ≤ (n_bands : ℝ) := by
    have h2_le_Xn : 2 ≤ X_n := (le_max_left 2 _).trans hXn_ge
    have hlt := Nat.sub_one_lt_floor X_n
    have hXn_eq : c_n * ε * Real.log H = X_n / 2 := by
      dsimp [c_n, X_n, B₀]; ring
    linarith
  -- Strict monotonicity of `k ↦ B₀ ^ k * m₀`
  have hstep_B₀ : ∀ {k₁ k₂ : ℕ}, k₁ < k₂ → B₀ * (B₀ ^ k₁ * m₀) ≤ B₀ ^ k₂ * m₀ := by
    intro k₁ k₂ hlt
    have hpow : B₀ ^ (k₁ + 1) ≤ B₀ ^ k₂ :=
      Nat.pow_le_pow_right (by dsimp [B₀]; positivity) hlt
    calc B₀ * (B₀ ^ k₁ * m₀) = B₀ ^ (k₁ + 1) * m₀ := by rw [pow_succ']; ring
      _ ≤ B₀ ^ k₂ * m₀ := Nat.mul_le_mul_right m₀ hpow
  have hstrict : StrictMono (fun k : ℕ => B₀ ^ k * m₀) := by
    intro k₁ k₂ hlt
    have h1 : B₀ ^ k₁ * m₀ < B₀ * (B₀ ^ k₁ * m₀) := by
      have hpos : 0 < B₀ ^ k₁ * m₀ := Nat.mul_pos (Nat.pow_pos (by dsimp [B₀]; positivity)) hm₀_pos
      have hB2 : 2 ≤ B₀ := by dsimp [B₀]; norm_num
      calc B₀ ^ k₁ * m₀ < 2 * (B₀ ^ k₁ * m₀) := by omega
        _ ≤ B₀ * (B₀ ^ k₁ * m₀) := Nat.mul_le_mul_right _ hB2
    exact lt_of_lt_of_le h1 (hstep_B₀ hlt)
  have hcard_I : I_bands.card = n_bands := by
    dsimp [I_bands]
    rw [Finset.card_image_of_injective _ hstrict.injective, Finset.card_range]
  -- The same bound supplies both the original clearance and the requested one.
  have hbounds : ∀ m ∈ I_bands, m_min ≤ m ∧ K * m ≤ r := by
    intro m hm
    obtain ⟨k, hk_rng, rfl⟩ := Finset.mem_image.mp hm
    have hk_lt : k < n_bands := Finset.mem_range.mp hk_rng
    have h1_le_pow : 1 ≤ B₀ ^ k := Nat.one_le_pow k B₀ (by dsimp [B₀]; positivity)
    refine ⟨hm₀_ge_mmin.trans (Nat.le_mul_of_pos_left m₀ h1_le_pow), ?_⟩
    have hk_le_Xn : (k : ℝ) ≤ X_n :=
      (Nat.cast_le.mpr hk_lt.le).trans (Nat.floor_le (le_trans zero_le_two ((le_max_left 2 _).trans hXn_ge)))
    have hB₀k_le : ((B₀ ^ k : ℕ) : ℝ) ≤ H ^ (ε / 4) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast,
        Real.rpow_def_of_pos (lt_trans zero_lt_one hB₀_gt1),
        Real.rpow_def_of_pos hH_pos]
      refine Real.exp_le_exp.mpr ?_
      have hm := mul_le_mul_of_nonneg_left hk_le_Xn hlogB₀.le
      dsimp [X_n] at hm
      have heq : Real.log (B₀ : ℝ) * ((ε / (4 * Real.log (B₀ : ℝ))) * Real.log H) =
          Real.log H * (ε / 4) := by
        field_simp [hlogB₀.ne']
      linarith
    have hK_le : (K : ℝ) ≤ H ^ (ε / 2) := by
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg K) _) hH_K
        (by positivity : 0 ≤ ε / 2)
      rw [← Real.rpow_mul (Nat.cast_nonneg K),
        div_mul_div_cancel₀ hε0.ne', show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one] at h1
      exact h1
    have hm₀_le : (m₀ : ℝ) ≤ (r : ℝ) * H ^ (-(3 * ε / 4)) :=
      Nat.floor_le (le_trans hH_pos.le hrH_ge_H)
    have hKm_real : ((K * (B₀ ^ k * m₀) : ℕ) : ℝ) ≤ (r : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_mul]
      calc (K : ℝ) * (((B₀ ^ k : ℕ) : ℝ) * (m₀ : ℝ))
          ≤ H ^ (ε / 2) * (H ^ (ε / 4) * ((r : ℝ) * H ^ (-(3 * ε / 4)))) :=
            mul_le_mul hK_le
              (mul_le_mul hB₀k_le hm₀_le (Nat.cast_nonneg _) (Real.rpow_nonneg hH_pos.le _))
              (by positivity) (Real.rpow_nonneg hH_pos.le _)
        _ = (r : ℝ) * (H ^ (ε / 2) * H ^ (ε / 4) * H ^ (-(3 * ε / 4))) := by ring
        _ = (r : ℝ) := by
            rw [← Real.rpow_add hH_pos, ← Real.rpow_add hH_pos,
              show ε / 2 + ε / 4 + -(3 * ε / 4) = 0 by ring, Real.rpow_zero, mul_one]
    exact Nat.cast_le.mp hKm_real
  refine ⟨I_bands, hcard_I ▸ hn_ge_nmin, hcard_I ▸ hn_ge_log, ?_, ?_, ?_,
    ⟨m₀, hm₀_ge_mmin, ?_⟩, ?_⟩
  · intro m hm
    obtain ⟨hmin, hKm⟩ := hbounds m hm
    exact ⟨hmin, (Nat.mul_le_mul_right m (le_max_left 200 M)).trans hKm⟩
  · -- `m₁ < m₂ → 2 ^ 18 * m₁ ≤ m₂`
    intro m₁ hm₁ m₂ hm₂ hlt
    obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp hm₁
    obtain ⟨k₂, _, rfl⟩ := Finset.mem_image.mp hm₂
    have hk_lt : k₁ < k₂ := by
      by_contra hge
      have hle : k₂ ≤ k₁ := Nat.le_of_not_lt hge
      have hm_le : B₀ ^ k₂ * m₀ ≤ B₀ ^ k₁ * m₀ := hstrict.monotone hle
      omega
    exact hstep_B₀ hk_lt
  · -- Near-mark separation & `(r : ℝ) / (m : ℝ) ≤ 2 * H`
    intro m hm
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hm
    have hm₀_le_m : m₀ ≤ B₀ ^ k * m₀ :=
      Nat.le_mul_of_pos_left m₀ (Nat.one_le_pow k B₀ (by dsimp [B₀]; positivity))
    have hs1_le_m₀ : ⌊(r : ℝ) * H ^ (-D_star)⌋₊ + 1 ≤ m₀ := by
      have hrHD_ge : H ≤ (r : ℝ) * H ^ (-D_star) := by
        calc H = H ^ (1 : ℝ) := (Real.rpow_one H).symm
          _ = H ^ (D_star + 1) * H ^ (-D_star) := by
              rw [← Real.rpow_add hH_pos]; congr 1; ring
          _ ≤ (r : ℝ) * H ^ (-D_star) :=
              mul_le_mul_of_nonneg_right hr_pow (Real.rpow_nonneg hH_pos.le _)
      have h4_le : (4 : ℝ) ≤ H ^ (D_star - 3 * ε / 4) := by
        calc (4 : ℝ) = √((4 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)).symm
          _ = √16 := by norm_num
          _ ≤ √H := Real.sqrt_le_sqrt hH16
          _ = H ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow H
          _ ≤ H ^ (D_star - 3 * ε / 4) :=
              Real.rpow_le_rpow_of_exponent_le hH1 (by linarith)
      have hfl_le : (⌊(r : ℝ) * H ^ (-D_star)⌋₊ : ℝ) ≤ (r : ℝ) * H ^ (-D_star) :=
        Nat.floor_le (le_trans hH_pos.le hrHD_ge)
      refine Nat.le_floor ?_
      push_cast
      calc (⌊(r : ℝ) * H ^ (-D_star)⌋₊ : ℝ) + 1
          ≤ (r : ℝ) * H ^ (-D_star) + 1 := by linarith
        _ ≤ 4 * ((r : ℝ) * H ^ (-D_star)) := by linarith [hH16.trans hrHD_ge]
        _ ≤ H ^ (D_star - 3 * ε / 4) * ((r : ℝ) * H ^ (-D_star)) :=
            mul_le_mul_of_nonneg_right h4_le (le_trans hH_pos.le hrHD_ge)
        _ = (r : ℝ) * (H ^ (D_star - 3 * ε / 4) * H ^ (-D_star)) := by ring
        _ = (r : ℝ) * H ^ (-(3 * ε / 4)) := by
            rw [← Real.rpow_add hH_pos, show (D_star - 3 * ε / 4) + -D_star = -(3 * ε / 4) by ring]
    have hϱ_le_m₀ : ⌊(r : ℝ) * H ^ (-ε)⌋₊ ≤ m₀ :=
      Nat.floor_mono (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hH1 (by linarith)) (Nat.cast_nonneg r))
    refine ⟨hs1_le_m₀.trans hm₀_le_m, hϱ_le_m₀.trans hm₀_le_m, ?_⟩
    have hm_pos : (0 : ℝ) < ((B₀ ^ k * m₀ : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le hm₀_pos hm₀_le_m)
    rw [div_le_iff₀ hm_pos]
    have hm₀_lb : (1 / 2 : ℝ) * ((r : ℝ) * H ^ (-(3 * ε / 4))) ≤ (m₀ : ℝ) := by
      have hlt := Nat.sub_one_lt_floor ((r : ℝ) * H ^ (-(3 * ε / 4)))
      have hge2 : (2 : ℝ) ≤ (r : ℝ) * H ^ (-(3 * ε / 4)) := hH2.trans hrH_ge_H
      linarith
    have hH_inv_le : H⁻¹ ≤ H ^ (-(3 * ε / 4)) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hH1 (by linarith)
    calc (r : ℝ) = (2 * H) * ((1 / 2 : ℝ) * ((r : ℝ) * H⁻¹)) := by
          field_simp [hH_pos.ne']
      _ ≤ (2 * H) * ((1 / 2 : ℝ) * ((r : ℝ) * H ^ (-(3 * ε / 4)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hH_inv_le (Nat.cast_nonneg r)) (by positivity))
            (by positivity)
      _ ≤ (2 * H) * (m₀ : ℝ) := mul_le_mul_of_nonneg_left hm₀_lb (by positivity)
      _ ≤ (2 * H) * ((B₀ ^ k * m₀ : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm₀_le_m) (by positivity)
  · rw [hcard_I]
  · intro m hm
    exact (Nat.mul_le_mul_right m (le_max_right 200 M)).trans (hbounds m hm).2

end IsingOrderedGap.AppAB4
