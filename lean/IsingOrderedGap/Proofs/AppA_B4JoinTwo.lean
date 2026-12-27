-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

-- The original A.2 proof from AppA_Full retains its Apache License 2.0 grant.
public import IsingOrderedGap.Proofs.AppA_B4Components
public import IsingOrderedGap.Proofs.AppA_B4Goal
public import IsingOrderedGap.Proofs.AppA_B4SmallNu
public import IsingOrderedGap.Proofs.AppA_B4Progression
public import IsingOrderedGap.Proofs.AppA_B4Floors

public import IsingOrderedGap.Proofs.AppA_JoiningTools
import all IsingOrderedGap.Proofs.AppA_Identities
import all IsingOrderedGap.Proofs.AppA_LossMatrix
import all IsingOrderedGap.Proofs.AppA_Comparison
import all IsingOrderedGap.Proofs.AppA_JoiningTools

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators ENNReal
open scoped Classical

namespace IsingOrderedGap.AppAFull

set_option maxHeartbeats 4000000 in
/-- **Theorem A.2 (`join:two`, version 3 TeX lines 526–535):**
Deduction of `ThmA2JoinTwo δ` combining `cov_spin_pair_eq_two_p_one_sub_p_delta`,
`expect_abs_spin_pair_sub_expect_eq`, `AppAB4.lem_A_3_band_cut_small_nu`, `lem_A_5_short_arm_for_nu`,
`lem_A_6_crossing_for_nu`, `lem_A_7_join_bond_adjacent`,
`AppA1JoiningCore.{thm_A_1_band_variation, thm_A_1_2_excluded_arms}`,
`AppAB4.Joining`, and
`AppA1Local261GSteps.thm_A_2_step3_two_ghosts_exact_p` with the exact factor `p * (1 - p)`. -/
theorem thm_A_2_join_two_of_joining {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ)
    (hPrior : AppAPriorPaperCitations Δ E δ)
    (hJoining : AppAB4.Joining δ) :
    ThmA2JoinTwo δ := by
  let pMinus : ℝ := (1 + 2 * Δ) / 2
  let pPlus : ℝ := (2 * Δ + 3 / 2) / 2
  have hpM1 : 1 < pMinus := by dsimp [pMinus]; linarith [h.critical.delta_gt]
  have hpM2 : pMinus < 2 * Δ := by dsimp [pMinus]; linarith [h.critical.delta_gt]
  have hpP1 : 2 * Δ < pPlus := by dsimp [pPlus]; linarith [h.critical.delta_lt]
  have hpP2 : pPlus < 3 / 2 := by dsimp [pPlus]; linarith [h.critical.delta_lt]
  obtain ⟨c_A, C_A, hc_A, hC_A, _, hA_ratio⟩ :=
    h.critical.critical_pair_bounds pMinus pPlus hpM1 hpM2 hpP1 hpP2
  obtain ⟨c_d, _, hc_d, _, hd_ratio⟩ := h.critical.bondNorm_ratio 1 zero_lt_one
  obtain ⟨νmax, cstar_tube, hνmax, hc_tube, hTube_all⟩ := hJoining
  obtain ⟨cstar_3, P', C_band, _, ν₀, hc_3, hP'1, hC_band, _, hν₀, hνmax', hev_3⟩ :=
    AppAB4.lem_A_3_band_cut_small_nu h hPrior νmax hνmax
  obtain ⟨cstar_5, C_tail, hc_5, hC_tail, hA5_gen⟩ := lem_A_5_short_arm_for_nu h hPrior hν₀
  obtain ⟨cstar_6, C_pairtail, hc_6, hC_pairtail, hA6_gen⟩ :=
    lem_A_6_crossing_for_nu h hPrior hν₀
  obtain ⟨cstar_7, ω, C_ope, c_b, c_I, C_X, C₂_min, r₀_7, ratio_min,
    hc_7, hω, hC_ope, hc_b, hc_I, hC_X, hC₂_60, hr₀_21, hrat_16, hev_7⟩ :=
    lem_A_7_join_bond_adjacent h hPrior
  obtain ⟨cstar_J1, C_J1, hc_J1, hC_J1, hev_J1⟩ := j1_j2_homogeneous_upper_bounds h
  have hTube_gen := hTube_all ν₀ hν₀ hνmax'
  let C₂ : ℕ := C₂_min
  have hC₂_pos : (0 : ℝ) < (C₂ : ℝ) := Nat.cast_pos.mpr (by omega)
  let cstar_all : ℝ :=
    min cstar_3 (min cstar_5 (min cstar_6 (min cstar_7 (min cstar_J1 cstar_tube))))
  have hcstar_all : 0 < cstar_all :=
    lt_min hc_3 (lt_min hc_5 (lt_min hc_6 (lt_min hc_7 (lt_min hc_J1 hc_tube))))
  let c₀ : ℝ := cstar_all / (C₂ : ℝ)
  refine ⟨c₀, C₂, div_pos hcstar_all hC₂_pos, by omega, ?_⟩
  intro ε P C₁ hε0 hε1 hP1 hC₁1
  let D_star : ℝ := (P + 1) / ω + 1
  have hD1 : 1 ≤ D_star := by
    dsimp [D_star]
    linarith [div_pos (by linarith : 0 < P + 1) hω]
  let C₅ : ℝ := D_star + 1
  let c_n : ℝ := (8 * Real.log ((2 ^ 18 : ℕ) : ℝ))⁻¹
  have hcn_pos : 0 < c_n := by
    have : (1 : ℝ) < ((2 ^ 18 : ℕ) : ℝ) := by norm_num
    have := Real.log_pos this
    dsimp [c_n]; positivity
  -- Inner family `I` excluded-arm & row-variation constants
  let c_I_pow : ℝ := (c_I / 2) * c_b * c_A * c_d * (2 : ℝ) ^ (-(E + 1))
  have hc_I_pow : 0 < c_I_pow := by dsimp [c_I_pow]; positivity
  let P_I : ℝ := D_star * (E + 1)
  have hPI_1 : 1 ≤ P_I := by
    dsimp [P_I]; nlinarith [h.critical.energy_gt]
  let C₁_I : ℝ := max 1 (D_star * pPlus)
  let C₃_I : ℝ := max 1 (max (C_J1 * C_A * (11 : ℝ) ^ pPlus) (C_J1 * c_A⁻¹))
  let C_dens_π : ℝ :=
    C_ope * (C_A / criticalA 1) + 26 * C_ope * C_J1 * C_A + C_J1 * c_A⁻¹
  let C_dens_ν : ℝ :=
    C_X * (C_A / criticalA 1) + 26 * C_X * C_J1 * C_A + C_J1 * c_A⁻¹
  let C_I_exc : ℝ :=
    max C₃_I (C₃_I * C_tail * √(C_dens_π * C_A * (2 : ℝ) ^ pPlus * C_dens_ν))
  have hCI_exc_pos : 0 < C_I_exc :=
    lt_of_lt_of_le zero_lt_one ((le_max_left 1 _).trans (le_max_left _ _))
  obtain ⟨P₁_I, L_I, H₀_I, hP₁_I_gt, hLI_1, hH₀_I2, hExc_I⟩ :=
    AppA1JoiningCore.thm_A_1_2_excluded_arms hε0 hPI_1 (le_max_left 1 _) hcn_pos
      (div_pos hCI_exc_pos hc_I_pow)
  let C₁_var : ℝ := max 1 (C_J1 * c_A⁻¹ * C_A * (2 : ℝ) ^ pPlus)
  let C₅_var : ℝ := max 1 c_A⁻¹
  obtain ⟨C_var_I, _, hVar_I⟩ :=
    AppA1JoiningCore.thm_A_1_band_variation (C₁ := C₁_var) (C₂ := pPlus) (C₃ := C₃_I)
      (C₄ := C_band) (C₅ := C₅_var) (P₁ := P₁_I) (P' := P')
      (le_max_left 1 _) (by linarith) (le_max_left 1 _) hC_band (le_max_left 1 _)
      (by linarith) (zero_le_one.trans hP'1)
  -- Outer family `O` excluded-arm & row-variation constants (two-ghost exact `p * (1 - p)`)
  let C_O_exc : ℝ := C_J1 * C_pairtail * √C_J1
  have hCO_exc_pos : 0 < C_O_exc := by
    have h1 : 0 < C_J1 := lt_of_lt_of_le zero_lt_one hC_J1
    have h2 : 0 < C_pairtail := lt_of_lt_of_le zero_lt_one hC_pairtail
    dsimp [C_O_exc]; positivity
  obtain ⟨P₁_O, L_O, H₀_O, hP₁_O_gt, hLO_1, hH₀_O2, hExc_O⟩ :=
    AppA1JoiningCore.thm_A_1_2_excluded_arms hε0 hP1 hC₁1 hcn_pos hCO_exc_pos
  obtain ⟨C_var_O, _, hVar_O⟩ :=
    AppA1JoiningCore.thm_A_1_band_variation (C₁ := C₁_var) (C₂ := pPlus) (C₃ := C_J1)
      (C₄ := C_band) (C₅ := C₅_var) (P₁ := P₁_O) (P' := P')
      (le_max_left 1 _) (by linarith) hC_J1 hC_band (le_max_left 1 _)
      (by linarith) (zero_le_one.trans hP'1)
  let L_tot : ℝ := max L_I L_O
  have hL_tot1 : 1 ≤ L_tot := hLI_1.trans (le_max_left _ _)
  obtain ⟨C_L5, hCL5_1, hev_5⟩ := hA5_gen L_tot hL_tot1
  obtain ⟨C_L6, hCL6_1, hev_6⟩ := hA6_gen L_tot hL_tot1
  let C_L : ℝ := max C_L5 C_L6
  have hCL1 : 1 ≤ C_L := hCL5_1.trans (le_max_left _ _)
  let C_var : ℝ := max 1 (max C_var_I C_var_O)
  have hC_var1 : 1 ≤ C_var := le_max_left 1 _
  obtain ⟨c_J, n_min, m_min, M, hc_J, hn_min, hm_min, hev_tube⟩ :=
    hTube_gen C_L C_var hCL1 hC_var1 ε D_star hε0 hε1 hD1
      c_I_pow P_I P C₁ C_J1 C_pairtail hc_I_pow hC_J1 hC_pairtail
  obtain ⟨_, H₀_band, hH₀_band2, hBands_gen⟩ :=
    AppAB4.exists_regular_band_radii_progression M hε0 hε1 hD1 hn_min hm_min
  let C_out : ℝ := 2 / (c_J * (c_I / 2))
  let H₀ : ℝ :=
    max H₀_band (max H₀_I (max H₀_O (max ratio_min
      (max (r₀_7 : ℝ) (4 * C_ope / (c_J * (c_I / 2)))))))
  refine ⟨C_out, C₅, H₀, by dsimp [C_out]; positivity, by dsimp [C₅]; linarith,
    hH₀_band2.trans (le_max_left _ _), ?_⟩
  filter_upwards [hev_3, hev_5, hev_6, hev_7, hev_J1, hev_tube] with
    β h3β h5β h6β h7β hJ1β htubeβ
  classical
  intro N V _ _ F ι z z' vz vz' r H hH_H0 hr_pow hr_c0 hadj hHom hιz hιz'
    ϱ η hη_nn _ hη_sum η₁ η₂ hη₁_Gc hη₂_Gc s_v g_v hsg_out hp0 hp1 Δ_F X_η
  let Q_ϱ : Finset Site := closedCube z ϱ
  let B_e : (V → Bool) → ℝ := fun σ => spin (σ vz) * spin (σ vz')
  let p : ℝ := signMatchProb F s_v g_v
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  obtain ⟨rc⟩ := h.appA1.exists_rc_model F
  have hH2 : 2 ≤ H := (hH₀_band2.trans (le_max_left _ _)).trans hH_H0
  have hH1 : 1 ≤ H := by linarith
  have hH_pos : 0 < H := by linarith
  have hC2r_all : ((C₂ * r : ℕ) : ℝ) ≤ cstar_all * (N : ℝ) := by
    rw [Nat.cast_mul]
    have hm := mul_le_mul_of_nonneg_left hr_c0 hC₂_pos.le
    dsimp [c₀] at hm
    rwa [← mul_assoc, mul_div_cancel₀ _ hC₂_pos.ne'] at hm
  have hC2r_3 : ((C₂ * r : ℕ) : ℝ) ≤ cstar_3 * (N : ℝ) :=
    hC2r_all.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg N))
  have hC2r_5 : ((C₂ * r : ℕ) : ℝ) ≤ cstar_5 * (N : ℝ) :=
    hC2r_all.trans (mul_le_mul_of_nonneg_right
      ((min_le_right _ _).trans (min_le_left _ _)) (Nat.cast_nonneg N))
  have hC2r_6 : ((C₂ * r : ℕ) : ℝ) ≤ cstar_6 * (N : ℝ) :=
    hC2r_all.trans (mul_le_mul_of_nonneg_right
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) (Nat.cast_nonneg N))
  have hC2r_7 : ((C₂ * r : ℕ) : ℝ) ≤ cstar_7 * (N : ℝ) :=
    hC2r_all.trans (mul_le_mul_of_nonneg_right
      ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))))
      (Nat.cast_nonneg N))
  have hC2r_J1 : ((C₂ * r : ℕ) : ℝ) ≤ cstar_J1 * (N : ℝ) :=
    hC2r_all.trans (mul_le_mul_of_nonneg_right
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))))
      (Nat.cast_nonneg N))
  have hC2r_tube : ((C₂ * r : ℕ) : ℝ) ≤ cstar_tube * (N : ℝ) :=
    hC2r_all.trans (mul_le_mul_of_nonneg_right
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _)))))
      (Nat.cast_nonneg N))
  obtain ⟨I_bands, hn_min_I, hn_log_I, hI_bounds, hI_sep, hI_near,
    hI_progression, hI_clearance⟩ :=
    hBands_gen H r ((le_max_left _ _).trans hH_H0) hr_pow
  have hr_r0 : r₀_7 ≤ r := by
    have hr0_H : (r₀_7 : ℝ) ≤ H :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans hH_H0))))
    have hH_HC5 : H ≤ H ^ C₅ := by
      calc H = H ^ (1 : ℝ) := (Real.rpow_one H).symm
        _ ≤ H ^ C₅ := Real.rpow_le_rpow_of_exponent_le hH1 (by dsimp [C₅]; linarith)
    exact Nat.cast_le.mp (hr0_H.trans (hH_HC5.trans hr_pow))
  have hr20 : 20 ≤ r := by omega
  have hr2 : 2 ≤ r := by omega
  have hr1 : 1 ≤ r := by omega
  have h60r : 60 * r ≤ C₂ * r := Nat.mul_le_mul_right r hC₂_60
  let s : ℕ := ⌊(r : ℝ) * H ^ (-D_star)⌋₊
  have hrHD_ge_H : H ≤ (r : ℝ) * H ^ (-D_star) := by
    calc H = H ^ (1 : ℝ) := (Real.rpow_one H).symm
      _ = H ^ C₅ * H ^ (-D_star) := by
          dsimp [C₅]; rw [← Real.rpow_add hH_pos]; congr 1; ring
      _ ≤ (r : ℝ) * H ^ (-D_star) :=
          mul_le_mul_of_nonneg_right hr_pow (Real.rpow_nonneg hH_pos.le _)
  have hs1 : 1 ≤ s := by
    have hs2 : 2 ≤ s := Nat.le_floor (by exact_mod_cast hH2.trans hrHD_ge_H)
    omega
  have hs_le_rHD : (s : ℝ) ≤ (r : ℝ) * H ^ (-D_star) :=
    Nat.floor_le (le_trans hH_pos.le hrHD_ge_H)
  have hsr_ub : (s : ℝ) / (r : ℝ) ≤ H ^ (-D_star) :=
    (div_le_iff₀ (Nat.cast_pos.mpr (by omega))).mpr (by linarith)
  have hrs_ub : (r : ℝ) / (s : ℝ) ≤ 2 * H ^ D_star := by
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
    have hs_lb : (1 / 2 : ℝ) * ((r : ℝ) * H ^ (-D_star)) ≤ (s : ℝ) := by
      have hlt := Nat.sub_one_lt_floor ((r : ℝ) * H ^ (-D_star))
      have hge2 : (2 : ℝ) ≤ (r : ℝ) * H ^ (-D_star) := hH2.trans hrHD_ge_H
      linarith
    rw [div_le_iff₀ hs_pos]
    calc (r : ℝ) = (2 * H ^ D_star) * ((1 / 2 : ℝ) * ((r : ℝ) * H ^ (-D_star))) := by
          have : H ^ D_star * H ^ (-D_star) = 1 := by
            rw [← Real.rpow_add hH_pos, add_neg_cancel, Real.rpow_zero]
          calc (r : ℝ) = (r : ℝ) * (H ^ D_star * H ^ (-D_star)) := by rw [this, mul_one]
            _ = (2 * H ^ D_star) * ((1 / 2 : ℝ) * ((r : ℝ) * H ^ (-D_star))) := by ring
      _ ≤ (2 * H ^ D_star) * (s : ℝ) := mul_le_mul_of_nonneg_left hs_lb (by positivity)
  have hrat_H : ratio_min ≤ H :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans hH_H0)))
  have hsmin : ⌊ratio_min⌋₊ ≤ s := Nat.floor_mono (hrat_H.trans hrHD_ge_H)
  have hrat_sr : ratio_min * (s : ℝ) ≤ (r : ℝ) := by
    have hHD_le : H ^ (-D_star) ≤ H⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hH1 (by linarith)
    calc ratio_min * (s : ℝ) ≤ ratio_min * ((r : ℝ) * H ^ (-D_star)) :=
          mul_le_mul_of_nonneg_left hs_le_rHD (by linarith)
      _ ≤ H * ((r : ℝ) * H⁻¹) :=
          mul_le_mul hrat_H (mul_le_mul_of_nonneg_left hHD_le (Nat.cast_nonneg r))
            (by positivity) hH_pos.le
      _ = (r : ℝ) := by field_simp [hH_pos.ne']
  have hAr_pos := h.critical.criticalA_pos r
  have hdr_pos := h.critical.bondNorm_pos (r : ℝ) (by exact_mod_cast hr1)
  -- Check `0 ≤ Δ_F B_e` for the trivial branch
  have hdelta_Be_nn : 0 ≤ Δ_F B_e := by
    have hcov_eq := cov_spin_pair_eq_two_p_one_sub_p_delta F s_v g_v B_e hp0 hp1
    dsimp only at hcov_eq
    have hcov_nn : 0 ≤ F.cov (fun σ => spin (σ s_v) * spin (σ g_v)) B_e :=
      finiteGraph_cov_pair_nonneg rc s_v g_v vz vz'
    rw [hcov_eq] at hcov_nn
    exact nonneg_of_mul_nonneg_right hcov_nn (mul_pos (mul_pos zero_lt_two hp0) h1p)
  by_cases htriv : Δ_F X_η ≤ H ^ (-P) * criticalA r
  · have hterm_nn : 0 ≤ C_out * (criticalA r / bondNorm (r : ℝ)) * Δ_F B_e :=
      mul_nonneg (mul_nonneg (by dsimp [C_out]; positivity) (div_nonneg hAr_pos.le hdr_pos.le))
        hdelta_Be_nn
    linarith
  push Not at htriv
  -- Canonical vertex embedding `vxOf : Site → V` on `closedCube z (C₂ * r)`
  let vxOf (x : Site) : V :=
    match ι x with
    | some v => v
    | none => vz
  have hι_vx : ∀ x ∈ closedCube z (C₂ * r), ι x = some (vxOf x) := by
    intro x hx
    dsimp [vxOf]
    cases hEq : ι x with
    | none =>
      exfalso
      have hs := hHom.emb_some x hx
      rw [hEq] at hs
      exact Bool.false_ne_true hs
    | some v => rfl
  have hI_ne : I_bands.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le hn_min hn_min_I)
  have ⟨m_any, hm_any⟩ := hI_ne
  have hϱ_le_r200 : ϱ ≤ r / 200 := by
    have h1 := (hI_near m_any hm_any).2.1
    have h2 := (hI_bounds m_any hm_any).2
    omega
  have hQϱ_C2r : Q_ϱ ⊆ closedCube z (C₂ * r) :=
    AppA1Local261GProof.closedCube_mono z (by omega)
  let η_F (u w : V) : ℝ :=
    ∑ x ∈ Q_ϱ, ∑ y ∈ Q_ϱ, if ι x = some u ∧ ι y = some w then η x y else 0
  have hηF_nn : ∀ u w, 0 ≤ η_F u w := fun u w =>
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => by
      split_ifs; exact hη_nn x y; exact le_rfl
  have hηF_supp : ∀ u w, η_F u w ≠ 0 →
      (∃ x ∈ Q_ϱ, ι x = some u) ∧ (∃ y ∈ Q_ϱ, ι y = some w) := by
    intro u w hne
    by_contra hnot
    apply hne
    dsimp [η_F]
    refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_
    split_ifs with hxy
    · exfalso; exact hnot ⟨⟨x, hx, hxy.1⟩, ⟨y, hy, hxy.2⟩⟩
    · rfl
  have hXη_eq : X_η = fun σ : V → Bool =>
      ∑ u : V, ∑ w : V, η_F u w * (spin (σ u) * spin (σ w)) := by
    funext σ
    have hpt : ∀ x ∈ Q_ϱ, ∀ y ∈ Q_ϱ,
        η x y * (match ι x, ι y with
          | some vx, some vy => spin (σ vx) * spin (σ vy)
          | _, _ => 0) =
        ∑ u : V, ∑ w : V,
          (if ι x = some u ∧ ι y = some w then η x y else 0) * (spin (σ u) * spin (σ w)) := by
      intro x hx y hy
      have hιx := hι_vx x (hQϱ_C2r hx)
      have hιy := hι_vx y (hQϱ_C2r hy)
      rw [Finset.sum_eq_single (vxOf x)
        (fun u _ hu => Finset.sum_eq_zero fun w _ => by
          have hne : ι x ≠ some u := fun hEq => hu (Option.some.inj (hEq.symm.trans hιx))
          simp [hne])
        (fun h0 => absurd (Finset.mem_univ _) h0)]
      rw [Finset.sum_eq_single (vxOf y)
        (fun w _ hw => by
          have hne : ι y ≠ some w := fun hEq => hw (Option.some.inj (hEq.symm.trans hιy))
          simp [hne])
        (fun h0 => absurd (Finset.mem_univ _) h0)]
      simp [hιx, hιy]
    change (∑ x ∈ Q_ϱ, ∑ y ∈ Q_ϱ,
        η x y * (match ι x, ι y with
          | some vx, some vy => spin (σ vx) * spin (σ vy)
          | _, _ => 0)) = _
    rw [Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => hpt x hx y hy]
    trans (∑ x ∈ Q_ϱ, ∑ u : V, ∑ y ∈ Q_ϱ, ∑ w : V,
      (if ι x = some u ∧ ι y = some w then η x y else 0) * (spin (σ u) * spin (σ w)))
    · exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      trans (∑ x ∈ Q_ϱ, ∑ w : V, ∑ y ∈ Q_ϱ,
        (if ι x = some u ∧ ι y = some w then η x y else 0) * (spin (σ u) * spin (σ w)))
      · exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => ?_
        dsimp [η_F]
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ => (Finset.sum_mul _ _ _).symm
  have hηF_marg1 : (fun u : V => ∑ w : V, η_F u w) = embeddedWeight ι Q_ϱ η₁ := by
    funext u
    dsimp [η_F, η₁, embeddedWeight, Q_ϱ]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    by_cases hιx : ι x = some u
    · rw [ite_eq_left hιx]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hιy := hι_vx y (hQϱ_C2r hy)
      rw [Finset.sum_eq_single (vxOf y)
        (fun w _ hw => by
          have hne : ι y ≠ some w := fun he => hw (Option.some.inj (he.symm.trans hιy))
          simp [hne])
        (fun h0 => absurd (Finset.mem_univ _) h0)]
      simp [hιx, hιy]
    · simp [hιx]
  have hηF_marg2 : (fun w : V => ∑ u : V, η_F u w) = embeddedWeight ι Q_ϱ η₂ := by
    funext w
    dsimp [η_F, η₂, embeddedWeight, Q_ϱ]
    rw [Finset.sum_comm]
    trans (∑ x ∈ closedCube z ϱ, ∑ y ∈ closedCube z ϱ, if ι y = some w then η x y else 0)
    · refine Finset.sum_congr rfl fun x hx => ?_
      have hιx := hι_vx x (hQϱ_C2r hx)
      rw [Finset.sum_eq_single (vxOf x)
        (fun u _ hu => Finset.sum_eq_zero fun y _ => by
          have hne : ι x ≠ some u := fun hEq => hu (Option.some.inj (hEq.symm.trans hιx))
          simp [hne])
        (fun h0 => absurd (Finset.mem_univ _) h0)]
      simp only [hιx, true_and]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hιy : ι y = some w <;> simp [hιy]
  -- Point-mass choice `(a₀, b₀) ∈ {(s_v, g_v), (g_v, s_v)}` so `O ≥ p * (1 - p) * Δ_F X_η`
  let δ_v (u : V) : V → ℝ := fun w => if w = u then 1 else 0
  have hlin_δ : ∀ u : V, linearSpin (δ_v u) = fun σ : V → Bool => spin (σ u) := by
    intro u; funext σ; unfold linearSpin
    rw [Finset.sum_eq_single u (fun w _ hw => by simp [δ_v, hw])
      (fun h0 => absurd (Finset.mem_univ _) h0)]
    simp [δ_v]
  let O_sg := ∑ u : V, ∑ w : V, ∑ a : V, ∑ b : V,
    η_F u w * δ_v s_v a * δ_v g_v b * rc.M w b u a
  let O_gs := ∑ u : V, ∑ w : V, ∑ a : V, ∑ b : V,
    η_F u w * δ_v g_v a * δ_v s_v b * rc.M w b u a
  have hcov_O : 2 * p * (1 - p) * Δ_F X_η = O_sg + O_gs := by
    have h1 := cov_spin_pair_eq_two_p_one_sub_p_delta F s_v g_v X_η hp0 hp1
    dsimp only at h1
    have h2 : F.cov (fun σ => spin (σ s_v) * spin (σ g_v)) X_η = O_sg + O_gs := by
      rw [show (fun σ : V → Bool => spin (σ s_v) * spin (σ g_v)) =
            (fun σ => linearSpin (δ_v s_v) σ * linearSpin (δ_v g_v) σ) by
            rw [hlin_δ, hlin_δ],
          hXη_eq]
      exact switching_cov_bilinear_ybxa rc η_F (δ_v s_v) (δ_v g_v)
    linarith
  let swap_O : Bool := decide (O_sg < O_gs)
  let a₀ : V := if swap_O then g_v else s_v
  let b₀ : V := if swap_O then s_v else g_v
  let α₁' : V → ℝ := δ_v a₀
  let α₂' : V → ℝ := δ_v b₀
  let O : ℝ := ∑ u : V, ∑ w : V, ∑ a : V, ∑ b : V, η_F u w * α₁' a * α₂' b * rc.M w b u a
  have hO_delta : p * (1 - p) * Δ_F X_η ≤ O := by
    have h2O : O_sg + O_gs ≤ 2 * O := by
      by_cases hlt : O_sg < O_gs
      · have hsw : swap_O = true := decide_eq_true hlt
        have hO_eq : O = O_gs := by dsimp [O, α₁', α₂', a₀, b₀]; simp [hsw]; rfl
        linarith
      · have hsw : swap_O = false := decide_eq_false hlt
        have hO_eq : O = O_sg := by dsimp [O, α₁', α₂', a₀, b₀]; simp [hsw]; rfl
        linarith [not_lt.mp hlt, hO_eq]
    linarith [hcov_O, h2O]
  have hO_lb : p * (1 - p) * (H ^ (-P) * criticalA r) < O :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_left htriv (mul_pos hp0 h1p)) hO_delta
  have hO_pos : 0 < O := lt_of_lt_of_le (by positivity) hO_lb.le
  have hp_ba : signMatchProb F b₀ a₀ = p := by
    dsimp [b₀, a₀, p]
    by_cases hsw : swap_O = true <;> simp only [hsw, ↓reduceIte]
    · unfold signMatchProb
      exact congrArg F.expect (funext fun σ => by
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases σ s_v <;> cases σ g_v <;> rfl)
  have hp_ab : signMatchProb F a₀ b₀ = p := by
    refine Eq.trans ?_ hp_ba
    unfold signMatchProb
    exact congrArg F.expect (funext fun σ => by cases σ a₀ <;> cases σ b₀ <;> rfl)
  have hba_out : ∀ q ∈ closedCube z (2 * r), ι q ≠ some b₀ ∧ ι q ≠ some a₀ := by
    intro q hq
    obtain ⟨h1, h2⟩ := hsg_out q hq
    dsimp [b₀, a₀]; cases swap_O
    · exact ⟨h2, h1⟩
    · exact ⟨h1, h2⟩
  have hS_prod_eq :
      (fun σ : V → Bool => linearSpin α₁' σ * linearSpin α₂' σ) =
      (fun σ => spin (σ s_v) * spin (σ g_v)) := by
    funext σ; dsimp [α₁', α₂', a₀, b₀]
    rw [hlin_δ, hlin_δ]
    cases swap_O <;> simp [mul_comm]
  -- Obtain near-`z` and scale-`r` averages from `lem_A_7_join_bond_adjacent`
  obtain ⟨S_π₁, S_π₂, S_ν₁, S_ν₂, π₁, π₂, ν₁, ν₂, b, c_star,
    hSπ₁_s, hSπ₂_s, hweights_nn, _, _, _, _,
    hπ₁_sum, hπ₂_sum, hν₁_sum, hν₂_sum, hπ_dens, hν_dens, hSν_range,
    hb_pos, hb_lo, p_cond, _, hp_sub, hOPE_cond, hCov_YX⟩ :=
    h7β F ι z z' vz vz' s r C₂ le_rfl hr_r0 hs1 hsmin hrat_sr hC2r_7 hadj hHom hιz hιz'
  let π₁_F := embeddedWeight ι S_π₁ π₁
  let π₂_F := embeddedWeight ι S_π₂ π₂
  let ν₁_F0 := embeddedWeight ι S_ν₁ ν₁
  let ν₂_F0 := embeddedWeight ι S_ν₂ ν₂
  have hXν_eq : ∀ (w₁ w₂ : V → ℝ),
      (fun σ : V → Bool => linearSpin w₁ σ * linearSpin w₂ σ) =
      (fun σ => ∑ u : V, ∑ w : V, (w₁ u * w₂ w) * (spin (σ u) * spin (σ w))) := by
    intro w₁ w₂; funext σ; unfold linearSpin; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ => by ring
  have hcov_symm : ∀ f g : (V → Bool) → ℝ, F.cov f g = F.cov g f := fun f g => by
    unfold FiniteGraph.cov gibbsCov
    rw [show (fun σ : V → Bool => f σ * g σ) = (fun σ => g σ * f σ) from funext fun _ => mul_comm _ _,
      mul_comm (gibbsMean _ _ f)]
  let I_12 := ∑ x : V, ∑ y : V, ∑ u : V, ∑ w : V, π₁_F x * π₂_F y * ν₁_F0 u * ν₂_F0 w * rc.M y w x u
  let I_21 := ∑ x : V, ∑ y : V, ∑ u : V, ∑ w : V, π₁_F x * π₂_F y * ν₂_F0 u * ν₁_F0 w * rc.M y w x u
  have hcov_I : F.cov (fun σ => linearSpin π₁_F σ * linearSpin π₂_F σ)
      (fun σ => linearSpin ν₁_F0 σ * linearSpin ν₂_F0 σ) = I_12 + I_21 := by
    rw [hcov_symm, hXν_eq π₁_F π₂_F, switching_cov_bilinear_ybxa rc (fun x y => π₁_F x * π₂_F y) ν₁_F0 ν₂_F0]
  let swap_I : Bool := decide (I_12 < I_21)
  let S_ν₁' : Finset Site := if swap_I then S_ν₂ else S_ν₁
  let S_ν₂' : Finset Site := if swap_I then S_ν₁ else S_ν₂
  let ν₁' : Site → ℝ := if swap_I then ν₂ else ν₁
  let ν₂' : Site → ℝ := if swap_I then ν₁ else ν₂
  let ν₁_F : V → ℝ := embeddedWeight ι S_ν₁' ν₁'
  let ν₂_F : V → ℝ := embeddedWeight ι S_ν₂' ν₂'
  let I : ℝ := ∑ x : V, ∑ y : V, ∑ u : V, ∑ w : V, π₁_F x * π₂_F y * ν₁_F u * ν₂_F w * rc.M y w x u
  have hI_lb : (c_I / 2) * b * bondNorm (r : ℝ) * criticalA r ≤ I := by
    have h12_21 : I_12 + I_21 ≤ 2 * I := by
      by_cases hlt : I_12 < I_21
      · have hsw : swap_I = true := decide_eq_true hlt
        have hI_eq : I = I_21 := by
          dsimp [I, ν₁_F, ν₂_F, S_ν₁', S_ν₂', ν₁', ν₂', ν₁_F0, ν₂_F0]; simp [hsw]; rfl
        linarith
      · have hsw : swap_I = false := decide_eq_false hlt
        have hI_eq : I = I_12 := by
          dsimp [I, ν₁_F, ν₂_F, S_ν₁', S_ν₂', ν₁', ν₂', ν₁_F0, ν₂_F0]; simp [hsw]; rfl
        linarith [not_lt.mp hlt, hI_eq]
    linarith [hCov_YX, hcov_I, h12_21]
  have hI_pos : 0 < I := lt_of_lt_of_le (by positivity) hI_lb
  -- Extract `(J1)–(J2)`, band-cut, `lem_A_5`, and `lem_A_6` at `β`
  obtain ⟨hJ1_A, hJ1_Gc, hJ2_sub⟩ := hJ1β F ι z C₂ r hC₂_60 hr2 hC2r_J1 hHom
  have hBandCut := (h3β F ι z C₂ r hC₂_60 hr1 hC2r_3 hHom).2
  have hI_range_5 : ∀ m ∈ I_bands, 1 ≤ m ∧ 8 * m ≤ r / 20 := fun m hm => by
    obtain ⟨hm_lo, hm_hi⟩ := hI_bounds m hm
    exact ⟨hm_min.trans hm_lo, by omega⟩
  obtain ⟨_, hA5_part2_raw⟩ :=
    h5β F rc ι z C₂ r I_bands hC₂_60 hr20 hC2r_5 hHom hI_range_5 hI_sep
  have hA5_part2 : ∀ (π ν : V → ℝ),
      (∀ v, 0 ≤ π v ∧ 0 ≤ ν v) →
      (∑ D : Finset V,
        if C_L * (I_bands.card : ℝ) < ∑ m ∈ I_bands, bandLoss F (F.deleteVertices D) ι z m ν₀
        then compWeightMeasure rc π ν D else 0) ≤
        C_tail * Real.exp (-(L_tot * (I_bands.card : ℝ))) *
          √(F.pairMeasure π π * F.pairMeasure ν ν) := by
    intro π ν hπν
    refine (Finset.sum_le_sum fun D _ => ?_).trans (hA5_part2_raw π ν hπν)
    by_cases hH : C_L * (I_bands.card : ℝ) < ∑ m ∈ I_bands, bandLoss F (F.deleteVertices D) ι z m ν₀
    · have hH5 : C_L5 * (I_bands.card : ℝ) < ∑ m ∈ I_bands, bandLoss F (F.deleteVertices D) ι z m ν₀ :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left C_L5 C_L6) (Nat.cast_nonneg _)) hH
      simp [hH, hH5]
    · simp only [hH, ↓reduceIte]
      split_ifs
      · exact Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun w _ =>
          mul_nonneg (mul_nonneg (hπν u).1 (hπν w).2) (rc.compWeight_nonneg u w D)
      · exact le_rfl
  -- Step 1(a)-(b) for inner family `I` via `inner_family_good_I`
  have hGood_I :
      ∃ Good_I : V → V → V → V → Finset V → Bool,
        (∀ x y u w D, Good_I x y u w D = true →
          0 < (F.deleteVertices D).pair x u ∧
          ∑ m ∈ I_bands, bandLoss F (F.deleteVertices D) ι z m ν₀ ≤
            C_L * (I_bands.card : ℝ) ∧
          ∀ m ∈ I_bands,
            let J' := F.deleteVertices D
            let Vm := embeddedUniform ι (bandSet z m)
            let a_m := J'.pairMeasure (fun q => if q = x then 1 else 0) Vm
            let b_m := J'.pairMeasure (fun q => if q = u then 1 else 0) Vm
            0 < a_m ∧ 0 < b_m ∧
            |Real.log (a_m / criticalA r)| + |Real.log (b_m / criticalA r)| ≤
              C_var * (1 + Real.log H + Real.log (bandLoss F J' ι z m ν₀))) ∧
        (3 / 4 : ℝ) * I ≤
          ∑ x : V, ∑ y : V, ∑ u : V, ∑ w : V, ∑ D : Finset V,
            if Good_I x y u w D = true then
              π₁_F x * π₂_F y * ν₁_F u * ν₂_F w * rc.compWeight y w D * F.pairDeleted D x u
            else 0 := by
    refine inner_family_good_I h.critical hpM1 hpP1 hpP2 hc_A hC_A hc_d
      hP'1 hC_band hC_tail hC_J1 hC_ope hc_b hc_I hC_X hA_ratio
      (fun u r' hu1 hur' => (hd_ratio u r' hu1 hur').1)
      (le_max_left L_I L_O) ((le_max_left C_var_I C_var_O).trans (le_max_right 1 _))
      hVar_I F rc ι vxOf z C₂ s r H b I_bands S_π₁ S_π₂ S_ν₁' S_ν₂' π₁ π₂ ν₁' ν₂'
      hC₂_60 hs1 hr20 hH2 hrs_ub hι_vx hHom.emb_inj
      (fun m hm => ⟨hm_min.trans (hI_bounds m hm).1, (hI_bounds m hm).2⟩)
      (fun m hm => ⟨(hI_near m hm).1, (hI_near m hm).2.2⟩)
      hSπ₁_s hSπ₂_s
      (fun q => ⟨(hweights_nn q).1, (hweights_nn q).2.1,
        by dsimp [ν₁']; cases swap_I; exact (hweights_nn q).2.2.1; exact (hweights_nn q).2.2.2,
        by dsimp [ν₂']; cases swap_I; exact (hweights_nn q).2.2.2; exact (hweights_nn q).2.2.1⟩)
      hπ₁_sum hπ₂_sum
      (by dsimp [S_ν₁', ν₁']; cases swap_I; exact hν₁_sum; exact hν₂_sum)
      (by dsimp [S_ν₂', ν₂']; cases swap_I; exact hν₂_sum; exact hν₁_sum)
      (fun q => (hπ_dens q).2)
      (fun q => by dsimp [ν₂']; cases swap_I; exact (hν_dens q).2; exact (hν_dens q).1)
      (fun q hq => by
        dsimp [S_ν₁'] at hq
        by_cases hsw : swap_I = true <;> simp only [hsw, ↓reduceIte] at hq
        · exact hSν_range q (Finset.mem_union_right _ hq)
        · exact hSν_range q (Finset.mem_union_left _ hq))
      (fun q hq => by
        dsimp [S_ν₂'] at hq
        by_cases hsw : swap_I = true <;> simp only [hsw, ↓reduceIte] at hq
        · exact hSν_range q (Finset.mem_union_left _ hq)
        · exact hSν_range q (Finset.mem_union_right _ hq))
      hb_pos hb_lo hJ1_A
      (fun J m hJF hm1 hsub => (hBandCut J z m hJF hm1 hsub).1)
      hA5_part2
      (hExc_I H (I_bands.card : ℝ)
        ((le_max_left _ _).trans ((le_max_right _ _).trans hH_H0)) hn_log_I)
      hI_ne hI_lb
  -- Both orders of the two ghosts use the same support and pair comparison.
  have hmarg_supp (μ : Site → ℝ) (v : V) (hne : embeddedWeight ι Q_ϱ μ v ≠ 0) :
      ∃ q ∈ closedCube z (r / 20), ι q = some v := by
    have hex : ∃ q ∈ Q_ϱ, ι q = some v := by
      by_contra hno
      push Not at hno
      apply hne
      unfold embeddedWeight
      exact Finset.sum_eq_zero fun q hq => by simp [hno q hq]
    obtain ⟨q, hq, hιq⟩ := hex
    exact ⟨q, AppA1Local261GProof.closedCube_mono z (by omega) hq, hιq⟩
  have hmarg_pair (μ : Site → ℝ) (hμ : ∀ q, 0 ≤ μ q)
      (henergy : (∑ x ∈ Q_ϱ, ∑ y ∈ Q_ϱ, μ x * μ y * criticalPair x y) ≤
        H ^ C₁ * criticalA r) :
      F.pairMeasure (embeddedWeight ι Q_ϱ μ) (embeddedWeight ι Q_ϱ μ) ≤
        C_J1 * H ^ C₁ * criticalA r := by
    rw [(embeddedWeight_identities ι Q_ϱ vxOf (fun q hq => hι_vx q (hQϱ_C2r hq))).2.2 F μ μ]
    have hQϱ_20 : Q_ϱ ⊆ closedCube z (20 * r) :=
      AppA1Local261GProof.closedCube_mono z (by omega)
    calc ∑ qx ∈ Q_ϱ, ∑ qy ∈ Q_ϱ, μ qx * μ qy * F.pair (vxOf qx) (vxOf qy)
        ≤ ∑ qx ∈ Q_ϱ, ∑ qy ∈ Q_ϱ, μ qx * μ qy * (C_J1 * criticalPair qx qy) := by
          refine Finset.sum_le_sum fun qx hqx => Finset.sum_le_sum fun qy hqy => ?_
          have h1 := hJ1_Gc qx (hQϱ_20 hqx) qy (hQϱ_20 hqy) (vxOf qx) (vxOf qy)
            (hι_vx qx (hQϱ_C2r hqx)) (hι_vx qy (hQϱ_C2r hqy))
          rw [← (criticalPair_eq_sub h.critical qx qy).2] at h1
          exact mul_le_mul_of_nonneg_left h1 (mul_nonneg (hμ qx) (hμ qy))
      _ = C_J1 * (∑ qx ∈ Q_ϱ, ∑ qy ∈ Q_ϱ, μ qx * μ qy * criticalPair qx qy) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun qx _ => by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun qy _ => by ring
      _ ≤ C_J1 * (H ^ C₁ * criticalA r) :=
          mul_le_mul_of_nonneg_left henergy (zero_le_one.trans hC_J1)
      _ = C_J1 * H ^ C₁ * criticalA r := by ring
  -- Step 1(a)-(b) for outer family `O` (unit `U₁ := fun _ => √(criticalA r)`)
  let U₁ : V → ℝ := fun _ => √(criticalA r)
  let HighLoss (D : Finset V) : Prop :=
    C_L * (I_bands.card : ℝ) < ∑ m ∈ I_bands, bandLoss F (F.deleteVertices D) ι z m ν₀
  let Good_O (x y a b : V) (D : Finset V) : Bool :=
    decide (η_F x y ≠ 0 ∧ a = a₀ ∧ b = b₀ ∧
      H ^ (-P₁_O) * √(criticalA r) ≤ F.pairDeleted D x a₀ ∧
      ∑ m ∈ I_bands, bandLoss F (F.deleteVertices D) ι z m ν₀ ≤ C_L * (I_bands.card : ℝ))
  have hGood_O :
      ∃ Good_O : V → V → V → V → Finset V → Bool,
        (∀ x y a b D, Good_O x y a b D = true →
          0 < U₁ a ∧
          ∑ m ∈ I_bands, bandLoss F (F.deleteVertices D) ι z m ν₀ ≤
            C_L * (I_bands.card : ℝ) ∧
          ∀ m ∈ I_bands,
            let J' := F.deleteVertices D
            let Vm := embeddedUniform ι (bandSet z m)
            let a_m := J'.pairMeasure (fun q => if q = x then 1 else 0) Vm
            let b_m := J'.pairMeasure (fun q => if q = a then 1 else 0) Vm
            0 < a_m ∧ 0 < b_m ∧
            |Real.log (a_m / criticalA r)| + |Real.log (b_m / U₁ a)| ≤
              C_var * (1 + Real.log H + Real.log (bandLoss F J' ι z m ν₀))) ∧
        (3 / 4 : ℝ) * O ≤
          ∑ x : V, ∑ y : V, ∑ a : V, ∑ b : V, ∑ D : Finset V,
            if Good_O x y a b D = true then
              η_F x y * α₁' a * α₂' b * rc.compWeight y b D * F.pairDeleted D x a
            else 0 := by
    refine ⟨Good_O, ?_, ?_⟩
    · -- Properties of `Good_O x y a b D = true`
      intro x y a b D hgood
      have hg : η_F x y ≠ 0 ∧ a = a₀ ∧ b = b₀ ∧
          H ^ (-P₁_O) * √(criticalA r) ≤ F.pairDeleted D x a₀ ∧
          ∑ m ∈ I_bands, bandLoss F (F.deleteVertices D) ι z m ν₀ ≤ C_L * (I_bands.card : ℝ) := by
        simpa [Good_O] using hgood
      obtain ⟨hηxy, rfl, rfl, hpair_lb, hloss_le⟩ := hg
      have hU1_pos : 0 < U₁ a₀ := Real.sqrt_pos.mpr hAr_pos
      have hpd_pos : 0 < F.pairDeleted D x a₀ :=
        lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos hH_pos _) hU1_pos) hpair_lb
      rw [(pairDeleted_eq_of_pos F D hpd_pos).2.2] at hpair_lb
      refine ⟨hU1_pos, hloss_le, ?_⟩
      intro m hm
      have hm1 : 1 ≤ m := hm_min.trans (hI_bounds m hm).1
      have h200m : 200 * m ≤ r := (hI_bounds m hm).2
      have hϱ_m : ϱ ≤ m := (hI_near m hm).2.1
      have hrm_H : (r : ℝ) / (m : ℝ) ≤ 2 * H := (hI_near m hm).2.2
      obtain ⟨⟨qx, hqx_ϱ, hιx⟩, _⟩ := hηF_supp x y hηxy
      have hqx_m : qx ∈ closedCube z m :=
        AppA1Local261GProof.closedCube_mono z hϱ_m hqx_ϱ
      have ha_out8 : ∀ qy ∈ closedCube z (8 * m - 1), ι qy ≠ some a₀ := fun qy hqy =>
        (hba_out qy (AppA1Local261GProof.closedCube_mono z (by omega) hqy)).2
      let J' := F.deleteVertices D
      have hJF : J'.IsSubgraph F := deleteVertices_isSubgraph F D
      have h20m_C2r : closedCube z (20 * m) ⊆ closedCube z (C₂ * r) :=
        AppA1Local261GProof.closedCube_mono z (by omega)
      have hcut_m := (hBandCut J' z m hJF hm1 h20m_C2r).1 qx x a₀ hqx_m hιx ha_out8
      obtain ⟨hband_ne, hband_dist⟩ := bandSet_nonempty_and_dist z hm1
      have hband_C2r : bandSet z m ⊆ closedCube z (C₂ * r) := fun qy hqy =>
        (mem_closedCube_iff_supDist z qy (C₂ * r)).mpr (by have := (hband_dist qy hqy).2; omega)
      have hbm_eq : J'.pairMeasure (fun q => if q = a₀ then 1 else 0) (embeddedUniform ι (bandSet z m)) =
          ∑ qy ∈ bandSet z m, uniformWeight (bandSet z m) qy * J'.pair a₀ (vxOf qy) :=
        (embeddedWeight_identities ι (bandSet z m) vxOf (fun qy hqy => hι_vx qy (hband_C2r hqy))).2.1
          J' a₀ (uniformWeight (bandSet z m))
      have hbm_ub : J'.pairMeasure (fun q => if q = a₀ then 1 else 0) (embeddedUniform ι (bandSet z m)) ≤
          C_J1 * U₁ a₀ := by
        rw [hbm_eq]
        have hUW_sum : ∑ qy ∈ bandSet z m, uniformWeight (bandSet z m) qy = 1 := by
          unfold uniformWeight
          simp only [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul]
          exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hband_ne.card_pos.ne')
        have hpt : ∀ qy ∈ bandSet z m, J'.pair a₀ (vxOf qy) ≤ C_J1 * U₁ a₀ := fun qy hqy =>
          hJ2_sub J' hJF qy
            ((mem_closedCube_iff_supDist z qy r).mpr (by have := (hband_dist qy hqy).2; omega))
            (vxOf qy) a₀ (hι_vx qy (hband_C2r hqy)) (fun q hq => (hba_out q hq).2)
        calc ∑ qy ∈ bandSet z m, uniformWeight (bandSet z m) qy * J'.pair a₀ (vxOf qy)
            ≤ ∑ qy ∈ bandSet z m, uniformWeight (bandSet z m) qy * (C_J1 * U₁ a₀) :=
              Finset.sum_le_sum fun qy hqy => mul_le_mul_of_nonneg_left (hpt qy hqy)
                (by unfold uniformWeight; split_ifs <;> positivity)
          _ = (∑ qy ∈ bandSet z m, uniformWeight (bandSet z m) qy) * (C_J1 * U₁ a₀) :=
              (Finset.sum_mul _ _ _).symm
          _ = C_J1 * U₁ a₀ := by rw [hUW_sum, one_mul]
      obtain ⟨ham_pos, hbm_pos, hlog_var⟩ :=
        band_row_variation_of_cut hpM1 (by linarith) hc_A hC_A hP'1 hC_band
          h.critical.criticalA_pos hA_ratio hC_J1 hVar_O F ι vxOf z C₂ r m H (U₁ a₀) D qx x a₀
          hH2 hm1 h200m hC₂_60 hrm_H hι_vx hJ1_A hcut_m hqx_m hιx hU1_pos hpair_lb hbm_ub
      have hK1 : 1 ≤ bandLoss F J' ι z m ν₀ :=
        bandLoss_ge_one F J' hJF ι z m ν₀ (h.critical.criticalA_pos m)
      have hlog_nn : 0 ≤ 1 + Real.log H + Real.log (bandLoss F J' ι z m ν₀) :=
        add_nonneg (add_nonneg zero_le_one (Real.log_nonneg hH1)) (Real.log_nonneg hK1)
      exact ⟨ham_pos, hbm_pos, hlog_var.trans
        (mul_le_mul_of_nonneg_right
          ((le_max_right C_var_I C_var_O).trans (le_max_right 1 _)) hlog_nn)⟩
    · -- Non-excluded mass `≥ (3 / 4) * O` via `lem_A_6_crossing_for_nu`
      let termO (x y a b : V) (D : Finset V) : ℝ :=
        η_F x y * α₁' a * α₂' b * rc.compWeight y b D * F.pairDeleted D x a
      have hO_split :
          O = (∑ x : V, ∑ y : V, ∑ a : V, ∑ b : V, ∑ D : Finset V,
                if Good_O x y a b D = true then termO x y a b D else 0) +
              (∑ x : V, ∑ y : V, ∑ a : V, ∑ b : V, ∑ D : Finset V,
                if Good_O x y a b D = false then termO x y a b D else 0) := by
        dsimp [O, RandomCurrentModel.M, termO]
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun D _ => ?_
        cases Good_O x y a b D <;> simp [mul_assoc]
      have hbadO_pt : ∀ x y a b D,
          (if Good_O x y a b D = false then termO x y a b D else 0) ≤
          (if a = a₀ ∧ b = b₀ ∧ a₀ ∉ D then
            η_F x y * rc.compWeight y b₀ D * (H ^ (-P₁_O) * √(criticalA r))
          else 0) +
          (if a = a₀ ∧ b = b₀ ∧ a₀ ∉ D ∧ HighLoss D then
            η_F x y * rc.compWeight y b₀ D * (C_J1 * √(criticalA r))
          else 0) := by
        intro x y a b D
        have hw_nn : 0 ≤ η_F x y * rc.compWeight y b₀ D :=
          mul_nonneg (hηF_nn x y) (rc.compWeight_nonneg y b₀ D)
        have hrhs1_nn : 0 ≤ if a = a₀ ∧ b = b₀ ∧ a₀ ∉ D then
            η_F x y * rc.compWeight y b₀ D * (H ^ (-P₁_O) * √(criticalA r)) else 0 := by
          split_ifs; exact mul_nonneg hw_nn (by positivity); exact le_rfl
        have hrhs2_nn : 0 ≤ if a = a₀ ∧ b = b₀ ∧ a₀ ∉ D ∧ HighLoss D then
            η_F x y * rc.compWeight y b₀ D * (C_J1 * √(criticalA r)) else 0 := by
          split_ifs; exact mul_nonneg hw_nn (by positivity); exact le_rfl
        cases hg : Good_O x y a b D with
        | false =>
          simp only [↓reduceIte]
          by_cases hη0 : η_F x y = 0
          · have h0_t : termO x y a b D = 0 := by dsimp [termO]; simp [hη0]
            rw [h0_t]; linarith
          · by_cases ha : a = a₀
            · subst ha
              by_cases hb : b = b₀
              · subst hb
                by_cases haD : a₀ ∈ D
                · have hpd0 : F.pairDeleted D x a₀ = 0 := by
                    unfold FiniteGraph.pairDeleted
                    have : x ∈ D ∨ a₀ ∈ D := Or.inr haD
                    simp [this]
                  have h0_t : termO x y a₀ b₀ D = 0 := by dsimp [termO]; simp [hpd0]
                  rw [h0_t]; linarith
                · have hnot : ¬ (H ^ (-P₁_O) * √(criticalA r) ≤ F.pairDeleted D x a₀ ∧
                      ∑ m ∈ I_bands, bandLoss F (F.deleteVertices D) ι z m ν₀ ≤
                        C_L * (I_bands.card : ℝ)) := by
                    intro hboth
                    have ht : Good_O x y a₀ b₀ D = true := by
                      simp [Good_O, hη0, hboth.1, hboth.2]
                    exact Bool.false_ne_true (hg.symm.trans ht)
                  have hterm_eq : termO x y a₀ b₀ D =
                      η_F x y * rc.compWeight y b₀ D * F.pairDeleted D x a₀ := by
                    dsimp [termO, α₁', α₂', δ_v]; simp
                  rw [hterm_eq]
                  by_cases hlt_p : F.pairDeleted D x a₀ < H ^ (-P₁_O) * √(criticalA r)
                  · have hcond1 : a₀ = a₀ ∧ b₀ = b₀ ∧ a₀ ∉ D := ⟨rfl, rfl, haD⟩
                    rw [ite_eq_left hcond1]
                    have h1 := mul_le_mul_of_nonneg_left hlt_p.le hw_nn
                    linarith
                  · have hHL : HighLoss D := by
                      dsimp [HighLoss]
                      by_contra hle_L
                      exact hnot ⟨not_lt.mp hlt_p, not_lt.mp hle_L⟩
                    have hcond2 : a₀ = a₀ ∧ b₀ = b₀ ∧ a₀ ∉ D ∧ HighLoss D :=
                      ⟨rfl, rfl, haD, hHL⟩
                    rw [ite_eq_left hcond2]
                    obtain ⟨⟨qx, hqx_ϱ, hιx⟩, _⟩ := hηF_supp x y hη0
                    have hqx_r : qx ∈ closedCube z r :=
                      AppA1Local261GProof.closedCube_mono z (by omega) hqx_ϱ
                    have hpd_ub : F.pairDeleted D x a₀ ≤ C_J1 * √(criticalA r) := by
                      refine (pairDeleted_le_deleteVertices_pair F D x a₀).trans ?_
                      rw [finiteGraph_pair_comm (F.deleteVertices D) x a₀]
                      exact hJ2_sub (F.deleteVertices D) (deleteVertices_isSubgraph F D)
                        qx hqx_r x a₀ hιx (fun q hq => (hba_out q hq).2)
                    have h2 := mul_le_mul_of_nonneg_left hpd_ub hw_nn
                    linarith
              · have h0 : α₂' b = 0 := by dsimp [α₂', δ_v]; simp [hb]
                have h0_t : termO x y a₀ b D = 0 := by dsimp [termO]; simp [h0]
                rw [h0_t]; linarith
            · have h0 : α₁' a = 0 := by dsimp [α₁', δ_v]; simp [ha]
              have h0_t : termO x y a b D = 0 := by dsimp [termO]; simp [h0]
              rw [h0_t]; linarith
        | true =>
          simp only [Bool.true_eq_false, ↓reduceIte]; linarith
      let η₂_F := embeddedWeight ι Q_ϱ η₂
      have hη₂F_nn : ∀ w, 0 ≤ η₂_F w := fun w => by
        dsimp [η₂_F]
        rw [← congrFun hηF_marg2 w]
        exact Finset.sum_nonneg fun u _ => hηF_nn u w
      obtain ⟨hA6_1, hA6_2⟩ :=
        h6β F rc ι z C₂ r I_bands η₂_F b₀ a₀ hC₂_60 hr20 hC2r_6 hHom hI_range_5 hI_sep
          hη₂F_nn (hmarg_supp η₂) hba_out
      dsimp only at hA6_1 hA6_2
      rw [hp_ba] at hA6_1 hA6_2
      -- Bound `√(F.pairMeasure η₂_F η₂_F) ≤ √C_J1 * H ^ (C₁ / 2) * √(criticalA r)`
      have hsqrt_η₂ :
          √(F.pairMeasure η₂_F η₂_F) ≤ √C_J1 * H ^ (C₁ / 2) * √(criticalA r) := by
        have hpm_η₂ : F.pairMeasure η₂_F η₂_F ≤ C_J1 * (H ^ (C₁ / 2)) ^ 2 * criticalA r := by
          have hHsq : (H ^ (C₁ / 2)) ^ 2 = H ^ C₁ := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hH_pos.le]
            congr 1; push_cast; ring
          rw [hHsq]
          exact hmarg_pair η₂ (fun q => Finset.sum_nonneg fun q' _ => hη_nn q' q) hη₂_Gc
        refine (Real.sqrt_le_sqrt hpm_η₂).trans_eq ?_
        rw [Real.sqrt_mul (mul_nonneg (zero_le_one.trans hC_J1) (sq_nonneg _)),
          Real.sqrt_mul (zero_le_one.trans hC_J1),
          Real.sqrt_sq (Real.rpow_nonneg hH_pos.le _)]
      -- Collapse helper for `(a = a₀ ∧ b = b₀ ∧ P D)` sums
      have hcollapse : ∀ (P_D : Finset V → Prop) [DecidablePred P_D] (K_val : ℝ),
          (∑ x : V, ∑ y : V, ∑ a : V, ∑ b : V, ∑ D : Finset V,
            if a = a₀ ∧ b = b₀ ∧ P_D D then η_F x y * rc.compWeight y b₀ D * K_val else 0) =
          K_val * ∑ D : Finset V, if P_D D then compWeightMeasure rc η₂_F (δ_v b₀) D else 0 := by
        intro P_D _ K_val
        have hab : ∀ x y,
            (∑ a : V, ∑ b : V, ∑ D : Finset V,
              if a = a₀ ∧ b = b₀ ∧ P_D D then η_F x y * rc.compWeight y b₀ D * K_val else 0) =
            ∑ D : Finset V, if P_D D then η_F x y * rc.compWeight y b₀ D * K_val else 0 := by
          intro x y
          rw [Finset.sum_eq_single a₀
            (fun a _ ha => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun D _ => by simp [ha])
            (fun h0 => absurd (Finset.mem_univ _) h0)]
          rw [Finset.sum_eq_single b₀
            (fun b _ hb => Finset.sum_eq_zero fun D _ => by simp [hb])
            (fun h0 => absurd (Finset.mem_univ _) h0)]
          simp
        simp_rw [hab]
        have hcm : ∀ D : Finset V,
            compWeightMeasure rc η₂_F (δ_v b₀) D = ∑ y : V, η₂_F y * rc.compWeight y b₀ D := by
          intro D; unfold compWeightMeasure
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_eq_single b₀ (fun b _ hb => by simp [δ_v, hb])
            (fun h0 => absurd (Finset.mem_univ _) h0)]
          simp [δ_v]
        simp_rw [hcm]
        trans (∑ x : V, ∑ D : Finset V, ∑ y : V,
          if P_D D then η_F x y * rc.compWeight y b₀ D * K_val else 0)
        · exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
        · rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun D _ => ?_
          rw [Finset.sum_comm]
          by_cases hP : P_D D
          · simp only [hP, ↓reduceIte, Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            have hy_eq : η₂_F y = ∑ x : V, η_F x y := (congrFun hηF_marg2 y).symm
            rw [hy_eq, Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun x _ => by ring
          · simp [hP]
      have hsum_badO1 :
          (∑ x : V, ∑ y : V, ∑ a : V, ∑ b : V, ∑ D : Finset V,
            if a = a₀ ∧ b = b₀ ∧ a₀ ∉ D then
              η_F x y * rc.compWeight y b₀ D * (H ^ (-P₁_O) * √(criticalA r))
            else 0) ≤
          C_O_exc * H ^ (-P₁_O + C₁ / 2) * (p * (1 - p) * criticalA r) := by
        rw [hcollapse (fun D => a₀ ∉ D) (H ^ (-P₁_O) * √(criticalA r))]
        have hCp_le : C_pairtail * √C_J1 ≤ C_O_exc := by
          dsimp [C_O_exc]
          have : 0 ≤ C_pairtail * √C_J1 := by positivity
          nlinarith [hC_J1]
        calc (H ^ (-P₁_O) * √(criticalA r)) *
              (∑ D : Finset V, if a₀ ∉ D then compWeightMeasure rc η₂_F (δ_v b₀) D else 0)
            ≤ (H ^ (-P₁_O) * √(criticalA r)) *
                (C_pairtail * p * (1 - p) * (√C_J1 * H ^ (C₁ / 2) * √(criticalA r))) :=
              mul_le_mul_of_nonneg_left
                (hA6_1.trans (mul_le_mul_of_nonneg_left hsqrt_η₂ (by positivity)))
                (by positivity)
          _ = (C_pairtail * √C_J1) * (H ^ (-P₁_O) * H ^ (C₁ / 2)) *
                (p * (1 - p) * (√(criticalA r)) ^ 2) := by ring
          _ = (C_pairtail * √C_J1) * H ^ (-P₁_O + C₁ / 2) * (p * (1 - p) * criticalA r) := by
              rw [← Real.rpow_add hH_pos, Real.sq_sqrt hAr_pos.le]
          _ ≤ C_O_exc * H ^ (-P₁_O + C₁ / 2) * (p * (1 - p) * criticalA r) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hCp_le (Real.rpow_nonneg hH_pos.le _))
                (by positivity)
      have hsum_badO2 :
          (∑ x : V, ∑ y : V, ∑ a : V, ∑ b : V, ∑ D : Finset V,
            if a = a₀ ∧ b = b₀ ∧ a₀ ∉ D ∧ HighLoss D then
              η_F x y * rc.compWeight y b₀ D * (C_J1 * √(criticalA r))
            else 0) ≤
          C_O_exc * Real.exp (-(L_O * (I_bands.card : ℝ))) * H ^ (C₁ / 2) *
            (p * (1 - p) * criticalA r) := by
        rw [hcollapse (fun D => a₀ ∉ D ∧ HighLoss D) (C_J1 * √(criticalA r))]
        have hHL_mono :
            (∑ D : Finset V, if a₀ ∉ D ∧ HighLoss D then
              compWeightMeasure rc η₂_F (δ_v b₀) D else 0) ≤
            (∑ D : Finset V,
              if a₀ ∉ D ∧ C_L6 * (I_bands.card : ℝ) <
                ∑ m ∈ I_bands, bandLoss F (F.deleteVertices D) ι z m ν₀
              then compWeightMeasure rc η₂_F (δ_v b₀) D else 0) := by
          refine Finset.sum_le_sum fun D _ => ?_
          by_cases hcond : a₀ ∉ D ∧ HighLoss D
          · have hH6 : C_L6 * (I_bands.card : ℝ) <
                ∑ m ∈ I_bands, bandLoss F (F.deleteVertices D) ι z m ν₀ :=
              lt_of_le_of_lt
                (mul_le_mul_of_nonneg_right (le_max_right C_L5 C_L6) (Nat.cast_nonneg _))
                hcond.2
            simp [hcond.1, hcond.2, hH6]
          · simp only [hcond, ↓reduceIte]
            split_ifs
            · exact Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun w _ =>
                mul_nonneg (mul_nonneg (hη₂F_nn u) (by dsimp [δ_v]; split_ifs <;> positivity))
                  (rc.compWeight_nonneg u w D)
            · exact le_rfl
        have hexp_le : Real.exp (-(L_tot * (I_bands.card : ℝ))) ≤
            Real.exp (-(L_O * (I_bands.card : ℝ))) :=
          Real.exp_le_exp.mpr (neg_le_neg
            (mul_le_mul_of_nonneg_right (le_max_right L_I L_O) (Nat.cast_nonneg _)))
        calc (C_J1 * √(criticalA r)) *
              (∑ D : Finset V, if a₀ ∉ D ∧ HighLoss D then
                compWeightMeasure rc η₂_F (δ_v b₀) D else 0)
            ≤ (C_J1 * √(criticalA r)) *
                (C_pairtail * Real.exp (-(L_O * (I_bands.card : ℝ))) * p * (1 - p) *
                  (√C_J1 * H ^ (C₁ / 2) * √(criticalA r))) :=
              mul_le_mul_of_nonneg_left
                ((hHL_mono.trans hA6_2).trans
                  (mul_le_mul
                    (mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_right
                        (mul_le_mul_of_nonneg_left hexp_le (zero_le_one.trans hC_pairtail))
                        hp0.le)
                      h1p.le)
                    hsqrt_η₂ (Real.sqrt_nonneg _) (by positivity)))
                (by positivity)
          _ = C_O_exc * Real.exp (-(L_O * (I_bands.card : ℝ))) * H ^ (C₁ / 2) *
                (p * (1 - p) * (√(criticalA r)) ^ 2) := by dsimp [C_O_exc]; ring
          _ = C_O_exc * Real.exp (-(L_O * (I_bands.card : ℝ))) * H ^ (C₁ / 2) *
                (p * (1 - p) * criticalA r) := by rw [Real.sq_sqrt hAr_pos.le]
      have hbadO_sum :
          (∑ x : V, ∑ y : V, ∑ a : V, ∑ b : V, ∑ D : Finset V,
            if Good_O x y a b D = false then termO x y a b D else 0) ≤
          (1 / 4 : ℝ) * O := by
        have h1 :
            (∑ x : V, ∑ y : V, ∑ a : V, ∑ b : V, ∑ D : Finset V,
              if Good_O x y a b D = false then termO x y a b D else 0) ≤
            (∑ x : V, ∑ y : V, ∑ a : V, ∑ b : V, ∑ D : Finset V,
              if a = a₀ ∧ b = b₀ ∧ a₀ ∉ D then
                η_F x y * rc.compWeight y b₀ D * (H ^ (-P₁_O) * √(criticalA r))
              else 0) +
            (∑ x : V, ∑ y : V, ∑ a : V, ∑ b : V, ∑ D : Finset V,
              if a = a₀ ∧ b = b₀ ∧ a₀ ∉ D ∧ HighLoss D then
                η_F x y * rc.compWeight y b₀ D * (C_J1 * √(criticalA r))
              else 0) := by
          simp_rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
            Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
              Finset.sum_le_sum fun D _ => hbadO_pt x y a b D
        have hexcO := hExc_O H (I_bands.card : ℝ)
          ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hH_H0)))
          hn_log_I
        have hexcO_mul :
            C_O_exc * H ^ (-P₁_O + C₁ / 2) * (p * (1 - p) * criticalA r) +
              C_O_exc * Real.exp (-(L_O * (I_bands.card : ℝ))) * H ^ (C₁ / 2) *
                (p * (1 - p) * criticalA r) ≤
            (1 / 4 : ℝ) * (p * (1 - p) * (H ^ (-P) * criticalA r)) := by
          have hm := mul_le_mul_of_nonneg_right hexcO
            (by positivity : 0 ≤ p * (1 - p) * criticalA r)
          linarith
        calc (∑ x : V, ∑ y : V, ∑ a : V, ∑ b : V, ∑ D : Finset V,
                if Good_O x y a b D = false then termO x y a b D else 0)
            ≤ C_O_exc * H ^ (-P₁_O + C₁ / 2) * (p * (1 - p) * criticalA r) +
                C_O_exc * Real.exp (-(L_O * (I_bands.card : ℝ))) * H ^ (C₁ / 2) *
                  (p * (1 - p) * criticalA r) :=
              h1.trans (add_le_add hsum_badO1 hsum_badO2)
          _ ≤ (1 / 4 : ℝ) * (p * (1 - p) * (H ^ (-P) * criticalA r)) := hexcO_mul
          _ ≤ (1 / 4 : ℝ) * O := by linarith [hO_lb]
      linarith [hO_split, hbadO_sum]
  -- Step 2: The first marginal controls the ghost arm in the joining order.
  let η₁_F := embeddedWeight ι Q_ϱ η₁
  have hη₁F_nn : ∀ u, 0 ≤ η₁_F u := fun u => by
    dsimp [η₁_F]
    rw [← congrFun hηF_marg1 u]
    exact Finset.sum_nonneg fun w _ => hηF_nn u w
  have hpm_η₁ := hmarg_pair η₁ (fun q => Finset.sum_nonneg fun q' _ => hη_nn q q') hη₁_Gc
  obtain ⟨hA6_ab, _⟩ :=
    h6β F rc ι z C₂ r I_bands η₁_F a₀ b₀ hC₂_60 hr20 hC2r_6 hHom hI_range_5 hI_sep
      hη₁F_nn (hmarg_supp η₁) (fun q hq => (hba_out q hq).symm)
  have hemb_supp : ∀ (S : Finset Site) (w : Site → ℝ) (v : V),
      embeddedWeight ι S w v ≠ 0 → ∃ q ∈ S, ι q = some v := by
    intro S w v hne
    by_contra hno
    push Not at hno
    apply hne
    unfold embeddedWeight
    exact Finset.sum_eq_zero fun q hq => by simp [hno q hq]
  have hα'_nn : ∀ v, 0 ≤ α₁' v ∧ 0 ≤ α₂' v := fun v =>
    ⟨by dsimp [α₁', δ_v]; split_ifs <;> positivity,
     by dsimp [α₂', δ_v]; split_ifs <;> positivity⟩
  have hnorm_inner (S : Finset Site) (w : Site → ℝ)
      (hS : S ⊆ closedCube z (2 * r)) (hw : ∑ q ∈ S, w q = 1) :
      ∑ v : V, embeddedWeight ι S w v = 1 := by
    have hs : S ⊆ closedCube z (C₂ * r) :=
      hS.trans (AppA1Local261GProof.closedCube_mono z
        (Nat.mul_le_mul_right r (by omega : 2 ≤ C₂)))
    exact ((embeddedWeight_identities ι S vxOf (fun q hq => hι_vx q (hs hq))).1 w).trans hw
  have hπr : closedCube z (s + 1) ⊆ closedCube z (2 * r) := by
    have hs := (hI_near m_any hm_any).1
    have hm := (hI_bounds m_any hm_any).2
    exact AppA1Local261GProof.closedCube_mono z (by omega)
  have hnν₁ := hnorm_inner S_ν₁ ν₁
    (fun q hq => (hSν_range q (Finset.mem_union_left _ hq)).1) hν₁_sum
  have hnν₂ := hnorm_inner S_ν₂ ν₂
    (fun q hq => (hSν_range q (Finset.mem_union_right _ hq)).1) hν₂_sum
  have hnη : (∑ x : V, ∑ y : V, η_F x y) = 1 := by
    rw [Finset.sum_comm]
    simp_rw [show ∀ w : V, (∑ u : V, η_F u w) = embeddedWeight ι Q_ϱ η₂ w from
      fun w => congrFun hηF_marg2 w]
    rw [(embeddedWeight_identities ι Q_ϱ vxOf (fun q hq => hι_vx q (hQϱ_C2r hq))).1 η₂]
    dsimp [η₂, Q_ϱ]; rw [Finset.sum_comm]; exact hη_sum
  have hJoined_M :
      c_J * (I * O) / criticalA r ^ 2 ≤
        ∑ x : V, ∑ y : V, ∑ a : V, ∑ b : V, π₁_F x * π₂_F y * α₁' a * α₂' b * rc.M x a y b :=
    htubeβ F rc ι z C₂ r H I O I_bands π₁_F π₂_F ν₁_F ν₂_F α₁' α₂' η_F U₁
      hC₂_60 hr20 hC2r_tube hHom hH2 hn_min_I hr_pow hn_log_I
      hI_bounds hI_sep hI_near hI_progression hI_clearance
      (fun v =>
        ⟨Finset.sum_nonneg fun q _ => by split_ifs; exact (hweights_nn q).1; exact le_rfl,
         Finset.sum_nonneg fun q _ => by split_ifs; exact (hweights_nn q).2.1; exact le_rfl,
         Finset.sum_nonneg fun q _ => by
           split_ifs
           · dsimp [ν₁']; cases swap_I; exact (hweights_nn q).2.2.1; exact (hweights_nn q).2.2.2
           · exact le_rfl,
         Finset.sum_nonneg fun q _ => by
           split_ifs
           · dsimp [ν₂']; cases swap_I; exact (hweights_nn q).2.2.2; exact (hweights_nn q).2.2.1
           · exact le_rfl,
         (hα'_nn v).1, (hα'_nn v).2⟩)
      hηF_nn
      (hnorm_inner S_π₁ π₁ (hSπ₁_s.trans hπr) hπ₁_sum)
      (hnorm_inner S_π₂ π₂ (hSπ₂_s.trans hπr) hπ₂_sum)
      (by dsimp only [ν₁_F, S_ν₁', ν₁']; cases swap_I; exact hnν₁; exact hnν₂)
      (by dsimp only [ν₂_F, S_ν₂', ν₂']; cases swap_I; exact hnν₂; exact hnν₁)
      hnη rfl rfl (Or.inr rfl)
      (fun v =>
        ⟨fun hne m hm => by
           obtain ⟨q, hq, hιq⟩ := hemb_supp S_π₁ π₁ v hne
           exact ⟨q, AppA1Local261GProof.closedCube_mono z (hI_near m hm).1 (hSπ₁_s hq), hιq⟩,
         fun hne m hm => by
           obtain ⟨q, hq, hιq⟩ := hemb_supp S_π₂ π₂ v hne
           exact ⟨q, AppA1Local261GProof.closedCube_mono z (hI_near m hm).1 (hSπ₂_s hq), hιq⟩⟩)
      (fun x y hne m hm => by
        obtain ⟨⟨qx, hqx, hιx⟩, ⟨qy, hqy, hιy⟩⟩ := hηF_supp x y hne
        exact ⟨⟨qx, AppA1Local261GProof.closedCube_mono z (hI_near m hm).2.1 hqx, hιx⟩,
               ⟨qy, AppA1Local261GProof.closedCube_mono z (hI_near m hm).2.1 hqy, hιy⟩⟩)
      (fun v hv => by
        have hmem_u : ∃ q ∈ S_ν₁ ∪ S_ν₂, ι q = some v := by
          rcases hv with hv1 | hv2
          · obtain ⟨q, hq, hιq⟩ := hemb_supp S_ν₁' ν₁' v hv1
            refine ⟨q, ?_, hιq⟩
            dsimp [S_ν₁'] at hq
            by_cases hsw : swap_I = true <;> simp only [hsw, ↓reduceIte] at hq
            · exact Finset.mem_union_right _ hq
            · exact Finset.mem_union_left _ hq
          · obtain ⟨q, hq, hιq⟩ := hemb_supp S_ν₂' ν₂' v hv2
            refine ⟨q, ?_, hιq⟩
            dsimp [S_ν₂'] at hq
            by_cases hsw : swap_I = true <;> simp only [hsw, ↓reduceIte] at hq
            · exact Finset.mem_union_left _ hq
            · exact Finset.mem_union_right _ hq
        obtain ⟨q, hq_u, hιq⟩ := hmem_u
        obtain ⟨hq_2r, hq_not4⟩ := hSν_range q hq_u
        refine ⟨⟨q, hq_2r, hιq⟩, fun q' hq' hιq' => ?_⟩
        have hq_C2r : q ∈ closedCube z (C₂ * r) :=
          AppA1Local261GProof.closedCube_mono z (by omega) hq_2r
        have hq'_C2r : q' ∈ closedCube z (C₂ * r) :=
          AppA1Local261GProof.closedCube_mono z (by omega) hq'
        have hEq : q' = q := hHom.emb_inj q' hq'_C2r q hq_C2r (hιq'.trans hιq.symm)
        subst hEq; exact hq_not4 hq')
      (fun v hv q hq hιq => by
        rcases hv with hv1 | hv2
        · have hv_eq : v = a₀ := by
            by_contra hne; exact hv1 (by dsimp [α₁', δ_v]; simp [hne])
          subst hv_eq; exact (hba_out q hq).2 hιq
        · have hv_eq : v = b₀ := by
            by_contra hne; exact hv2 (by dsimp [α₂', δ_v]; simp [hne])
          subst hv_eq; exact (hba_out q hq).1 hιq)
      hI_pos hO_pos
      (AppAB4.hI_pow_lb h.critical hpM1 hc_A hc_d hc_b hc_I
        (fun u v hu huv => (hA_ratio u v hu huv).1)
        (fun u v hu huv => (hd_ratio u v hu huv).1)
        hs1 hrat_16 hrat_sr hH_pos hrs_ub hb_lo hI_lb)
      (Or.inr (by
        refine ⟨a₀, b₀, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hp_ab]
          exact hp0
        · rw [hp_ab]
          exact hp1
        · rw [hp_ab]
          exact hO_lb.le
        · rw [hηF_marg1]
          exact hpm_η₁
        · rw [hηF_marg1]
          exact hA6_ab))
      hGood_I hGood_O
  -- Step 3: Return to the bond keeping exact `p * (1 - p)` (`thm_A_2_step3_two_ghosts_exact_p`)
  let Y_F : (V → Bool) → ℝ := fun σ => linearSpin π₁_F σ * linearSpin π₂_F σ
  let sg : (V → Bool) → ℝ := fun σ => spin (σ s_v) * spin (σ g_v)
  have hJoined_cov : c_J * (I * O) / criticalA r ^ 2 ≤ F.cov Y_F sg := by
    refine hJoined_M.trans ?_
    dsimp [Y_F, sg]
    rw [hcov_symm, ← hS_prod_eq, hXν_eq π₁_F π₂_F,
      switching_cov_bilinear rc (fun x y => π₁_F x * π₂_F y) α₁' α₂']
    simp_rw [mul_assoc]
    refine le_add_of_nonneg_right ?_
    exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
        mul_nonneg
          (Finset.sum_nonneg fun q _ => by split_ifs; exact (hweights_nn q).1; exact le_rfl)
          (mul_nonneg
            (Finset.sum_nonneg fun q _ => by split_ifs; exact (hweights_nn q).2.1; exact le_rfl)
            (mul_nonneg (hα'_nn a).2 (mul_nonneg (hα'_nn b).1 (rc_M_bounds rc x a y b).1)))
  have hsg_ext : ∀ σ₁ σ₂ : V → Bool,
      (∀ v : V, ¬ p_cond v → σ₁ v = σ₂ v) → sg σ₁ = sg σ₂ := by
    intro σ₁ σ₂ hEq
    have hs_not : ¬ p_cond s_v := fun hp => by
      obtain ⟨q, hq, hιq⟩ := hp_sub s_v hp
      exact (hsg_out q hq).1 hιq
    have hg_not : ¬ p_cond g_v := fun hp => by
      obtain ⟨q, hq, hιq⟩ := hp_sub g_v hp
      exact (hsg_out q hq).2 hιq
    dsimp [sg]; rw [hEq s_v hs_not, hEq g_v hg_not]
  have herr_nn : 0 ≤ C_ope * b * bondNorm (r : ℝ) * ((s : ℝ) / (r : ℝ)) ^ ω :=
    mul_nonneg (mul_nonneg (mul_nonneg hC_ope.le hb_pos.le) hdr_pos.le)
      (Real.rpow_nonneg (by positivity) _)
  have hcov_diff := (AppA1Local261GProof.homogeneous_cov_bound_of_condMean
    F p_cond (fun σ => Y_F σ - b * B_e σ) sg c_star
    (C_ope * b * bondNorm (r : ℝ) * ((s : ℝ) / (r : ℝ)) ^ ω)
    herr_nn hsg_ext hOPE_cond).1
  have hexp_sg : F.expect (fun σ => |sg σ - F.expect sg|) = 4 * p * (1 - p) :=
    expect_abs_spin_pair_sub_expect_eq F s_v g_v
  rw [cov_sub_const_mul_left F Y_F B_e sg b, hexp_sg] at hcov_diff
  have hBond_step3 :
      F.cov Y_F sg ≤
        b * (2 * p * (1 - p) * Δ_F B_e) +
          4 * p * (1 - p) * C_ope * b * bondNorm (r : ℝ) * ((s : ℝ) / (r : ℝ)) ^ ω := by
    have h1 := (le_abs_self _).trans hcov_diff
    have hcov_Be : F.cov B_e sg = 2 * p * (1 - p) * Δ_F B_e := by
      rw [hcov_symm B_e sg]
      exact cov_spin_pair_eq_two_p_one_sub_p_delta F s_v g_v B_e hp0 hp1
    rw [hcov_Be] at h1
    linarith
  have hH_large : 4 * C_ope / (c_J * (c_I / 2)) ≤ H ^ (1 + ω) := by
    have hH_c : 4 * C_ope / (c_J * (c_I / 2)) ≤ H :=
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans hH_H0))))
    calc 4 * C_ope / (c_J * (c_I / 2)) ≤ H := hH_c
      _ = H ^ (1 : ℝ) := (Real.rpow_one H).symm
      _ ≤ H ^ (1 + ω) := Real.rpow_le_rpow_of_exponent_le hH1 (by linarith)
  exact AppA1Local261GSteps.thm_A_2_step3_two_ghosts_exact_p
    hAr_pos hdr_pos hb_pos hp0 hp1 hH1 hω (half_pos hc_I) hc_J hC_ope
    hO_pos.le hO_delta hI_lb hJoined_cov hBond_step3
    (by positivity) hsr_ub hH_large

end IsingOrderedGap.AppAFull
