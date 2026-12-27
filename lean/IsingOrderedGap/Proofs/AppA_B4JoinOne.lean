-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

-- The existing A.1 argument from AppA_Full retains its Apache License 2.0 grant.
public import IsingOrderedGap.Proofs.AppA_B4Goal
public import IsingOrderedGap.Proofs.AppA_B4SmallNu
public import IsingOrderedGap.Proofs.AppA_B4Floors
public import IsingOrderedGap.Proofs.AppA_B4Progression

public import IsingOrderedGap.Proofs.AppA_JoiningTools
import all IsingOrderedGap.Proofs.AppA_Identities
import all IsingOrderedGap.Proofs.AppA_LossMatrix
import all IsingOrderedGap.Proofs.AppA_Comparison
import all IsingOrderedGap.Proofs.AppA_JoiningTools

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators ENNReal

namespace IsingOrderedGap.AppAFull

set_option maxHeartbeats 4000000 in
/-- **Theorem A.1 (`join:main`, version 3 TeX lines 501–515):**
Deduction of `ThmA1JoinOne δ` combining `lem_A_3_band_cut`,
`lem_A_4_two_currents`, `lem_A_5_short_arm_for_nu`, `lem_A_7_join_bond_adjacent`,
`AppA1JoiningCore.{thm_A_1_band_variation, thm_A_1_2_excluded_arms}`,
`AppAB4.Joining`, and `AppA1Local261GSteps.thm_A_1_step3_return_to_bond`. -/
theorem thm_A_1_join_one_of_joining {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ)
    (hPrior : AppAPriorPaperCitations Δ E δ) (hJoining : AppAB4.Joining δ) :
    ThmA1JoinOne δ := by
  let pMinus : ℝ := (1 + 2 * Δ) / 2
  let pPlus : ℝ := (2 * Δ + 3 / 2) / 2
  have hpM1 : 1 < pMinus := by dsimp [pMinus]; linarith [h.critical.delta_gt]
  have hpM2 : pMinus < 2 * Δ := by dsimp [pMinus]; linarith [h.critical.delta_gt]
  have hpP1 : 2 * Δ < pPlus := by dsimp [pPlus]; linarith [h.critical.delta_lt]
  have hpP2 : pPlus < 3 / 2 := by dsimp [pPlus]; linarith [h.critical.delta_lt]
  obtain ⟨c_A, C_A, hc_A, hC_A, _, hA_ratio⟩ :=
    h.critical.critical_pair_bounds pMinus pPlus hpM1 hpM2 hpP1 hpP2
  obtain ⟨c_d, _, hc_d, _, hd_ratio⟩ := h.critical.bondNorm_ratio 1 zero_lt_one
  obtain ⟨νmax,cstar_tube,hνmax,hc_tube,hTube_all⟩ := hJoining
  obtain ⟨cstar_3, P', C_band, _, ν₀, hc_3, hP'1, hC_band, _, hν₀, hνmax', hev_3⟩ :=
    AppAB4.lem_A_3_band_cut_small_nu h hPrior νmax hνmax
  obtain ⟨cstar_4, C_rows, hc_4, hC_rows, hev_4⟩ := lem_A_4_two_currents h hPrior
  obtain ⟨cstar_5, C_tail, hc_5, hC_tail, hA5_gen⟩ := lem_A_5_short_arm_for_nu h hPrior hν₀
  obtain ⟨cstar_7, ω, C_ope, c_b, c_I, C_X, C₂_min, r₀_7, ratio_min,
    hc_7, hω, hC_ope, hc_b, hc_I, hC_X, hC₂_60, hr₀_21, hrat_16, hev_7⟩ :=
    lem_A_7_join_bond_adjacent h hPrior
  obtain ⟨cstar_J1, C_J1, hc_J1, hC_J1, hev_J1⟩ := j1_j2_homogeneous_upper_bounds h
  have hTube_gen := hTube_all ν₀ hν₀ hνmax'
  let C₂ : ℕ := C₂_min
  have hC₂_pos : (0 : ℝ) < (C₂ : ℝ) := Nat.cast_pos.mpr (by omega)
  let cstar_all : ℝ :=
    min cstar_3 (min cstar_4 (min cstar_5 (min cstar_7 (min cstar_J1 cstar_tube))))
  have hcstar_all : 0 < cstar_all :=
    lt_min hc_3 (lt_min hc_4 (lt_min hc_5 (lt_min hc_7 (lt_min hc_J1 hc_tube))))
  let c₀ : ℝ := cstar_all / (C₂ : ℝ)
  refine ⟨c₀, C₂, div_pos hcstar_all hC₂_pos, by omega, ?_⟩
  intro ε P C₁ hε0 hε1 hP1 hC₁1
  let D_star : ℝ := (2 * C₁ + P + 1) / ω + 1
  have hD1 : 1 ≤ D_star := by
    dsimp [D_star]
    linarith [div_pos (by linarith : 0 < 2 * C₁ + P + 1) hω]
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
  -- Outer family `O` excluded-arm & row-variation constants
  let C_O_exc : ℝ := 2 * max C_rows (C_rows * C_tail * √C_J1)
  have hCO_exc_pos : 0 < C_O_exc := by
    have : 1 ≤ max C_rows (C_rows * C_tail * √C_J1) := hC_rows.trans (le_max_left _ _)
    dsimp [C_O_exc]; linarith
  obtain ⟨P₁_O, L_O, H₀_O, hP₁_O_gt, hLO_1, hH₀_O2, hExc_O⟩ :=
    AppA1JoiningCore.thm_A_1_2_excluded_arms hε0 hP1 hC₁1 hcn_pos hCO_exc_pos
  obtain ⟨C_var_O, _, hVar_O⟩ :=
    AppA1JoiningCore.thm_A_1_band_variation (C₁ := C₁_var) (C₂ := pPlus) (C₃ := C_rows)
      (C₄ := C_band) (C₅ := C₅_var) (P₁ := P₁_O) (P' := P')
      (le_max_left 1 _) (by linarith) hC_rows hC_band (le_max_left 1 _)
      (by linarith) (zero_le_one.trans hP'1)
  let L_tot : ℝ := max L_I L_O
  have hL_tot1 : 1 ≤ L_tot := hLI_1.trans (le_max_left _ _)
  obtain ⟨C_L, hCL1, hev_5⟩ := hA5_gen L_tot hL_tot1
  let C_var : ℝ := max 1 (max C_var_I C_var_O)
  have hC_var1 : 1 ≤ C_var := le_max_left 1 _
  obtain ⟨c_J, n_min, m_min, M_clear, hc_J, hn_min, hm_min, hev_tube⟩ :=
    hTube_gen C_L C_var hCL1 hC_var1 ε D_star hε0 hε1 hD1
      c_I_pow P_I P C₁ C_J1 1 hc_I_pow hC_J1 le_rfl
  obtain ⟨_, H₀_band, hH₀_band2, hBands_gen⟩ :=
    AppAB4.exists_regular_band_radii_progression M_clear hε0 hε1 hD1 hn_min hm_min
  let C_out : ℝ := 2 / (c_J * (c_I / 2))
  let H₀ : ℝ :=
    max H₀_band (max H₀_I (max H₀_O (max ratio_min
      (max (r₀_7 : ℝ) (4 * (2 * C_ope) / (c_J * (c_I / 2)))))))
  refine ⟨C_out, C₅, H₀, by dsimp [C_out]; positivity, by dsimp [C₅]; linarith,
    hH₀_band2.trans (le_max_left _ _), ?_⟩
  filter_upwards [hev_3, hev_4, hev_5, hev_7, hev_J1, hev_tube] with
    β h3β h4β h5β h7β hJ1β htubeβ
  classical
  intro N V _ _ F ι z z' vz vz' r H hH_H0 hr_pow hr_c0 hadj hHom hιz hιz'
    ϱ η hη_nn _ hη_sum η₁ η₂ hη₁_Gc hη₂_Gc α₁ α₂ hα₁_nn hα₂_nn hα_out
    S₁ S₂ V_Qr N₁ N₂ hfloor₁ hfloor₂ X_η
  let Q_ϱ : Finset Site := closedCube z ϱ
  let B_e : (V → Bool) → ℝ := fun σ => spin (σ vz) * spin (σ vz')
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
  have hC2r_4 : ((C₂ * r : ℕ) : ℝ) ≤ cstar_4 * (N : ℝ) :=
    hC2r_all.trans (mul_le_mul_of_nonneg_right
      ((min_le_right _ _).trans (min_le_left _ _)) (Nat.cast_nonneg N))
  have hC2r_5 : ((C₂ * r : ℕ) : ℝ) ≤ cstar_5 * (N : ℝ) :=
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
  obtain ⟨I_bands, hn_min_I, hn_log_I, hI_bounds, hI_sep, hI_near, hI_progression, hI_clearance⟩ :=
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
  -- Check `0 ≤ F.cov (S₁ * S₂, B_e)` for the trivial branch
  have hcov_Be_nn : 0 ≤ F.cov (fun σ => S₁ σ * S₂ σ) B_e := by
    let η_e (u w : V) : ℝ := if u = vz ∧ w = vz' then 1 else 0
    have hBe_sum : B_e = (fun σ => ∑ u : V, ∑ w : V, η_e u w * (spin (σ u) * spin (σ w))) := by
      funext σ; dsimp [B_e]
      rw [Finset.sum_eq_single vz (fun u _ hu => Finset.sum_eq_zero fun w _ => by simp [η_e, hu])
        (fun h0 => absurd (Finset.mem_univ _) h0)]
      rw [Finset.sum_eq_single vz' (fun w _ hw => by simp [η_e, hw])
        (fun h0 => absurd (Finset.mem_univ _) h0)]
      simp [η_e]
    rw [hBe_sum, switching_cov_bilinear rc η_e α₁ α₂]
    exact add_nonneg
      (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun w _ =>
        Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
          mul_nonneg (mul_nonneg (mul_nonneg (by dsimp [η_e]; split_ifs <;> positivity) (hα₁_nn a))
            (hα₂_nn b)) (rc_M_bounds rc u a w b).1)
      (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun w _ =>
        Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
          mul_nonneg (mul_nonneg (mul_nonneg (by dsimp [η_e]; split_ifs <;> positivity) (hα₂_nn a))
            (hα₁_nn b)) (rc_M_bounds rc u a w b).1)
  have hAr_pos := h.critical.criticalA_pos r
  have hdr_pos := h.critical.bondNorm_pos (r : ℝ) (by exact_mod_cast hr1)
  have hN₁_nn : 0 ≤ N₁ :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun w _ =>
      mul_nonneg (mul_nonneg (embeddedUniform_nonneg _ _ u) (hα₁_nn w))
        (le_trans (pairDeleted_bounds F ∅ u w).1 (pairDeleted_bounds F ∅ u w).2.1)
  have hN₂_nn : 0 ≤ N₂ :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun w _ =>
      mul_nonneg (mul_nonneg (embeddedUniform_nonneg _ _ u) (hα₂_nn w))
        (le_trans (pairDeleted_bounds F ∅ u w).1 (pairDeleted_bounds F ∅ u w).2.1)
  by_cases htriv : F.cov (fun σ => S₁ σ * S₂ σ) X_η ≤ H ^ (-P) * N₁ * N₂
  · have hterm_nn : 0 ≤ C_out * (criticalA r / bondNorm (r : ℝ)) *
        F.cov (fun σ => S₁ σ * S₂ σ) B_e :=
      mul_nonneg (mul_nonneg (by dsimp [C_out]; positivity) (div_nonneg hAr_pos.le hdr_pos.le))
        hcov_Be_nn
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
  -- Choose `(α₁', α₂')` so `O ≥ (1 / 2) * F.cov (S₁ * S₂, X_η) > (1 / 2) * H^{-P} N₁ N₂`
  let O_12 := ∑ u : V, ∑ w : V, ∑ a : V, ∑ b : V, η_F u w * α₁ a * α₂ b * rc.M w b u a
  let O_21 := ∑ u : V, ∑ w : V, ∑ a : V, ∑ b : V, η_F u w * α₂ a * α₁ b * rc.M w b u a
  have hcov_O : F.cov (fun σ => S₁ σ * S₂ σ) X_η = O_12 + O_21 := by
    rw [hXη_eq]; exact switching_cov_bilinear_ybxa rc η_F α₁ α₂
  let swap_O : Bool := decide (O_12 < O_21)
  let α₁' : V → ℝ := if swap_O then α₂ else α₁
  let α₂' : V → ℝ := if swap_O then α₁ else α₂
  let N₁' : ℝ := F.pairMeasure V_Qr α₁'
  let N₂' : ℝ := F.pairMeasure V_Qr α₂'
  let O : ℝ := ∑ u : V, ∑ w : V, ∑ a : V, ∑ b : V, η_F u w * α₁' a * α₂' b * rc.M w b u a
  have hN_prod_eq : N₁' * N₂' = N₁ * N₂ := by
    dsimp [N₁', N₂', α₁', α₂']; cases swap_O <;> simp [N₁, N₂, mul_comm]
  have hS_prod_eq : (fun σ : V → Bool => linearSpin α₁' σ * linearSpin α₂' σ) =
      (fun σ => S₁ σ * S₂ σ) := by
    funext σ; dsimp [α₁', α₂', S₁, S₂]; cases swap_O <;> simp [mul_comm]
  have hα'_nn : ∀ v, 0 ≤ α₁' v ∧ 0 ≤ α₂' v := fun v => by
    dsimp [α₁', α₂']
    cases swap_O
    · exact ⟨hα₁_nn v, hα₂_nn v⟩
    · exact ⟨hα₂_nn v, hα₁_nn v⟩
  have hα'_out : ∀ x ∈ closedCube z (2 * r), ∀ vx, ι x = some vx → α₁' vx = 0 ∧ α₂' vx = 0 := by
    intro x hx vx hιx
    obtain ⟨h1, h2⟩ := hα_out x hx vx hιx
    dsimp [α₁', α₂']; cases swap_O <;> simp [h1, h2]
  have hO_cov : F.cov (fun σ => S₁ σ * S₂ σ) X_η ≤ 2 * O := by
    rw [hcov_O]
    by_cases hlt : O_12 < O_21
    · have hsw : swap_O = true := decide_eq_true hlt
      have hO_eq : O = O_21 := by dsimp [O, α₁', α₂']; simp [hsw]; rfl
      linarith
    · have hsw : swap_O = false := decide_eq_false hlt
      have hO_eq : O = O_12 := by dsimp [O, α₁', α₂']; simp [hsw]; rfl
      linarith [not_lt.mp hlt, hO_eq]
  have hO_lb : (1 / 2 : ℝ) * H ^ (-P) * N₁' * N₂' < O := by
    rw [mul_assoc ((1 / 2 : ℝ) * H ^ (-P)), hN_prod_eq]
    linarith [htriv, hO_cov]
  have hN'_nn : 0 ≤ N₁' ∧ 0 ≤ N₂' := by
    dsimp [N₁', N₂', α₁', α₂']
    cases swap_O <;> simp [N₁, N₂, hN₁_nn, hN₂_nn]
  have hN₁'_nn : 0 ≤ N₁' := hN'_nn.1
  have hN₂'_nn : 0 ≤ N₂' := hN'_nn.2
  have hO_pos : 0 < O := lt_of_le_of_lt (by positivity) hO_lb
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
  -- Extract `(J1)`, band-cut, and `lem_A_5` at `β`
  obtain ⟨hJ1_A, hJ1_Gc, _⟩ := hJ1β F ι z C₂ r hC₂_60 hr2 hC2r_J1 hHom
  have hBandCut := (h3β F ι z C₂ r hC₂_60 hr1 hC2r_3 hHom).2
  have hI_range_5 : ∀ m ∈ I_bands, 1 ≤ m ∧ 8 * m ≤ r / 20 := fun m hm => by
    obtain ⟨hm_lo, hm_hi⟩ := hI_bounds m hm
    exact ⟨hm_min.trans hm_lo, by omega⟩
  obtain ⟨hA5_part1, hA5_part2⟩ :=
    h5β F rc ι z C₂ r I_bands hC₂_60 hr20 hC2r_5 hHom hI_range_5 hI_sep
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
  -- Step 1(a)-(b) for outer family `O`
  let U₁ (a : V) : ℝ := F.pairMeasure V_Qr (fun v => if v = a then 1 else 0)
  have hU₁_nn : ∀ a, 0 ≤ U₁ a := fun a =>
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun w _ =>
      mul_nonneg (mul_nonneg (embeddedUniform_nonneg _ _ u) (by dsimp only; split_ifs <;> positivity))
        ((pairDeleted_bounds F ∅ u w).1.trans (pairDeleted_bounds F ∅ u w).2.1)
  have hU₁_sum : ∑ a : V, α₁' a * U₁ a = N₁' := by
    dsimp [U₁, N₁', FiniteGraph.pairMeasure]
    have h1 : ∀ a : V,
        (∑ u : V, ∑ w : V, V_Qr u * (if w = a then 1 else 0) * F.pair u w) =
        ∑ u : V, V_Qr u * F.pair u a := by
      intro a
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_eq_single a (fun w _ hw => by simp [hw])
        (fun h0 => absurd (Finset.mem_univ _) h0)]
      simp
    simp_rw [h1, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun a _ => by ring
  have hU₁_rows : ∀ (qx : Site) (vx a : V),
      qx ∈ closedCube z r → ι qx = some vx → α₁' a ≠ 0 →
      F.pair vx a ≤ C_rows * U₁ a := by
    intro qx vx a hqx_r hιx hαa
    let δ_a : V → ℝ := fun v => if v = a then 1 else 0
    have hδ_out : ∀ q ∈ closedCube z (2 * r), ∀ vq, ι q = some vq → δ_a vq = 0 := by
      intro q hq vq hιq
      dsimp [δ_a]
      split_ifs with hEq
      · subst hEq; exfalso; exact hαa (hα'_out q hq vq hιq).1
      · rfl
    have hrows_a := (h4β F ι z C₂ r δ_a hC₂_60 hr20 hC2r_4 hHom
      (fun v => by dsimp [δ_a]; split_ifs <;> positivity) hδ_out).1 qx vx hqx_r hιx |>.2
    have hsum_δ : (∑ v : V, δ_a v * F.pair vx v) = F.pair vx a := by
      rw [Finset.sum_eq_single a (fun v _ hv => by simp [δ_a, hv])
        (fun h0 => absurd (Finset.mem_univ _) h0)]
      simp [δ_a]
    rwa [hsum_δ] at hrows_a
  let HighLoss (D : Finset V) : Prop :=
    C_L * (I_bands.card : ℝ) < ∑ m ∈ I_bands, bandLoss F (F.deleteVertices D) ι z m ν₀
  let Good_O (x y a b : V) (D : Finset V) : Bool :=
    decide (η_F x y ≠ 0 ∧ α₁' a ≠ 0 ∧ 0 < U₁ a ∧
      H ^ (-P₁_O) * U₁ a ≤ F.pairDeleted D x a ∧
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
      have hg : η_F x y ≠ 0 ∧ α₁' a ≠ 0 ∧ 0 < U₁ a ∧
          H ^ (-P₁_O) * U₁ a ≤ F.pairDeleted D x a ∧
          ∑ m ∈ I_bands, bandLoss F (F.deleteVertices D) ι z m ν₀ ≤ C_L * (I_bands.card : ℝ) := by
        simpa [Good_O] using hgood
      obtain ⟨hηxy, hαa, hU1_pos, hpair_lb, hloss_le⟩ := hg
      have hpd_pos : 0 < F.pairDeleted D x a :=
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
      have ha_out8 : ∀ qy ∈ closedCube z (8 * m - 1), ι qy ≠ some a := fun qy hqy hιqy =>
        hαa (hα'_out qy (AppA1Local261GProof.closedCube_mono z (by omega) hqy) a hιqy).1
      let J' := F.deleteVertices D
      have hJF : J'.IsSubgraph F := deleteVertices_isSubgraph F D
      have h20m_C2r : closedCube z (20 * m) ⊆ closedCube z (C₂ * r) :=
        AppA1Local261GProof.closedCube_mono z (by omega)
      have hcut_m := (hBandCut J' z m hJF hm1 h20m_C2r).1 qx x a hqx_m hιx ha_out8
      obtain ⟨hband_ne, hband_dist⟩ := bandSet_nonempty_and_dist z hm1
      have hband_C2r : bandSet z m ⊆ closedCube z (C₂ * r) := fun qy hqy =>
        (mem_closedCube_iff_supDist z qy (C₂ * r)).mpr (by have := (hband_dist qy hqy).2; omega)
      have hbm_eq : J'.pairMeasure (fun q => if q = a then 1 else 0) (embeddedUniform ι (bandSet z m)) =
          ∑ qy ∈ bandSet z m, uniformWeight (bandSet z m) qy * J'.pair a (vxOf qy) :=
        (embeddedWeight_identities ι (bandSet z m) vxOf (fun qy hqy => hι_vx qy (hband_C2r hqy))).2.1
          J' a (uniformWeight (bandSet z m))
      have hbm_ub : J'.pairMeasure (fun q => if q = a then 1 else 0) (embeddedUniform ι (bandSet z m)) ≤
          C_rows * U₁ a := by
        rw [hbm_eq]
        have hUW_sum : ∑ qy ∈ bandSet z m, uniformWeight (bandSet z m) qy = 1 := by
          unfold uniformWeight
          simp only [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul]
          exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hband_ne.card_pos.ne')
        have hpt : ∀ qy ∈ bandSet z m, J'.pair a (vxOf qy) ≤ C_rows * U₁ a := by
          intro qy hqy
          have hqy_r : qy ∈ closedCube z r :=
            (mem_closedCube_iff_supDist z qy r).mpr (by have := (hband_dist qy hqy).2; omega)
          have hJF_pair : J'.pair (vxOf qy) a ≤ F.pair (vxOf qy) a := by
            unfold FiniteGraph.pair FiniteGraph.expect
            have hsp : (spinProd (Pi.single (vxOf qy) 1 + Pi.single a 1) : (V → Bool) → ℝ) =
                (fun σ => spin (σ (vxOf qy)) * spin (σ a)) := by
              funext σ; rw [spinProd_add, spinProd_single, spinProd_single]
            rw [← hsp]
            exact gibbsMean_spinProd_mono J'.J F.J J'.nonneg hJF
              (fun _ => 0) (fun _ => 0) (fun _ => le_rfl) (fun _ => le_rfl) _
          rw [finiteGraph_pair_comm J' a (vxOf qy)]
          exact hJF_pair.trans (hU₁_rows qy (vxOf qy) a hqy_r (hι_vx qy (hband_C2r hqy)) hαa)
        calc ∑ qy ∈ bandSet z m, uniformWeight (bandSet z m) qy * J'.pair a (vxOf qy)
            ≤ ∑ qy ∈ bandSet z m, uniformWeight (bandSet z m) qy * (C_rows * U₁ a) :=
              Finset.sum_le_sum fun qy hqy => mul_le_mul_of_nonneg_left (hpt qy hqy)
                (by unfold uniformWeight; split_ifs; positivity)
          _ = (∑ qy ∈ bandSet z m, uniformWeight (bandSet z m) qy) * (C_rows * U₁ a) :=
              (Finset.sum_mul _ _ _).symm
          _ = C_rows * U₁ a := by rw [hUW_sum, one_mul]
      obtain ⟨ham_pos, hbm_pos, hlog_var⟩ :=
        band_row_variation_of_cut hpM1 (by linarith) hc_A hC_A hP'1 hC_band
          h.critical.criticalA_pos hA_ratio hC_J1 hVar_O F ι vxOf z C₂ r m H (U₁ a) D qx x a
          hH2 hm1 h200m hC₂_60 hrm_H hι_vx hJ1_A hcut_m hqx_m hιx hU1_pos hpair_lb hbm_ub
      have hK1 : 1 ≤ bandLoss F J' ι z m ν₀ :=
        bandLoss_ge_one F J' hJF ι z m ν₀ (h.critical.criticalA_pos m)
      have hlog_nn : 0 ≤ 1 + Real.log H + Real.log (bandLoss F J' ι z m ν₀) :=
        add_nonneg (add_nonneg zero_le_one (Real.log_nonneg hH1)) (Real.log_nonneg hK1)
      exact ⟨ham_pos, hbm_pos, hlog_var.trans
        (mul_le_mul_of_nonneg_right
          ((le_max_right C_var_I C_var_O).trans (le_max_right 1 _)) hlog_nn)⟩
    · -- Non-excluded mass `≥ (3 / 4) * O`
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
          η_F x y * α₁' a * α₂' b * rc.compWeight y b D * (H ^ (-P₁_O) * U₁ a) +
          (if HighLoss D then
            η_F x y * α₁' a * α₂' b * rc.compWeight y b D * (C_rows * U₁ a)
          else 0) := by
        intro x y a b D
        have hw_nn : 0 ≤ η_F x y * α₁' a * α₂' b * rc.compWeight y b D :=
          mul_nonneg (mul_nonneg (mul_nonneg (hηF_nn x y) (hα'_nn a).1) (hα'_nn b).2)
            (rc.compWeight_nonneg y b D)
        have hrhs1_nn : 0 ≤ η_F x y * α₁' a * α₂' b * rc.compWeight y b D *
            (H ^ (-P₁_O) * U₁ a) :=
          mul_nonneg hw_nn (mul_nonneg (Real.rpow_nonneg hH_pos.le _) (hU₁_nn a))
        have hrhs2_nn : 0 ≤ if HighLoss D then
            η_F x y * α₁' a * α₂' b * rc.compWeight y b D * (C_rows * U₁ a) else 0 := by
          split_ifs
          · exact mul_nonneg hw_nn (mul_nonneg (zero_le_one.trans hC_rows) (hU₁_nn a))
          · exact le_rfl
        cases hg : Good_O x y a b D with
        | false =>
          simp only [↓reduceIte]
          by_cases hη0 : η_F x y = 0
          · have h0_t : termO x y a b D = 0 := by dsimp [termO]; simp [hη0]
            rw [h0_t]; linarith
          · by_cases hα0 : α₁' a = 0
            · have h0_t : termO x y a b D = 0 := by dsimp [termO]; simp [hα0]
              rw [h0_t]; linarith
            · obtain ⟨⟨qx, hqx_ϱ, hιx⟩, _⟩ := hηF_supp x y hη0
              have hqx_r : qx ∈ closedCube z r :=
                AppA1Local261GProof.closedCube_mono z (by omega) hqx_ϱ
              have hpd_ub : F.pairDeleted D x a ≤ C_rows * U₁ a :=
                (pairDeleted_bounds F D x a).2.1.trans (hU₁_rows qx x a hqx_r hιx hα0)
              by_cases hU0 : U₁ a ≤ 0
              · have hpd0 : F.pairDeleted D x a = 0 :=
                  le_antisymm (hpd_ub.trans (mul_nonpos_of_nonneg_of_nonpos
                    (zero_le_one.trans hC_rows) hU0))
                    (pairDeleted_bounds F D x a).1
                have h0_t : termO x y a b D = 0 := by dsimp [termO]; simp [hpd0]
                rw [h0_t]; linarith
              · have hU_pos : 0 < U₁ a := not_le.mp hU0
                have hnot : ¬ (H ^ (-P₁_O) * U₁ a ≤ F.pairDeleted D x a ∧
                    ∑ m ∈ I_bands, bandLoss F (F.deleteVertices D) ι z m ν₀ ≤
                      C_L * (I_bands.card : ℝ)) := by
                  intro hboth
                  have ht : Good_O x y a b D = true := by
                    simp [Good_O, hη0, hα0, hU_pos, hboth.1, hboth.2]
                  exact Bool.false_ne_true (hg.symm.trans ht)
                by_cases hlt_p : F.pairDeleted D x a < H ^ (-P₁_O) * U₁ a
                · have h1 : termO x y a b D ≤
                      η_F x y * α₁' a * α₂' b * rc.compWeight y b D * (H ^ (-P₁_O) * U₁ a) :=
                    mul_le_mul_of_nonneg_left hlt_p.le hw_nn
                  linarith
                · have hHL : HighLoss D := by
                    dsimp [HighLoss]
                    by_contra hle_L
                    exact hnot ⟨not_lt.mp hlt_p, not_lt.mp hle_L⟩
                  simp only [hHL, ↓reduceIte]
                  have h2 : termO x y a b D ≤
                      η_F x y * α₁' a * α₂' b * rc.compWeight y b D * (C_rows * U₁ a) :=
                    mul_le_mul_of_nonneg_left hpd_ub hw_nn
                  linarith
        | true =>
          simp only [Bool.true_eq_false, ↓reduceIte]; linarith
      let η₂_F := embeddedWeight ι Q_ϱ η₂
      have hη₂F_nn : ∀ w, 0 ≤ η₂_F w := fun w => by
        dsimp [η₂_F]
        rw [← congrFun hηF_marg2 w]
        exact Finset.sum_nonneg fun u _ => hηF_nn u w
      have hη₂F_sum1 : ∑ y : V, η₂_F y = 1 := by
        rw [(embeddedWeight_identities ι Q_ϱ vxOf (fun q hq => hι_vx q (hQϱ_C2r hq))).1 η₂]
        dsimp [η₂, Q_ϱ]; rw [Finset.sum_comm]; exact hη_sum
      have hη₂F_supp : ∀ y : V, η₂_F y ≠ 0 → ∃ qy ∈ Q_ϱ, ι qy = some y := by
        intro y hne
        by_contra hno
        push Not at hno
        apply hne
        dsimp [η₂_F, embeddedWeight]
        exact Finset.sum_eq_zero fun q hq => by simp [hno q hq]
      have hrows_α₂ : ∀ y : V, η₂_F y ≠ 0 → ∑ b : V, α₂' b * F.pair y b ≤ C_rows * N₂' := by
        intro y hne
        obtain ⟨qy, hqy_ϱ, hιy⟩ := hη₂F_supp y hne
        have hqy_r : qy ∈ closedCube z r :=
          AppA1Local261GProof.closedCube_mono z (by omega) hqy_ϱ
        exact (h4β F ι z C₂ r α₂' hC₂_60 hr20 hC2r_4 hHom
          (fun v => (hα'_nn v).2) (fun q hq vq hιq => (hα'_out q hq vq hιq).2)).1
          qy y hqy_r hιy |>.2
      have hsum_badO1 :
          (∑ x : V, ∑ y : V, ∑ a : V, ∑ b : V, ∑ D : Finset V,
            η_F x y * α₁' a * α₂' b * rc.compWeight y b D * (H ^ (-P₁_O) * U₁ a)) ≤
          (C_O_exc / 2) * H ^ (-P₁_O + C₁ / 2) * N₁' * N₂' := by
        have hfac1 :
            (∑ x : V, ∑ y : V, ∑ a : V, ∑ b : V, ∑ D : Finset V,
              η_F x y * α₁' a * α₂' b * rc.compWeight y b D * (H ^ (-P₁_O) * U₁ a)) =
            H ^ (-P₁_O) * (∑ a : V, α₁' a * U₁ a) *
              (∑ y : V, η₂_F y * (∑ b : V, α₂' b * F.pair y b)) := by
          have hD : ∀ x y a b,
              (∑ D : Finset V,
                η_F x y * α₁' a * α₂' b * rc.compWeight y b D * (H ^ (-P₁_O) * U₁ a)) =
              H ^ (-P₁_O) * (α₁' a * U₁ a) * (η_F x y * (α₂' b * F.pair y b)) := by
            intro x y a b
            calc (∑ D : Finset V,
                  η_F x y * α₁' a * α₂' b * rc.compWeight y b D * (H ^ (-P₁_O) * U₁ a))
                = (η_F x y * α₁' a * α₂' b * (H ^ (-P₁_O) * U₁ a)) *
                    (∑ D : Finset V, rc.compWeight y b D) := by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun D _ => by ring
              _ = _ := by rw [rc.compWeight_sum_eq_pair]; ring
          simp_rw [hD]
          have hr :
              H ^ (-P₁_O) * (∑ a : V, α₁' a * U₁ a) *
                (∑ y : V, η₂_F y * (∑ b : V, α₂' b * F.pair y b)) =
              ∑ y : V, ∑ x : V, ∑ a : V, ∑ b : V,
                H ^ (-P₁_O) * (α₁' a * U₁ a) * (η_F x y * (α₂' b * F.pair y b)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            have hy_eq : η₂_F y = ∑ x : V, η_F x y := (congrFun hηF_marg2 y).symm
            rw [hy_eq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
          rw [hr, Finset.sum_comm]
        rw [hfac1, hU₁_sum]
        have hy_sum_ub : ∑ y : V, η₂_F y * (∑ b : V, α₂' b * F.pair y b) ≤ C_rows * N₂' := by
          calc ∑ y : V, η₂_F y * (∑ b : V, α₂' b * F.pair y b)
              ≤ ∑ y : V, η₂_F y * (C_rows * N₂') := by
                refine Finset.sum_le_sum fun y _ => ?_
                by_cases hy0 : η₂_F y = 0
                · simp [hy0]
                · exact mul_le_mul_of_nonneg_left (hrows_α₂ y hy0) (hη₂F_nn y)
            _ = (∑ y : V, η₂_F y) * (C_rows * N₂') := (Finset.sum_mul _ _ _).symm
            _ = C_rows * N₂' := by rw [hη₂F_sum1, one_mul]
        have hpow_le : H ^ (-P₁_O) ≤ H ^ (-P₁_O + C₁ / 2) :=
          Real.rpow_le_rpow_of_exponent_le hH1 (by linarith)
        have hCr_le : C_rows ≤ C_O_exc / 2 := by
          dsimp [C_O_exc]; linarith [le_max_left C_rows (C_rows * C_tail * √C_J1)]
        calc H ^ (-P₁_O) * N₁' * (∑ y : V, η₂_F y * (∑ b : V, α₂' b * F.pair y b))
            ≤ H ^ (-P₁_O) * N₁' * (C_rows * N₂') :=
              mul_le_mul_of_nonneg_left hy_sum_ub
                (mul_nonneg (Real.rpow_nonneg hH_pos.le _) hN'_nn.1)
          _ = C_rows * H ^ (-P₁_O) * (N₁' * N₂') := by ring
          _ ≤ (C_O_exc / 2) * H ^ (-P₁_O + C₁ / 2) * (N₁' * N₂') :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul hCr_le hpow_le (Real.rpow_nonneg hH_pos.le _)
                  (le_trans (zero_le_one.trans hC_rows) hCr_le))
                (mul_nonneg hN'_nn.1 hN'_nn.2)
          _ = (C_O_exc / 2) * H ^ (-P₁_O + C₁ / 2) * N₁' * N₂' := by ring
      -- Bound `F.pairMeasure η₂_F η₂_F ≤ C_J1 * H ^ C₁ * criticalA r`
      have hpm_η₂ : F.pairMeasure η₂_F η₂_F ≤ C_J1 * H ^ C₁ * criticalA r := by
        rw [(embeddedWeight_identities ι Q_ϱ vxOf (fun q hq => hι_vx q (hQϱ_C2r hq))).2.2 F η₂ η₂]
        have hQϱ_20 : Q_ϱ ⊆ closedCube z (20 * r) :=
          AppA1Local261GProof.closedCube_mono z (by omega)
        have hη₂_nn_site : ∀ q, 0 ≤ η₂ q := fun q => Finset.sum_nonneg fun q' _ => hη_nn q' q
        calc ∑ qx ∈ Q_ϱ, ∑ qy ∈ Q_ϱ, η₂ qx * η₂ qy * F.pair (vxOf qx) (vxOf qy)
            ≤ ∑ qx ∈ Q_ϱ, ∑ qy ∈ Q_ϱ, η₂ qx * η₂ qy * (C_J1 * criticalPair qx qy) := by
              refine Finset.sum_le_sum fun qx hqx => Finset.sum_le_sum fun qy hqy => ?_
              have h1 := hJ1_Gc qx (hQϱ_20 hqx) qy (hQϱ_20 hqy) (vxOf qx) (vxOf qy)
                (hι_vx qx (hQϱ_C2r hqx)) (hι_vx qy (hQϱ_C2r hqy))
              rw [← (criticalPair_eq_sub h.critical qx qy).2] at h1
              exact mul_le_mul_of_nonneg_left h1 (mul_nonneg (hη₂_nn_site qx) (hη₂_nn_site qy))
          _ = C_J1 * (∑ qx ∈ Q_ϱ, ∑ qy ∈ Q_ϱ, η₂ qx * η₂ qy * criticalPair qx qy) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun qx _ => by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun qy _ => by ring
          _ ≤ C_J1 * (H ^ C₁ * criticalA r) :=
              mul_le_mul_of_nonneg_left hη₂_Gc (zero_le_one.trans hC_J1)
          _ = C_J1 * H ^ C₁ * criticalA r := by ring
      have hsum_badO2 :
          (∑ x : V, ∑ y : V, ∑ a : V, ∑ b : V, ∑ D : Finset V,
            if HighLoss D then
              η_F x y * α₁' a * α₂' b * rc.compWeight y b D * (C_rows * U₁ a)
            else 0) ≤
          (C_O_exc / 2) * Real.exp (-(L_O * (I_bands.card : ℝ))) * H ^ (C₁ / 2) * N₁' * N₂' := by
        have hfac2 :
            (∑ x : V, ∑ y : V, ∑ a : V, ∑ b : V, ∑ D : Finset V,
              if HighLoss D then
                η_F x y * α₁' a * α₂' b * rc.compWeight y b D * (C_rows * U₁ a)
              else 0) =
            (C_rows * ∑ a : V, α₁' a * U₁ a) *
              (∑ D : Finset V, if HighLoss D then compWeightMeasure rc η₂_F α₂' D else 0) := by
          unfold compWeightMeasure
          have h1 : ∀ x y a b D,
              (if HighLoss D then
                η_F x y * α₁' a * α₂' b * rc.compWeight y b D * (C_rows * U₁ a)
              else 0) =
              (C_rows * (α₁' a * U₁ a)) *
                (if HighLoss D then η_F x y * α₂' b * rc.compWeight y b D else 0) := by
            intro x y a b D; split_ifs <;> ring
          simp_rw [h1]
          have hr :
              (C_rows * ∑ a : V, α₁' a * U₁ a) *
                (∑ D : Finset V, if HighLoss D then
                  ∑ y : V, ∑ b : V, η₂_F y * α₂' b * rc.compWeight y b D else 0) =
              ∑ y : V, ∑ x : V, ∑ a : V, ∑ b : V, ∑ D : Finset V,
                (C_rows * (α₁' a * U₁ a)) *
                  (if HighLoss D then η_F x y * α₂' b * rc.compWeight y b D else 0) := by
            trans (∑ D : Finset V, ∑ y : V, ∑ x : V, ∑ a : V, ∑ b : V,
              (C_rows * (α₁' a * U₁ a)) *
                (if HighLoss D then η_F x y * α₂' b * rc.compWeight y b D else 0))
            · rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun D _ => ?_
              by_cases hH : HighLoss D
              · simp only [hH, ↓reduceIte]
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun y _ => ?_
                have hy_eq : η₂_F y = ∑ x : V, η_F x y := (congrFun hηF_marg2 y).symm
                have hb_swap :
                    (∑ b : V, η₂_F y * α₂' b * rc.compWeight y b D) =
                    ∑ x : V, ∑ b : V, η_F x y * α₂' b * rc.compWeight y b D := by
                  rw [hy_eq]
                  simp_rw [Finset.sum_mul]
                  exact Finset.sum_comm
                rw [hb_swap, Finset.mul_sum]
                refine Finset.sum_congr rfl fun x _ => ?_
                rw [Finset.mul_sum]
                trans (∑ b : V, ∑ a : V, C_rows * (α₁' a * U₁ a) * (η_F x y * α₂' b * rc.compWeight y b D))
                · refine Finset.sum_congr rfl fun b _ => ?_
                  rw [Finset.mul_sum, Finset.sum_mul]
                · exact Finset.sum_comm
              · simp [hH]
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
          rw [hr, Finset.sum_comm]
        rw [hfac2, hU₁_sum]
        have htail1 := hA5_part1 η₂_F α₂'
          (fun v => ⟨hη₂F_nn v, (hα'_nn v).2⟩)
          (fun y hne => by
            obtain ⟨qy, hqy_ϱ, hιy⟩ := hη₂F_supp y hne
            exact ⟨qy, AppA1Local261GProof.closedCube_mono z (by omega) hqy_ϱ, hιy⟩)
          (fun q hq vq hιq => (hα'_out q hq vq hιq).2)
        have hexp_le : Real.exp (-(L_tot * (I_bands.card : ℝ))) ≤
            Real.exp (-(L_O * (I_bands.card : ℝ))) :=
          Real.exp_le_exp.mpr (neg_le_neg
            (mul_le_mul_of_nonneg_right (le_max_right L_I L_O) (Nat.cast_nonneg _)))
        have hsqrt_η₂ : √(F.pairMeasure η₂_F η₂_F / criticalA r) ≤ √C_J1 * H ^ (C₁ / 2) := by
          have hdiv : F.pairMeasure η₂_F η₂_F / criticalA r ≤ C_J1 * (H ^ (C₁ / 2)) ^ 2 := by
            have hHsq : (H ^ (C₁ / 2)) ^ 2 = H ^ C₁ := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hH_pos.le]
              congr 1; push_cast; ring
            rw [hHsq, div_le_iff₀ hAr_pos]
            exact hpm_η₂
          refine (Real.sqrt_le_sqrt hdiv).trans_eq ?_
          rw [Real.sqrt_mul (zero_le_one.trans hC_J1), Real.sqrt_sq (Real.rpow_nonneg hH_pos.le _)]
        have hCr_le : C_rows * C_tail * √C_J1 ≤ C_O_exc / 2 := by
          dsimp [C_O_exc]; linarith [le_max_right C_rows (C_rows * C_tail * √C_J1)]
        calc (C_rows * N₁') *
              (∑ D : Finset V, if HighLoss D then compWeightMeasure rc η₂_F α₂' D else 0)
            ≤ (C_rows * N₁') *
                (C_tail * Real.exp (-(L_O * (I_bands.card : ℝ))) *
                  (√C_J1 * H ^ (C₁ / 2)) * N₂') :=
              mul_le_mul_of_nonneg_left
                (htail1.trans (mul_le_mul_of_nonneg_right
                  (mul_le_mul
                    (mul_le_mul_of_nonneg_left hexp_le (zero_le_one.trans hC_tail))
                    hsqrt_η₂ (Real.sqrt_nonneg _) (by positivity))
                  hN'_nn.2))
                (mul_nonneg (zero_le_one.trans hC_rows) hN'_nn.1)
          _ = (C_rows * C_tail * √C_J1) * Real.exp (-(L_O * (I_bands.card : ℝ))) *
                H ^ (C₁ / 2) * (N₁' * N₂') := by ring
          _ ≤ (C_O_exc / 2) * Real.exp (-(L_O * (I_bands.card : ℝ))) *
                H ^ (C₁ / 2) * (N₁' * N₂') :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hCr_le (Real.exp_pos _).le)
                  (Real.rpow_nonneg hH_pos.le _))
                (mul_nonneg hN'_nn.1 hN'_nn.2)
          _ = (C_O_exc / 2) * Real.exp (-(L_O * (I_bands.card : ℝ))) *
                H ^ (C₁ / 2) * N₁' * N₂' := by ring
      have hbadO_sum :
          (∑ x : V, ∑ y : V, ∑ a : V, ∑ b : V, ∑ D : Finset V,
            if Good_O x y a b D = false then termO x y a b D else 0) ≤
          (1 / 4 : ℝ) * O := by
        have h1 :
            (∑ x : V, ∑ y : V, ∑ a : V, ∑ b : V, ∑ D : Finset V,
              if Good_O x y a b D = false then termO x y a b D else 0) ≤
            (∑ x : V, ∑ y : V, ∑ a : V, ∑ b : V, ∑ D : Finset V,
              η_F x y * α₁' a * α₂' b * rc.compWeight y b D * (H ^ (-P₁_O) * U₁ a)) +
            (∑ x : V, ∑ y : V, ∑ a : V, ∑ b : V, ∑ D : Finset V,
              if HighLoss D then
                η_F x y * α₁' a * α₂' b * rc.compWeight y b D * (C_rows * U₁ a)
              else 0) := by
          simp_rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
            Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
              Finset.sum_le_sum fun D _ => hbadO_pt x y a b D
        have hexcO := hExc_O H (I_bands.card : ℝ)
          ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hH_H0)))
          hn_log_I
        have hexcO_mul :
            (C_O_exc / 2) * H ^ (-P₁_O + C₁ / 2) * N₁' * N₂' +
              (C_O_exc / 2) * Real.exp (-(L_O * (I_bands.card : ℝ))) * H ^ (C₁ / 2) *
                N₁' * N₂' ≤
            (1 / 8 : ℝ) * H ^ (-P) * N₁' * N₂' := by
          have hm := mul_le_mul_of_nonneg_right hexcO
            (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (mul_nonneg hN'_nn.1 hN'_nn.2))
          linarith
        calc (∑ x : V, ∑ y : V, ∑ a : V, ∑ b : V, ∑ D : Finset V,
                if Good_O x y a b D = false then termO x y a b D else 0)
            ≤ (C_O_exc / 2) * H ^ (-P₁_O + C₁ / 2) * N₁' * N₂' +
                (C_O_exc / 2) * Real.exp (-(L_O * (I_bands.card : ℝ))) * H ^ (C₁ / 2) *
                  N₁' * N₂' :=
              h1.trans (add_le_add hsum_badO1 hsum_badO2)
          _ ≤ (1 / 8 : ℝ) * H ^ (-P) * N₁' * N₂' := hexcO_mul
          _ ≤ (1 / 4 : ℝ) * O := by linarith [hO_lb]
      linarith [hO_split, hbadO_sum]
  -- Step 2: Apply the weighted joining estimate (`htubeβ`)
  have hemb_supp : ∀ (S : Finset Site) (w : Site → ℝ) (v : V),
      embeddedWeight ι S w v ≠ 0 → ∃ q ∈ S, ι q = some v := by
    intro S w v hne
    by_contra hno
    push Not at hno
    apply hne
    unfold embeddedWeight
    exact Finset.sum_eq_zero fun q hq => by simp [hno q hq]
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
      hnη rfl rfl (Or.inl rfl)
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
        obtain ⟨h1, h2⟩ := hα'_out q hq v hιq
        exact hv.elim (fun hne => hne h1) (fun hne => hne h2))
      hI_pos hO_pos
      (AppAB4.hI_pow_lb h.critical hpM1 hc_A hc_d hc_b hc_I
        (fun u v hu huv => (hA_ratio u v hu huv).1)
        (fun u v hu huv => (hd_ratio u v hu huv).1)
        hs1 hrat_16 hrat_sr hH_pos hrs_ub hb_lo hI_lb)
      (.inl hO_lb.le) hGood_I hGood_O
  -- Step 3: Return to the bond (`AppA1Local261GSteps.thm_A_1_step3_return_to_bond`)
  let Y_F : (V → Bool) → ℝ := fun σ => linearSpin π₁_F σ * linearSpin π₂_F σ
  have hJoined_cov : c_J * (I * O) / criticalA r ^ 2 ≤ F.cov Y_F (fun σ => S₁ σ * S₂ σ) := by
    refine hJoined_M.trans ?_
    dsimp [Y_F]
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
  have hZ_ext : ∀ σ₁ σ₂ : V → Bool,
      (∀ v : V, ¬ p_cond v → σ₁ v = σ₂ v) → S₁ σ₁ * S₂ σ₁ = S₁ σ₂ * S₂ σ₂ := by
    intro σ₁ σ₂ hEq
    have hlin : ∀ α : V → ℝ, (∀ q ∈ closedCube z (2 * r), ∀ a, ι q = some a → α a = 0) →
        linearSpin α σ₁ = linearSpin α σ₂ := by
      intro α hα0
      unfold linearSpin
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hpv : p_cond v
      · obtain ⟨q, hq_2r, hιq⟩ := hp_sub v hpv
        rw [hα0 q hq_2r v hιq, zero_mul, zero_mul]
      · rw [hEq v hpv]
    dsimp [S₁, S₂]
    rw [hlin α₁ (fun q hq a hιa => (hα_out q hq a hιa).1),
        hlin α₂ (fun q hq a hιa => (hα_out q hq a hιa).2)]
  have herr_nn : 0 ≤ C_ope * b * bondNorm (r : ℝ) * ((s : ℝ) / (r : ℝ)) ^ ω :=
    mul_nonneg (mul_nonneg (mul_nonneg hC_ope.le hb_pos.le) hdr_pos.le)
      (Real.rpow_nonneg (by positivity) _)
  have hcov_diff := (AppA1Local261GProof.homogeneous_cov_bound_of_condMean
    F p_cond (fun σ => Y_F σ - b * B_e σ) (fun σ => S₁ σ * S₂ σ) c_star
    (C_ope * b * bondNorm (r : ℝ) * ((s : ℝ) / (r : ℝ)) ^ ω)
    herr_nn hZ_ext hOPE_cond).2
  rw [cov_sub_const_mul_left F Y_F B_e (fun σ => S₁ σ * S₂ σ) b] at hcov_diff
  have hBond_step3 :
      F.cov Y_F (fun σ => S₁ σ * S₂ σ) ≤
        b * F.cov (fun σ => S₁ σ * S₂ σ) B_e +
          (2 * C_ope) * b * bondNorm (r : ℝ) * ((s : ℝ) / (r : ℝ)) ^ ω *
            F.expect (fun σ => |S₁ σ * S₂ σ|) := by
    have h1 := (le_abs_self _).trans hcov_diff
    rw [hcov_symm B_e (fun σ => S₁ σ * S₂ σ)] at h1
    linarith
  have hE_abs :
      F.expect (fun σ => |S₁ σ * S₂ σ|) ≤ H ^ (2 * C₁) * (N₁ * N₂ / criticalA r) := by
    have hcs := expect_abs_mul_le_sqrt_mul_sqrt F S₁ S₂
    have hf1 : √(F.expect (fun σ => S₁ σ ^ 2)) ≤ H ^ C₁ * N₁ / √(criticalA r) := by
      have hpos : 0 < H ^ (-C₁) * √(criticalA r) :=
        mul_pos (Real.rpow_pos_of_pos hH_pos _) (Real.sqrt_pos.mpr hAr_pos)
      have hm := (le_div_iff₀' hpos).mpr hfloor₁
      refine hm.trans_eq ?_
      rw [div_eq_mul_inv, mul_inv, Real.rpow_neg hH_pos.le, inv_inv]
      ring
    have hf2 : √(F.expect (fun σ => S₂ σ ^ 2)) ≤ H ^ C₁ * N₂ / √(criticalA r) := by
      have hpos : 0 < H ^ (-C₁) * √(criticalA r) :=
        mul_pos (Real.rpow_pos_of_pos hH_pos _) (Real.sqrt_pos.mpr hAr_pos)
      have hm := (le_div_iff₀' hpos).mpr hfloor₂
      refine hm.trans_eq ?_
      rw [div_eq_mul_inv, mul_inv, Real.rpow_neg hH_pos.le, inv_inv]
      ring
    calc F.expect (fun σ => |S₁ σ * S₂ σ|)
        ≤ (H ^ C₁ * N₁ / √(criticalA r)) * (H ^ C₁ * N₂ / √(criticalA r)) :=
          hcs.trans (mul_le_mul hf1 hf2 (Real.sqrt_nonneg _) (by positivity))
      _ = (H ^ C₁ * H ^ C₁) * (N₁ * N₂ / (√(criticalA r)) ^ 2) := by ring
      _ = H ^ (2 * C₁) * (N₁ * N₂ / criticalA r) := by
          rw [← Real.rpow_add hH_pos, show C₁ + C₁ = 2 * C₁ by ring, Real.sq_sqrt hAr_pos.le]
  have hH_large : 4 * (2 * C_ope) / (c_J * (c_I / 2)) ≤ H ^ (1 + ω) := by
    have hH_c : 4 * (2 * C_ope) / (c_J * (c_I / 2)) ≤ H :=
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans hH_H0))))
    calc 4 * (2 * C_ope) / (c_J * (c_I / 2)) ≤ H := hH_c
      _ = H ^ (1 : ℝ) := (Real.rpow_one H).symm
      _ ≤ H ^ (1 + ω) := Real.rpow_le_rpow_of_exponent_le hH1 (by linarith)
  exact AppA1Local261GSteps.thm_A_1_step3_return_to_bond
    hAr_pos hdr_pos hb_pos hN₁_nn hN₂_nn hH1 hω (half_pos hc_I) hc_J
    (mul_pos zero_lt_two hC_ope) hO_pos.le hO_cov hI_lb hJoined_cov hBond_step3 hE_abs
    (by positivity) hsr_ub hH_large

end IsingOrderedGap.AppAFull
