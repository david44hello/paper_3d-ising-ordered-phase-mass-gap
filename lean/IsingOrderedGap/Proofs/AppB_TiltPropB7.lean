-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Earlier material and modification notices are listed in NOTICE.
module

public import IsingOrderedGap.Proofs.AppB_TerminalShell

/-! # The shell and ray bounds for the patch tilt

The shell estimate is adapted to use the lattice comparison through interpolation.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped BigOperators ENNReal

namespace IsingOrderedGap
namespace AppBTiltPropB7
section LemmaB11Shell

/-! ### 4.3. Lemma B.11 (`tilt:shell`) Complete Proof -/

set_option maxHeartbeats 2600000 in
/-- **Adaptation of Lemma B.11 (`tilt:shell`), summed over patches on the shell defined by `shellSet`.**
given the fixed sub-scale `r_sub` comparable to `r` (`r ≤ K_sh * r_sub`, `20 * r_sub ≤ r`),
`∑_i ∑_{x ∈ Q_{4r}(z_i)} π_i(x) w_x ≤ C₁ C₃ u₀ A_r^{1/2} n + C₁ ϑ^8 A_r^{1/2} n + C_ϑ ∑_i avg_{S_i} w`. -/
theorem lem_B_11_tilt_shell {β β' u₀ C₃ C_loc C_therm C_lat C_sep C_A K_A ϑ : ℝ}
    {ℓ₀ K_sh r r_sub n : ℕ} {z : Fin n → Site} {π : Fin n → Site → ℝ}
    (hβc_nn : 0 ≤ criticalCoupling) (hβ'_lo : criticalCoupling ≤ β') (hβ'_hi : β' ≤ β)
    (hu₀_pos : 0 < u₀) (hC₃ : 1 ≤ C₃)
    (hC_loc : 0 < C_loc) (hC_therm : 0 < C_therm) (hC_sep : 0 < C_sep)
    (hC_A : 0 < C_A) (hK_A : 0 < K_A)
    (hℓ₀ : 2 ≤ ℓ₀) (hK_sh : 1 ≤ K_sh)
    (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1 / 100)
    (hr_sub_large : 2 * (ℓ₀ : ℝ) / ϑ ≤ (r_sub : ℝ))
    (hr_le_K : r ≤ K_sh * r_sub) (h20r_sub : 20 * r_sub ≤ r)
    (hAr_pos : 0 < criticalA r)
    (hA_all_pos : ∀ s : ℕ, 0 < criticalA s)
    (hAr_sub_le : criticalA r_sub ≤ K_A * criticalA r)
    (hA_ratio : ∀ s s' : ℕ, 1 ≤ s → s ≤ s' →
      criticalA s' / criticalA s ≤ C_A * ((s' : ℝ) / (s : ℝ)) ^ (2 : ℝ))
    (hplus_β' : Tendsto (fun M : ℕ => plusBoxLaw β' (cube M) 0) atTop (𝓝 (plusState β')))
    (hfree_β' : Tendsto (fun M : ℕ => boxLaw β' (cube M) 0) atTop (𝓝 (fieldState β' 0)))
    (hfree_β : Tendsto (fun M : ℕ => boxLaw β (cube M) 0) atTop (𝓝 (fieldState β 0)))
    (hpair_eq : ∀ x y : Site, plusPair β x y = stateCorr β 2 ![x, y])
    (hloc_β' : ∀ x : Site,
      boxMean β' (closedCube x r_sub) (boundaryField β' (closedCube x r_sub) fun _ => 1) x ≤
        C_loc * √(criticalA r_sub))
    (hsep_β' : ∀ (y : Site) (J_lat : Site → Site → ℝ), IsCoupling 0 β' J_lat →
      ∀ (B_lat : Finset Site), B_lat ⊆ closedCube y r_sub →
        ∀ (g_lat : Site → ℝ) (τ : Site → Bool),
          |logOdds (couplingLaw J_lat (closedCube y (4 * r_sub - 1)) g_lat : Measure _)
            B_lat (closedCube y (4 * r_sub - 1) \ openCube y (4 * r_sub - 1)) τ| ≤ C_sep)
    (hcoef : C_therm = Real.exp (6 * C_sep) * C_lat)
    (htherm_β : ∀ b : ℕ, ⌊ϑ * (r_sub : ℝ)⌋₊ ≤ b → ℓ₀ * b ≤ r_sub →
      LatticeShellAt β' ℓ₀ b C_lat)
    (hpatch : ∀ i : Fin n, (∀ x : Site, 0 ≤ π i x) ∧
      (∀ x : Site, x ∉ closedCube (z i) (4 * r) → π i x = 0) ∧
      (∑ x ∈ closedCube (z i) (4 * r), π i x = 1) ∧
      (∑ x ∈ closedCube (z i) (4 * r), ∑ y ∈ closedCube (z i) (4 * r),
        π i x * π i y * plusPair β x y ≤ C₃ * criticalA r))
    (hsep_patches : ∀ i j : Fin n, i ≠ j → 100 * (r : ℝ) ≤ (supDist (z i) (z j) : ℝ)) :
    let u := u₀ * (criticalA r) ^ (-(1 / 2 : ℝ))
    let C₁_out : ℝ :=
      max 2 (54 * (10 * (K_sh : ℝ) + 16) ^ 2 * (C_loc * √K_A) *
        (2 * (ℓ₀ : ℝ)) ^ 10 * (2 * Real.exp (8 * C_sep)))
    let C_ϑ_out : ℝ :=
      54 * (10 * (K_sh : ℝ) + 16) ^ 2 * (C_loc * C_therm * √C_A) *
        (10 * (K_sh : ℝ) + 21) ^ 3 * 32 * ϑ ^ (-(7 : ℝ))
    (∑ i : Fin n, ∑ x ∈ closedCube (z i) (4 * r), π i x * tiltW β' u r z π x) ≤
      C₁_out * C₃ * u₀ * √(criticalA r) * (n : ℝ) +
      C₁_out * ϑ ^ 8 * √(criticalA r) * (n : ℝ) +
      C_ϑ_out * ∑ i : Fin n,
        ((shellSet r r_sub (z i)).card : ℝ)⁻¹ *
          ∑ w ∈ shellSet r r_sub (z i), tiltW β' u r z π w := by
  intro u C₁_out C_ϑ_out
  have hβ'_nn : 0 ≤ β' := hβc_nn.trans hβ'_lo
  have hu_nn : 0 ≤ u := by dsimp [u]; positivity
  have hπ0 : ∀ j x, 0 ≤ π j x := fun j => (hpatch j).1
  have hπ1 : ∀ j, ∑ x ∈ closedCube (z j) (4 * r), π j x = 1 := fun j => (hpatch j).2.2.1
  -- Basic scale arithmetic for `r_sub`, `b = ⌊ϑ * r_sub⌋₊`, `r_rad = 5 * r + 7 * r_sub`, `m`:
  have hϑr_ge4 : 4 ≤ ϑ * (r_sub : ℝ) := by
    have h1 := (div_le_iff₀ hϑ0).mp hr_sub_large
    have h2 : (2 : ℝ) ≤ (ℓ₀ : ℝ) := by exact_mod_cast hℓ₀
    nlinarith
  have hr_sub1 : 1 ≤ r_sub := by
    have : (4 : ℝ) < (r_sub : ℝ) := by nlinarith
    have h1 : (1 : ℝ) ≤ (r_sub : ℝ) := by linarith
    exact_mod_cast h1
  have hr_pos_nat : 1 ≤ r := by omega
  let b : ℕ := ⌊ϑ * (r_sub : ℝ)⌋₊
  have hb_ge2 : 2 ≤ b := Nat.le_floor (by norm_num; linarith)
  have hb1 : 1 ≤ b := by omega
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb1
  have hb_le_real : (b : ℝ) ≤ ϑ * (r_sub : ℝ) := Nat.floor_le (by positivity)
  have hb_gt_real : ϑ * (r_sub : ℝ) - 1 < (b : ℝ) := by
    have := Nat.lt_floor_add_one (ϑ * (r_sub : ℝ)); linarith
  have hb_ge_half : (ϑ / 2) * (r_sub : ℝ) ≤ (b : ℝ) := by linarith
  have hb_lt_rsub : b < r_sub := by
    have : (b : ℝ) < (r_sub : ℝ) := by nlinarith
    exact_mod_cast this
  have hrsub_div_b : (r_sub : ℝ) / (b : ℝ) ≤ 2 / ϑ := by
    rw [div_le_div_iff₀ hb_pos hϑ0]; linarith
  let r_rad : ℕ := 5 * r + 7 * r_sub
  have h2b_le_rad : 2 * b ≤ r_rad := by omega
  have hrad_div_b : ((r_rad + b : ℕ) : ℝ) / (b : ℝ) ≤ (10 * (K_sh : ℝ) + 16) / ϑ := by
    have hnum : ((r_rad + b : ℕ) : ℝ) ≤ (5 * (K_sh : ℝ) + 8) * (r_sub : ℝ) := by
      have hnat : r_rad + b ≤ (5 * K_sh + 8) * r_sub := by
        dsimp [r_rad]; nlinarith
      exact_mod_cast hnat
    calc ((r_rad + b : ℕ) : ℝ) / (b : ℝ)
        ≤ ((5 * (K_sh : ℝ) + 8) * (r_sub : ℝ)) / (b : ℝ) :=
          div_le_div_of_nonneg_right hnum hb_pos.le
      _ = (5 * (K_sh : ℝ) + 8) * ((r_sub : ℝ) / (b : ℝ)) := by ring
      _ ≤ (5 * (K_sh : ℝ) + 8) * (2 / ϑ) :=
          mul_le_mul_of_nonneg_left hrsub_div_b (by positivity)
      _ = (10 * (K_sh : ℝ) + 16) / ϑ := by ring
  let m : ℕ := Nat.log ℓ₀ (r_sub / b)
  have hsm_le : ∀ j ≤ m, ℓ₀ ^ j * b ≤ r_sub := by
    intro j hj
    have hpow : ℓ₀ ^ j ≤ ℓ₀ ^ m := Nat.pow_le_pow_right (by omega) hj
    have hlog_le : ℓ₀ ^ m ≤ r_sub / b :=
      Nat.pow_log_le_self ℓ₀ (Nat.div_pos hb_lt_rsub.le (by omega)).ne'
    exact (Nat.mul_le_mul_right b (hpow.trans hlog_le)).trans (Nat.div_mul_le_self r_sub b)
  have hrem_pow : (ℓ₀ : ℝ) ^ (-(10 * (m : ℝ))) ≤ (2 * (ℓ₀ : ℝ)) ^ 10 * ϑ ^ 10 := by
    have hlt_next : r_sub / b < ℓ₀ ^ (m + 1) :=
      Nat.lt_pow_succ_log_self (by omega : 1 < ℓ₀) (r_sub / b)
    have hdiv_ge1 : 1 ≤ r_sub / b := Nat.div_pos hb_lt_rsub.le (by omega)
    have h1 : (r_sub : ℝ) < ((r_sub / b + 1 : ℕ) : ℝ) * (b : ℝ) := by
      have hmod : r_sub < (r_sub / b + 1) * b := by
        have := Nat.div_add_mod r_sub b
        have := Nat.mod_lt r_sub (by omega : 0 < b)
        nlinarith
      exact_mod_cast hmod
    have h2 : ((r_sub / b + 1 : ℕ) : ℝ) ≤ 2 * ((r_sub / b : ℕ) : ℝ) := by
      have : r_sub / b + 1 ≤ 2 * (r_sub / b) := by omega
      exact_mod_cast this
    have h3 : ((r_sub / b : ℕ) : ℝ) ≤ (ℓ₀ : ℝ) * ((ℓ₀ : ℝ) ^ m) := by
      have : r_sub / b ≤ ℓ₀ * ℓ₀ ^ m := by rw [pow_succ'] at hlt_next; exact hlt_next.le
      exact_mod_cast this
    have h23 : ((r_sub / b + 1 : ℕ) : ℝ) ≤ 2 * (ℓ₀ : ℝ) * ((ℓ₀ : ℝ) ^ m) := by linarith
    have h4 : (1 : ℝ) ≤ 2 * (ℓ₀ : ℝ) * ((ℓ₀ : ℝ) ^ m) * ϑ := by
      have hrsub_pos : (0 : ℝ) < (r_sub : ℝ) := Nat.cast_pos.mpr hr_sub1
      have h5 : (r_sub : ℝ) ≤ (2 * (ℓ₀ : ℝ) * ((ℓ₀ : ℝ) ^ m)) * (ϑ * (r_sub : ℝ)) := by
        calc (r_sub : ℝ) ≤ ((r_sub / b + 1 : ℕ) : ℝ) * (b : ℝ) := h1.le
          _ ≤ (2 * (ℓ₀ : ℝ) * ((ℓ₀ : ℝ) ^ m)) * (ϑ * (r_sub : ℝ)) :=
              mul_le_mul h23 hb_le_real hb_pos.le (by positivity)
      nlinarith
    have hℓm_pos : 0 < (ℓ₀ : ℝ) ^ m := by positivity
    have hbase : (ℓ₀ : ℝ) ^ (-(m : ℝ)) ≤ 2 * (ℓ₀ : ℝ) * ϑ := by
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
      exact (inv_le_iff_one_le_mul₀ hℓm_pos).mpr (by linarith)
    have hrpow10 : (ℓ₀ : ℝ) ^ (-(10 * (m : ℝ))) = ((ℓ₀ : ℝ) ^ (-(m : ℝ))) ^ (10 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1; push_cast; ring
    rw [hrpow10, ← mul_pow]
    exact pow_le_pow_left₀ (Real.rpow_nonneg (by positivity) _) hbase 10
  -- Single-patch inequality for each `i : Fin n`:
  have hsingle : ∀ i : Fin n,
      (∑ x ∈ closedCube (z i) (4 * r), π i x * tiltW β' u r z π x) ≤
        C₁_out * C₃ * u₀ * √(criticalA r) +
        C₁_out * ϑ ^ 8 * √(criticalA r) +
        C_ϑ_out * (((shellSet r r_sub (z i)).card : ℝ)⁻¹ *
          ∑ w ∈ shellSet r r_sub (z i), tiltW β' u r z π w) := by
    intro i
    obtain ⟨Y_cov, hY_sub, hY_cov, hY_card⟩ := exists_surface_cover (z i) hb1 h2b_le_rad
    have hY_card_ub : (Y_cov.card : ℝ) ≤ 54 * (10 * (K_sh : ℝ) + 16) ^ 2 * ϑ ^ (-(2 : ℝ)) := by
      have hsq : (((r_rad + b : ℕ) : ℝ) / (b : ℝ)) ^ 2 ≤ ((10 * (K_sh : ℝ) + 16) / ϑ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hrad_div_b 2
      calc (Y_cov.card : ℝ) ≤ 54 * (((r_rad + b : ℕ) : ℝ) / (b : ℝ)) ^ 2 := hY_card
        _ ≤ 54 * ((10 * (K_sh : ℝ) + 16) / ϑ) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (by norm_num)
        _ = 54 * (10 * (K_sh : ℝ) + 16) ^ 2 * ϑ ^ (-(2 : ℝ)) := by
            rw [div_pow, div_eq_mul_inv, Real.rpow_neg hϑ0.le, Real.rpow_two]; ring
    obtain ⟨hcard_sh_ge1, hcard_sh_ub⟩ := shellSet_card_bounds hr_sub1 hr_le_K (z i)
    -- Pass from finite box `cube M` to `M → ∞`:
    have ht_w : ∀ w : Site,
        Tendsto (fun M : ℕ =>
          gibbsMean (fun u_v v_v : cube M => coupling β' u_v.1 v_v.1)
            (fun v : cube M => boundaryField β' (cube M) (fun _ => 1) v.1 + u * patchField r z π v.1)
            (fun τ => spin (extend (cube M) τ w)) -
          gibbsMean (fun u_v v_v : cube M => coupling β' u_v.1 v_v.1)
            (fun v : cube M => boundaryField β' (cube M) (fun _ => 1) v.1 + -u * patchField r z π v.1)
            (fun τ => spin (extend (cube M) τ w)))
          atTop (𝓝 (tiltW β' u r z π w)) := fun w =>
      (tendsto_boxTilt_spin (b := u) hplus_β' hπ0 hπ1 w).sub
        (tendsto_boxTilt_spin (b := -u) hplus_β' hπ0 hπ1 w)
    have ht_lhs := tendsto_finsetSum (closedCube (z i) (4 * r)) fun x _ =>
      (tendsto_const_nhds (x := π i x)).mul (ht_w x)
    have ht_rhs :=
      (tendsto_const_nhds
        (x := C₁_out * C₃ * u₀ * √(criticalA r) + C₁_out * ϑ ^ 8 * √(criticalA r))).add
        ((tendsto_const_nhds (x := C_ϑ_out)).mul
          ((tendsto_const_nhds (x := ((shellSet r r_sub (z i)).card : ℝ)⁻¹)).mul
            (tendsto_finsetSum (shellSet r r_sub (z i)) fun w _ => ht_w w)))
    refine le_of_tendsto_of_tendsto ht_lhs ht_rhs ?_
    filter_upwards [eventually_ge_atTop
      (max (patchSupportRadius r z) (supNorm (z i) + 5 * r + 30 * r_sub + 5))] with M hM
    have hM_supp : patchSupportRadius r z ≤ M := (le_max_left _ _).trans hM
    have hM_zi : closedCube (z i) (5 * r + 28 * r_sub + 2) ⊆ cube M :=
      closedCube_subset_cube (by have := (le_max_right _ _).trans hM; omega)
    let J_M : cube M → cube M → ℝ := fun u_v v_v => coupling β' u_v.1 v_v.1
    let g_plus : cube M → ℝ := fun v => boundaryField β' (cube M) (fun _ => 1) v.1
    let w_M (w : Site) : ℝ :=
      gibbsMean J_M (fun v => g_plus v + u * patchField r z π v.1)
        (fun τ => spin (extend (cube M) τ w)) -
      gibbsMean J_M (fun v => g_plus v + -u * patchField r z π v.1)
        (fun τ => spin (extend (cube M) τ w))
    let w_wo (w : Site) : ℝ :=
      gibbsMean J_M (fun v => g_plus v + u * patchFieldWithout i r z π v.1)
        (fun τ => spin (extend (cube M) τ w)) -
      gibbsMean J_M (fun v => g_plus v + -u * patchFieldWithout i r z π v.1)
        (fun τ => spin (extend (cube M) τ w))
    have hw_M_nn : ∀ w ∈ cube M, 0 ≤ w_M w := by
      intro w hwM
      dsimp [w_M]
      have hex : (fun τ : cube M → Bool => spin (extend (cube M) τ w)) =
          fun τ => spin (τ ⟨w, hwM⟩) := by funext τ; exact congrArg spin (extend_cube_of_mem τ hwM)
      rw [hex, sub_nonneg]
      exact spinMean_mono J_M (fun u_v v_v => coupling_nonneg' hβ'_nn u_v.1 v_v.1)
        (fun v => by
          have := mul_nonneg hu_nn (patchField_nonneg r z hπ0 v.1); linarith) ⟨w, hwM⟩
    have hw_wo_le_wM : ∀ w ∈ cube M, w_wo w ≤ w_M w := by
      intro w hwM
      dsimp [w_wo, w_M]
      have hex : (fun τ : cube M → Bool => spin (extend (cube M) τ w)) =
          fun τ => spin (τ ⟨w, hwM⟩) := by funext τ; exact congrArg spin (extend_cube_of_mem τ hwM)
      rw [hex]
      have hhi : spinMean J_M (fun v => g_plus v + u * patchFieldWithout i r z π v.1) ⟨w, hwM⟩ ≤
          spinMean J_M (fun v => g_plus v + u * patchField r z π v.1) ⟨w, hwM⟩ :=
        spinMean_mono J_M (fun u_v v_v => coupling_nonneg' hβ'_nn u_v.1 v_v.1)
          (fun v => by
            rw [patchField_split i r z π v.1]
            have := mul_nonneg hu_nn (singlePatchField_nonneg i r z hπ0 v.1); linarith) ⟨w, hwM⟩
      have hlo : spinMean J_M (fun v => g_plus v + -u * patchField r z π v.1) ⟨w, hwM⟩ ≤
          spinMean J_M (fun v => g_plus v + -u * patchFieldWithout i r z π v.1) ⟨w, hwM⟩ :=
        spinMean_mono J_M (fun u_v v_v => coupling_nonneg' hβ'_nn u_v.1 v_v.1)
          (fun v => by
            rw [patchField_split i r z π v.1]
            have := mul_nonneg hu_nn (singlePatchField_nonneg i r z hπ0 v.1); linarith) ⟨w, hwM⟩
      unfold spinMean at hhi hlo
      linarith
    -- Step 1: Patch-`i` removal cost via Ding–Song–Sun:
    have hdss_patch :
        (∑ x ∈ closedCube (z i) (4 * r), π i x * w_M x) ≤
          (∑ x ∈ closedCube (z i) (4 * r), π i x * w_wo x) +
            C₁_out * C₃ * u₀ * √(criticalA r) := by
      have hsub_4r : closedCube (z i) (4 * r) ⊆ cube M := patch_closedCube_subset_cube hM_supp i
      have hpt_dss : ∀ x ∈ closedCube (z i) (4 * r),
          w_M x ≤ w_wo x + 2 * u * ∑ y ∈ closedCube (z i) (4 * r), π i y * plusPair β x y := by
        intro x hx
        have hxM : x ∈ cube M := hsub_4r hx
        have hex_x : (fun τ : cube M → Bool => spin (extend (cube M) τ x)) =
            fun τ => spin (τ ⟨x, hxM⟩) := by funext τ; exact congrArg spin (extend_cube_of_mem τ hxM)
        have hd1 := (dss_cor_1_3_spinMean_diff J_M
          (fun u_v v_v => coupling_symm' β' u_v.1 v_v.1)
          (fun u_v => coupling_self' β' u_v.1)
          (fun u_v v_v => coupling_nonneg' hβ'_nn u_v.1 v_v.1)
          (fun v => g_plus v + u * patchFieldWithout i r z π v.1)
          (fun v => u * singlePatchField i r z π v.1)
          (fun v => mul_nonneg hu_nn (singlePatchField_nonneg i r z hπ0 v.1))
          ⟨x, hxM⟩).2
        have hd2 := (dss_cor_1_3_spinMean_diff J_M
          (fun u_v v_v => coupling_symm' β' u_v.1 v_v.1)
          (fun u_v => coupling_self' β' u_v.1)
          (fun u_v v_v => coupling_nonneg' hβ'_nn u_v.1 v_v.1)
          (fun v => g_plus v + -u * patchField r z π v.1)
          (fun v => u * singlePatchField i r z π v.1)
          (fun v => mul_nonneg hu_nn (singlePatchField_nonneg i r z hπ0 v.1))
          ⟨x, hxM⟩).2
        have hf1 : (fun v : cube M => g_plus v + u * patchFieldWithout i r z π v.1 + u * singlePatchField i r z π v.1) =
            fun v => g_plus v + u * patchField r z π v.1 := by
          funext v; rw [patchField_split i r z π v.1]; ring
        have hf2 : (fun v : cube M => g_plus v + -u * patchField r z π v.1 + u * singlePatchField i r z π v.1) =
            fun v => g_plus v + -u * patchFieldWithout i r z π v.1 := by
          funext v; rw [patchField_split i r z π v.1]; ring
        rw [hf1] at hd1; rw [hf2] at hd2
        have hsum_pair :
            (∑ v : cube M, (u * singlePatchField i r z π v.1) *
              gibbsMean J_M (fun _ => 0) (fun σ => spin (σ ⟨x, hxM⟩) * spin (σ v))) ≤
            u * ∑ y ∈ closedCube (z i) (4 * r), π i y * plusPair β x y := by
          have h1 : (∑ v : cube M, (u * singlePatchField i r z π v.1) *
              gibbsMean J_M (fun _ => 0) (fun σ => spin (σ ⟨x, hxM⟩) * spin (σ v))) =
              u * ∑ y ∈ cube M, singlePatchField i r z π y *
                boxExpect β' (cube M) 0 (fun σ => spin (σ x) * spin (σ y)) := by
            rw [Finset.mul_sum, ← Finset.sum_coe_sort (cube M)]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [mul_assoc]; congr 1; congr 1
            unfold boxExpect
            have hg0 : (fun w : cube M => (0 : Site → ℝ) w.1) = (fun _ => 0) := rfl
            rw [hg0]
            refine congrArg (gibbsMean (fun u_v v_v : cube M => coupling β' u_v.1 v_v.1) (fun _ => 0))
              (funext fun τ => ?_)
            have h1' : extend (cube M) τ x = τ ⟨x, hxM⟩ := extend_cube_of_mem τ hxM
            have h2' : extend (cube M) τ v.1 = τ v := extend_cube_of_mem τ v.2
            dsimp only; rw [h1', h2']
          rw [h1, ← Finset.sum_subset hsub_4r]
          · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y hy => ?_) hu_nn
            simp only [singlePatchField, hy, ↓reduceIte]
            refine mul_le_mul_of_nonneg_left ?_ (hπ0 i y)
            have hle1 := boxExpect_zero_pair_le_stateCorr hβ'_nn hfree_β' hxM (hsub_4r hy)
            have hle2 := stateCorr_pair_mono hβ'_nn hβ'_hi hfree_β' hfree_β x y
            rw [hpair_eq x y]; exact hle1.trans hle2
          · intro y _ hnot; simp [singlePatchField, hnot]
        dsimp [w_M, w_wo]; rw [hex_x]
        unfold spinMean at hd1 hd2
        linarith
      calc (∑ x ∈ closedCube (z i) (4 * r), π i x * w_M x)
          ≤ ∑ x ∈ closedCube (z i) (4 * r),
              π i x * (w_wo x + 2 * u * ∑ y ∈ closedCube (z i) (4 * r), π i y * plusPair β x y) :=
            Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hpt_dss x hx) (hπ0 i x)
        _ = (∑ x ∈ closedCube (z i) (4 * r), π i x * w_wo x) +
              2 * u * ∑ x ∈ closedCube (z i) (4 * r), ∑ y ∈ closedCube (z i) (4 * r),
                π i x * π i y * plusPair β x y := by
            simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun x _ => ?_
            exact Finset.sum_congr rfl fun y _ => by ring
        _ ≤ (∑ x ∈ closedCube (z i) (4 * r), π i x * w_wo x) + 2 * u * (C₃ * criticalA r) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left (hpatch i).2.2.2 (by positivity))
        _ ≤ (∑ x ∈ closedCube (z i) (4 * r), π i x * w_wo x) +
              C₁_out * C₃ * u₀ * √(criticalA r) := by
            have hu_Ar : u * criticalA r = u₀ * √(criticalA r) := by
              dsimp [u]
              rw [Real.rpow_neg hAr_pos.le, ← Real.sqrt_eq_rpow]
              have hs : 0 < √(criticalA r) := Real.sqrt_pos.mpr hAr_pos
              calc u₀ * (√(criticalA r))⁻¹ * criticalA r
                  = u₀ * ((√(criticalA r))⁻¹ * (√(criticalA r) * √(criticalA r))) := by
                    rw [Real.mul_self_sqrt hAr_pos.le]; ring
                _ = u₀ * √(criticalA r) := by field_simp [hs.ne']
            have h2_le : (2 : ℝ) ≤ C₁_out := le_max_left 2 _
            have h1 : 2 * u * (C₃ * criticalA r) = 2 * (C₃ * u₀ * √(criticalA r)) := by
              calc 2 * u * (C₃ * criticalA r) = 2 * C₃ * (u * criticalA r) := by ring
                _ = 2 * (C₃ * u₀ * √(criticalA r)) := by rw [hu_Ar]; ring
            have h2 : 2 * (C₃ * u₀ * √(criticalA r)) ≤ C₁_out * C₃ * u₀ * √(criticalA r) := by
              have := mul_le_mul_of_nonneg_right h2_le (by positivity : 0 ≤ C₃ * u₀ * √(criticalA r))
              linarith
            linarith
    -- Step 2: 1-Ghost graph `F_i` without patch `i`, martingale + FKG + iterated defect:
    let g_wo : Site → ℝ := fun w => u * patchFieldWithout i r z π w
    have hg_wo_nn : ∀ w, 0 ≤ g_wo w := fun w =>
      mul_nonneg hu_nn (patchFieldWithout_nonneg i r z hπ0 w)
    have hg_wo_zero : ∀ w ∈ closedCube (z i) (5 * r + 28 * r_sub), g_wo w = 0 := by
      intro w hw
      dsimp [g_wo, patchFieldWithout]
      rw [Finset.sum_eq_zero fun j hj => ?_, mul_zero]
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      have hsep_ij : 100 * r ≤ supDist (z i) (z j) := by
        have := hsep_patches i j hne.symm; exact_mod_cast this
      have hw_zi : supDist w (z i) ≤ 5 * r + 28 * r_sub :=
        (mem_closedCube_iff_supDist (z i) w _).mp hw
      have hnot : w ∉ closedCube (z j) (4 * r) := by
        rw [mem_closedCube_iff_supDist]
        have htri := supDist_triangle (z i) w (z j)
        rw [supDist_symm (z i) w] at htri
        omega
      simp [hnot]
    obtain ⟨F_i, hFi⟩ : ∃ F_i, F_i = tiltOneGhostGraph hβ'_nn M g_wo hg_wo_nn := ⟨_, rfl⟩
    let g_ext := oneGhostExtField β' M
    let s_gh := oneGhostS M
    let ι_M := oneGhostEmb M
    let embSet (Q : Finset Site) : Finset (OneGhostV M) :=
      Finset.univ.filter fun v => ∃ w ∈ Q, ι_M w = some v
    obtain ⟨_, _, hQ_pos, hcov_id⟩ := cov_single_spin_eq_half_Q_delta F_i g_ext s_gh
    set Q_M := 4 * gibbsMean F_i.J g_ext (fun σ => if σ s_gh = true then 1 else 0) *
      (1 - gibbsMean F_i.J g_ext (fun σ => if σ s_gh = true then 1 else 0))
    have hhalfQ_pos : 0 < (1 / 2 : ℝ) * Q_M := by positivity
    have hcov_spin_wo : ∀ (w : Site) (hwM : w ∈ cube M),
        gibbsCov F_i.J g_ext (fun σ => spin (σ s_gh)) (fun σ => spin (σ (Sum.inl ⟨w, hwM⟩))) =
          (1 / 2 : ℝ) * Q_M * w_wo w := by
      intro w hwM
      rw [hcov_id]
      congr 1
      have ht := tiltOneGhostGraph_condMean_eq hβ'_nn M g_wo hg_wo_nn true
        (fun τ => spin (extend (cube M) τ w))
      have hf := tiltOneGhostGraph_condMean_eq hβ'_nn M g_wo hg_wo_nn false
        (fun τ => spin (extend (cube M) τ w))
      rw [← hFi] at ht hf
      have hex_lhs : (fun σ : OneGhostV M → Bool =>
          spin (extend (cube M) (fun v => σ (Sum.inl (boxSiteEquiv M v))) w)) =
          fun σ => spin (σ (Sum.inl ⟨w, hwM⟩)) := by
        funext σ
        have : extend (cube M) (fun v => σ (Sum.inl (boxSiteEquiv M v))) w =
            σ (Sum.inl ⟨w, hwM⟩) := extend_cube_of_mem _ hwM
        rw [this]
      rw [hex_lhs] at ht hf
      have hft : (fun v : cube M => boundaryField β' (cube M) (fun _ => 1) v.1 + spin true * g_wo v.1) =
          fun v => g_plus v + u * patchFieldWithout i r z π v.1 := by
        funext v; change _ + 1 * (u * _) = _; ring
      have hff : (fun v : cube M => boundaryField β' (cube M) (fun _ => 1) v.1 + spin false * g_wo v.1) =
          fun v => g_plus v + -u * patchFieldWithout i r z π v.1 := by
        funext v; change _ + (-1) * (u * _) = _; ring
      rw [ht, hf, hft, hff]
    -- Enumerate `Y_cov` as `k < K_cov`:
    let K_cov : ℕ := Y_cov.card
    let y_enum : Fin K_cov ≃ Y_cov := Y_cov.equivFin.symm
    let B_piece (k : ℕ) : Finset (OneGhostV M) :=
      if hk : k < K_cov then embSet (closedCube (y_enum ⟨k, hk⟩).1 b) else ∅
    have hbiUnion_eq : (Finset.range K_cov).biUnion B_piece =
        embSet (Y_cov.biUnion fun y => closedCube y b) := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_range, B_piece, embSet, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨k, hk, hv⟩
        rw [dif_pos hk] at hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        rcases hv with ⟨w, hw, hιw⟩
        exact ⟨w, ⟨(y_enum ⟨k, hk⟩).1, (y_enum ⟨k, hk⟩).2, hw⟩, hιw⟩
      · rintro ⟨w, ⟨y, hy, hwy⟩, hιw⟩
        let idx := y_enum.symm ⟨y, hy⟩
        refine ⟨idx.1, idx.2, ?_⟩
        rw [dif_pos idx.2]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨w, ?_, hιw⟩
        have : (y_enum ⟨idx.1, idx.2⟩).1 = y :=
          congrArg Subtype.val (y_enum.apply_symm_apply ⟨y, hy⟩)
        rwa [this]
    -- Homogeneity of `F_i` on `closedCube (z i) (5 * r + 28 * r_sub)`:
    have hsub_hom_big : closedCube (z i) (5 * r + 28 * r_sub + 1) ⊆ cube M :=
      (AppA1Local261GProof.closedCube_mono (z i) (by omega)).trans hM_zi
    obtain ⟨hHom_big, hg_ext_zero_big, hs_out_big⟩ :=
      hFi ▸ tiltOneGhostGraph_homogeneous hβ'_nn M g_wo hg_wo_nn hsub_hom_big hg_wo_zero
    -- Iterated defect bound on each `y ∈ Y_cov`:
    let S_sh := shellSet r r_sub (z i)
    have hS_sh_sub_M : S_sh ⊆ cube M :=
      Finset.sdiff_subset.trans
        ((AppA1Local261GProof.closedCube_mono (z i) (by omega)).trans hM_zi)
    let sum_w_sh : ℝ := ∑ w ∈ S_sh, w_M w
    have hsum_w_sh_nn : 0 ≤ sum_w_sh := Finset.sum_nonneg fun w hw => hw_M_nn w (hS_sh_sub_M hw)
    let D_osc (S : Finset (OneGhostV M)) : ℝ :=
      F_i.condMeanFieldOnConst g_ext S true (fun σ => spin (σ s_gh)) -
      F_i.condMeanFieldOnConst g_ext S false (fun σ => spin (σ s_gh))
    have hosc_y : ∀ y ∈ Y_cov,
        D_osc (embSet (closedCube y b)) ≤
          ((1 / 2 : ℝ) * Q_M) *
            ((2 * Real.exp (8 * C_sep)) * (ℓ₀ : ℝ) ^ (-(10 * (m : ℝ))) +
             C_therm * ((√C_A * 32 * ϑ ^ (-(5 : ℝ))) / √(criticalA r_sub)) *
               ((10 * (K_sh : ℝ) + 21) ^ 3 * ((S_sh.card : ℝ)⁻¹ * sum_w_sh))) := by
      intro y hy
      have hy_surf := hY_sub hy
      have hy_dist : supDist y (z i) = r_rad := by
        have h1 := (mem_closedCube_iff_supDist (z i) y r_rad).mp (Finset.mem_sdiff.mp hy_surf).1
        have h2 : ¬ supDist y (z i) < r_rad := fun hlt =>
          (Finset.mem_sdiff.mp hy_surf).2
            ((mem_openCube_iff_supDist (z i) y (by omega)).mpr hlt)
        omega
      have hy_20_sub : closedCube y (20 * r_sub) ⊆ closedCube (z i) (5 * r + 28 * r_sub) :=
        closedCube_subset_of_supDist_add_le (by omega)
      have hHom_y20 : IsHomogeneousInCube F_i ι_M β' y (20 * r_sub) :=
        isHomogeneousInCube_mono hHom_big hy_20_sub
      have hg_y20 : ∀ w ∈ closedCube y (20 * r_sub), ∀ v, ι_M w = some v → g_ext v = 0 :=
        fun w hw => hg_ext_zero_big w (hy_20_sub hw)
      have hs_y20 : ∀ w ∈ closedCube y (20 * r_sub), ι_M w ≠ some s_gh :=
        fun w hw => hs_out_big w (hy_20_sub hw)
      let s_at (j : ℕ) : ℕ := ℓ₀ ^ j * b
      let B_at (j : ℕ) : Finset (OneGhostV M) := embSet (closedCube y (s_at j))
      let Z_val (j : ℕ) : ℝ :=
        gibbsCov F_i.J g_ext (fun σ => spin (σ s_gh))
          (fun σ => (√(criticalA (s_at j)))⁻¹ * (((B_at j).card : ℝ)⁻¹ * ∑ v ∈ B_at j, spin (σ v)))
      -- Iterate in the logarithms. Conversion to ordinary oscillation
      -- costs a single constant at the first radius.
      let D_log := terminalDefect F_i g_ext s_gh C_sep
      have hstep_j : ∀ j < m,
          D_log (B_at j) ≤ (ℓ₀ : ℝ) ^ (-(10 : ℝ)) * D_log (B_at (j + 1)) + C_therm * Z_val j := by
        intro j hj
        have hsj_next : ℓ₀ * s_at j = s_at (j + 1) := by dsimp [s_at]; rw [pow_succ']; ring
        have hle_rsub : ℓ₀ * s_at j ≤ r_sub := by rw [hsj_next]; exact hsm_le (j + 1) (by omega)
        have hsj_ge_b : b ≤ s_at j :=
          Nat.le_mul_of_pos_left b (Nat.pow_pos (by omega : 0 < ℓ₀))
        have hsmall : closedCube y (ℓ₀ * s_at j + 1) ⊆
            closedCube (z i) (5 * r + 28 * r_sub) :=
          (AppA1Local261GProof.closedCube_mono y (by omega)).trans hy_20_sub
        have hplus := hsmall.trans
          ((AppA1Local261GProof.closedCube_mono (z i) (by omega)).trans hM_zi)
        have hz : ∀ w ∈ closedCube y (ℓ₀ * s_at j), g_wo w = 0 := fun w hw =>
          hg_wo_zero w (hsmall (AppA1Local261GProof.closedCube_mono y (by omega) hw))
        have hth := terminal_shell_step (K := C_sep) hβ'_nn g_wo hg_wo_nn hplus hz
          (htherm_β (s_at j) hsj_ge_b hle_rsub)
        dsimp only at hth
        rw [hsj_next] at hth
        dsimp only [D_log, Z_val]
        rw [hFi, hcoef]
        exact hth
      have hiter := iterated_defect_le_m (by exact_mod_cast hℓ₀ : (2 : ℝ) ≤ (ℓ₀ : ℝ))
        (fun j => D_log (B_at j)) Z_val hstep_j
      have hB0 : B_at 0 = embSet (closedCube y b) := by simp [B_at, s_at]
      have hend : ∀ j ≤ m, D_osc (B_at j) ≤ D_log (B_at j) ∧
          D_log (B_at j) ≤ Real.exp (8 * C_sep) * Q_M := by
        intro j hj
        have hsm_rsub : s_at j ≤ r_sub := hsm_le j hj
        have hy_4_sub : closedCube y (4 * r_sub) ⊆ closedCube y (20 * r_sub) :=
          AppA1Local261GProof.closedCube_mono y (by omega)
        have hHom_y4 : IsHomogeneousInCube F_i ι_M β' y (4 * r_sub) :=
          isHomogeneousInCube_mono hHom_y20 hy_4_sub
        have hB_in_open : closedCube y (s_at j) ⊆ openCube y (4 * r_sub - 1) := by
          intro w hw
          rw [mem_openCube_iff_supDist y w (by omega)]
          have := (mem_closedCube_iff_supDist y w (s_at j)).mp hw
          omega
        exact terminal_defect_bounds g_ext hβ'_nn (by omega : 2 ≤ 4 * r_sub) hHom_y4 hC_sep.le
          hB_in_open
          (fun w hw => hg_y20 w ((AppA1Local261GProof.closedCube_mono y (by omega)).trans hy_4_sub hw))
          (fun w hw => hs_y20 w ((AppA1Local261GProof.closedCube_mono y (by omega)).trans hy_4_sub hw))
          (fun J_lat hJ => hsep_β' y J_lat hJ (closedCube y (s_at j))
            (AppA1Local261GProof.closedCube_mono y hsm_rsub))
          (B_at j) (fun v hv => (Finset.mem_filter.mp hv).2)
      have hstart := (hend 0 (Nat.zero_le _)).1.trans hiter
      rw [hB0] at hstart
      have hDm_ub := (hend m le_rfl).2
      -- Bound each `Z_val j` for `j < m`:
      have hZ_ub : ∀ j < m,
          Z_val j ≤ ((1 / 2 : ℝ) * Q_M) *
            (((√C_A * 16 * ϑ ^ (-(4 : ℝ))) / √(criticalA r_sub)) *
              ((10 * (K_sh : ℝ) + 21) ^ 3 * ((S_sh.card : ℝ)⁻¹ * sum_w_sh))) := by
        intro j hj
        have hsj_le : s_at j ≤ r_sub := hsm_le j hj.le
        have hsj_ge_b : b ≤ s_at j :=
          Nat.le_mul_of_pos_left b (Nat.pow_pos (by omega : 0 < ℓ₀))
        have hsj1 : 1 ≤ s_at j := hb1.trans hsj_ge_b
        have hQ_sub_sh : closedCube y (s_at j) ⊆ S_sh :=
          closedCube_subset_shellSet hr_sub1 hy_dist hsj_le
        have hQ_sub_M : closedCube y (s_at j) ⊆ cube M := hQ_sub_sh.trans hS_sh_sub_M
        -- Bijection between `closedCube y (s_at j)` and `B_at j`:
        have hB_img : B_at j = (closedCube y (s_at j)).attach.image
            (fun w => (Sum.inl ⟨w.1, hQ_sub_M w.2⟩ : OneGhostV M)) := by
          ext v
          simp only [B_at, embSet, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_image, Finset.mem_attach]
          constructor
          · rintro ⟨w, hw, hιw⟩
            have hwM : w ∈ cube M := hQ_sub_M hw
            rw [show ι_M w = some (Sum.inl ⟨w, hwM⟩) from oneGhostEmb_of_mem hwM] at hιw
            exact ⟨⟨w, hw⟩, Option.some.inj hιw⟩
          · rintro ⟨⟨w, hw⟩, rfl⟩
            exact ⟨w, hw, oneGhostEmb_of_mem (hQ_sub_M hw)⟩
        have hinj_img : Function.Injective
            (fun w : {w // w ∈ closedCube y (s_at j)} =>
              (Sum.inl ⟨w.1, hQ_sub_M w.2⟩ : OneGhostV M)) := by
          intro w₁ w₂ h
          exact Subtype.ext (congrArg BoxSite.val (Sum.inl.inj h))
        have hB_card : (B_at j).card = (closedCube y (s_at j)).card := by
          rw [hB_img, Finset.card_image_of_injective _ hinj_img, Finset.card_attach]
        have hcov_Z : Z_val j =
            ((1 / 2 : ℝ) * Q_M) *
              ((√(criticalA (s_at j)))⁻¹ * (((closedCube y (s_at j)).card : ℝ)⁻¹ *
                ∑ w ∈ closedCube y (s_at j), w_wo w)) := by
          dsimp only [Z_val]
          rw [gibbsCov_const_mul_right', gibbsCov_const_mul_right', gibbsCov_sum_right', hB_card]
          have hsum_v : (∑ v ∈ B_at j, gibbsCov F_i.J g_ext (fun σ => spin (σ s_gh)) (fun σ => spin (σ v))) =
              ∑ w ∈ closedCube y (s_at j), ((1 / 2 : ℝ) * Q_M * w_wo w) := by
            rw [hB_img, Finset.sum_image fun a _ b _ h => hinj_img h]
            calc (∑ w ∈ (closedCube y (s_at j)).attach,
                    gibbsCov F_i.J g_ext (fun σ => spin (σ s_gh))
                      (fun σ => spin (σ (Sum.inl ⟨w.1, hQ_sub_M w.2⟩))))
                = ∑ w ∈ (closedCube y (s_at j)).attach, ((1 / 2 : ℝ) * Q_M * w_wo w.1) :=
                  Finset.sum_congr rfl fun w _ => hcov_spin_wo w.1 (hQ_sub_M w.2)
              _ = ∑ w ∈ closedCube y (s_at j), ((1 / 2 : ℝ) * Q_M * w_wo w) :=
                  Finset.sum_attach (closedCube y (s_at j)) (fun w => (1 / 2 : ℝ) * Q_M * w_wo w)
          rw [hsum_v, ← Finset.mul_sum]; ring
        rw [hcov_Z]
        refine mul_le_mul_of_nonneg_left ?_ hhalfQ_pos.le
        have hsum_le_sh : (∑ w ∈ closedCube y (s_at j), w_wo w) ≤ sum_w_sh := by
          calc (∑ w ∈ closedCube y (s_at j), w_wo w)
              ≤ ∑ w ∈ closedCube y (s_at j), w_M w :=
                Finset.sum_le_sum fun w hw => hw_wo_le_wM w (hQ_sub_M hw)
            _ ≤ ∑ w ∈ S_sh, w_M w :=
                Finset.sum_le_sum_of_subset_of_nonneg hQ_sub_sh
                  fun w hw _ => hw_M_nn w (hS_sh_sub_M hw)
        -- Bound `(√(criticalA (s_at j)))⁻¹ ≤ (√C_A * 2 * ϑ^{-1}) / √(criticalA r_sub)`:
        have hA_inv : (√(criticalA (s_at j)))⁻¹ ≤
            (√C_A * (2 / ϑ)) / √(criticalA r_sub) := by
          have hrat := hA_ratio (s_at j) r_sub hsj1 hsj_le
          have hsj_pos : (0 : ℝ) < (s_at j : ℝ) := Nat.cast_pos.mpr hsj1
          have hdiv_le : (r_sub : ℝ) / (s_at j : ℝ) ≤ 2 / ϑ := by
            calc (r_sub : ℝ) / (s_at j : ℝ) ≤ (r_sub : ℝ) / (b : ℝ) :=
                  div_le_div_of_nonneg_left (Nat.cast_nonneg _) hb_pos
                    (Nat.cast_le.mpr hsj_ge_b)
              _ ≤ 2 / ϑ := hrsub_div_b
          have h1 : criticalA r_sub / criticalA (s_at j) ≤ C_A * (2 / ϑ) ^ 2 := by
            rw [Real.rpow_two] at hrat
            exact hrat.trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) hdiv_le 2) hC_A.le)
          have h2 := Real.sqrt_le_sqrt h1
          rw [Real.sqrt_div (hA_all_pos r_sub).le,
            Real.sqrt_mul hC_A.le, Real.sqrt_sq (by positivity : 0 ≤ 2 / ϑ)] at h2
          have hAsj_sqrt : 0 < √(criticalA (s_at j)) := Real.sqrt_pos.mpr (hA_all_pos _)
          have hArs_sqrt : 0 < √(criticalA r_sub) := Real.sqrt_pos.mpr (hA_all_pos _)
          have h3 := (div_le_iff₀ hAsj_sqrt).mp h2
          rw [inv_eq_one_div, div_le_div_iff₀ hAsj_sqrt hArs_sqrt]
          nlinarith
        -- Bound `((closedCube y (s_at j)).card : ℝ)⁻¹ ≤ 8 * ϑ^{-3} * (10 K_sh + 21)^3 * (S_sh.card)⁻¹`:
        have hcard_inv : (((closedCube y (s_at j)).card : ℝ))⁻¹ ≤
            (8 / ϑ ^ 3) * (10 * (K_sh : ℝ) + 21) ^ 3 * ((S_sh.card : ℝ))⁻¹ := by
          have hcard_ge : (b : ℝ) ^ 3 ≤ ((closedCube y (s_at j)).card : ℝ) := by
            rw [card_closedCube]
            have : b ^ 3 ≤ (2 * s_at j + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
            exact_mod_cast this
          have hb3_ge : (ϑ / 2) ^ 3 * (r_sub : ℝ) ^ 3 ≤ (b : ℝ) ^ 3 := by
            rw [← mul_pow]
            exact pow_le_pow_left₀ (by positivity) hb_ge_half 3
          have hsh_pos : (0 : ℝ) < (S_sh.card : ℝ) := Nat.cast_pos.mpr hcard_sh_ge1
          have hrsub3_pos : (0 : ℝ) < (r_sub : ℝ) ^ 3 := pow_pos (Nat.cast_pos.mpr hr_sub1) 3
          have h1 : (((closedCube y (s_at j)).card : ℝ))⁻¹ ≤ ((ϑ / 2) ^ 3 * (r_sub : ℝ) ^ 3)⁻¹ :=
            inv_anti₀ (by positivity) (hb3_ge.trans hcard_ge)
          have h2 : ((r_sub : ℝ) ^ 3)⁻¹ ≤ (10 * (K_sh : ℝ) + 21) ^ 3 * ((S_sh.card : ℝ))⁻¹ := by
            rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ hrsub3_pos hsh_pos]
            linarith
          calc (((closedCube y (s_at j)).card : ℝ))⁻¹
              ≤ ((ϑ / 2) ^ 3)⁻¹ * ((r_sub : ℝ) ^ 3)⁻¹ := by
                rwa [mul_inv] at h1
            _ = (8 / ϑ ^ 3) * ((r_sub : ℝ) ^ 3)⁻¹ := by field_simp [hϑ0.ne']; ring
            _ ≤ (8 / ϑ ^ 3) * ((10 * (K_sh : ℝ) + 21) ^ 3 * ((S_sh.card : ℝ))⁻¹) :=
                mul_le_mul_of_nonneg_left h2 (by positivity)
            _ = (8 / ϑ ^ 3) * (10 * (K_sh : ℝ) + 21) ^ 3 * ((S_sh.card : ℝ))⁻¹ := by ring
        have hw_wo_sum_nn : 0 ≤ ∑ w ∈ closedCube y (s_at j), w_wo w := by
          refine Finset.sum_nonneg fun w hw => ?_
          dsimp [w_wo]
          have hwM : w ∈ cube M := hQ_sub_M hw
          have hex : (fun τ : cube M → Bool => spin (extend (cube M) τ w)) =
              fun τ => spin (τ ⟨w, hwM⟩) := by funext τ; exact congrArg spin (extend_cube_of_mem τ hwM)
          rw [hex, sub_nonneg]
          exact spinMean_mono J_M (fun u_v v_v => coupling_nonneg' hβ'_nn u_v.1 v_v.1)
            (fun v => by
              have := mul_nonneg hu_nn (patchFieldWithout_nonneg i r z hπ0 v.1); linarith)
            ⟨w, hwM⟩
        calc (√(criticalA (s_at j)))⁻¹ *
              ((((closedCube y (s_at j)).card : ℝ))⁻¹ * ∑ w ∈ closedCube y (s_at j), w_wo w)
            ≤ ((√C_A * (2 / ϑ)) / √(criticalA r_sub)) *
                (((8 / ϑ ^ 3) * (10 * (K_sh : ℝ) + 21) ^ 3 * ((S_sh.card : ℝ))⁻¹) * sum_w_sh) :=
              mul_le_mul hA_inv
                (mul_le_mul hcard_inv hsum_le_sh hw_wo_sum_nn (by positivity))
                (mul_nonneg (by positivity) hw_wo_sum_nn) (by positivity)
          _ = ((√C_A * 16 * ϑ ^ (-(4 : ℝ))) / √(criticalA r_sub)) *
                ((10 * (K_sh : ℝ) + 21) ^ 3 * ((S_sh.card : ℝ)⁻¹ * sum_w_sh)) := by
              have hϑ4 : ϑ ^ (-(4 : ℝ)) = (ϑ ^ 4)⁻¹ := by
                rw [Real.rpow_neg hϑ0.le]; norm_cast
              rw [hϑ4]; field_simp [hϑ0.ne', (Real.sqrt_pos.mpr (hA_all_pos r_sub)).ne']; ring
      -- Sum `ℓ₀^{-10 j}` over `j < m` (`≤ ∑_{j < m} (1 / 2)^j ≤ 2`):
      have hgeom_sum : ∑ j ∈ Finset.range m, (ℓ₀ : ℝ) ^ (-(10 * (j : ℝ))) ≤ 2 := by
        have hterm_le : ∀ j : ℕ, (ℓ₀ : ℝ) ^ (-(10 * (j : ℝ))) ≤ (1 / 2 : ℝ) ^ j := by
          intro j
          have hbase : (ℓ₀ : ℝ) ^ (-(10 : ℝ)) ≤ (1 / 2 : ℝ) := by
            have h1 : (2 : ℝ) ≤ (ℓ₀ : ℝ) ^ (10 : ℝ) := by
              calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
                _ ≤ (2 : ℝ) ^ (10 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                _ ≤ (ℓ₀ : ℝ) ^ (10 : ℝ) :=
                    Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hℓ₀) (by norm_num)
            rw [Real.rpow_neg (by positivity), one_div]
            exact inv_anti₀ two_pos h1
          have hrpow_j : (ℓ₀ : ℝ) ^ (-(10 * (j : ℝ))) = ((ℓ₀ : ℝ) ^ (-(10 : ℝ))) ^ j := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            congr 1; ring
          rw [hrpow_j]
          exact pow_le_pow_left₀ (Real.rpow_nonneg (by positivity) _) hbase j
        have hhalf_sum : ∀ k : ℕ, ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j ≤ 2 := by
          intro k
          have hid : ∀ l : ℕ, (∑ j ∈ Finset.range l, (1 / 2 : ℝ) ^ j) + 2 * (1 / 2 : ℝ) ^ l = 2 := by
            intro l; induction l with
            | zero => simp
            | succ l' ih => rw [Finset.sum_range_succ, pow_succ]; linarith
          have : 0 ≤ 2 * (1 / 2 : ℝ) ^ k := by positivity
          linarith [hid k]
        exact (Finset.sum_le_sum fun j _ => hterm_le j).trans (hhalf_sum m)
      set Z_cap : ℝ := ((1 / 2 : ℝ) * Q_M) *
        (((√C_A * 16 * ϑ ^ (-(4 : ℝ))) / √(criticalA r_sub)) *
          ((10 * (K_sh : ℝ) + 21) ^ 3 * ((S_sh.card : ℝ)⁻¹ * sum_w_sh)))
      have hZ_cap_nn : 0 ≤ Z_cap := by dsimp [Z_cap]; positivity
      have hsum_Z : ∑ j ∈ Finset.range m, (ℓ₀ : ℝ) ^ (-(10 * (j : ℝ))) * Z_val j ≤ 2 * Z_cap := by
        calc ∑ j ∈ Finset.range m, (ℓ₀ : ℝ) ^ (-(10 * (j : ℝ))) * Z_val j
            ≤ ∑ j ∈ Finset.range m, (ℓ₀ : ℝ) ^ (-(10 * (j : ℝ))) * Z_cap :=
              Finset.sum_le_sum fun j hj =>
                mul_le_mul_of_nonneg_left (hZ_ub j (Finset.mem_range.mp hj))
                  (Real.rpow_nonneg (by positivity) _)
          _ = (∑ j ∈ Finset.range m, (ℓ₀ : ℝ) ^ (-(10 * (j : ℝ)))) * Z_cap :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ 2 * Z_cap := mul_le_mul_of_nonneg_right hgeom_sum hZ_cap_nn
      calc D_osc (embSet (closedCube y b))
          ≤ C_therm * (∑ j ∈ Finset.range m, (ℓ₀ : ℝ) ^ (-(10 * (j : ℝ))) * Z_val j) +
              (ℓ₀ : ℝ) ^ (-(10 * (m : ℝ))) * D_log (B_at m) := hstart
        _ ≤ C_therm * (2 * Z_cap) +
              (ℓ₀ : ℝ) ^ (-(10 * (m : ℝ))) * (Real.exp (8 * C_sep) * Q_M) :=
            add_le_add (mul_le_mul_of_nonneg_left hsum_Z hC_therm.le)
              (mul_le_mul_of_nonneg_left hDm_ub (Real.rpow_nonneg (by positivity) _))
        _ ≤ ((1 / 2 : ℝ) * Q_M) *
              ((2 * Real.exp (8 * C_sep)) * (ℓ₀ : ℝ) ^ (-(10 * (m : ℝ))) +
               C_therm * ((√C_A * 32 * ϑ ^ (-(5 : ℝ))) / √(criticalA r_sub)) *
                 ((10 * (K_sh : ℝ) + 21) ^ 3 * ((S_sh.card : ℝ)⁻¹ * sum_w_sh))) := by
            have hϑ45 : ϑ ^ (-(4 : ℝ)) ≤ ϑ ^ (-(5 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_ge hϑ0 (by linarith) (by norm_num)
            have hcoeff_nn : 0 ≤ ((1 / 2 : ℝ) * Q_M) *
                (C_therm * ((√C_A * 32) / √(criticalA r_sub)) *
                  ((10 * (K_sh : ℝ) + 21) ^ 3 * ((S_sh.card : ℝ)⁻¹ * sum_w_sh))) := by positivity
            have hmul_le := mul_le_mul_of_nonneg_left hϑ45 hcoeff_nn
            have hL : C_therm * (2 * Z_cap) =
                ((1 / 2 : ℝ) * Q_M) *
                  (C_therm * ((√C_A * 32) / √(criticalA r_sub)) *
                    ((10 * (K_sh : ℝ) + 21) ^ 3 * ((S_sh.card : ℝ)⁻¹ * sum_w_sh))) *
                  ϑ ^ (-(4 : ℝ)) := by dsimp [Z_cap]; ring
            have hR : ((1 / 2 : ℝ) * Q_M) *
                ((2 * Real.exp (8 * C_sep)) * (ℓ₀ : ℝ) ^ (-(10 * (m : ℝ))) +
                 C_therm * ((√C_A * 32 * ϑ ^ (-(5 : ℝ))) / √(criticalA r_sub)) *
                   ((10 * (K_sh : ℝ) + 21) ^ 3 * ((S_sh.card : ℝ)⁻¹ * sum_w_sh))) =
                ((1 / 2 : ℝ) * Q_M) *
                  (C_therm * ((√C_A * 32) / √(criticalA r_sub)) *
                    ((10 * (K_sh : ℝ) + 21) ^ 3 * ((S_sh.card : ℝ)⁻¹ * sum_w_sh))) *
                  ϑ ^ (-(5 : ℝ)) +
                (ℓ₀ : ℝ) ^ (-(10 * (m : ℝ))) * (Real.exp (8 * C_sep) * Q_M) := by ring
            linarith
    -- Apply `cov_le_cond_spin_mul_sum_osc` for every `x ∈ closedCube (z i) (4 * r)`:
    have hpt_x : ∀ x ∈ closedCube (z i) (4 * r),
        w_wo x ≤ C₁_out * ϑ ^ 8 * √(criticalA r) +
          C_ϑ_out * ((S_sh.card : ℝ)⁻¹ * sum_w_sh) := by
      intro x hx
      have hx_dist : supDist x (z i) ≤ 4 * r := (mem_closedCube_iff_supDist (z i) x _).mp hx
      have hxM : x ∈ cube M := (patch_closedCube_subset_cube hM_supp i) hx
      let vx : OneGhostV M := Sum.inl ⟨x, hxM⟩
      let P_K := (Finset.range K_cov).biUnion B_piece
      let p_cut : OneGhostV M → Prop := fun v =>
        inSiteSet ι_M (openCube (z i) r_rad) v ∧ v ∉ P_K
      let p_loc : OneGhostV M → Prop := inSiteSet ι_M (closedCube x r_sub)
      have hvx_not_PK : vx ∉ P_K := by
        dsimp only [P_K]; rw [hbiUnion_eq]
        simp only [embSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
        rintro ⟨w, ⟨y, hy, hwy⟩, hιw⟩
        have hwM : w ∈ cube M := by
          apply hM_zi; rw [mem_closedCube_iff_supDist]
          have h1 := (mem_closedCube_iff_supDist y w b).mp hwy
          have h2 := (mem_closedCube_iff_supDist (z i) y r_rad).mp (Finset.mem_sdiff.mp (hY_sub hy)).1
          have h3 := supDist_triangle w y (z i)
          omega
        rw [show ι_M w = some (Sum.inl ⟨w, hwM⟩) from oneGhostEmb_of_mem hwM] at hιw
        have hwx : w = x := congrArg BoxSite.val (Sum.inl.inj (Option.some.inj hιw))
        subst hwx
        have h1 := (mem_closedCube_iff_supDist y w b).mp hwy
        have hy_s := hY_sub hy
        have h2 : ¬ supDist y (z i) < r_rad := fun hlt =>
          (Finset.mem_sdiff.mp hy_s).2 ((mem_openCube_iff_supDist (z i) y (by omega)).mpr hlt)
        have h3 := supDist_triangle y w (z i)
        rw [supDist_symm y w] at h3
        omega
      have hvx_cut : p_cut vx :=
        ⟨⟨x, (mem_openCube_iff_supDist (z i) x (by omega)).mpr (by omega), oneGhostEmb_of_mem hxM⟩, hvx_not_PK⟩
      have hs_cut : ¬ p_cut s_gh := by
        rintro ⟨⟨w, _, hιw⟩, _⟩
        by_cases hwM : w ∈ cube M <;> simp [ι_M, oneGhostEmb, s_gh, oneGhostS, hwM] at hιw
      have hdisj_cut : ∀ v ∈ P_K, ¬ p_cut v := fun _ hv hpc => hpc.2 hv
      have hcut_bonds : ∀ u_v : OneGhostV M, p_cut u_v → ∀ w_v : OneGhostV M,
          ¬ p_cut w_v → w_v ∉ P_K → F_i.J u_v w_v = 0 := by
        intro u_v hu w_v hw hw_notP
        rcases hu.1 with ⟨x_u, hx_u_open, hι_xu⟩
        have hxu_lt : supDist x_u (z i) < r_rad :=
          (mem_openCube_iff_supDist (z i) x_u (by omega)).mp hx_u_open
        have hxu_M : x_u ∈ cube M :=
          hM_zi ((mem_closedCube_iff_supDist (z i) x_u _).mpr (by omega))
        rw [show ι_M x_u = some (Sum.inl ⟨x_u, hxu_M⟩) from oneGhostEmb_of_mem hxu_M] at hι_xu
        have hu_eq : u_v = Sum.inl ⟨x_u, hxu_M⟩ := Option.some.inj hι_xu.symm
        subst hu_eq
        rw [hFi]
        cases w_v with
        | inr u_unit =>
          cases u_unit
          change g_wo x_u = 0
          exact hg_wo_zero x_u ((mem_closedCube_iff_supDist (z i) x_u _).mpr (by omega))
        | inl y_box =>
          change coupling β' x_u y_box.val = 0
          unfold coupling
          refine if_neg fun hadj => ?_
          have hd1 : supDist y_box.val x_u ≤ 1 := by
            rw [supDist_symm]; exact supDist_le_one_of_adjacent hadj
          have htri := supDist_triangle y_box.val x_u (z i)
          have hle_rad : supDist y_box.val (z i) ≤ r_rad := by omega
          by_cases hlt_rad : supDist y_box.val (z i) < r_rad
          · exact hw ⟨⟨y_box.val,
              (mem_openCube_iff_supDist (z i) y_box.val (by omega)).mpr hlt_rad,
              oneGhostEmb_of_mem y_box.prop⟩, hw_notP⟩
          · have hsurf : y_box.val ∈ closedCube (z i) r_rad \ openCube (z i) r_rad :=
              Finset.mem_sdiff.mpr ⟨(mem_closedCube_iff_supDist _ _ _).mpr hle_rad,
                fun ho => hlt_rad ((mem_openCube_iff_supDist _ _ (by omega)).mp ho)⟩
            have hin_PK : (Sum.inl y_box : OneGhostV M) ∈ P_K := by
              dsimp only [P_K]; rw [hbiUnion_eq]
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, y_box.val, hY_cov hsurf,
                oneGhostEmb_of_mem y_box.prop⟩
            exact hw_notP hin_PK
      have hdisj_loc : ∀ v ∈ P_K, ¬ p_loc v := by
        intro v hv ⟨w, hw_x, hιw⟩
        dsimp only [P_K] at hv; rw [hbiUnion_eq] at hv
        rcases (Finset.mem_filter.mp hv).2 with ⟨w', hw'_cov, hιw'⟩
        rcases Finset.mem_biUnion.mp hw'_cov with ⟨y, hy, hw'y⟩
        have hwM : w ∈ cube M := by
          apply hM_zi; rw [mem_closedCube_iff_supDist]
          have := (mem_closedCube_iff_supDist x w r_sub).mp hw_x
          have := supDist_triangle w x (z i); omega
        have hw'M : w' ∈ cube M := by
          apply hM_zi; rw [mem_closedCube_iff_supDist]
          have := (mem_closedCube_iff_supDist y w' b).mp hw'y
          have := (mem_closedCube_iff_supDist (z i) y r_rad).mp (Finset.mem_sdiff.mp (hY_sub hy)).1
          have := supDist_triangle w' y (z i); omega
        rw [show ι_M w = some (Sum.inl ⟨w, hwM⟩) from oneGhostEmb_of_mem hwM] at hιw
        rw [show ι_M w' = some (Sum.inl ⟨w', hw'M⟩) from oneGhostEmb_of_mem hw'M] at hιw'
        have hww' : w = w' :=
          congrArg BoxSite.val (Sum.inl.inj (Option.some.inj (hιw.trans hιw'.symm)))
        subst hww'
        have hd_wx := (mem_closedCube_iff_supDist x w r_sub).mp hw_x
        have hd_wy := (mem_closedCube_iff_supDist y w b).mp hw'y
        have hy_s := hY_sub hy
        have hnot_lt : ¬ supDist y (z i) < r_rad := fun hlt =>
          (Finset.mem_sdiff.mp hy_s).2 ((mem_openCube_iff_supDist (z i) y (by omega)).mpr hlt)
        have ht1 := supDist_triangle y w (z i)
        have ht2 := supDist_triangle w x (z i)
        rw [supDist_symm y w] at ht1
        omega
      have hMx_bound : ∀ η : {v : OneGhostV M // ¬ p_loc v} → Bool,
          |gibbsMean (fun u_v w_v : {v : OneGhostV M // p_loc v} => F_i.J u_v.1 w_v.1)
            (inducedField p_loc F_i.J g_ext η)
            (fun ξ => spin ((Equiv.piEquivPiSubtypeProd p_loc (fun _ => Bool)).symm (ξ, η) vx))| ≤
          C_loc * √(criticalA r_sub) := by
        intro η
        have hcube_x : closedCube x (r_sub + 1) ⊆ closedCube (z i) (5 * r + 28 * r_sub) :=
          closedCube_subset_of_supDist_add_le (by omega)
        have hj2 := homog_J2_subgraph_cond_spin_abs_le g_ext hβ'_nn hHom_big (isSubgraph_refl F_i)
          hr_sub1 hcube_x
          (fun w hw => hg_ext_zero_big w ((AppA1Local261GProof.closedCube_mono x (Nat.le_succ _)).trans hcube_x hw))
          (oneGhostEmb_of_mem hxM : ι_M x = some vx) η
        exact hj2.trans (hloc_β' x)
      have hmart := cov_le_cond_spin_mul_sum_osc F_i g_ext s_gh vx p_cut p_loc K_cov B_piece
        hvx_cut hs_cut hdisj_cut hcut_bonds hdisj_loc
        (mul_nonneg hC_loc.le (Real.sqrt_nonneg _)) hMx_bound
      rw [hcov_spin_wo x hxM] at hmart
      -- Sum `D_osc (B_piece k)` over `k < K_cov`:
      set U_each : ℝ := ((1 / 2 : ℝ) * Q_M) *
        ((2 * Real.exp (8 * C_sep)) * (ℓ₀ : ℝ) ^ (-(10 * (m : ℝ))) +
         C_therm * ((√C_A * 32 * ϑ ^ (-(5 : ℝ))) / √(criticalA r_sub)) *
           ((10 * (K_sh : ℝ) + 21) ^ 3 * ((S_sh.card : ℝ)⁻¹ * sum_w_sh)))
      have hsum_osc : ∑ k ∈ Finset.range K_cov, D_osc (B_piece k) ≤ (K_cov : ℝ) * U_each := by
        calc ∑ k ∈ Finset.range K_cov, D_osc (B_piece k)
            ≤ ∑ _k ∈ Finset.range K_cov, U_each := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hk_lt : k < K_cov := Finset.mem_range.mp hk
              dsimp [B_piece]; rw [dif_pos hk_lt]
              exact hosc_y (y_enum ⟨k, hk_lt⟩).1 (y_enum ⟨k, hk_lt⟩).2
          _ = (K_cov : ℝ) * U_each := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hcov_ub : (1 / 2 : ℝ) * Q_M * w_wo x ≤
          (C_loc * √(criticalA r_sub)) * ((K_cov : ℝ) * U_each) :=
        hmart.trans (mul_le_mul_of_nonneg_left hsum_osc (by positivity))
      -- Cancel `(1 / 2) * Q_M > 0`:
      have hw_ub1 : w_wo x ≤ (C_loc * √(criticalA r_sub)) * (K_cov : ℝ) *
          ((2 * Real.exp (8 * C_sep)) * (ℓ₀ : ℝ) ^ (-(10 * (m : ℝ))) +
           C_therm * ((√C_A * 32 * ϑ ^ (-(5 : ℝ))) / √(criticalA r_sub)) *
             ((10 * (K_sh : ℝ) + 21) ^ 3 * ((S_sh.card : ℝ)⁻¹ * sum_w_sh))) := by
        have h1 : ((1 / 2 : ℝ) * Q_M) * w_wo x ≤
            ((1 / 2 : ℝ) * Q_M) * ((C_loc * √(criticalA r_sub)) * (K_cov : ℝ) *
              ((2 * Real.exp (8 * C_sep)) * (ℓ₀ : ℝ) ^ (-(10 * (m : ℝ))) +
               C_therm * ((√C_A * 32 * ϑ ^ (-(5 : ℝ))) / √(criticalA r_sub)) *
                 ((10 * (K_sh : ℝ) + 21) ^ 3 * ((S_sh.card : ℝ)⁻¹ * sum_w_sh)))) := by
          have heq : (C_loc * √(criticalA r_sub)) * ((K_cov : ℝ) * U_each) =
              ((1 / 2 : ℝ) * Q_M) * ((C_loc * √(criticalA r_sub)) * (K_cov : ℝ) *
                ((2 * Real.exp (8 * C_sep)) * (ℓ₀ : ℝ) ^ (-(10 * (m : ℝ))) +
                 C_therm * ((√C_A * 32 * ϑ ^ (-(5 : ℝ))) / √(criticalA r_sub)) *
                   ((10 * (K_sh : ℝ) + 21) ^ 3 * ((S_sh.card : ℝ)⁻¹ * sum_w_sh)))) := by
            dsimp [U_each]; ring
          linarith
        exact le_of_mul_le_mul_left h1 hhalfQ_pos
      -- Bound term 1 (`≤ C₁_out * ϑ^8 * √(criticalA r)`) and term 2 (`≤ C_ϑ_out * avg_sh`):
      have hArs_le_sqrt : √(criticalA r_sub) ≤ √K_A * √(criticalA r) := by
        rw [← Real.sqrt_mul hK_A.le]; exact Real.sqrt_le_sqrt hAr_sub_le
      have hterm1 : (C_loc * √(criticalA r_sub)) * (K_cov : ℝ) *
          ((2 * Real.exp (8 * C_sep)) * (ℓ₀ : ℝ) ^ (-(10 * (m : ℝ)))) ≤
          C₁_out * ϑ ^ 8 * √(criticalA r) := by
        have hϑ_cancel : ϑ ^ (-(2 : ℝ)) * ϑ ^ (10 : ℕ) = ϑ ^ (8 : ℕ) := by
          rw [← Real.rpow_natCast ϑ 10, ← Real.rpow_natCast ϑ 8, ← Real.rpow_add hϑ0]
          norm_num
        calc (C_loc * √(criticalA r_sub)) * (K_cov : ℝ) *
              ((2 * Real.exp (8 * C_sep)) * (ℓ₀ : ℝ) ^ (-(10 * (m : ℝ))))
            ≤ (C_loc * (√K_A * √(criticalA r))) *
                (54 * (10 * (K_sh : ℝ) + 16) ^ 2 * ϑ ^ (-(2 : ℝ))) *
                ((2 * Real.exp (8 * C_sep)) * ((2 * (ℓ₀ : ℝ)) ^ 10 * ϑ ^ 10)) := by
              refine mul_le_mul
                (mul_le_mul (mul_le_mul_of_nonneg_left hArs_le_sqrt hC_loc.le) hY_card_ub
                  (Nat.cast_nonneg _) (by positivity))
                (mul_le_mul_of_nonneg_left hrem_pow (by positivity))
                (by positivity) (by positivity)
          _ = (54 * (10 * (K_sh : ℝ) + 16) ^ 2 * (C_loc * √K_A) *
                (2 * (ℓ₀ : ℝ)) ^ 10 * (2 * Real.exp (8 * C_sep))) *
                (ϑ ^ (-(2 : ℝ)) * ϑ ^ (10 : ℕ)) * √(criticalA r) := by ring
          _ = (54 * (10 * (K_sh : ℝ) + 16) ^ 2 * (C_loc * √K_A) *
                (2 * (ℓ₀ : ℝ)) ^ 10 * (2 * Real.exp (8 * C_sep))) *
                ϑ ^ 8 * √(criticalA r) := by rw [hϑ_cancel]
          _ ≤ C₁_out * ϑ ^ 8 * √(criticalA r) := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (le_max_right 2 _) (by positivity))
                (Real.sqrt_nonneg _)
      have hterm2 : (C_loc * √(criticalA r_sub)) * (K_cov : ℝ) *
          (C_therm * ((√C_A * 32 * ϑ ^ (-(5 : ℝ))) / √(criticalA r_sub)) *
            ((10 * (K_sh : ℝ) + 21) ^ 3 * ((S_sh.card : ℝ)⁻¹ * sum_w_sh))) ≤
          C_ϑ_out * ((S_sh.card : ℝ)⁻¹ * sum_w_sh) := by
        have hAs_ne : √(criticalA r_sub) ≠ 0 := (Real.sqrt_pos.mpr (hA_all_pos r_sub)).ne'
        have hϑ_prod : ϑ ^ (-(2 : ℝ)) * ϑ ^ (-(5 : ℝ)) = ϑ ^ (-(7 : ℝ)) := by
          rw [← Real.rpow_add hϑ0]; norm_num
        calc (C_loc * √(criticalA r_sub)) * (K_cov : ℝ) *
              (C_therm * ((√C_A * 32 * ϑ ^ (-(5 : ℝ))) / √(criticalA r_sub)) *
                ((10 * (K_sh : ℝ) + 21) ^ 3 * ((S_sh.card : ℝ)⁻¹ * sum_w_sh)))
            ≤ (C_loc * √(criticalA r_sub)) *
                (54 * (10 * (K_sh : ℝ) + 16) ^ 2 * ϑ ^ (-(2 : ℝ))) *
                (C_therm * ((√C_A * 32 * ϑ ^ (-(5 : ℝ))) / √(criticalA r_sub)) *
                  ((10 * (K_sh : ℝ) + 21) ^ 3 * ((S_sh.card : ℝ)⁻¹ * sum_w_sh))) := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hY_card_ub (by positivity)) (by positivity)
          _ = (54 * (10 * (K_sh : ℝ) + 16) ^ 2 * (C_loc * C_therm * √C_A) *
                (10 * (K_sh : ℝ) + 21) ^ 3 * 32 * (ϑ ^ (-(2 : ℝ)) * ϑ ^ (-(5 : ℝ)))) *
                ((S_sh.card : ℝ)⁻¹ * sum_w_sh) := by
              field_simp [hAs_ne]
          _ = C_ϑ_out * ((S_sh.card : ℝ)⁻¹ * sum_w_sh) := by
              rw [hϑ_prod]
      linarith
    -- Average `hpt_x` against `π i x` (with `∑_x π i x = 1`) and combine with `hdss_patch`:
    have havg_wo : (∑ x ∈ closedCube (z i) (4 * r), π i x * w_wo x) ≤
        C₁_out * ϑ ^ 8 * √(criticalA r) + C_ϑ_out * ((S_sh.card : ℝ)⁻¹ * sum_w_sh) := by
      calc (∑ x ∈ closedCube (z i) (4 * r), π i x * w_wo x)
          ≤ ∑ x ∈ closedCube (z i) (4 * r),
              π i x * (C₁_out * ϑ ^ 8 * √(criticalA r) +
                C_ϑ_out * ((S_sh.card : ℝ)⁻¹ * sum_w_sh)) :=
            Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hpt_x x hx) (hπ0 i x)
        _ = (∑ x ∈ closedCube (z i) (4 * r), π i x) *
              (C₁_out * ϑ ^ 8 * √(criticalA r) +
                C_ϑ_out * ((S_sh.card : ℝ)⁻¹ * sum_w_sh)) := (Finset.sum_mul _ _ _).symm
        _ = C₁_out * ϑ ^ 8 * √(criticalA r) + C_ϑ_out * ((S_sh.card : ℝ)⁻¹ * sum_w_sh) := by
            rw [hπ1 i, one_mul]
    dsimp [w_M, sum_w_sh, S_sh] at hdss_patch havg_wo
    linarith
  -- Sum `hsingle i` over `i : Fin n`:
  calc (∑ i : Fin n, ∑ x ∈ closedCube (z i) (4 * r), π i x * tiltW β' u r z π x)
      ≤ ∑ i : Fin n,
          (C₁_out * C₃ * u₀ * √(criticalA r) +
           C₁_out * ϑ ^ 8 * √(criticalA r) +
           C_ϑ_out * (((shellSet r r_sub (z i)).card : ℝ)⁻¹ *
             ∑ w ∈ shellSet r r_sub (z i), tiltW β' u r z π w)) :=
        Finset.sum_le_sum fun i _ => hsingle i
    _ = C₁_out * C₃ * u₀ * √(criticalA r) * (n : ℝ) +
        C₁_out * ϑ ^ 8 * √(criticalA r) * (n : ℝ) +
        C_ϑ_out * ∑ i : Fin n,
          ((shellSet r r_sub (z i)).card : ℝ)⁻¹ *
            ∑ w ∈ shellSet r r_sub (z i), tiltW β' u r z π w := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end LemmaB11Shell

/-! ### 5. Lemma B.12 (`tilt:rays`): Outward Cone Geometry, Dyadic Sums, and Two-Stage Ray Transport -/

section LemmaB12Rays

/-- Pointwise upper bound `tiltU β' u r z π x ≤ spontMag β + u * ∑_j ∑_y π_j(y) truncPair β x y`
for any `0 ≤ β' ≤ β` and `0 ≤ u`, obtained by Griffiths II (`β' ≤ β`) and GHS (`spinMean_add_le`). -/
theorem tiltU_le_spontMag_add_cov_sum {β' β u : ℝ} {r n : ℕ}
    {z : Fin n → Site} {π : Fin n → Site → ℝ}
    (hβ' : 0 ≤ β') (hle : β' ≤ β) (hu : 0 ≤ u)
    (hplus' : Tendsto (fun M : ℕ => plusBoxLaw β' (cube M) 0) atTop (𝓝 (plusState β')))
    (hplus : Tendsto (fun M : ℕ => plusBoxLaw β (cube M) 0) atTop (𝓝 (plusState β)))
    (htrans : ∀ z₀ : Site,
      (plusState β : Measure (Site → Bool)).map (fun σ y => σ (y + z₀)) =
        (plusState β : Measure (Site → Bool)))
    (hπ0 : ∀ i y, 0 ≤ π i y) (hπ1 : ∀ i, ∑ y ∈ closedCube (z i) (4 * r), π i y = 1)
    (x : Site) :
    tiltU β' u r z π x ≤
      spontMag β + u * ∑ j : Fin n, ∑ y ∈ closedCube (z j) (4 * r), π j y * truncPair β x y := by
  have hβ : 0 ≤ β := hβ'.trans hle
  have habs_spin : ∀ (w : Site) (σ : Site → Bool), |spin (σ w)| ≤ 1 := fun w σ => by
    cases σ w <;> simp [spin]
  have habs_pair : ∀ (w₁ w₂ : Site) (σ : Site → Bool), |spin (σ w₁) * spin (σ w₂)| ≤ 1 :=
    fun w₁ w₂ σ => by rw [abs_mul]; cases σ w₁ <;> cases σ w₂ <;> norm_num [spin]
  have hmono_beta : tiltU β' u r z π x ≤ tiltU β u r z π x := by
    refine le_of_tendsto_of_tendsto
      (tendsto_boxTilt_spin (b := u) hplus' hπ0 hπ1 x)
      (tendsto_boxTilt_spin (b := u) hplus hπ0 hπ1 x) ?_
    filter_upwards [eventually_ge_atTop (max (patchSupportRadius r z) (supNorm x))] with M hM
    have hxM : x ∈ cube M := (mem_cube_iff_supNorm x M).mpr ((le_max_right _ _).trans hM)
    have hext : ∀ τ : cube M → Bool, spin (extend (cube M) τ x) = spinProd (Pi.single ⟨x, hxM⟩ 1) τ :=
      fun τ => by simp [extend, hxM, spinProd_single]
    simp_rw [hext]
    exact gibbsMean_spinProd_mono
      (fun u_v v_v : cube M => coupling β' u_v.1 v_v.1)
      (fun u_v v_v : cube M => coupling β u_v.1 v_v.1)
      (fun u_v v_v => coupling_nonneg' hβ' u_v.1 v_v.1)
      (fun u_v v_v => by unfold coupling; split_ifs <;> linarith)
      (fun v => boundaryField β' (cube M) (fun _ => 1) v.1 + u * patchField r z π v.1)
      (fun v => boundaryField β (cube M) (fun _ => 1) v.1 + u * patchField r z π v.1)
      (fun v => add_nonneg (boundaryField_one_nonneg' hβ' (cube M) v.1)
        (mul_nonneg hu (patchField_nonneg r z hπ0 v.1)))
      (fun v => add_le_add
        (by
          unfold boundaryField
          exact mul_le_mul_of_nonneg_right hle (Finset.sum_nonneg fun _ _ => zero_le_one))
        le_rfl)
      _
  have ht_x0 : Tendsto (fun M : ℕ => plusBoxExpect β (cube M) (fun σ => spin (σ x)))
      atTop (𝓝 (spontMag β)) := by
    rw [← plusExpect_spin_eq_spontMag htrans x]
    simpa [integral_plusBoxLaw_eq_plusBoxExpect', plusExpect] using
      tendsto_integral_of_bounded hplus (continuous_spin_at x) (habs_spin x)
  have ht_cov : ∀ y : Site,
      Tendsto (fun M : ℕ => plusBoxCov β (cube M) x y) atTop (𝓝 (truncPair β x y)) := by
    intro y
    have ht_xy : Tendsto (fun M : ℕ => plusBoxExpect β (cube M) (fun σ => spin (σ x) * spin (σ y)))
        atTop (𝓝 (plusPair β x y)) := by
      simpa [integral_plusBoxLaw_eq_plusBoxExpect', plusPair, plusExpect] using
        tendsto_integral_of_bounded hplus (continuous_spin_pair x y) (habs_pair x y)
    have ht_y0 : Tendsto (fun M : ℕ => plusBoxExpect β (cube M) (fun σ => spin (σ y)))
        atTop (𝓝 (spontMag β)) := by
      rw [← plusExpect_spin_eq_spontMag htrans y]
      simpa [integral_plusBoxLaw_eq_plusBoxExpect', plusExpect] using
        tendsto_integral_of_bounded hplus (continuous_spin_at y) (habs_spin y)
    unfold plusBoxCov truncPair; rw [sq]
    exact ht_xy.sub (ht_x0.mul ht_y0)
  have ht_rhs : Tendsto (fun M : ℕ =>
      plusBoxExpect β (cube M) (fun σ => spin (σ x)) +
        u * ∑ j : Fin n, ∑ y ∈ closedCube (z j) (4 * r), π j y * plusBoxCov β (cube M) x y)
      atTop (𝓝 (spontMag β +
        u * ∑ j : Fin n, ∑ y ∈ closedCube (z j) (4 * r), π j y * truncPair β x y)) :=
    ht_x0.add ((tendsto_const_nhds (x := u)).mul
      (tendsto_finsetSum Finset.univ fun j _ =>
        tendsto_finsetSum (closedCube (z j) (4 * r)) fun y _ =>
          (tendsto_const_nhds (x := π j y)).mul (ht_cov y)))
  refine hmono_beta.trans (le_of_tendsto_of_tendsto
    (tendsto_boxTilt_spin (b := u) hplus hπ0 hπ1 x) ht_rhs ?_)
  filter_upwards [eventually_ge_atTop (max (patchSupportRadius r z) (supNorm x))] with M hM
  have hM_supp : patchSupportRadius r z ≤ M := (le_max_left _ _).trans hM
  have hxM : x ∈ cube M := (mem_cube_iff_supNorm x M).mpr ((le_max_right _ _).trans hM)
  have hghs := spinMean_add_le_of_nonneg_field
    (fun u_v v_v : cube M => coupling β u_v.1 v_v.1)
    (fun u_v v_v => coupling_nonneg' hβ u_v.1 v_v.1)
    (g₀ := fun v : cube M => boundaryField β (cube M) (fun _ => 1) v.1)
    (h := fun v : cube M => u * patchField r z π v.1)
    (fun v => boundaryField_one_nonneg' hβ (cube M) v.1)
    (fun v => mul_nonneg hu (patchField_nonneg r z hπ0 v.1))
    ⟨x, hxM⟩
  have hlhs : gibbsMean (fun u_v v_v : cube M => coupling β u_v.1 v_v.1)
      (fun v : cube M => boundaryField β (cube M) (fun _ => 1) v.1 + u * patchField r z π v.1)
      (fun τ => spin (extend (cube M) τ x)) =
      spinMean (fun u_v v_v : cube M => coupling β u_v.1 v_v.1)
        (fun v : cube M => boundaryField β (cube M) (fun _ => 1) v.1 + u * patchField r z π v.1)
        ⟨x, hxM⟩ := by
    unfold spinMean
    exact congrArg (gibbsMean _ _) (funext fun τ => congrArg spin (extend_cube_of_mem τ hxM))
  have h0_eq : spinMean (fun u_v v_v : cube M => coupling β u_v.1 v_v.1)
      (fun v : cube M => boundaryField β (cube M) (fun _ => 1) v.1) ⟨x, hxM⟩ =
      plusBoxExpect β (cube M) (fun σ => spin (σ x)) := by
    unfold spinMean plusBoxExpect boxExpect
    exact (congrArg (gibbsMean _ _) (funext fun τ => congrArg spin (extend_cube_of_mem τ hxM))).symm
  have hsum_eq :
      (∑ v : cube M, (u * patchField r z π v.1) *
        gibbsCov (fun u_v v_v : cube M => coupling β u_v.1 v_v.1)
          (fun w : cube M => boundaryField β (cube M) (fun _ => 1) w.1)
          (fun τ => spin (τ ⟨x, hxM⟩)) (fun τ => spin (τ v))) =
      u * ∑ j : Fin n, ∑ y ∈ closedCube (z j) (4 * r), π j y * plusBoxCov β (cube M) x y := by
    unfold patchField
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsub := patch_closedCube_subset_cube hM_supp j
    have h1 :
        (∑ v : cube M,
          (u * if v.1 ∈ closedCube (z j) (4 * r) then π j v.1 else 0) *
            gibbsCov (fun u_v v_v : cube M => coupling β u_v.1 v_v.1)
              (fun w : cube M => boundaryField β (cube M) (fun _ => 1) w.1)
              (fun τ => spin (τ ⟨x, hxM⟩)) (fun τ => spin (τ v))) =
        ∑ y ∈ cube M,
          (u * if y ∈ closedCube (z j) (4 * r) then π j y else 0) * plusBoxCov β (cube M) x y := by
      rw [← Finset.sum_coe_sort (cube M)]
      refine Finset.sum_congr rfl fun v _ => ?_
      congr 1
      unfold gibbsCov plusBoxCov plusBoxExpect boxExpect
      have he1 : (fun σ : cube M → Bool => spin (extend (cube M) σ x) * spin (extend (cube M) σ v.1)) =
          fun τ => spin (τ ⟨x, hxM⟩) * spin (τ v) := by
        funext τ; rw [extend_cube_of_mem τ hxM, extend_cube_of_mem τ v.2]
      have he2 : (fun σ : cube M → Bool => spin (extend (cube M) σ x)) =
          fun τ => spin (τ ⟨x, hxM⟩) := by funext τ; exact congrArg spin (extend_cube_of_mem τ hxM)
      have he3 : (fun σ : cube M → Bool => spin (extend (cube M) σ v.1)) =
          fun τ => spin (τ v) := by funext τ; exact congrArg spin (extend_cube_of_mem τ v.2)
      rw [he1, he2, he3]
    rw [h1, ← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun y hy => by simp only [hy, ↓reduceIte]; ring
    · intro y _ hnot; simp [hnot]
  rw [hlhs]; rw [h0_eq, hsum_eq] at hghs
  exact hghs

/-- On `shellSet r r_sub (z i)`, `tiltW w = tiltU w * (1 - tiltRho w) ≤ C_U * √(criticalA r) * (1 - tiltRho w)`. -/
theorem tiltW_shell_le_one_sub_rho {β' β u₀ a C₃ C₄ H C_mag_r C_inv K_A : ℝ} {r r_sub n : ℕ}
    {z : Fin n → Site} {π : Fin n → Site → ℝ}
    (hβ' : 0 ≤ β') (hle : β' ≤ β) (hu₀0 : 0 ≤ u₀) (hu₀1 : u₀ ≤ 1)
    (hH20 : 20 ≤ H) (hr_sub1 : 1 ≤ r_sub) (h20r_sub : 20 * r_sub ≤ r)
    (hAr : 0 < criticalA r) (hC_inv : 0 ≤ C_inv) (hK_A : 0 ≤ K_A)
    (hmag_ub : spontMag β ≤ C_mag_r * √(criticalA r))
    (hplus' : Tendsto (fun M : ℕ => plusBoxLaw β' (cube M) 0) atTop (𝓝 (plusState β')))
    (hplus : Tendsto (fun M : ℕ => plusBoxLaw β (cube M) 0) atTop (𝓝 (plusState β)))
    (htrans' : ∀ z₀ : Site,
      (plusState β' : Measure (Site → Bool)).map (fun σ y => σ (y + z₀)) =
        (plusState β' : Measure (Site → Bool)))
    (htrans : ∀ z₀ : Site,
      (plusState β : Measure (Site → Bool)).map (fun σ y => σ (y + z₀)) =
        (plusState β : Measure (Site → Bool)))
    (htrunc_nn : ∀ x y : Site, 0 ≤ truncPair β x y)
    (htrunc_rsub : ∀ x y : Site, r_sub ≤ supDist x y → truncPair β x y ≤ C_inv * K_A * criticalA r)
    (hadm : TiltGapAssembly.IsAdmissiblePatchFamily β r a C₃ C₄ H z π)
    (i : Fin n) {w : Site} (hw : w ∈ shellSet r r_sub (z i))
    (hUw_pos : 0 < tiltU β' (u₀ * (criticalA r) ^ (-(1 / 2 : ℝ))) r z π w) :
    let u := u₀ * (criticalA r) ^ (-(1 / 2 : ℝ))
    tiltW β' u r z π w ≤
      (C_mag_r + C_inv * K_A + 1) * √(criticalA r) * (1 - tiltRho β' u r z π w) := by
  intro u
  have hπ0 : ∀ j y, 0 ≤ π j y := fun j => (hadm.1 j).1
  have hπ1 : ∀ j, ∑ y ∈ closedCube (z j) (4 * r), π j y = 1 := fun j => (hadm.1 j).2.2.1
  have hu : 0 ≤ u := mul_nonneg hu₀0 (Real.rpow_nonneg hAr.le _)
  have hbas := tilt_basic_and_lp_bounds hβ' hu hplus' htrans' hπ0 hπ1
  have hW_nn : 0 ≤ tiltW β' u r z π w := (hbas.1 w).2.1
  have h1_sub_rho_nn : 0 ≤ 1 - tiltRho β' u r z π w := by
    unfold tiltRho
    rw [sub_nonneg, div_le_one hUw_pos]
    unfold tiltW at hW_nn; linarith
  have hW_eq : tiltW β' u r z π w = tiltU β' u r z π w * (1 - tiltRho β' u r z π w) := by
    have hUw_ne : tiltU β' u r z π w ≠ 0 := hUw_pos.ne'
    unfold tiltW tiltRho
    field_simp [hUw_ne]
  have hU_cov := tiltU_le_spontMag_add_cov_sum hβ' hle hu hplus' hplus htrans hπ0 hπ1 w
  have hw_sdiff := Finset.mem_sdiff.mp hw
  have hw_hi : supDist w (z i) ≤ 5 * r + 10 * r_sub :=
    (mem_closedCube_iff_supDist (z i) w _).mp hw_sdiff.1
  have hw_lo : ¬ supDist w (z i) ≤ 5 * r + 5 * r_sub := fun hle' =>
    hw_sdiff.2 ((mem_closedCube_iff_supDist (z i) w _).mpr hle')
  have hcov_split :
      (∑ j : Fin n, ∑ y ∈ closedCube (z j) (4 * r), π j y * truncPair β w y) ≤
        (C_inv * K_A + 1) * criticalA r := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have hself :
        (∑ y ∈ closedCube (z i) (4 * r), π i y * truncPair β w y) ≤
          C_inv * K_A * criticalA r := by
      calc (∑ y ∈ closedCube (z i) (4 * r), π i y * truncPair β w y)
          ≤ ∑ y ∈ closedCube (z i) (4 * r), π i y * (C_inv * K_A * criticalA r) := by
            refine Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left ?_ (hπ0 i y)
            apply htrunc_rsub
            have hyz := (mem_closedCube_iff_supDist (z i) y (4 * r)).mp hy
            have htri := supDist_triangle w y (z i)
            omega
        _ = C_inv * K_A * criticalA r := by rw [← Finset.sum_mul, hπ1 i, one_mul]
    have hother :
        (∑ j ∈ Finset.univ.erase i, ∑ y ∈ closedCube (z j) (4 * r), π j y * truncPair β w y) ≤
          criticalA r := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ =>
        Finset.sum_nonneg fun y _ => mul_nonneg (hπ0 j y) (htrunc_nn w y)).trans (hadm.2.2.2 w)
      intro j hj
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
      have hsep : H * (r : ℝ) ≤ (supDist (z i) (z j) : ℝ) := hadm.2.2.1 i j hne.symm
      have hw_6r : (supDist w (z i) : ℝ) ≤ 6 * (r : ℝ) := by
        have : supDist w (z i) ≤ 6 * r := by omega
        exact_mod_cast this
      have htri : (supDist (z i) (z j) : ℝ) ≤ (supDist (z i) w : ℝ) + (supDist w (z j) : ℝ) := by
        exact_mod_cast supDist_triangle (z i) w (z j)
      rw [supDist_symm (z i) w] at htri
      have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      nlinarith
    linarith
  have hu_Ar : u * criticalA r ≤ √(criticalA r) := by
    dsimp [u]
    rw [Real.rpow_neg hAr.le, ← Real.sqrt_eq_rpow]
    have hs : 0 < √(criticalA r) := Real.sqrt_pos.mpr hAr
    calc u₀ * (√(criticalA r))⁻¹ * criticalA r
        = u₀ * √(criticalA r) := by
          nth_rw 2 [← Real.mul_self_sqrt hAr.le]
          field_simp [hs.ne']
      _ ≤ 1 * √(criticalA r) := mul_le_mul_of_nonneg_right hu₀1 hs.le
      _ = √(criticalA r) := one_mul _
  have hU_ub : tiltU β' u r z π w ≤ (C_mag_r + C_inv * K_A + 1) * √(criticalA r) := by
    calc tiltU β' u r z π w
        ≤ spontMag β + u * ∑ j : Fin n, ∑ y ∈ closedCube (z j) (4 * r), π j y * truncPair β w y :=
          hU_cov
      _ ≤ C_mag_r * √(criticalA r) + u * ((C_inv * K_A + 1) * criticalA r) :=
          add_le_add hmag_ub (mul_le_mul_of_nonneg_left hcov_split hu)
      _ = C_mag_r * √(criticalA r) + (C_inv * K_A + 1) * (u * criticalA r) := by ring
      _ ≤ C_mag_r * √(criticalA r) + (C_inv * K_A + 1) * √(criticalA r) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hu_Ar (by positivity))
      _ = (C_mag_r + C_inv * K_A + 1) * √(criticalA r) := by ring
  rw [hW_eq]
  exact mul_le_mul_of_nonneg_right hU_ub h1_sub_rho_nn

/-- Slightly fattened shell `Q_{5 r + 11 r_sub}(z₀) \ Q_{5 r + 4 r_sub}(z₀)` containing
`closedCube w b₀` for every `w ∈ shellSet r r_sub z₀` whenever `b₀ ≤ r_sub`. -/
def shellSetPlus (r r_sub : ℕ) (z₀ : Site) : Finset Site :=
  closedCube z₀ (5 * r + 11 * r_sub) \ closedCube z₀ (5 * r + 4 * r_sub)

theorem sum_shell_le_sum_shellSetPlus_avg {r r_sub b₀ : ℕ} (hb₀ : b₀ ≤ r_sub)
    (z₀ : Site) {f : Site → ℝ} (hf_nn : ∀ x : Site, 0 ≤ f x) :
    (∑ w ∈ shellSet r r_sub z₀, f w) ≤
      ∑ y₀ ∈ shellSetPlus r r_sub z₀,
        (((closedCube y₀ b₀).card : ℝ)⁻¹ * ∑ w ∈ closedCube y₀ b₀, f w) := by
  have hcard_eq : ∀ y : Site, ((closedCube y b₀).card : ℝ) = ((2 * b₀ + 1) ^ 3 : ℝ) :=
    fun y => by rw [card_closedCube]; push_cast; rfl
  have hN_pos : (0 : ℝ) < ((2 * b₀ + 1) ^ 3 : ℝ) := by positivity
  have hsub_plus : ∀ w ∈ shellSet r r_sub z₀, closedCube w b₀ ⊆ shellSetPlus r r_sub z₀ := by
    intro w hw y₀ hy₀
    have hw_sdiff := Finset.mem_sdiff.mp hw
    have hw_hi := (mem_closedCube_iff_supDist z₀ w _).mp hw_sdiff.1
    have hw_lo : ¬ supDist w z₀ ≤ 5 * r + 5 * r_sub := fun hle =>
      hw_sdiff.2 ((mem_closedCube_iff_supDist z₀ w _).mpr hle)
    have hwy := (mem_closedCube_iff_supDist w y₀ b₀).mp hy₀
    have ht1 := supDist_triangle y₀ w z₀
    have ht2 := supDist_triangle w y₀ z₀
    rw [supDist_symm w y₀] at ht2
    refine Finset.mem_sdiff.mpr ⟨(mem_closedCube_iff_supDist z₀ y₀ _).mpr (by omega), ?_⟩
    rw [mem_closedCube_iff_supDist]; omega
  have hsymm_mem : ∀ w y₀ : Site, y₀ ∈ closedCube w b₀ ↔ w ∈ closedCube y₀ b₀ := by
    intro w y₀
    rw [mem_closedCube_iff_supDist, mem_closedCube_iff_supDist, supDist_symm]
  calc (∑ w ∈ shellSet r r_sub z₀, f w)
      = ∑ w ∈ shellSet r r_sub z₀,
          ((((2 * b₀ + 1) ^ 3 : ℝ))⁻¹ * ∑ _y₀ ∈ closedCube w b₀, f w) := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul, hcard_eq w, inv_mul_cancel_left₀ hN_pos.ne']
    _ ≤ ∑ w ∈ shellSet r r_sub z₀,
          ((((2 * b₀ + 1) ^ 3 : ℝ))⁻¹ *
            ∑ y₀ ∈ shellSetPlus r r_sub z₀, if w ∈ closedCube y₀ b₀ then f w else 0) := by
        refine Finset.sum_le_sum fun w hw => mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h1 : (∑ _y₀ ∈ closedCube w b₀, f w) =
            ∑ y₀ ∈ closedCube w b₀, if w ∈ closedCube y₀ b₀ then f w else 0 :=
          Finset.sum_congr rfl fun y₀ hy₀ => (if_pos ((hsymm_mem w y₀).mp hy₀)).symm
        rw [h1]
        exact Finset.sum_le_sum_of_subset_of_nonneg (hsub_plus w hw)
          fun y₀ _ _ => by split_ifs <;> [exact hf_nn w; exact le_rfl]
    _ = ∑ y₀ ∈ shellSetPlus r r_sub z₀,
          ((((2 * b₀ + 1) ^ 3 : ℝ))⁻¹ *
            ∑ w ∈ shellSet r r_sub z₀, if w ∈ closedCube y₀ b₀ then f w else 0) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
    _ ≤ ∑ y₀ ∈ shellSetPlus r r_sub z₀,
          (((closedCube y₀ b₀).card : ℝ)⁻¹ * ∑ w ∈ closedCube y₀ b₀, f w) := by
        refine Finset.sum_le_sum fun y₀ _ => ?_
        rw [hcard_eq y₀]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← Finset.sum_filter]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun w _ _ => hf_nn w
        intro w hw; exact (Finset.mem_filter.mp hw).2

theorem shellSetPlus_div_shellSet_le {r r_sub K_sh : ℕ} (hr_sub1 : 1 ≤ r_sub)
    (hr_le : r ≤ K_sh * r_sub) (z₀ : Site) :
    (r_sub : ℝ) ^ 3 ≤ ((shellSet r r_sub z₀).card : ℝ) ∧
    ((shellSetPlus r r_sub z₀).card : ℝ) / ((shellSet r r_sub z₀).card : ℝ) ≤
      (10 * (K_sh : ℝ) + 23) ^ 3 := by
  let y_c : Site := z₀ + Pi.single 0 ((5 * r + 7 * r_sub : ℕ) : ℤ)
  have hy_dist : supDist y_c z₀ = 5 * r + 7 * r_sub := by
    have hsub : y_c - z₀ = Pi.single 0 ((5 * r + 7 * r_sub : ℕ) : ℤ) := by
      dsimp [y_c]; abel
    unfold supDist supNorm; rw [hsub]
    apply le_antisymm
    · refine Finset.sup_le fun c _ => ?_
      fin_cases c <;> simp <;> omega
    · have h0 := Finset.le_sup (f := fun c : Fin 3 =>
        ((Pi.single (0 : Fin 3) ((5 * r + 7 * r_sub : ℕ) : ℤ) : Site) c).natAbs)
        (Finset.mem_univ (0 : Fin 3))
      simp only [Pi.single_eq_same, Int.natAbs_natCast] at h0
      exact h0
  have hsub_sh : closedCube y_c r_sub ⊆ shellSet r r_sub z₀ :=
    closedCube_subset_shellSet hr_sub1 hy_dist le_rfl
  have hlb_nat : r_sub ^ 3 ≤ (shellSet r r_sub z₀).card := by
    calc r_sub ^ 3 ≤ (2 * r_sub + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ = (closedCube y_c r_sub).card := (card_closedCube y_c r_sub).symm
      _ ≤ (shellSet r r_sub z₀).card := Finset.card_le_card hsub_sh
  have hlb : (r_sub : ℝ) ^ 3 ≤ ((shellSet r r_sub z₀).card : ℝ) := by exact_mod_cast hlb_nat
  have hub_nat : (shellSetPlus r r_sub z₀).card ≤ ((10 * K_sh + 23) * r_sub) ^ 3 := by
    have h1 : (shellSetPlus r r_sub z₀).card ≤ (closedCube z₀ (5 * r + 11 * r_sub)).card :=
      Finset.card_le_card Finset.sdiff_subset
    rw [card_closedCube] at h1
    have hside : 2 * (5 * r + 11 * r_sub) + 1 ≤ (10 * K_sh + 23) * r_sub := by
      have : 5 * r ≤ 5 * K_sh * r_sub := by nlinarith
      nlinarith
    exact h1.trans (Nat.pow_le_pow_left hside 3)
  have hub : ((shellSetPlus r r_sub z₀).card : ℝ) ≤ (10 * (K_sh : ℝ) + 23) ^ 3 * (r_sub : ℝ) ^ 3 := by
    have hcast : ((shellSetPlus r r_sub z₀).card : ℝ) ≤ (((10 * K_sh + 23) * r_sub : ℕ) : ℝ) ^ 3 := by
      exact_mod_cast hub_nat
    calc ((shellSetPlus r r_sub z₀).card : ℝ)
        ≤ (((10 * K_sh + 23) * r_sub : ℕ) : ℝ) ^ 3 := hcast
      _ = (10 * (K_sh : ℝ) + 23) ^ 3 * (r_sub : ℝ) ^ 3 := by push_cast; ring
  have hsh_pos : (0 : ℝ) < ((shellSet r r_sub z₀).card : ℝ) :=
    lt_of_lt_of_le (pow_pos (Nat.cast_pos.mpr hr_sub1) 3) hlb
  refine ⟨hlb, (div_le_iff₀ hsh_pos).mpr ?_⟩
  exact hub.trans (mul_le_mul_of_nonneg_left hlb (by positivity))

/-! #### 5.1. Integer-Arc-Length Outward Cone Grid and Hit-Count Lemma -/

def domCoord (z₀ y₀ : Site) : Fin 3 :=
  if (y₀ 0 - z₀ 0).natAbs = supDist y₀ z₀ then 0
  else if (y₀ 1 - z₀ 1).natAbs = supDist y₀ z₀ then 1
  else 2

def domSign (z₀ y₀ : Site) : ℤ :=
  if z₀ (domCoord z₀ y₀) ≤ y₀ (domCoord z₀ y₀) then 1 else -1

def transCoords (c₀ : Fin 3) : Fin 3 × Fin 3 :=
  match c₀ with
  | 0 => (1, 2)
  | 1 => (0, 2)
  | 2 => (0, 1)

theorem transCoords_spec (c₀ : Fin 3) :
    c₀ ≠ (transCoords c₀).1 ∧
    c₀ ≠ (transCoords c₀).2 ∧
    (transCoords c₀).1 ≠ (transCoords c₀).2 ∧
    ∀ c : Fin 3, c = c₀ ∨ c = (transCoords c₀).1 ∨ c = (transCoords c₀).2 := by
  fin_cases c₀ <;> decide

theorem natAbs_domCoord (z₀ y₀ : Site) :
    (y₀ (domCoord z₀ y₀) - z₀ (domCoord z₀ y₀)).natAbs = supDist y₀ z₀ := by
  obtain ⟨c, _, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 3 => ((y₀ - z₀) c).natAbs)
  have hsup : supDist y₀ z₀ = (y₀ c - z₀ c).natAbs := hc
  unfold domCoord
  by_cases h0 : (y₀ 0 - z₀ 0).natAbs = supDist y₀ z₀
  · simp [h0]
  · by_cases h1 : (y₀ 1 - z₀ 1).natAbs = supDist y₀ z₀
    · simp [h0, h1]
    · simp only [h0, h1, ↓reduceIte]
      fin_cases c
      · exact absurd hsup.symm h0
      · exact absurd hsup.symm h1
      · exact hsup.symm

theorem domSign_spec (z₀ y₀ : Site) :
    domSign z₀ y₀ * domSign z₀ y₀ = 1 ∧
    (domSign z₀ y₀).natAbs = 1 ∧
    y₀ (domCoord z₀ y₀) - z₀ (domCoord z₀ y₀) = domSign z₀ y₀ * (supDist y₀ z₀ : ℤ) := by
  have hd := natAbs_domCoord z₀ y₀
  unfold domSign
  split_ifs with hle <;> refine ⟨by norm_num, by decide, ?_⟩ <;> omega

def coneGrid (M_g : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(M_g : ℤ)) (M_g : ℤ) ×ˢ Finset.Icc (-(M_g : ℤ)) (M_g : ℤ)

theorem card_coneGrid (M_g : ℕ) : (coneGrid M_g).card = (2 * M_g + 1) ^ 2 := by
  unfold coneGrid
  rw [Finset.card_product, Int.card_Icc]
  have h : ((M_g : ℤ) + 1 - -(M_g : ℤ)).toNat = 2 * M_g + 1 := by omega
  rw [h, sq]

/-- Integer-arc-length ray point starting at `y₀` moving outward from `z₀` in grid direction `p`. -/
def rayPt (z₀ y₀ : Site) (M_g : ℕ) (p : ℤ × ℤ) (t : ℕ) : Site :=
  let c₀ := domCoord z₀ y₀
  let σ₀ := domSign z₀ y₀
  let tc := transCoords c₀
  fun c =>
    if c = c₀ then y₀ c₀ + (t : ℤ) * σ₀
    else if c = tc.1 then y₀ tc.1 + ((t : ℤ) * p.1) / (4 * (M_g : ℤ))
    else y₀ tc.2 + ((t : ℤ) * p.2) / (4 * (M_g : ℤ))

theorem rayPt_zero (z₀ y₀ : Site) (M_g : ℕ) (p : ℤ × ℤ) :
    rayPt z₀ y₀ M_g p 0 = y₀ := by
  funext c
  rcases (transCoords_spec (domCoord z₀ y₀)) with ⟨hne1, hne2, hne12, hcov⟩
  rcases hcov c with rfl | rfl | rfl
  · simp [rayPt]
  · simp [rayPt, hne1.symm]
  · simp [rayPt, hne2.symm, hne12.symm]

private lemma ediv_sub_natAbs_le {M_g : ℕ} (hMg : 1 ≤ M_g) {p_m : ℤ}
    (hlo : -(M_g : ℤ) ≤ p_m) (hhi : p_m ≤ (M_g : ℤ)) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    (((t₂ : ℤ) * p_m) / (4 * (M_g : ℤ)) - ((t₁ : ℤ) * p_m) / (4 * (M_g : ℤ))).natAbs ≤
      t₂ - t₁ := by
  let D : ℤ := 4 * (M_g : ℤ)
  have hD_pos : 0 < D := by dsimp [D]; omega
  set q₂ : ℤ := ((t₂ : ℤ) * p_m) / D
  set r₂ : ℤ := ((t₂ : ℤ) * p_m) % D
  set q₁ : ℤ := ((t₁ : ℤ) * p_m) / D
  set r₁ : ℤ := ((t₁ : ℤ) * p_m) % D
  have heq₂ : r₂ + D * q₂ = (t₂ : ℤ) * p_m := Int.emod_add_mul_ediv ((t₂ : ℤ) * p_m) D
  have hr₂_0 : 0 ≤ r₂ := Int.emod_nonneg _ hD_pos.ne'
  have hr₂_D : r₂ < D := Int.emod_lt_of_pos _ hD_pos
  have heq₁ : r₁ + D * q₁ = (t₁ : ℤ) * p_m := Int.emod_add_mul_ediv ((t₁ : ℤ) * p_m) D
  have hr₁_0 : 0 ≤ r₁ := Int.emod_nonneg _ hD_pos.ne'
  have hr₁_D : r₁ < D := Int.emod_lt_of_pos _ hD_pos
  have hdiff : D * (q₂ - q₁) = ((t₂ : ℤ) - (t₁ : ℤ)) * p_m - (r₂ - r₁) := by linarith
  have hd_nn : 0 ≤ (t₂ : ℤ) - (t₁ : ℤ) := by omega
  have hpm_hi : ((t₂ : ℤ) - (t₁ : ℤ)) * p_m ≤ ((t₂ : ℤ) - (t₁ : ℤ)) * (M_g : ℤ) :=
    mul_le_mul_of_nonneg_left hhi hd_nn
  have hpm_lo : -(((t₂ : ℤ) - (t₁ : ℤ)) * (M_g : ℤ)) ≤ ((t₂ : ℤ) - (t₁ : ℤ)) * p_m := by
    have := mul_le_mul_of_nonneg_left hlo hd_nn; linarith
  rcases eq_or_lt_of_le ht with rfl | hlt
  · simp [q₁, q₂]
  · by_cases h1 : t₂ = t₁ + 1
    · subst h1
      have hq_hi : q₂ - q₁ ≤ 1 := by dsimp [D] at hdiff hr₁_D hr₂_D; nlinarith
      have hq_lo : -1 ≤ q₂ - q₁ := by dsimp [D] at hdiff hr₁_D hr₂_D; nlinarith
      omega
    · have hd2 : 2 ≤ (t₂ : ℤ) - (t₁ : ℤ) := by omega
      have hq_hi : q₂ - q₁ ≤ (t₂ : ℤ) - (t₁ : ℤ) := by dsimp [D] at hdiff hr₁_D hr₂_D; nlinarith
      have hq_lo : -((t₂ : ℤ) - (t₁ : ℤ)) ≤ q₂ - q₁ := by dsimp [D] at hdiff hr₁_D hr₂_D; nlinarith
      omega

theorem supDist_rayPt_sub (z₀ y₀ : Site) {M_g : ℕ} (hMg : 1 ≤ M_g)
    {p : ℤ × ℤ} (hp : p ∈ coneGrid M_g) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    supDist (rayPt z₀ y₀ M_g p t₁) (rayPt z₀ y₀ M_g p t₂) = t₂ - t₁ := by
  obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
  obtain ⟨hp1_lo, hp1_hi⟩ := Finset.mem_Icc.mp hp1
  obtain ⟨hp2_lo, hp2_hi⟩ := Finset.mem_Icc.mp hp2
  rcases transCoords_spec (domCoord z₀ y₀) with ⟨hne1, hne2, hne12, hcov⟩
  obtain ⟨_, hσ_abs, _⟩ := domSign_spec z₀ y₀
  have hc₀_eq :
      ((rayPt z₀ y₀ M_g p t₁ - rayPt z₀ y₀ M_g p t₂) (domCoord z₀ y₀)).natAbs = t₂ - t₁ := by
    simp only [Pi.sub_apply, rayPt, ↓reduceIte]
    have hsub : (y₀ (domCoord z₀ y₀) + (t₁ : ℤ) * domSign z₀ y₀) -
        (y₀ (domCoord z₀ y₀) + (t₂ : ℤ) * domSign z₀ y₀) =
        -((t₂ - t₁ : ℕ) : ℤ) * domSign z₀ y₀ := by
      rw [Nat.cast_sub ht]; ring
    rw [hsub, Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast, hσ_abs, mul_one]
  apply le_antisymm
  · unfold supDist supNorm
    refine Finset.sup_le fun c _ => ?_
    rcases hcov c with rfl | rfl | rfl
    · exact hc₀_eq.le
    · simp only [Pi.sub_apply, rayPt, hne1.symm, ↓reduceIte]
      have hneg : (y₀ (transCoords (domCoord z₀ y₀)).1 + ((t₁ : ℤ) * p.1) / (4 * (M_g : ℤ))) -
          (y₀ (transCoords (domCoord z₀ y₀)).1 + ((t₂ : ℤ) * p.1) / (4 * (M_g : ℤ))) =
          -(((t₂ : ℤ) * p.1) / (4 * (M_g : ℤ)) - ((t₁ : ℤ) * p.1) / (4 * (M_g : ℤ))) := by ring
      rw [hneg, Int.natAbs_neg]
      exact ediv_sub_natAbs_le hMg hp1_lo hp1_hi ht
    · simp only [Pi.sub_apply, rayPt, hne2.symm, hne12.symm, ↓reduceIte]
      have hneg : (y₀ (transCoords (domCoord z₀ y₀)).2 + ((t₁ : ℤ) * p.2) / (4 * (M_g : ℤ))) -
          (y₀ (transCoords (domCoord z₀ y₀)).2 + ((t₂ : ℤ) * p.2) / (4 * (M_g : ℤ))) =
          -(((t₂ : ℤ) * p.2) / (4 * (M_g : ℤ)) - ((t₁ : ℤ) * p.2) / (4 * (M_g : ℤ))) := by ring
      rw [hneg, Int.natAbs_neg]
      exact ediv_sub_natAbs_le hMg hp2_lo hp2_hi ht
  · rw [← hc₀_eq]
    unfold supDist supNorm
    exact Finset.le_sup (f := fun c : Fin 3 =>
      ((rayPt z₀ y₀ M_g p t₁ - rayPt z₀ y₀ M_g p t₂) c).natAbs) (Finset.mem_univ _)

theorem supDist_rayPt_center (z₀ y₀ : Site) {M_g : ℕ} (hMg : 1 ≤ M_g)
    {p : ℤ × ℤ} (hp : p ∈ coneGrid M_g) (t : ℕ) :
    supDist (rayPt z₀ y₀ M_g p t) z₀ = supDist y₀ z₀ + t := by
  apply le_antisymm
  · have htri := supDist_triangle (rayPt z₀ y₀ M_g p t) y₀ z₀
    have hd0 : supDist (rayPt z₀ y₀ M_g p t) y₀ = t := by
      nth_rw 2 [← rayPt_zero z₀ y₀ M_g p]
      rw [supDist_symm, supDist_rayPt_sub z₀ y₀ hMg hp (Nat.zero_le t), Nat.sub_zero]
    omega
  · obtain ⟨_, hσ_abs, hdom_diff⟩ := domSign_spec z₀ y₀
    have hc₀ : ((rayPt z₀ y₀ M_g p t - z₀) (domCoord z₀ y₀)).natAbs = supDist y₀ z₀ + t := by
      simp only [Pi.sub_apply, rayPt, ↓reduceIte]
      have h1 : y₀ (domCoord z₀ y₀) + (t : ℤ) * domSign z₀ y₀ - z₀ (domCoord z₀ y₀) =
          domSign z₀ y₀ * ((supDist y₀ z₀ + t : ℕ) : ℤ) := by
        push_cast; linarith [hdom_diff]
      rw [h1, Int.natAbs_mul, hσ_abs, one_mul, Int.natAbs_natCast]
    rw [← hc₀]
    unfold supDist supNorm
    exact Finset.le_sup (f := fun c : Fin 3 => ((rayPt z₀ y₀ M_g p t - z₀) c).natAbs)
      (Finset.mem_univ _)

private lemma int_natAbs_le_iff_abs_le {x : ℤ} {B : ℕ} :
    x.natAbs ≤ B ↔ |x| ≤ (B : ℤ) := by
  cases x with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, Int.natAbs_natCast,
      abs_of_nonneg (Nat.cast_nonneg (α := ℤ) n)]
    exact Int.ofNat_le.symm
  | negSucc n =>
    rw [Int.natAbs_negSucc, Int.negSucc_eq, abs_neg,
      abs_of_nonneg (by positivity : (0 : ℤ) ≤ (n : ℤ) + 1)]
    push_cast
    omega

theorem rayPt_apply (z₀ y₀ : Site) (M_g : ℕ) (p : ℤ × ℤ) (t : ℕ) :
    rayPt z₀ y₀ M_g p t (domCoord z₀ y₀) =
      y₀ (domCoord z₀ y₀) + (t : ℤ) * domSign z₀ y₀ ∧
    rayPt z₀ y₀ M_g p t (transCoords (domCoord z₀ y₀)).1 =
      y₀ (transCoords (domCoord z₀ y₀)).1 + ((t : ℤ) * p.1) / (4 * (M_g : ℤ)) ∧
    rayPt z₀ y₀ M_g p t (transCoords (domCoord z₀ y₀)).2 =
      y₀ (transCoords (domCoord z₀ y₀)).2 + ((t : ℤ) * p.2) / (4 * (M_g : ℤ)) := by
  rcases transCoords_spec (domCoord z₀ y₀) with ⟨hne1, hne2, hne12, _⟩
  refine ⟨by simp [rayPt], by simp [rayPt, hne1.symm], by simp [rayPt, hne2.symm, hne12.symm]⟩

open Classical in
/-- **Universal Outward-Cone Hit-Count Lemma (`cone_hit_card_le`):**
the number of grid directions `p ∈ coneGrid M_g` whose ray `t ↦ rayPt z₀ y₀ M_g p t` ever enters
`closedCube w B` (with `8 * (B + 1) ≤ T_min`, `T_min ≤ supDist w y₀`, `T_min ≤ M_g`) is at most
`111 * ((B + 1) / T_min)^2 * (coneGrid M_g).card`. -/
theorem cone_hit_card_le (z₀ y₀ w : Site) {M_g B T_min : ℕ}
    (hB_T : 8 * (B + 1) ≤ T_min) (hT_dist : T_min ≤ supDist w y₀) (hT_Mg : T_min ≤ M_g) :
    (((coneGrid M_g).filter
      (fun p => ∃ t : ℕ, rayPt z₀ y₀ M_g p t ∈ closedCube w B)).card : ℝ) ≤
      111 * (((B + 1 : ℕ) : ℝ) / (T_min : ℝ)) ^ 2 * ((coneGrid M_g).card : ℝ) := by
  have hT_pos_nat : 8 ≤ T_min := by omega
  have hMg1 : 1 ≤ M_g := by omega
  set H_set : Finset (ℤ × ℤ) :=
    (coneGrid M_g).filter (fun p => ∃ t : ℕ, rayPt z₀ y₀ M_g p t ∈ closedCube w B)
  by_cases hne : H_set.Nonempty
  · let c₀ := domCoord z₀ y₀
    let σ₀ := domSign z₀ y₀
    let tc := transCoords c₀
    obtain ⟨hσ_sq, hσ_abs, _⟩ := domSign_spec z₀ y₀
    have hσ_abs_z : |σ₀| = 1 := by
      have h1 : σ₀.natAbs ≤ 1 := hσ_abs.le
      have h2 : ¬ σ₀.natAbs ≤ 0 := by omega
      have hle1 := int_natAbs_le_iff_abs_le.mp h1
      have hgt0 : ¬ |σ₀| ≤ (0 : ℕ) := fun h0 => h2 (int_natAbs_le_iff_abs_le.mpr h0)
      push_cast at hle1 hgt0
      omega
    let t₀ : ℤ := σ₀ * (w c₀ - y₀ c₀)
    let R_hit : ℤ := 5 * ((B : ℤ) + 1) * (M_g : ℤ)
    let A₁ : ℤ := 4 * (M_g : ℤ) * (w tc.1 - y₀ tc.1)
    let A₂ : ℤ := 4 * (M_g : ℤ) * (w tc.2 - y₀ tc.2)
    have hR_nn : 0 ≤ R_hit := by dsimp [R_hit]; positivity
    -- Extract lower bound `T_min ≤ 2 * t₀` from a single witness in `H_set`:
    obtain ⟨p₀, hp₀⟩ := hne
    obtain ⟨hp₀_grid, t_wit, htwit_mem⟩ := Finset.mem_filter.mp hp₀
    have htwit_dist : supDist (rayPt z₀ y₀ M_g p₀ t_wit) w ≤ B :=
      (mem_closedCube_iff_supDist w _ B).mp htwit_mem
    have htwit_y₀ : supDist (rayPt z₀ y₀ M_g p₀ t_wit) y₀ = t_wit := by
      nth_rw 2 [← rayPt_zero z₀ y₀ M_g p₀]
      rw [supDist_symm, supDist_rayPt_sub z₀ y₀ hMg1 hp₀_grid (Nat.zero_le _), Nat.sub_zero]
    have htri_wit := supDist_triangle w (rayPt z₀ y₀ M_g p₀ t_wit) y₀
    rw [supDist_symm w (rayPt z₀ y₀ M_g p₀ t_wit)] at htri_wit
    have htwit_lb : T_min ≤ t_wit + B := by omega
    have htwit_c0 : (rayPt z₀ y₀ M_g p₀ t_wit c₀ - w c₀).natAbs ≤ B :=
      (Finset.le_sup (f := fun c : Fin 3 => ((rayPt z₀ y₀ M_g p₀ t_wit - w) c).natAbs)
        (Finset.mem_univ c₀)).trans htwit_dist
    have htwit_t0 : |(t_wit : ℤ) - t₀| ≤ (B : ℤ) := by
      have h1 : |(y₀ c₀ + (t_wit : ℤ) * σ₀) - w c₀| ≤ (B : ℤ) := by
        have hr0 : rayPt z₀ y₀ M_g p₀ t_wit c₀ = y₀ c₀ + (t_wit : ℤ) * σ₀ :=
          (rayPt_apply z₀ y₀ M_g p₀ t_wit).1
        rw [hr0] at htwit_c0
        exact int_natAbs_le_iff_abs_le.mp htwit_c0
      have h2 : (t_wit : ℤ) - t₀ = σ₀ * ((y₀ c₀ + (t_wit : ℤ) * σ₀) - w c₀) := by
        dsimp [t₀]; ring_nf; rw [show σ₀ ^ 2 = 1 by nlinarith only [hσ_sq]]; ring
      rw [h2, abs_mul, hσ_abs_z, one_mul]; exact h1
    have ht₀_ge : (T_min : ℤ) ≤ 2 * t₀ := by
      have h1 := (abs_le.mp htwit_t0).2
      omega
    have ht₀_pos : 0 < t₀ := by omega
    -- Every `p ∈ H_set` satisfies `|t₀ * p.1 - A₁| ≤ R_hit` and `|t₀ * p.2 - A₂| ≤ R_hit`:
    let S₁ : Finset ℤ := (Finset.Icc (-(M_g : ℤ)) (M_g : ℤ)).filter fun q => |t₀ * q - A₁| ≤ R_hit
    let S₂ : Finset ℤ := (Finset.Icc (-(M_g : ℤ)) (M_g : ℤ)).filter fun q => |t₀ * q - A₂| ≤ R_hit
    have hsub_prod : H_set ⊆ S₁ ×ˢ S₂ := by
      intro p hp
      obtain ⟨hp_grid, t, ht_mem⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1_Icc, hp2_Icc⟩ := Finset.mem_product.mp hp_grid
      have hdist_B : supDist (rayPt z₀ y₀ M_g p t) w ≤ B :=
        (mem_closedCube_iff_supDist w _ B).mp ht_mem
      have hc0_le : (rayPt z₀ y₀ M_g p t c₀ - w c₀).natAbs ≤ B :=
        (Finset.le_sup (f := fun c : Fin 3 => ((rayPt z₀ y₀ M_g p t - w) c).natAbs)
          (Finset.mem_univ c₀)).trans hdist_B
      have ht_t0 : |(t : ℤ) - t₀| ≤ (B : ℤ) := by
        have h1 : |(y₀ c₀ + (t : ℤ) * σ₀) - w c₀| ≤ (B : ℤ) := by
          have hr0 : rayPt z₀ y₀ M_g p t c₀ = y₀ c₀ + (t : ℤ) * σ₀ :=
            (rayPt_apply z₀ y₀ M_g p t).1
          rw [hr0] at hc0_le
          exact int_natAbs_le_iff_abs_le.mp hc0_le
        have h2 : (t : ℤ) - t₀ = σ₀ * ((y₀ c₀ + (t : ℤ) * σ₀) - w c₀) := by
          dsimp [t₀]; ring_nf; rw [show σ₀ ^ 2 = 1 by nlinarith only [hσ_sq]]; ring
        rw [h2, abs_mul, hσ_abs_z, one_mul]; exact h1
      have hcoord_bound : ∀ (q : ℤ) (hq : q ∈ Finset.Icc (-(M_g : ℤ)) (M_g : ℤ))
          (c_m : Fin 3),
          (((y₀ c_m + ((t : ℤ) * q) / (4 * (M_g : ℤ))) - w c_m).natAbs ≤ B) →
          |t₀ * q - 4 * (M_g : ℤ) * (w c_m - y₀ c_m)| ≤ R_hit := by
        intro q hq c_m hcm
        have hq_abs : |q| ≤ (M_g : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hq)
        have h1 : |(t : ℤ) * q - t₀ * q| ≤ (B : ℤ) * (M_g : ℤ) := by
          rw [← sub_mul, abs_mul]; exact mul_le_mul ht_t0 hq_abs (abs_nonneg q) (by positivity)
        let D : ℤ := 4 * (M_g : ℤ)
        have hD_pos : 0 < D := by dsimp [D]; omega
        have hed := Int.emod_add_mul_ediv ((t : ℤ) * q) D
        have hrem0 := Int.emod_nonneg ((t : ℤ) * q) hD_pos.ne'
        have hremD := Int.emod_lt_of_pos ((t : ℤ) * q) hD_pos
        have hquo_B : |((t : ℤ) * q) / D - (w c_m - y₀ c_m)| ≤ (B : ℤ) := by
          have hcm_abs : |(y₀ c_m + ((t : ℤ) * q) / D) - w c_m| ≤ (B : ℤ) :=
            int_natAbs_le_iff_abs_le.mp hcm
          have heq_sub : (y₀ c_m + ((t : ℤ) * q) / D) - w c_m =
              ((t : ℤ) * q) / D - (w c_m - y₀ c_m) := by ring
          rwa [heq_sub] at hcm_abs
        have h2 : |(t : ℤ) * q - D * (w c_m - y₀ c_m)| ≤ D * ((B : ℤ) + 1) := by
          obtain ⟨hq_lo, hq_hi⟩ := abs_le.mp hquo_B
          have hm_lo := mul_le_mul_of_nonneg_left hq_lo hD_pos.le
          have hm_hi := mul_le_mul_of_nonneg_left hq_hi hD_pos.le
          rw [abs_le]
          constructor <;> linarith only [hed, hrem0, hremD, hm_lo, hm_hi, hD_pos]
        have htri_abs := abs_add_le (t₀ * q - (t : ℤ) * q) ((t : ℤ) * q - D * (w c_m - y₀ c_m))
        rw [abs_sub_comm (t₀ * q)] at htri_abs
        have hsum_eq : (t₀ * q - (t : ℤ) * q) + ((t : ℤ) * q - D * (w c_m - y₀ c_m)) =
            t₀ * q - D * (w c_m - y₀ c_m) := by ring
        rw [hsum_eq] at htri_abs
        dsimp [D, R_hit] at h2 htri_abs ⊢
        linarith
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hp1_Icc, ?_⟩,
        Finset.mem_filter.mpr ⟨hp2_Icc, ?_⟩⟩
      · apply hcoord_bound p.1 hp1_Icc tc.1
        have h1 : (rayPt z₀ y₀ M_g p t tc.1 - w tc.1).natAbs ≤ B :=
          (Finset.le_sup (f := fun c : Fin 3 => ((rayPt z₀ y₀ M_g p t - w) c).natAbs)
            (Finset.mem_univ tc.1)).trans hdist_B
        have hr1 : rayPt z₀ y₀ M_g p t tc.1 = y₀ tc.1 + ((t : ℤ) * p.1) / (4 * (M_g : ℤ)) :=
          (rayPt_apply z₀ y₀ M_g p t).2.1
        rwa [hr1] at h1
      · apply hcoord_bound p.2 hp2_Icc tc.2
        have h2 : (rayPt z₀ y₀ M_g p t tc.2 - w tc.2).natAbs ≤ B :=
          (Finset.le_sup (f := fun c : Fin 3 => ((rayPt z₀ y₀ M_g p t - w) c).natAbs)
            (Finset.mem_univ tc.2)).trans hdist_B
        have hr2 : rayPt z₀ y₀ M_g p t tc.2 = y₀ tc.2 + ((t : ℤ) * p.2) / (4 * (M_g : ℤ)) :=
          (rayPt_apply z₀ y₀ M_g p t).2.2
        rwa [hr2] at h2
    -- Bound `S₁.card` and `S₂.card` via interval containment:
    have hcard_S : ∀ A_m : ℤ,
        (((Finset.Icc (-(M_g : ℤ)) (M_g : ℤ)).filter fun q => |t₀ * q - A_m| ≤ R_hit).card : ℝ) ≤
          21 * ((B + 1 : ℕ) : ℝ) * (M_g : ℝ) / (T_min : ℝ) := by
      intro A_m
      set S : Finset ℤ :=
        (Finset.Icc (-(M_g : ℤ)) (M_g : ℤ)).filter fun q => |t₀ * q - A_m| ≤ R_hit
      by_cases hS : S.Nonempty
      · let q_min := S.min' hS
        let L_int : ℤ := (2 * R_hit) / t₀
        have hL_nn : 0 ≤ L_int := Int.ediv_nonneg (by positivity) ht₀_pos.le
        have hS_sub : S ⊆ Finset.Icc q_min (q_min + L_int) := by
          intro q hq
          have hq_ge : q_min ≤ q := Finset.min'_le S q hq
          have h1 := abs_le.mp (Finset.mem_filter.mp hq).2
          have h0 := abs_le.mp (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
          have hmul_le : t₀ * (q - q_min) ≤ 2 * R_hit := by linarith only [h1.2, h0.1]
          have hed := Int.emod_add_mul_ediv (2 * R_hit) t₀
          have hrem := Int.emod_lt_of_pos (2 * R_hit) ht₀_pos
          have hq_le : q ≤ q_min + L_int := by
            dsimp [L_int] at hed ⊢
            nlinarith only [hmul_le, hed, hrem, ht₀_pos]
          exact Finset.mem_Icc.mpr ⟨hq_ge, hq_le⟩
        have hcard_z : (S.card : ℤ) ≤ L_int + 1 := by
          have hc := Finset.card_le_card hS_sub
          rw [Int.card_Icc] at hc
          omega
        have hL_le_T : (T_min : ℤ) * L_int ≤ 20 * ((B : ℤ) + 1) * (M_g : ℤ) := by
          have hed := Int.emod_add_mul_ediv (2 * R_hit) t₀
          have hrem0 := Int.emod_nonneg (2 * R_hit) ht₀_pos.ne'
          have hmul1 : (T_min : ℤ) * L_int ≤ (2 * t₀) * L_int :=
            mul_le_mul_of_nonneg_right ht₀_ge hL_nn
          have hmul2 : (2 * t₀) * L_int ≤ 4 * R_hit := by
            dsimp [L_int] at hed ⊢
            linarith only [hed, hrem0]
          dsimp [R_hit] at hmul2
          linarith only [hmul1, hmul2]
        have hcard_T : (T_min : ℤ) * (S.card : ℤ) ≤ 21 * ((B : ℤ) + 1) * (M_g : ℤ) := by
          have hTM : (T_min : ℤ) ≤ ((B : ℤ) + 1) * (M_g : ℤ) := by
            have h1 : (T_min : ℤ) ≤ 1 * (M_g : ℤ) := by
              rw [one_mul]; exact (Nat.cast_le (α := ℤ)).mpr hT_Mg
            have h2 : 1 * (M_g : ℤ) ≤ ((B : ℤ) + 1) * (M_g : ℤ) :=
              mul_le_mul_of_nonneg_right (by omega) (Nat.cast_nonneg M_g)
            exact h1.trans h2
          have hmul3 := mul_le_mul_of_nonneg_left hcard_z (Nat.cast_nonneg T_min)
          linarith only [hmul3, hL_le_T, hTM]
        have hT_pos_R : (0 : ℝ) < (T_min : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [le_div_iff₀ hT_pos_R]
        have hreal : ((T_min : ℝ) * (S.card : ℝ)) ≤ 21 * ((B + 1 : ℕ) : ℝ) * (M_g : ℝ) := by
          push_cast at hcard_T ⊢; exact_mod_cast hcard_T
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty, Nat.cast_zero]
        positivity
    have hH_card : (H_set.card : ℝ) ≤ (S₁.card : ℝ) * (S₂.card : ℝ) := by
      have hc := Finset.card_le_card hsub_prod
      rw [Finset.card_product] at hc
      exact_mod_cast hc
    have hgrid_lb : 4 * (M_g : ℝ) ^ 2 ≤ ((coneGrid M_g).card : ℝ) := by
      rw [card_coneGrid]; push_cast
      have hMg0 : (0 : ℝ) ≤ (M_g : ℝ) := Nat.cast_nonneg M_g
      nlinarith only [hMg0]
    calc (H_set.card : ℝ)
        ≤ (S₁.card : ℝ) * (S₂.card : ℝ) := hH_card
      _ ≤ (21 * ((B + 1 : ℕ) : ℝ) * (M_g : ℝ) / (T_min : ℝ)) *
            (21 * ((B + 1 : ℕ) : ℝ) * (M_g : ℝ) / (T_min : ℝ)) :=
          mul_le_mul (hcard_S A₁) (hcard_S A₂) (Nat.cast_nonneg _) (by positivity)
      _ = (441 / 4 : ℝ) * (((B + 1 : ℕ) : ℝ) / (T_min : ℝ)) ^ 2 * (4 * (M_g : ℝ) ^ 2) := by ring
      _ ≤ 111 * (((B + 1 : ℕ) : ℝ) / (T_min : ℝ)) ^ 2 * ((coneGrid M_g).card : ℝ) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))
            hgrid_lb (by positivity) (by positivity)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
    positivity

/-- **Universal Dyadic Patch-Power Summation Lemma (`dyadic_patch_power_sum_le`):**
for any patch family satisfying `(B.4)` (`count ≤ C₄ (R / r)^a`) with `1 ≤ a`, `0 ≤ η`,
`a + η < 2`, and `1 ≤ D_min`, summing `((supDist w (z j)) / r)^(-2 + η)` over patches `j` at
distance `≥ D_min * r` from `w` is bounded by
`C₄ * 2^a * (1 - 2^(a + η - 2))⁻¹ * D_min^(a + η - 2)`. -/
theorem dyadic_patch_power_sum_le {r n : ℕ} {a η C₄ D_min : ℝ} {z : Fin n → Site}
    (hr1 : 1 ≤ r) (ha1 : 1 ≤ a) (hη0 : 0 ≤ η) (haη : a + η < 2)
    (hC₄ : 0 ≤ C₄) (hD_min : 1 ≤ D_min)
    (hgrow : ∀ (R : ℕ) (y : Site), r ≤ R →
      ((Finset.univ.filter fun i : Fin n => z i ∈ closedCube y R).card : ℝ) ≤
        C₄ * ((R : ℝ) / (r : ℝ)) ^ a)
    (w : Site) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin n => D_min * (r : ℝ) ≤ (supDist w (z j) : ℝ)),
      ((supDist w (z j) : ℝ) / (r : ℝ)) ^ (-2 + η)) ≤
      C₄ * (2 : ℝ) ^ a * (1 - (2 : ℝ) ^ (a + η - 2))⁻¹ * D_min ^ (a + η - 2) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  have hD_pos : 0 < D_min := lt_of_lt_of_le zero_lt_one hD_min
  set F := Finset.univ.filter (fun j : Fin n => D_min * (r : ℝ) ≤ (supDist w (z j) : ℝ))
  let shellIdx (j : Fin n) : ℕ := Nat.log 2 ⌊((supDist w (z j) : ℝ) / (D_min * (r : ℝ)))⌋₊
  have hshell : ∀ j ∈ F,
      (2 : ℝ) ^ (shellIdx j) * D_min ≤ (supDist w (z j) : ℝ) / (r : ℝ) ∧
      (supDist w (z j) : ℝ) < (2 : ℝ) ^ (shellIdx j + 1) * D_min * (r : ℝ) := by
    intro j hj
    have hge : D_min * (r : ℝ) ≤ (supDist w (z j) : ℝ) := (Finset.mem_filter.mp hj).2
    let Q := ⌊(supDist w (z j) : ℝ) / (D_min * (r : ℝ))⌋₊
    have hQ1 : 1 ≤ Q := Nat.le_floor (by rw [Nat.cast_one]; exact (one_le_div (mul_pos hD_pos hr_pos)).mpr hge)
    have hlo_nat : 2 ^ (shellIdx j) ≤ Q := Nat.pow_log_le_self 2 (by omega)
    have hhi_nat : Q < 2 ^ (shellIdx j + 1) := Nat.lt_pow_succ_log_self (by decide) Q
    have hlo_R : ((2 : ℝ) ^ (shellIdx j)) ≤ (supDist w (z j) : ℝ) / (D_min * (r : ℝ)) :=
      (by exact_mod_cast hlo_nat : (2 : ℝ) ^ (shellIdx j) ≤ (Q : ℝ)).trans
        (Nat.floor_le (by positivity))
    have hhi_R : (supDist w (z j) : ℝ) / (D_min * (r : ℝ)) < (2 : ℝ) ^ (shellIdx j + 1) :=
      (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hhi_nat)
    refine ⟨?_, by have := (div_lt_iff₀ (mul_pos hD_pos hr_pos)).mp hhi_R; linarith⟩
    have h1 := (le_div_iff₀ (mul_pos hD_pos hr_pos)).mp hlo_R
    rw [le_div_iff₀ hr_pos]; linarith
  have hinner : ∀ j ∈ F,
      ((supDist w (z j) : ℝ) / (r : ℝ)) ^ (-2 + η) ≤
        ((2 : ℝ) ^ (shellIdx j) * D_min) ^ (-2 + η) := by
    intro j hj
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (hshell j hj).1 (by linarith)
  refine (Finset.sum_le_sum hinner).trans ?_
  rw [Finset.sum_comp (fun m : ℕ => ((2 : ℝ) ^ m * D_min) ^ (-2 + η)) shellIdx]
  have hshell_term : ∀ m ∈ F.image shellIdx,
      (F.filter (fun j => shellIdx j = m)).card • (((2 : ℝ) ^ m * D_min) ^ (-2 + η)) ≤
        (C₄ * (2 : ℝ) ^ a) * (((2 : ℝ) ^ m * D_min) ^ ((a + η) - 2)) := by
    intro m _
    let R_m : ℕ := ⌊(2 : ℝ) ^ (m + 1) * D_min * (r : ℝ)⌋₊
    have hr_le_Rm : r ≤ R_m := by
      apply Nat.le_floor
      have h2m : (2 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
        rw [pow_succ']; have : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num); linarith
      have h1 : 1 * (r : ℝ) ≤ ((2 : ℝ) ^ (m + 1) * D_min) * (r : ℝ) :=
        mul_le_mul_of_nonneg_right (by nlinarith) hr_pos.le
      linarith
    have hsub : (F.filter (fun j => shellIdx j = m)).card ≤
        (Finset.univ.filter fun i : Fin n => z i ∈ closedCube w R_m).card := by
      refine Finset.card_le_card fun j hj => ?_
      obtain ⟨hjF, hjm⟩ := Finset.mem_filter.mp hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
      rw [mem_closedCube_iff_supDist, supDist_symm]
      have hlt := (hshell j hjF).2
      rw [hjm] at hlt
      exact Nat.le_floor hlt.le
    have hRm_div : (R_m : ℝ) / (r : ℝ) ≤ 2 * ((2 : ℝ) ^ m * D_min) := by
      rw [div_le_iff₀ hr_pos]
      calc (R_m : ℝ) ≤ (2 : ℝ) ^ (m + 1) * D_min * (r : ℝ) := Nat.floor_le (by positivity)
        _ = 2 * ((2 : ℝ) ^ m * D_min) * (r : ℝ) := by rw [pow_succ']; ring
    have hcard_ub : ((F.filter (fun j => shellIdx j = m)).card : ℝ) ≤
        C₄ * (2 : ℝ) ^ a * ((2 : ℝ) ^ m * D_min) ^ a := by
      calc ((F.filter (fun j => shellIdx j = m)).card : ℝ)
          ≤ ((Finset.univ.filter fun i : Fin n => z i ∈ closedCube w R_m).card : ℝ) :=
            Nat.cast_le.mpr hsub
        _ ≤ C₄ * ((R_m : ℝ) / (r : ℝ)) ^ a := hgrow R_m w hr_le_Rm
        _ ≤ C₄ * (2 * ((2 : ℝ) ^ m * D_min)) ^ a :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by positivity) hRm_div (by linarith)) hC₄
        _ = C₄ * (2 : ℝ) ^ a * ((2 : ℝ) ^ m * D_min) ^ a := by
            rw [Real.mul_rpow (by norm_num) (by positivity)]; ring
    rw [nsmul_eq_mul]
    calc ((F.filter (fun j => shellIdx j = m)).card : ℝ) * (((2 : ℝ) ^ m * D_min) ^ (-2 + η))
        ≤ (C₄ * (2 : ℝ) ^ a * ((2 : ℝ) ^ m * D_min) ^ a) * (((2 : ℝ) ^ m * D_min) ^ (-2 + η)) :=
          mul_le_mul_of_nonneg_right hcard_ub (Real.rpow_nonneg (by positivity) _)
      _ = (C₄ * (2 : ℝ) ^ a) *
            (((2 : ℝ) ^ m * D_min) ^ a * ((2 : ℝ) ^ m * D_min) ^ (-2 + η)) := by ring
      _ = (C₄ * (2 : ℝ) ^ a) * (((2 : ℝ) ^ m * D_min) ^ ((a + η) - 2)) := by
          rw [← Real.rpow_add (by positivity : 0 < (2 : ℝ) ^ m * D_min)]
          congr 2; ring
  obtain ⟨hsum_dyad, htsum_eq⟩ :=
    AppBTiltShellAndRays.lem_B_12_excluded_directions haη hD_pos
  calc (∑ m ∈ F.image shellIdx,
          (F.filter (fun j => shellIdx j = m)).card • (((2 : ℝ) ^ m * D_min) ^ (-2 + η)))
      ≤ ∑ m ∈ F.image shellIdx,
          (C₄ * (2 : ℝ) ^ a) * (((2 : ℝ) ^ m * D_min) ^ ((a + η) - 2)) :=
        Finset.sum_le_sum hshell_term
    _ = (C₄ * (2 : ℝ) ^ a) *
          ∑ m ∈ F.image shellIdx, ((2 : ℝ) ^ m * D_min) ^ ((a + η) - 2) := by
        rw [← Finset.mul_sum]
    _ ≤ (C₄ * (2 : ℝ) ^ a) *
          ∑' m : ℕ, ((2 : ℝ) ^ m * D_min) ^ ((a + η) - 2) :=
        mul_le_mul_of_nonneg_left
          (hsum_dyad.sum_le_tsum (F.image shellIdx) fun m _ => Real.rpow_nonneg (by positivity) _)
          (by positivity)
    _ = C₄ * (2 : ℝ) ^ a * (1 - (2 : ℝ) ^ (a + η - 2))⁻¹ * D_min ^ (a + η - 2) := by
        rw [htsum_eq]; ring

/-! #### 5.2. Step-2 Adaptive Schedule and Hit/Error Sum Lemmas -/

noncomputable def stepSchedule (H₀ ε : ℝ) (r_sub D_0 : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
      let t_k := stepSchedule H₀ ε r_sub D_0 k
      let H_k := max H₀ (((D_0 + t_k : ℕ) : ℝ) / (r_sub : ℝ))
      t_k + ⌊(1 / 10 : ℝ) * (r_sub : ℝ) * H_k ^ (-ε)⌋₊

noncomputable def stepH (H₀ ε : ℝ) (r_sub D_0 k : ℕ) : ℝ :=
  max H₀ (((D_0 + stepSchedule H₀ ε r_sub D_0 k : ℕ) : ℝ) / (r_sub : ℝ))

noncomputable def stepB (H₀ ε : ℝ) (r_sub D_0 k : ℕ) : ℕ :=
  ⌊(1 / 10 : ℝ) * (r_sub : ℝ) * (stepH H₀ ε r_sub D_0 k) ^ (-ε)⌋₊

theorem stepSchedule_succ (H₀ ε : ℝ) (r_sub D_0 k : ℕ) :
    stepSchedule H₀ ε r_sub D_0 (k + 1) =
      stepSchedule H₀ ε r_sub D_0 k + stepB H₀ ε r_sub D_0 k := rfl

theorem stepSchedule_mono (H₀ ε : ℝ) (r_sub D_0 : ℕ) :
    Monotone (stepSchedule H₀ ε r_sub D_0) := by
  intro k₁ k₂ hle
  induction hle with
  | refl => exact le_rfl
  | @step m _ ih => exact ih.trans (Nat.le_add_right _ _)

theorem stepH_ge_H₀ (H₀ ε : ℝ) (r_sub D_0 k : ℕ) :
    H₀ ≤ stepH H₀ ε r_sub D_0 k := le_max_left _ _

theorem stepH_mono (H₀ ε : ℝ) (r_sub D_0 : ℕ) :
    Monotone (stepH H₀ ε r_sub D_0) := by
  intro k₁ k₂ hle
  unfold stepH
  refine max_le_max le_rfl (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg r_sub))
  exact Nat.cast_le.mpr (Nat.add_le_add_left (stepSchedule_mono H₀ ε r_sub D_0 hle) D_0)

theorem stepB_anti {H₀ ε : ℝ} (hH₀ : 1 ≤ H₀) (hε0 : 0 ≤ ε) (r_sub D_0 : ℕ) :
    Antitone (stepB H₀ ε r_sub D_0) := by
  intro k₁ k₂ hle
  unfold stepB
  refine Nat.floor_mono (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact Real.rpow_le_rpow_of_nonpos
    (lt_of_lt_of_le zero_lt_one (hH₀.trans (stepH_ge_H₀ H₀ ε r_sub D_0 k₁)))
    (stepH_mono H₀ ε r_sub D_0 hle) (by linarith)

theorem stepB_le_rsub {H₀ ε : ℝ} (hH₀ : 1 ≤ H₀) (hε0 : 0 ≤ ε) (r_sub D_0 k : ℕ) :
    stepB H₀ ε r_sub D_0 k ≤ r_sub := by
  have hH_nn : 0 ≤ stepH H₀ ε r_sub D_0 k :=
    le_trans zero_le_one (hH₀.trans (stepH_ge_H₀ H₀ ε r_sub D_0 k))
  have hpow : (stepH H₀ ε r_sub D_0 k) ^ (-ε) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (hH₀.trans (stepH_ge_H₀ H₀ ε r_sub D_0 k)) (by linarith)
  have hle_R : ((stepB H₀ ε r_sub D_0 k : ℕ) : ℝ) ≤ (r_sub : ℝ) := by
    unfold stepB
    refine (Nat.floor_le (by positivity)).trans ?_
    calc (1 / 10 : ℝ) * (r_sub : ℝ) * (stepH H₀ ε r_sub D_0 k) ^ (-ε)
        ≤ (1 / 10 : ℝ) * (r_sub : ℝ) * 1 := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ (r_sub : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) r_sub]
  exact_mod_cast hle_R

theorem stepSchedule_diff_ge {H₀ ε : ℝ} (hH₀ : 1 ≤ H₀) (hε0 : 0 ≤ ε) (r_sub D_0 : ℕ)
    {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) :
    (k₂ - k₁) * stepB H₀ ε r_sub D_0 k₂ ≤
      stepSchedule H₀ ε r_sub D_0 k₂ - stepSchedule H₀ ε r_sub D_0 k₁ := by
  induction hle with
  | refl => simp
  | @step m hkm ih =>
    have hanti1 := stepB_anti hH₀ hε0 r_sub D_0 (Nat.le_succ m)
    have hm_ge := stepSchedule_mono H₀ ε r_sub D_0 hkm
    have h1 : (m + 1 - k₁) * stepB H₀ ε r_sub D_0 (m + 1) =
        (m - k₁) * stepB H₀ ε r_sub D_0 (m + 1) + stepB H₀ ε r_sub D_0 (m + 1) := by
      rw [Nat.succ_sub hkm, Nat.succ_mul]
    have h2 : (m - k₁) * stepB H₀ ε r_sub D_0 (m + 1) + stepB H₀ ε r_sub D_0 (m + 1) ≤
        (m - k₁) * stepB H₀ ε r_sub D_0 m + stepB H₀ ε r_sub D_0 m :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hanti1) hanti1
    change (m + 1 - k₁) * stepB H₀ ε r_sub D_0 (m + 1) ≤
      (stepSchedule H₀ ε r_sub D_0 m + stepB H₀ ε r_sub D_0 m) -
        stepSchedule H₀ ε r_sub D_0 k₁
    omega

/-- Dyadic error sum `∑_{k < k_*} (stepH k)^(-5) ≤ 672 * H₀^(-3)` via `lem_B_12_step2_error_sum`. -/
theorem step2_error_sum_le {H₀ ε : ℝ} {r_sub D_0 k_star : ℕ}
    (hH₀ : 2 ≤ H₀) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 100)
    (hr_sub1 : 1 ≤ r_sub) (hD0 : r_sub ≤ D_0)
    (hb_ge2 : ∀ k < k_star,
      2 ≤ (1 / 10 : ℝ) * (r_sub : ℝ) * (stepH H₀ ε r_sub D_0 k) ^ (-ε)) :
    (∑ k ∈ Finset.range k_star, (stepH H₀ ε r_sub D_0 k) ^ (-(5 : ℝ))) ≤
      672 * H₀ ^ (-(3 : ℝ)) := by
  have hH₀1 : 1 ≤ H₀ := by linarith
  have hr_pos : (0 : ℝ) < (r_sub : ℝ) := Nat.cast_pos.mpr hr_sub1
  let dyad (k : ℕ) : ℕ := Nat.log 2 ((D_0 + stepSchedule H₀ ε r_sub D_0 k) / r_sub)
  have hdyad_bounds : ∀ k : ℕ,
      (2 : ℝ) ^ (dyad k) ≤ ((D_0 + stepSchedule H₀ ε r_sub D_0 k : ℕ) : ℝ) / (r_sub : ℝ) ∧
      ((D_0 + stepSchedule H₀ ε r_sub D_0 k : ℕ) : ℝ) / (r_sub : ℝ) < 2 * (2 : ℝ) ^ (dyad k) := by
    intro k
    let q := (D_0 + stepSchedule H₀ ε r_sub D_0 k) / r_sub
    have hq1 : 1 ≤ q := Nat.div_pos (hD0.trans (Nat.le_add_right _ _)) (by omega)
    have hlo_q : 2 ^ (dyad k) ≤ q := Nat.pow_log_le_self 2 (by omega)
    have hhi_q : q < 2 ^ (dyad k + 1) := Nat.lt_pow_succ_log_self (by decide) q
    have hdiv_mod : r_sub * q + (D_0 + stepSchedule H₀ ε r_sub D_0 k) % r_sub =
        D_0 + stepSchedule H₀ ε r_sub D_0 k :=
      Nat.div_add_mod (D_0 + stepSchedule H₀ ε r_sub D_0 k) r_sub
    have hmod_lt := Nat.mod_lt (D_0 + stepSchedule H₀ ε r_sub D_0 k) (by omega : 0 < r_sub)
    have hlo_nat : 2 ^ (dyad k) * r_sub ≤ D_0 + stepSchedule H₀ ε r_sub D_0 k := by
      have hmul : r_sub * (2 ^ (dyad k)) ≤ r_sub * q := Nat.mul_le_mul_left r_sub hlo_q
      rw [Nat.mul_comm] at hmul
      omega
    have hhi_nat : D_0 + stepSchedule H₀ ε r_sub D_0 k < (2 * 2 ^ (dyad k)) * r_sub := by
      have hq_le : q + 1 ≤ 2 * 2 ^ (dyad k) := by rw [pow_succ'] at hhi_q; omega
      have hmul : r_sub * (q + 1) ≤ r_sub * (2 * 2 ^ (dyad k)) := Nat.mul_le_mul_left r_sub hq_le
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm r_sub (2 * 2 ^ dyad k)] at hmul
      omega
    refine ⟨(le_div_iff₀ hr_pos).mpr (by exact_mod_cast hlo_nat),
      (div_lt_iff₀ hr_pos).mpr (by exact_mod_cast hhi_nat)⟩
  have hpt : ∀ k ∈ Finset.range k_star,
      (stepH H₀ ε r_sub D_0 k) ^ (-(5 : ℝ)) ≤ (max H₀ ((2 : ℝ) ^ (dyad k))) ^ (-(5 : ℝ)) := by
    intro k _
    refine Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one (hH₀1.trans (le_max_left _ _)))
      (max_le_max le_rfl (hdyad_bounds k).1) (by norm_num)
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_comp (fun m : ℕ => (max H₀ ((2 : ℝ) ^ m)) ^ (-(5 : ℝ))) dyad]
  have hshell_m : ∀ m ∈ (Finset.range k_star).image dyad,
      ((Finset.range k_star).filter (fun k => dyad k = m)).card •
        ((max H₀ ((2 : ℝ) ^ m)) ^ (-(5 : ℝ))) ≤
      21 * ((2 : ℝ) ^ m * (max H₀ (2 * (2 : ℝ) ^ m)) ^ ε * (max H₀ ((2 : ℝ) ^ m)) ^ (-(5 : ℝ))) := by
    intro m _
    set S_m : Finset ℕ := (Finset.range k_star).filter (fun k => dyad k = m)
    rw [nsmul_eq_mul]
    have hcard_m : (S_m.card : ℝ) ≤ 21 * ((2 : ℝ) ^ m * (max H₀ (2 * (2 : ℝ) ^ m)) ^ ε) := by
      by_cases hne : S_m.Nonempty
      · let k₀ := S_m.min' hne
        let k₁ := S_m.max' hne
        have hk₀_mem := Finset.min'_mem S_m hne
        have hk₁_mem := Finset.max'_mem S_m hne
        have hk₀_le_k₁ : k₀ ≤ k₁ := Finset.min'_le S_m k₁ hk₁_mem
        have hk₁_lt : k₁ < k_star := Finset.mem_range.mp (Finset.mem_filter.mp hk₁_mem).1
        have hdy₀ : dyad k₀ = m := (Finset.mem_filter.mp hk₀_mem).2
        have hdy₁ : dyad k₁ = m := (Finset.mem_filter.mp hk₁_mem).2
        have hsub_Icc : S_m ⊆ Finset.Icc k₀ k₁ := fun k hk =>
          Finset.mem_Icc.mpr ⟨Finset.min'_le S_m k hk, Finset.le_max' S_m k hk⟩
        have hcard_le : S_m.card ≤ k₁ - k₀ + 1 := by
          have hc := Finset.card_le_card hsub_Icc
          rw [Nat.card_Icc] at hc; omega
        have hH₁_ub : stepH H₀ ε r_sub D_0 k₁ ≤ max H₀ (2 * (2 : ℝ) ^ m) := by
          unfold stepH
          exact max_le_max le_rfl (by have := (hdyad_bounds k₁).2; rw [hdy₁] at this; exact this.le)
        have hB₁_lb : (1 / 20 : ℝ) * (r_sub : ℝ) * (max H₀ (2 * (2 : ℝ) ^ m)) ^ (-ε) ≤
            (stepB H₀ ε r_sub D_0 k₁ : ℝ) := by
          have h2 := hb_ge2 k₁ hk₁_lt
          have hfl := (Nat.lt_floor_add_one
            ((1 / 10 : ℝ) * (r_sub : ℝ) * (stepH H₀ ε r_sub D_0 k₁) ^ (-ε))).le
          have hhalf : (1 / 20 : ℝ) * (r_sub : ℝ) * (stepH H₀ ε r_sub D_0 k₁) ^ (-ε) ≤
              (stepB H₀ ε r_sub D_0 k₁ : ℝ) := by unfold stepB; linarith
          refine le_trans ?_ hhalf
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Real.rpow_le_rpow_of_nonpos
            (lt_of_lt_of_le zero_lt_one (hH₀1.trans (stepH_ge_H₀ _ _ _ _ _)))
            hH₁_ub (by linarith)
        have ht_diff_ub : ((stepSchedule H₀ ε r_sub D_0 k₁ - stepSchedule H₀ ε r_sub D_0 k₀ : ℕ) : ℝ) ≤
            (2 : ℝ) ^ m * (r_sub : ℝ) := by
          have hlo := (le_div_iff₀ hr_pos).mp (hdyad_bounds k₀).1
          have hhi := (div_lt_iff₀ hr_pos).mp (hdyad_bounds k₁).2
          rw [hdy₀] at hlo; rw [hdy₁] at hhi
          have hle_t := stepSchedule_mono H₀ ε r_sub D_0 hk₀_le_k₁
          have hsub_cast : ((stepSchedule H₀ ε r_sub D_0 k₁ - stepSchedule H₀ ε r_sub D_0 k₀ : ℕ) : ℝ) =
              ((D_0 + stepSchedule H₀ ε r_sub D_0 k₁ : ℕ) : ℝ) -
                ((D_0 + stepSchedule H₀ ε r_sub D_0 k₀ : ℕ) : ℝ) := by
            rw [Nat.cast_sub hle_t]; push_cast; ring
          linarith
        have ht_diff_lb : ((k₁ - k₀ : ℕ) : ℝ) * (stepB H₀ ε r_sub D_0 k₁ : ℝ) ≤
            ((stepSchedule H₀ ε r_sub D_0 k₁ - stepSchedule H₀ ε r_sub D_0 k₀ : ℕ) : ℝ) := by
          exact_mod_cast stepSchedule_diff_ge hH₀1 hε0.le r_sub D_0 hk₀_le_k₁
        have hpos_pow : 0 < (max H₀ (2 * (2 : ℝ) ^ m)) ^ ε :=
          Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (hH₀1.trans (le_max_left _ _))) ε
        have hk_diff_ub : ((k₁ - k₀ : ℕ) : ℝ) ≤ 20 * (2 : ℝ) ^ m * (max H₀ (2 * (2 : ℝ) ^ m)) ^ ε := by
          have h1 : ((k₁ - k₀ : ℕ) : ℝ) *
              ((1 / 20 : ℝ) * (r_sub : ℝ) * (max H₀ (2 * (2 : ℝ) ^ m)) ^ (-ε)) ≤
              (2 : ℝ) ^ m * (r_sub : ℝ) :=
            (mul_le_mul_of_nonneg_left hB₁_lb (Nat.cast_nonneg _)).trans (ht_diff_lb.trans ht_diff_ub)
          have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (20 / (r_sub : ℝ)) * (max H₀ (2 * (2 : ℝ) ^ m)) ^ ε)
          have hcancel_l : ((k₁ - k₀ : ℕ) : ℝ) *
              ((1 / 20 : ℝ) * (r_sub : ℝ) * (max H₀ (2 * (2 : ℝ) ^ m)) ^ (-ε)) *
              ((20 / (r_sub : ℝ)) * (max H₀ (2 * (2 : ℝ) ^ m)) ^ ε) =
              ((k₁ - k₀ : ℕ) : ℝ) := by
            rw [Real.rpow_neg (le_trans zero_le_one (hH₀1.trans (le_max_left _ _)))]
            field_simp [hr_pos.ne', hpos_pow.ne']
          have hcancel_r : ((2 : ℝ) ^ m * (r_sub : ℝ)) *
              ((20 / (r_sub : ℝ)) * (max H₀ (2 * (2 : ℝ) ^ m)) ^ ε) =
              20 * (2 : ℝ) ^ m * (max H₀ (2 * (2 : ℝ) ^ m)) ^ ε := by
            field_simp [hr_pos.ne']
          rwa [hcancel_l, hcancel_r] at h2
        have h1_le_prod : (1 : ℝ) ≤ (2 : ℝ) ^ m * (max H₀ (2 * (2 : ℝ) ^ m)) ^ ε := by
          have h2m1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
          have hp1 : (1 : ℝ) ≤ (max H₀ (2 * (2 : ℝ) ^ m)) ^ ε :=
            Real.one_le_rpow (hH₀1.trans (le_max_left _ _)) hε0.le
          nlinarith
        have hcard_R : (S_m.card : ℝ) ≤ ((k₁ - k₀ : ℕ) : ℝ) + 1 := by exact_mod_cast hcard_le
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
        positivity
    calc (S_m.card : ℝ) * (max H₀ ((2 : ℝ) ^ m)) ^ (-(5 : ℝ))
        ≤ (21 * ((2 : ℝ) ^ m * (max H₀ (2 * (2 : ℝ) ^ m)) ^ ε)) *
            (max H₀ ((2 : ℝ) ^ m)) ^ (-(5 : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard_m
            (Real.rpow_nonneg (le_trans zero_le_one (hH₀1.trans (le_max_left _ _))) _)
      _ = 21 * ((2 : ℝ) ^ m * (max H₀ (2 * (2 : ℝ) ^ m)) ^ ε *
            (max H₀ ((2 : ℝ) ^ m)) ^ (-(5 : ℝ))) := by ring
  obtain ⟨hsum_err, htsum_err⟩ := AppBTiltShellAndRays.lem_B_12_step2_error_sum hH₀1 hε0 hε1
  calc (∑ m ∈ (Finset.range k_star).image dyad,
          ((Finset.range k_star).filter (fun k => dyad k = m)).card •
            ((max H₀ ((2 : ℝ) ^ m)) ^ (-(5 : ℝ))))
      ≤ ∑ m ∈ (Finset.range k_star).image dyad,
          21 * ((2 : ℝ) ^ m * (max H₀ (2 * (2 : ℝ) ^ m)) ^ ε *
            (max H₀ ((2 : ℝ) ^ m)) ^ (-(5 : ℝ))) := Finset.sum_le_sum hshell_m
    _ = 21 * ∑ m ∈ (Finset.range k_star).image dyad,
          (2 : ℝ) ^ m * (max H₀ (2 * (2 : ℝ) ^ m)) ^ ε *
            (max H₀ ((2 : ℝ) ^ m)) ^ (-(5 : ℝ)) := by rw [← Finset.mul_sum]
    _ ≤ 21 * ∑' m : ℕ,
          (2 : ℝ) ^ m * (max H₀ (2 * (2 : ℝ) ^ m)) ^ ε *
            (max H₀ ((2 : ℝ) ^ m)) ^ (-(5 : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (hsum_err.sum_le_tsum _ fun m _ => by
            have := le_trans zero_le_one (hH₀1.trans (le_max_left H₀ ((2 : ℝ) ^ m)))
            have := le_trans zero_le_one (hH₀1.trans (le_max_left H₀ (2 * (2 : ℝ) ^ m)))
            positivity)
          (by norm_num)
    _ ≤ 21 * (32 * H₀ ^ (-(3 : ℝ))) := mul_le_mul_of_nonneg_left htsum_err (by norm_num)
    _ = 672 * H₀ ^ (-(3 : ℝ)) := by ring

/-- Fixed-ray step-hit bound: at most `9` indices `k < k_*` satisfy
`z_e ∈ closedCube (rayPt z₀ y₀ M_g p (stepSchedule ... k)) (stepB ... k)`. -/
theorem step_hit_card_le_nine {H₀ ε : ℝ} {r_sub D_0 k_star M_g : ℕ}
    (hH₀ : 2 ≤ H₀) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 100)
    (hr_sub1 : 1 ≤ r_sub) (hMg1 : 1 ≤ M_g)
    (z₀ y₀ z_e : Site) {p : ℤ × ℤ} (hp : p ∈ coneGrid M_g)
    (hb_ge2 : ∀ k < k_star,
      2 ≤ (1 / 10 : ℝ) * (r_sub : ℝ) * (stepH H₀ ε r_sub D_0 k) ^ (-ε)) :
    (((Finset.range k_star).filter fun k =>
      z_e ∈ closedCube (rayPt z₀ y₀ M_g p (stepSchedule H₀ ε r_sub D_0 k))
        (stepB H₀ ε r_sub D_0 k)).card) ≤ 9 := by
  have hH₀1 : 1 ≤ H₀ := by linarith
  have hr_pos : (0 : ℝ) < (r_sub : ℝ) := Nat.cast_pos.mpr hr_sub1
  set S_hit : Finset ℕ := (Finset.range k_star).filter fun k =>
    z_e ∈ closedCube (rayPt z₀ y₀ M_g p (stepSchedule H₀ ε r_sub D_0 k))
      (stepB H₀ ε r_sub D_0 k)
  by_cases hne : S_hit.Nonempty
  · let k₀ := S_hit.min' hne
    let k₁ := S_hit.max' hne
    have hk₀_in := Finset.min'_mem S_hit hne
    have hk₁_in := Finset.max'_mem S_hit hne
    have hk₀_le_k₁ : k₀ ≤ k₁ := Finset.min'_le S_hit k₁ hk₁_in
    have hk₁_lt : k₁ < k_star := Finset.mem_range.mp (Finset.mem_filter.mp hk₁_in).1
    have hd₀ : supDist z_e (rayPt z₀ y₀ M_g p (stepSchedule H₀ ε r_sub D_0 k₀)) ≤
        stepB H₀ ε r_sub D_0 k₀ :=
      (mem_closedCube_iff_supDist _ z_e _).mp (Finset.mem_filter.mp hk₀_in).2
    have hd₁ : supDist z_e (rayPt z₀ y₀ M_g p (stepSchedule H₀ ε r_sub D_0 k₁)) ≤
        stepB H₀ ε r_sub D_0 k₁ :=
      (mem_closedCube_iff_supDist _ z_e _).mp (Finset.mem_filter.mp hk₁_in).2
    have ht_le_t : stepSchedule H₀ ε r_sub D_0 k₀ ≤ stepSchedule H₀ ε r_sub D_0 k₁ :=
      stepSchedule_mono H₀ ε r_sub D_0 hk₀_le_k₁
    have ht_diff_2B : stepSchedule H₀ ε r_sub D_0 k₁ - stepSchedule H₀ ε r_sub D_0 k₀ ≤
        2 * stepB H₀ ε r_sub D_0 k₀ := by
      have hray := supDist_rayPt_sub z₀ y₀ hMg1 hp ht_le_t
      have htri := supDist_triangle
        (rayPt z₀ y₀ M_g p (stepSchedule H₀ ε r_sub D_0 k₀)) z_e
        (rayPt z₀ y₀ M_g p (stepSchedule H₀ ε r_sub D_0 k₁))
      rw [supDist_symm _ z_e] at htri
      have hanti := stepB_anti hH₀1 hε0.le r_sub D_0 hk₀_le_k₁
      omega
    have hH₁_le_2H₀ : stepH H₀ ε r_sub D_0 k₁ ≤ 2 * stepH H₀ ε r_sub D_0 k₀ := by
      have ht_2r : stepSchedule H₀ ε r_sub D_0 k₁ ≤ stepSchedule H₀ ε r_sub D_0 k₀ + 2 * r_sub := by
        have := stepB_le_rsub hH₀1 hε0.le r_sub D_0 k₀; omega
      have hd_add2 : ((D_0 + stepSchedule H₀ ε r_sub D_0 k₁ : ℕ) : ℝ) / (r_sub : ℝ) ≤
          ((D_0 + stepSchedule H₀ ε r_sub D_0 k₀ : ℕ) : ℝ) / (r_sub : ℝ) + 2 := by
        have hnat : D_0 + stepSchedule H₀ ε r_sub D_0 k₁ ≤
            D_0 + stepSchedule H₀ ε r_sub D_0 k₀ + 2 * r_sub := by omega
        have hcast : ((D_0 + stepSchedule H₀ ε r_sub D_0 k₁ : ℕ) : ℝ) ≤
            ((D_0 + stepSchedule H₀ ε r_sub D_0 k₀ : ℕ) : ℝ) + 2 * (r_sub : ℝ) := by
          exact_mod_cast hnat
        refine (div_le_iff₀ hr_pos).mpr ?_
        rw [add_mul, div_mul_cancel₀ _ hr_pos.ne']
        linarith
      have hH₀_ge2 : 2 ≤ stepH H₀ ε r_sub D_0 k₀ := hH₀.trans (stepH_ge_H₀ _ _ _ _ _)
      have hd_le_H₀ : ((D_0 + stepSchedule H₀ ε r_sub D_0 k₀ : ℕ) : ℝ) / (r_sub : ℝ) ≤
          stepH H₀ ε r_sub D_0 k₀ := le_max_right _ _
      have hH_def : stepH H₀ ε r_sub D_0 k₁ =
          max H₀ (((D_0 + stepSchedule H₀ ε r_sub D_0 k₁ : ℕ) : ℝ) / (r_sub : ℝ)) := rfl
      rw [hH_def]
      exact max_le (by linarith [stepH_ge_H₀ H₀ ε r_sub D_0 k₀]) (by linarith)
    have hB₀_le_4B₁ : stepB H₀ ε r_sub D_0 k₀ ≤ 4 * stepB H₀ ε r_sub D_0 k₁ := by
      have h2 := hb_ge2 k₁ hk₁_lt
      have hH₀_pos : 0 < stepH H₀ ε r_sub D_0 k₀ :=
        lt_of_lt_of_le (by norm_num) (hH₀.trans (stepH_ge_H₀ _ _ _ _ _))
      have hfl₁ := (Nat.lt_floor_add_one
        ((1 / 10 : ℝ) * (r_sub : ℝ) * (stepH H₀ ε r_sub D_0 k₁) ^ (-ε))).le
      have hfl₀ : (stepB H₀ ε r_sub D_0 k₀ : ℝ) ≤
          (1 / 10 : ℝ) * (r_sub : ℝ) * (stepH H₀ ε r_sub D_0 k₀) ^ (-ε) :=
        Nat.floor_le (by positivity)
      have h2pow : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-ε) := by
        rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hpow_cmp : (1 / 2 : ℝ) * (stepH H₀ ε r_sub D_0 k₀) ^ (-ε) ≤
          (stepH H₀ ε r_sub D_0 k₁) ^ (-ε) := by
        calc (1 / 2 : ℝ) * (stepH H₀ ε r_sub D_0 k₀) ^ (-ε)
            ≤ (2 : ℝ) ^ (-ε) * (stepH H₀ ε r_sub D_0 k₀) ^ (-ε) :=
              mul_le_mul_of_nonneg_right h2pow (Real.rpow_nonneg hH₀_pos.le _)
          _ = (2 * stepH H₀ ε r_sub D_0 k₀) ^ (-ε) :=
              (Real.mul_rpow (by norm_num) hH₀_pos.le).symm
          _ ≤ (stepH H₀ ε r_sub D_0 k₁) ^ (-ε) :=
              Real.rpow_le_rpow_of_nonpos
                (lt_of_lt_of_le (by norm_num) (hH₀.trans (stepH_ge_H₀ _ _ _ _ _)))
                hH₁_le_2H₀ (by linarith)
      have hreal : (stepB H₀ ε r_sub D_0 k₀ : ℝ) ≤ 4 * (stepB H₀ ε r_sub D_0 k₁ : ℝ) := by
        unfold stepB at *; nlinarith
      exact_mod_cast hreal
    have hB₁_ge1 : 1 ≤ stepB H₀ ε r_sub D_0 k₁ := Nat.le_floor (by linarith [hb_ge2 k₁ hk₁_lt])
    have hk_diff_8 : k₁ - k₀ ≤ 8 := by
      have htel := stepSchedule_diff_ge hH₀1 hε0.le r_sub D_0 hk₀_le_k₁
      have hmul : (k₁ - k₀) * stepB H₀ ε r_sub D_0 k₁ ≤ 8 * stepB H₀ ε r_sub D_0 k₁ :=
        htel.trans (ht_diff_2B.trans (by omega))
      exact Nat.le_of_mul_le_mul_right hmul (by omega)
    have hsub_Icc : S_hit ⊆ Finset.Icc k₀ k₁ := fun k hk =>
      Finset.mem_Icc.mpr ⟨Finset.min'_le S_hit k hk, Finset.le_max' S_hit k hk⟩
    have hc := Finset.card_le_card hsub_Icc
    rw [Nat.card_Icc] at hc
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; omega

/-- Fixed-ray Step-3 hit bound: for `1 ≤ s'`, the number of `l < L_ray` such that
`rayPt z₀ y₀ M_g p (T_start + s' * l) ∈ closedCube z_e R_rad` is at most `(2 * R_rad) / s' + 1`. -/
theorem far_step_hit_card_le {M_g T_start s' R_rad L_ray : ℕ}
    (hMg1 : 1 ≤ M_g) (hs'1 : 1 ≤ s')
    (z₀ y₀ z_e : Site) {p : ℤ × ℤ} (hp : p ∈ coneGrid M_g) :
    (((Finset.range L_ray).filter fun l =>
      rayPt z₀ y₀ M_g p (T_start + s' * l) ∈ closedCube z_e R_rad).card : ℝ) ≤
      2 * (R_rad : ℝ) / (s' : ℝ) + 1 := by
  set S_hit : Finset ℕ := (Finset.range L_ray).filter fun l =>
    rayPt z₀ y₀ M_g p (T_start + s' * l) ∈ closedCube z_e R_rad
  by_cases hne : S_hit.Nonempty
  · let l₀ := S_hit.min' hne
    let l₁ := S_hit.max' hne
    have hl₀_in := Finset.min'_mem S_hit hne
    have hl₁_in := Finset.max'_mem S_hit hne
    have hl₀_le_l₁ : l₀ ≤ l₁ := Finset.min'_le S_hit l₁ hl₁_in
    have hd₀ : supDist (rayPt z₀ y₀ M_g p (T_start + s' * l₀)) z_e ≤ R_rad :=
      (mem_closedCube_iff_supDist z_e _ R_rad).mp (Finset.mem_filter.mp hl₀_in).2
    have hd₁ : supDist z_e (rayPt z₀ y₀ M_g p (T_start + s' * l₁)) ≤ R_rad := by
      rw [supDist_symm]
      exact (mem_closedCube_iff_supDist z_e _ R_rad).mp (Finset.mem_filter.mp hl₁_in).2
    have ht_le : T_start + s' * l₀ ≤ T_start + s' * l₁ :=
      Nat.add_le_add_left (Nat.mul_le_mul_left s' hl₀_le_l₁) T_start
    have hray := supDist_rayPt_sub z₀ y₀ hMg1 hp ht_le
    have htri := supDist_triangle
      (rayPt z₀ y₀ M_g p (T_start + s' * l₀)) z_e
      (rayPt z₀ y₀ M_g p (T_start + s' * l₁))
    have hmul_le : s' * (l₁ - l₀) ≤ 2 * R_rad := by
      have : (T_start + s' * l₁) - (T_start + s' * l₀) = s' * (l₁ - l₀) := by
        rw [Nat.add_sub_add_left, ← Nat.mul_sub_left_distrib]
      omega
    have hsub_Icc : S_hit ⊆ Finset.Icc l₀ l₁ := fun l hl =>
      Finset.mem_Icc.mpr ⟨Finset.min'_le S_hit l hl, Finset.le_max' S_hit l hl⟩
    have hc := Finset.card_le_card hsub_Icc
    rw [Nat.card_Icc] at hc
    have hs'_pos : (0 : ℝ) < (s' : ℝ) := Nat.cast_pos.mpr hs'1
    have h1 : ((l₁ - l₀ : ℕ) : ℝ) ≤ 2 * (R_rad : ℝ) / (s' : ℝ) := by
      rw [le_div_iff₀ hs'_pos]
      have hcast : (s' : ℝ) * ((l₁ - l₀ : ℕ) : ℝ) ≤ 2 * (R_rad : ℝ) := by exact_mod_cast hmul_le
      linarith
    have h2 : (S_hit.card : ℝ) ≤ ((l₁ - l₀ : ℕ) : ℝ) + 1 := by
      have : S_hit.card ≤ (l₁ - l₀) + 1 := by omega
      exact_mod_cast this
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
    positivity

end LemmaB12Rays

end AppBTiltPropB7

end IsingOrderedGap
