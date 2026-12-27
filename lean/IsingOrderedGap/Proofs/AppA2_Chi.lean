-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Earlier material and modification notices are listed in NOTICE.
module

public import IsingOrderedGap.Proofs.AppA2_ChiJoin
public import IsingOrderedGap.Proofs.AppA2_Hilbert
public import IsingOrderedGap.Proofs.AppA2_BondSum

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators ENNReal

namespace IsingOrderedGap

namespace AppA2OrderPropA14


set_option maxHeartbeats 3300000 in
/-- **Proposition A.13 (`order:chi`, version 3 TeX lines 856–925):**
With `c₁ > 0` fixed as the constant of `prop_A_12_order_block` at `P = 200`, for sufficiently
small `c₀ ∈ (0, c_cap]` there exists `H₀ ≥ 2` such that eventually as `t ↓ 0`, at almost every
`c₁`-regular `β ∈ [β_c + t, β_c + 2 t]` with `H = A_r / m(β)² ≥ H₀` and `m'(β) ≤ W(r) m(β) H`,
  `∑ a ∈ closedCube 0 ⌊H ^ 10 * r⌋₊, truncPair β 0 a ≤ H ^ 7 * r ^ 3 * criticalA r`. -/
theorem prop_A_13_order_chi {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ)
    (hA1 : ThmA1JoinOne δ)
    (hA2 : ThmA2JoinTwo δ)
    (hblock :
    ∃ (K₀ : ℕ) (c_cap : ℝ), 1000 ≤ K₀ ∧ 0 < c_cap ∧ c_cap ≤ 1 ∧
      ∀ (P : ℝ), 1 ≤ P →
        ∃ (c₁ : ℝ), 0 < c₁ ∧
          ∀ (c₀ : ℝ), 0 < c₀ → c₀ ≤ c_cap →
            ∃ (H₀ : ℝ), 2 ≤ H₀ ∧
              ∀ᶠ (t : ℝ) in 𝓝[>] (0 : ℝ),
                let r : ℕ := ⌊c₀ * (firstExcessScale (criticalCoupling + 2 * t) δ : ℝ)⌋₊
                ∀ β ∈ Icc (criticalCoupling + t) (criticalCoupling + 2 * t),
                  let H : ℝ := criticalA r / spontMag β ^ 2
                  OrderMainAssembly.IsRegularOn t c₁ r β →
                  H₀ ≤ H →
                  (plusState β : Measure (Site → Bool)).real
                    {σ : Site → Bool | islandSpin K₀ r (H ^ 2) σ ≤ spontMag β / 2} ≤
                    H ^ (-P)) :
    ∃ (c₁ c_cap : ℝ), 0 < c₁ ∧ 0 < c_cap ∧ c_cap ≤ 1 ∧
      ∀ (c₀ : ℝ), 0 < c₀ → c₀ ≤ c_cap →
        ∃ (H₀ : ℝ), 2 ≤ H₀ ∧
          ∀ᶠ (t : ℝ) in 𝓝[>] (0 : ℝ),
            let r : ℕ := ⌊c₀ * (firstExcessScale (criticalCoupling + 2 * t) δ : ℝ)⌋₊
            ∀ᵐ β ∂(volume.restrict (Icc (criticalCoupling + t) (criticalCoupling + 2 * t))),
              let H : ℝ := criticalA r / spontMag β ^ 2
              OrderMainAssembly.IsRegularOn t c₁ r β →
              H₀ ≤ H →
              deriv spontMag β ≤ energyResponse r * spontMag β * H →
              ∑ a ∈ closedCube 0 ⌊H ^ (10 : ℝ) * (r : ℝ)⌋₊, truncPair β 0 a ≤
                H ^ 7 * (r : ℝ) ^ 3 * criticalA r := by
  obtain ⟨K₀, c_cap_12, hK₀, hc_cap_12_pos, hc_cap_12_le1, hblock_all⟩ :=
    hblock
  obtain ⟨c₁, hc₁_pos, hblock_200⟩ := hblock_all 200 (by norm_num)
  obtain ⟨c₀_join, K₀_join, hc₀_join, hK₀_join, hjoin_all⟩ := prop_A_9_order_join h hA1 hA2
  obtain ⟨C_join, C₅, H₀_join, hC_join, hC₅, hH₀_join, hjoin_ev⟩ :=
    hjoin_all 40 64 (by norm_num) (by norm_num)
  obtain ⟨K_N, hKN1, hsetting⟩ := order_setting_on_J h
  obtain ⟨C_D_1, hCD1, hfactc_1⟩ :=
    fact_c_lowtemp_weighted_cov h (D_dens := 1) zero_lt_one
  obtain ⟨C_D_V, hCDV, hfactc_V⟩ :=
    fact_c_lowtemp_weighted_cov h (D_dens := (20 * (K₀ : ℝ)) ^ 3) (by positivity)
  obtain ⟨C_tp, hC_tp, htp_ev⟩ := weighted_truncPair_le_of_density h
  let c_cap : ℝ := min c_cap_12 (min (1 / (2 * K_N)) (c₀_join / K_N))
  have hc_cap_pos : 0 < c_cap :=
    lt_min hc_cap_12_pos (lt_min (by positivity) (by positivity))
  have hc_cap_le1 : c_cap ≤ 1 := (min_le_left _ _).trans hc_cap_12_le1
  refine ⟨c₁, c_cap, hc₁_pos, hc_cap_pos, hc_cap_le1, ?_⟩
  intro c₀ hc₀ hc₀_le
  obtain ⟨H₀_12, hH₀_12, hblock_ev⟩ :=
    hblock_200 c₀ hc₀ (hc₀_le.trans (min_le_left _ _))
  obtain ⟨c_W, C_W, hc_W, hC_W, hset_ev⟩ :=
    hsetting c₀ C₅ 10 hc₀ (hc₀_le.trans ((min_le_right _ _).trans (min_le_left _ _)))
      (by linarith) (by norm_num)
  let C₃_main : ℝ :=
    25 * (2 * 29 ^ 3 * (1 + 2 * C_tp) + C_join + 1331 * 27 * (1 + 2 * C_tp))
  have hC₃_nn : 0 ≤ C₃_main := by dsimp [C₃_main]; positivity
  obtain ⟨H₀_comb, _, hchi_comb⟩ :=
    AppA2OrderCutAndBlock.prop_A_13_chi_combine (C₁ := 0) (C₂ := 0) (C₃ := C₃_main)
      le_rfl le_rfl hC₃_nn
  let C_tail_0 : ℝ :=
    2 * ((48 * Real.exp (1 / 2 : ℝ) * (1 + C_D_1) ^ 2) *
         (48 * Real.exp (1 / 2 : ℝ) * (729 * (1 + C_D_1)) ^ 2) *
         (8 * (1 + 48 * Real.exp (1 / 2 : ℝ) * (1 + C_D_V) ^ 2)) * 2) ^ (1 / 4 : ℝ)
  let H₀ : ℝ :=
    max (max H₀_12 (max H₀_join H₀_comb))
      (max (max (40 * (K₀ : ℝ)) ((100 : ℝ) ^ (200 : ℝ)))
        (max (27 * √(2 * (1 + C_D_1))) (1331 * C_tail_0 + 2)))
  have hH₀_ge2 : 2 ≤ H₀ := hH₀_12.trans ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨H₀, hH₀_ge2, ?_⟩
  have hev_J := eventually_Icc_of_nhdsWithin
    (h.upstream.plus_state_exists.and
      (h.upstream.plus_trans_inv.and
        (h.upstream.plus_state_trans_inv.and
          (h.upstream.truncPair_nonneg.and
            ((H_cov_triangle_eventually h).and
              (hfactc_1.and (hfactc_V.and (htp_ev.and hjoin_ev))))))))
  filter_upwards [self_mem_nhdsWithin, hblock_ev, hset_ev, hev_J,
    h.upstream.ordered_bondsum_deriv] with t ht_pos hblock_t hset_t hJ_all hbond_ae
  intro r
  rw [ae_restrict_iff' measurableSet_Icc] at hbond_ae ⊢
  filter_upwards [hbond_ae] with β hbond_β hβJ
  intro H hreg hH_ge hderiv_ub
  obtain ⟨hr10, _, _, hset_J⟩ := hset_t
  have hr1 : 1 ≤ r := by omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨hβ_gt, hm_pos, hr_le_cKN, hr_le_N, hHC5⟩ := hset_J β hβJ
  have hβ_nn : 0 ≤ β := criticalCoupling_nonneg.trans hβ_gt.le
  obtain ⟨hplus_β, htrans_pair, htrans_state, hT_nn, hhilb_β,
    hfc1_β, hfcV_β, htp_β, hjoin_β_all⟩ := hJ_all β hβJ
  set A := criticalA r
  set d := bondNorm (r : ℝ)
  set m := spontMag β
  have hA_pos : 0 < A := h.critical.criticalA_pos r
  have hd_pos : 0 < d := h.critical.bondNorm_pos (r : ℝ) (by exact_mod_cast hr1)
  have hH_ge2 : 2 ≤ H := hH₀_ge2.trans hH_ge
  have hH_pos : 0 < H := lt_of_lt_of_le zero_lt_two hH_ge2
  have hH_ge1 : 1 ≤ H := by linarith
  have hm_sq : m ^ 2 = A / H := by
    change spontMag β ^ 2 = A / (A / spontMag β ^ 2)
    rw [div_div_cancel₀ hA_pos.ne']
  have hr_c₀_join : (r : ℝ) ≤ c₀_join * (firstExcessScale β δ : ℝ) := by
    have h1 : c₀ * K_N ≤ c₀_join :=
      (le_div_iff₀ (lt_of_lt_of_le zero_lt_one hKN1)).mp
        (hc₀_le.trans ((min_le_right _ _).trans (min_le_right _ _)))
    exact hr_le_cKN.trans (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _))
  -- Scales `ϱ`, `L`, `w_cell`, `R_10`, `R_chi`, `M_cov`:
  let ϱ : ℝ := H ^ (-(1 / 200 : ℝ))
  let L : ℝ := H ^ 2
  have hϱ_pos : 0 < ϱ := Real.rpow_pos_of_pos hH_pos _
  have hr_ge_H2 : H ^ (2 : ℝ) ≤ (r : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hH_ge1 hC₅).trans hHC5
  have hϱr_ge2 : 2 ≤ ϱ * (r : ℝ) := by
    have h1 : H ^ (399 / 200 : ℝ) ≤ ϱ * (r : ℝ) := by
      calc H ^ (399 / 200 : ℝ) = ϱ * H ^ (2 : ℝ) := by
            dsimp [ϱ]; rw [← Real.rpow_add hH_pos]; norm_num
        _ ≤ ϱ * (r : ℝ) := mul_le_mul_of_nonneg_left hr_ge_H2 hϱ_pos.le
    have h2 : (2 : ℝ) ≤ H ^ (399 / 200 : ℝ) :=
      (by simpa using hH_ge2 : (2 : ℝ) ≤ H ^ (1 : ℝ)).trans
        (Real.rpow_le_rpow_of_exponent_le hH_ge1 (by norm_num))
    linarith
  let w_cell : ℕ := ⌊ϱ * (r : ℝ)⌋₊
  have hw_cell_ge2 : 2 ≤ w_cell := Nat.le_floor hϱr_ge2
  have hw_cell_ge1 : 1 ≤ w_cell := by omega
  have hw_cell_ub : (w_cell : ℝ) ≤ ϱ * (r : ℝ) := Nat.floor_le (by positivity)
  have hw_cell_lb : (1 / 2 : ℝ) * (ϱ * (r : ℝ)) ≤ (w_cell : ℝ) := by
    have := Nat.lt_floor_add_one (ϱ * (r : ℝ)); linarith
  have h100ϱ_le1 : 100 * ϱ ≤ 1 := by
    have hH100 : (100 : ℝ) ^ (200 : ℝ) ≤ H :=
      ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hH_ge
    have h1 := Real.rpow_le_rpow (by positivity) hH100 (by norm_num : (0 : ℝ) ≤ 1 / 200)
    rw [← Real.rpow_mul (by norm_num),
      show (200 : ℝ) * (1 / 200 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
    have hm := mul_le_mul_of_nonneg_right h1 hϱ_pos.le
    rwa [show H ^ (1 / 200 : ℝ) * ϱ = 1 by dsimp [ϱ]; rw [← Real.rpow_add hH_pos]; norm_num] at hm
  have hw_le_r : w_cell ≤ r := by
    have : (w_cell : ℝ) ≤ (r : ℝ) := hw_cell_ub.trans (by nlinarith [h100ϱ_le1, hr_pos])
    exact_mod_cast this
  let R_10 : ℕ := ⌊H ^ (10 : ℝ) * (r : ℝ)⌋₊
  let R_chi : ℕ := ⌊2 * H ^ (10 : ℝ) * (r : ℝ)⌋₊
  let M_cov : ℕ := R_chi / (2 * r + 1) + 1
  let S_cov : Finset Site := (cube M_cov).biUnion (unitCubeCell r)
  obtain ⟨huc_card, huc_disj, huc_cov⟩ := unitCubeCell_partition r R_chi
  -- Step 0: Translation reduction `T_sum ≤ ∑ a ∈ S_cov, ∑ x ∈ closedCube 0 r, π x * truncPair β x a`:
  let π : Site → ℝ := uniformWeight (closedCube 0 r)
  have hQ0_ne : (closedCube 0 r).Nonempty :=
    Finset.card_pos.mp (by rw [card_closedCube_eq]; positivity)
  have hπ_nn : ∀ x, 0 ≤ π x := fun x => by
    unfold π uniformWeight
    split
    · exact inv_nonneg.mpr (Nat.cast_nonneg _)
    · exact le_rfl
  have hπ_sum : ∑ x ∈ closedCube 0 r, π x = 1 := by
    dsimp [π]; unfold uniformWeight
    rw [Finset.sum_congr rfl fun x hx => if_pos hx, Finset.sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_pos.mpr (Finset.card_pos.mpr hQ0_ne)).ne'
  have hπ_dens : ∀ x ∈ closedCube 0 r, π x ≤ 1 / (r : ℝ) ^ 3 := by
    intro x hx; dsimp [π]; unfold uniformWeight; rw [if_pos hx, one_div]
    refine inv_anti₀ (pow_pos hr_pos 3) ?_
    rw [card_closedCube_eq]; push_cast
    exact pow_le_pow_left₀ hr_pos.le (by linarith) 3
  have hR10_add_r : R_10 + r ≤ R_chi := by
    refine Nat.le_floor ?_
    push_cast
    have hfl : (R_10 : ℝ) ≤ H ^ (10 : ℝ) * (r : ℝ) := Nat.floor_le (by positivity)
    have h1 : (1 : ℝ) ≤ H ^ (10 : ℝ) := Real.one_le_rpow hH_ge1 (by norm_num)
    nlinarith
  have hT_le_Scov :
      ∑ a ∈ closedCube 0 R_10, truncPair β 0 a ≤
      ∑ a ∈ S_cov, ∑ x ∈ closedCube 0 r, π x * truncPair β x a := by
    have hper_x : ∀ x ∈ closedCube 0 r,
        ∑ a ∈ closedCube 0 R_10, truncPair β 0 a ≤
        ∑ b ∈ S_cov, truncPair β x b := by
      intro x hx
      have htr_x : ∀ a : Site, truncPair β 0 a = truncPair β x (a + x) := fun a => by
        have h := (htrans_pair 0 a x).2; simp only [zero_add] at h; exact h.symm
      simp_rw [htr_x]
      have himg_sub : (closedCube 0 R_10).image (fun a => a + x) ⊆ S_cov := by
        refine Finset.image_subset_iff.mpr fun a ha => huc_cov ?_
        simp only [closedCube, Fintype.mem_piFinset, Finset.mem_Icc] at ha hx ⊢
        intro d
        have h1 := ha d; have h2 := hx d
        change _ ≤ a d + x d ∧ a d + x d ≤ _
        simp only [Pi.zero_apply] at h1 h2 ⊢
        push_cast
        omega
      rw [← Finset.sum_image (f := fun y => truncPair β x y)
        (fun a₁ _ a₂ _ h => add_right_cancel h)]
      exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun b _ _ => hT_nn x b
    calc ∑ a ∈ closedCube 0 R_10, truncPair β 0 a
        = (∑ x ∈ closedCube 0 r, π x) * (∑ a ∈ closedCube 0 R_10, truncPair β 0 a) := by
          rw [hπ_sum, one_mul]
      _ = ∑ x ∈ closedCube 0 r, π x * (∑ a ∈ closedCube 0 R_10, truncPair β 0 a) :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ x ∈ closedCube 0 r, π x * (∑ a ∈ S_cov, truncPair β x a) :=
          Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hper_x x hx) (hπ_nn x)
      _ = ∑ a ∈ S_cov, ∑ x ∈ closedCube 0 r, π x * truncPair β x a := by
          simp_rw [Finset.mul_sum]; exact Finset.sum_comm
  -- Island properties for `L = H ^ 2`:
  have hH_40K : 40 * (K₀ : ℝ) ≤ H :=
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hH_ge
  have hL_40K : 40 * (K₀ : ℝ) ≤ L := by
    dsimp [L]
    calc 40 * (K₀ : ℝ) ≤ H := hH_40K
      _ ≤ H * H := le_mul_of_one_le_right hH_pos.le hH_ge1
      _ = H ^ 2 := (sq H).symm
  have hprop_L := islandGrid_properties (r := r) hK₀ hr1 hL_40K
  let V_isl := islandWeight K₀ r L
  -- Step 1: Finite-box two-copy splitting `(A.26)` passed to `plusState β`:
  -- Normalization scalars `N₁, N₂, N₃, N₄ > 0` for the `(4, 4, 4, 4)` AM-GM tail bound:
  let M₁ : ℝ := 48 * Real.exp (1 / 2 : ℝ) * ((1 + C_D_1) * A) ^ 2
  let M₂ : ℝ := 48 * Real.exp (1 / 2 : ℝ) * (729 * (1 + C_D_1) * (r : ℝ) ^ 6 * A) ^ 2
  let M₃ : ℝ := 8 * (1 + 48 * Real.exp (1 / 2 : ℝ) * (1 + C_D_V) ^ 2) * m ^ 4
  let M₄ : ℝ := 2 * H ^ (-(200 : ℝ))
  have hM₁_pos : 0 < M₁ := by dsimp [M₁]; positivity
  have hM₂_pos : 0 < M₂ := by dsimp [M₂]; positivity
  have hM₃_pos : 0 < M₃ := by dsimp [M₃]; positivity
  have hM₄_pos : 0 < M₄ := by dsimp [M₄]; positivity
  let N₁ : ℝ := M₁ ^ (1 / 4 : ℝ)
  let N₂ : ℝ := M₂ ^ (1 / 4 : ℝ)
  let N₃ : ℝ := M₃ ^ (1 / 4 : ℝ)
  let N₄ : ℝ := M₄ ^ (1 / 4 : ℝ)
  have hN₁_pos : 0 < N₁ := Real.rpow_pos_of_pos hM₁_pos _
  have hN₂_pos : 0 < N₂ := Real.rpow_pos_of_pos hM₂_pos _
  have hN₃_pos : 0 < N₃ := Real.rpow_pos_of_pos hM₃_pos _
  have hN₄_pos : 0 < N₄ := Real.rpow_pos_of_pos hM₄_pos _
  have hNi_pow4 : ∀ {M_x : ℝ}, 0 < M_x → (M_x ^ (1 / 4 : ℝ)) ^ 4 = M_x := fun {M_x} hMx => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hMx.le,
      show (1 / 4 : ℝ) * ((4 : ℕ) : ℝ) = 1 by push_cast; norm_num, Real.rpow_one]
  -- Infinite-volume 4th-moment bounds matching `M₁, M₂, M₃, M₄`:
  let X_π (τ : Site → Bool) : ℝ := ∑ x ∈ closedCube 0 r, π x * spin (τ x)
  let X_cell (k : Site) (τ : Site → Bool) : ℝ := ∑ a ∈ unitCubeCell r k, (1 : ℝ) * spin (τ a)
  let ind_SL (τ : Site → Bool) : ℝ := if islandSpin K₀ r L τ ≤ m / 2 then 1 else 0
  have hXπ_4 : plusExpect β (fun τ => X_π τ ^ 4) ≤ M₁ := by
    obtain ⟨hm2, hm4⟩ := plusState_fourth_moment_le_sq_second hβ_nn hplus_β htrans_state
      (closedCube 0 r) π (fun x _ => hπ_nn x)
    refine hm4.trans ?_
    dsimp only [M₁]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hnn2 : 0 ≤ plusExpect β (fun τ => X_π τ ^ 2) := by
      rw [hm2]
      exact add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
          mul_nonneg (mul_nonneg (hπ_nn x) (hπ_nn y)) (hT_nn x y))
    refine pow_le_pow_left₀ hnn2 ?_ 2
    rw [hm2, hπ_sum, one_pow, one_mul]
    have hm_le_A : m ^ 2 ≤ A := by rw [hm_sq]; exact div_le_self hA_pos.le hH_ge1
    have hvar_π := (hfc1_β r 1 (closedCube 0 r) π hr1 hr_le_N le_rfl hπ_nn hπ_sum
      (fun y hy => by simpa only [one_mul] using hπ_dens y hy)).2
    rw [div_one] at hvar_π
    linarith
  have hXcell_4 : ∀ k : Site, plusExpect β (fun τ => X_cell k τ ^ 4) ≤ M₂ := by
    intro k
    obtain ⟨hm2, hm4⟩ := plusState_fourth_moment_le_sq_second hβ_nn hplus_β htrans_state
      (unitCubeCell r k) (fun _ => 1) (fun _ _ => zero_le_one)
    refine hm4.trans ?_
    dsimp only [M₂]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    set B := unitCubeCell r k
    have hB_ne : B.Nonempty := Finset.card_pos.mp (by rw [huc_card k]; positivity)
    have hwB_nn : ∀ y, 0 ≤ uniformWeight B y := fun y => by
      unfold uniformWeight
      split
      · exact inv_nonneg.mpr (Nat.cast_nonneg _)
      · exact le_rfl
    have hwB_sum : ∑ y ∈ B, uniformWeight B y = 1 := by
      unfold uniformWeight
      rw [Finset.sum_congr rfl fun y hy => if_pos hy, Finset.sum_const, nsmul_eq_mul]
      exact mul_inv_cancel₀ (Nat.cast_pos.mpr (Finset.card_pos.mpr hB_ne)).ne'
    have hwB_dens : ∀ y ∈ B, uniformWeight B y ≤ 1 / (1 * (r : ℝ)) ^ 3 := by
      intro y hy; unfold uniformWeight; rw [if_pos hy, one_mul, one_div]
      refine inv_anti₀ (pow_pos hr_pos 3) ?_
      rw [huc_card k]; push_cast
      exact pow_le_pow_left₀ hr_pos.le (by linarith) 3
    have hnn2 : 0 ≤ plusExpect β (fun τ => X_cell k τ ^ 2) := by
      rw [hm2]
      exact add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
          mul_nonneg (mul_nonneg zero_le_one zero_le_one) (hT_nn x y))
    refine pow_le_pow_left₀ hnn2 ?_ 2
    rw [hm2]
    have hsum1 : ∑ _a ∈ B, (1 : ℝ) = (B.card : ℝ) := by simp
    rw [hsum1]
    have htp_B2 : (∑ x ∈ B, ∑ y ∈ B, (1 : ℝ) * (1 : ℝ) * truncPair β x y) =
        (B.card : ℝ) ^ 2 * (∑ x ∈ B, ∑ y ∈ B, uniformWeight B x * uniformWeight B y * truncPair β x y) := by
      have hcard_ne : (B.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Finset.card_pos.mpr hB_ne)).ne'
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y hy => ?_
      unfold uniformWeight; rw [if_pos hx, if_pos hy, sq]; field_simp [hcard_ne]
    rw [htp_B2]
    have hB2_ub : (B.card : ℝ) ^ 2 ≤ 729 * (r : ℝ) ^ 6 := by
      rw [huc_card k]; push_cast
      have hr1_r : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
      calc ((2 * (r : ℝ) + 1) ^ 3) ^ 2
        _ ≤ ((3 * (r : ℝ)) ^ 3) ^ 2 :=
            pow_le_pow_left₀ (by positivity)
              (pow_le_pow_left₀ (by positivity) (by linarith) 3) 2
        _ = 729 * (r : ℝ) ^ 6 := by ring
    have hm_le_A : m ^ 2 ≤ A := by rw [hm_sq]; exact div_le_self hA_pos.le hH_ge1
    have hvar_B := (hfc1_β r 1 B (uniformWeight B) hr1 hr_le_N le_rfl hwB_nn hwB_sum hwB_dens).2
    rw [div_one] at hvar_B
    calc (B.card : ℝ) ^ 2 * m ^ 2 +
          (B.card : ℝ) ^ 2 * (∑ x ∈ B, ∑ y ∈ B, uniformWeight B x * uniformWeight B y * truncPair β x y)
        = (B.card : ℝ) ^ 2 * (m ^ 2 +
            ∑ x ∈ B, ∑ y ∈ B, uniformWeight B x * uniformWeight B y * truncPair β x y) := by ring
      _ ≤ (729 * (r : ℝ) ^ 6) * (A + C_D_1 * A) :=
          mul_le_mul hB2_ub (add_le_add hm_le_A hvar_B)
            (add_nonneg (sq_nonneg _)
              (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
                mul_nonneg (mul_nonneg (hwB_nn x) (hwB_nn y)) (hT_nn x y)))
            (by positivity)
      _ = 729 * (1 + C_D_1) * (r : ℝ) ^ 6 * A := by ring
  have hSL_4 : 8 * (m ^ 4 + plusExpect β (fun τ => islandSpin K₀ r L τ ^ 4)) ≤ M₃ := by
    obtain ⟨hm2, hm4⟩ := plusState_fourth_moment_le_sq_second hβ_nn hplus_β htrans_state
      (islandSites K₀ r L) V_isl (fun x _ => hprop_L.2.2.2.2.2.2.1 x)
    dsimp only [M₃]
    have hSL_eq : (fun τ : Site → Bool => ∑ x ∈ islandSites K₀ r L, V_isl x * spin (τ x)) =
        islandSpin K₀ r L := rfl
    rw [hSL_eq] at hm2 hm4
    have h2_ub : plusExpect β (fun τ => islandSpin K₀ r L τ ^ 2) ≤ (1 + C_D_V) * m ^ 2 := by
      rw [hm2, hprop_L.2.2.2.2.2.2.2.2.1, one_pow, one_mul]
      have hL1 : 1 ≤ L := by dsimp [L]; nlinarith [hH_ge1]
      have hvar_V := (hfcV_β r L (islandSites K₀ r L) V_isl hr1 hr_le_N hL1
        hprop_L.2.2.2.2.2.2.1 hprop_L.2.2.2.2.2.2.2.2.1
        (fun y _ => hprop_L.2.2.2.2.2.2.2.2.2.1 y)).2
      have hAL_le : C_D_V * A / L ≤ C_D_V * m ^ 2 := by
        have hAm2 : A = H * m ^ 2 := (div_mul_cancel₀ _ (sq_pos_of_pos hm_pos).ne').symm
        dsimp [L]; rw [hAm2]
        have h1 : C_D_V * (H * m ^ 2) / H ^ 2 = (C_D_V / H) * m ^ 2 := by
          field_simp [hH_pos.ne']
        rw [h1]
        exact mul_le_mul_of_nonneg_right (div_le_self hCDV.le hH_ge1) (sq_nonneg _)
      linarith
    have hnn2 : 0 ≤ plusExpect β (fun τ => islandSpin K₀ r L τ ^ 2) := by
      rw [hm2]
      exact add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
          mul_nonneg (mul_nonneg (hprop_L.2.2.2.2.2.2.1 x) (hprop_L.2.2.2.2.2.2.1 y)) (hT_nn x y))
    have h4_ub : plusExpect β (fun τ => islandSpin K₀ r L τ ^ 4) ≤
        48 * Real.exp (1 / 2 : ℝ) * (1 + C_D_V) ^ 2 * m ^ 4 := by
      calc plusExpect β (fun τ => islandSpin K₀ r L τ ^ 4)
          ≤ 48 * Real.exp (1 / 2 : ℝ) * ((1 + C_D_V) * m ^ 2) ^ 2 :=
            hm4.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn2 h2_ub 2) (by positivity))
        _ = 48 * Real.exp (1 / 2 : ℝ) * (1 + C_D_V) ^ 2 * m ^ 4 := by ring
    linarith
  have hind_SL_int : 2 * plusExpect β ind_SL ≤ M₄ := by
    have hcont_SL : Continuous (islandSpin K₀ r L) :=
      continuous_finset_sum _ fun x _ => continuous_const.mul (continuous_spin_at x)
    have hmeas_E : MeasurableSet {τ : Site → Bool | islandSpin K₀ r L τ ≤ m / 2} :=
      measurableSet_le hcont_SL.measurable measurable_const
    have hind_eq : ind_SL = {τ : Site → Bool | islandSpin K₀ r L τ ≤ m / 2}.indicator (fun _ => (1 : ℝ)) := by
      funext τ; dsimp [ind_SL]
      simp only [Set.indicator, Set.mem_setOf_eq]
    unfold plusExpect
    rw [hind_eq, integral_indicator_const _ hmeas_E, smul_eq_mul, mul_one]
    have h12_le : H₀_12 ≤ H :=
      ((le_max_left _ _).trans (le_max_left _ _)).trans hH_ge
    exact mul_le_mul_of_nonneg_left (hblock_t β hβJ hreg h12_le) zero_le_two
  -- Pass `two_copy_pq_split_finite` on `cube n` (`n → ∞`) to `plusState β`:
  obtain ⟨_, ht_cov3, hH_tr, hH_pair⟩ := H_cov_properties hβ_nn hplus_β htrans_state
  have hsplit_inf :
      (m / 2) * (∑ a ∈ S_cov, ∑ x ∈ closedCube 0 r, π x * truncPair β x a) ≤
      (∑ a ∈ S_cov, ∑ v ∈ islandSites K₀ r L, V_isl v *
        ∑ x ∈ closedCube 0 r, π x * H_cov β a x v) +
      ((cube M_cov).card : ℝ) * (2 * (N₁ * N₂ * N₃ * N₄)) := by
    -- Suffices to bound by the infinite-volume 4th-moment expression before `≤ 1`:
    let tail_lim (k : Site) : ℝ :=
      2 * (N₁ * N₂ * N₃ * N₄) * (1 / 4 : ℝ) *
        (plusExpect β (fun τ => X_π τ ^ 4) / N₁ ^ 4 +
         plusExpect β (fun τ => X_cell k τ ^ 4) / N₂ ^ 4 +
         8 * (m ^ 4 + plusExpect β (fun τ => islandSpin K₀ r L τ ^ 4)) / N₃ ^ 4 +
         2 * plusExpect β ind_SL / N₄ ^ 4)
    have htail_lim_le : ∀ k : Site, tail_lim k ≤ 2 * (N₁ * N₂ * N₃ * N₄) := by
      intro k
      dsimp [tail_lim]
      rw [hNi_pow4 hM₁_pos, hNi_pow4 hM₂_pos, hNi_pow4 hM₃_pos, hNi_pow4 hM₄_pos]
      have h1 : plusExpect β (fun τ => X_π τ ^ 4) / M₁ ≤ 1 := (div_le_one hM₁_pos).mpr hXπ_4
      have h2 : plusExpect β (fun τ => X_cell k τ ^ 4) / M₂ ≤ 1 := (div_le_one hM₂_pos).mpr (hXcell_4 k)
      have h3 : 8 * (m ^ 4 + plusExpect β (fun τ => islandSpin K₀ r L τ ^ 4)) / M₃ ≤ 1 :=
        (div_le_one hM₃_pos).mpr hSL_4
      have h4 : 2 * plusExpect β ind_SL / M₄ ≤ 1 := (div_le_one hM₄_pos).mpr hind_SL_int
      have havg : (1 / 4 : ℝ) *
          (plusExpect β (fun τ => X_π τ ^ 4) / M₁ +
           plusExpect β (fun τ => X_cell k τ ^ 4) / M₂ +
           8 * (m ^ 4 + plusExpect β (fun τ => islandSpin K₀ r L τ ^ 4)) / M₃ +
           2 * plusExpect β ind_SL / M₄) ≤ 1 := by linarith
      calc 2 * (N₁ * N₂ * N₃ * N₄) * (1 / 4 : ℝ) * _
          = (2 * (N₁ * N₂ * N₃ * N₄)) * ((1 / 4 : ℝ) * _) := by ring
        _ ≤ (2 * (N₁ * N₂ * N₃ * N₄)) * 1 :=
            mul_le_mul_of_nonneg_left havg (by positivity)
        _ = 2 * (N₁ * N₂ * N₃ * N₄) := mul_one _
    suffices hlim_ineq :
        (m / 2) * (∑ a ∈ S_cov, ∑ x ∈ closedCube 0 r, π x * truncPair β x a) ≤
        (∑ a ∈ S_cov, ∑ v ∈ islandSites K₀ r L, V_isl v *
          ∑ x ∈ closedCube 0 r, π x * H_cov β a x v) +
        ∑ k ∈ cube M_cov, tail_lim k by
      refine hlim_ineq.trans (add_le_add le_rfl ?_)
      calc ∑ k ∈ cube M_cov, tail_lim k
          ≤ ∑ _k ∈ cube M_cov, 2 * (N₁ * N₂ * N₃ * N₄) :=
            Finset.sum_le_sum fun k _ => htail_lim_le k
        _ = ((cube M_cov).card : ℝ) * (2 * (N₁ * N₂ * N₃ * N₄)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    -- Define finite-box LHS and RHS sequences and take `n → ∞`:
    let lhs_n (n : ℕ) : ℝ :=
      (m / 2) * ∑ a ∈ S_cov, ∑ x ∈ closedCube 0 r, π x * plusBoxCov β (cube n) x a
    let tail_n (n : ℕ) (k : Site) : ℝ :=
      2 * (N₁ * N₂ * N₃ * N₄) * (1 / 4 : ℝ) *
        (plusBoxExpect β (cube n) (fun τ => X_π τ ^ 4) / N₁ ^ 4 +
         plusBoxExpect β (cube n) (fun τ => X_cell k τ ^ 4) / N₂ ^ 4 +
         8 * (m ^ 4 + plusBoxExpect β (cube n) (fun τ => islandSpin K₀ r L τ ^ 4)) / N₃ ^ 4 +
         2 * plusBoxExpect β (cube n) ind_SL / N₄ ^ 4)
    let rhs_n (n : ℕ) : ℝ :=
      (∑ a ∈ S_cov, ∑ v ∈ islandSites K₀ r L, V_isl v *
        ∑ x ∈ closedCube 0 r, π x *
          (plusBoxExpect β (cube n) (fun τ => spin (τ a) * (spin (τ x) * spin (τ v))) -
            plusBoxExpect β (cube n) (fun τ => spin (τ a)) *
              plusBoxExpect β (cube n) (fun τ => spin (τ x) * spin (τ v)))) +
      ∑ k ∈ cube M_cov, tail_n n k
    have ht_lhs_n : Tendsto lhs_n atTop
        (𝓝 ((m / 2) * ∑ a ∈ S_cov, ∑ x ∈ closedCube 0 r, π x * truncPair β x a)) := by
      refine Tendsto.const_mul (m / 2) (tendsto_finset_sum S_cov fun a _ =>
        tendsto_finset_sum (closedCube 0 r) fun x _ => ?_)
      have htxy := tendsto_integral_of_bounded (F := fun σ => spin (σ x) * spin (σ a)) hplus_β
        ((continuous_spin_at x).mul (continuous_spin_at a))
        (fun σ => by rw [abs_mul, abs_spin_eq_one, abs_spin_eq_one, mul_one])
      have htx := tendsto_integral_of_bounded (F := fun σ => spin (σ x)) hplus_β
        (continuous_spin_at x) (fun σ => by rw [abs_spin_eq_one])
      have hta := tendsto_integral_of_bounded (F := fun σ => spin (σ a)) hplus_β
        (continuous_spin_at a) (fun σ => by rw [abs_spin_eq_one])
      simp_rw [integral_plusBoxLaw_eq] at htxy htx hta
      have hx := plusExpect_spin_eq_spontMag htrans_state x
      have ha := plusExpect_spin_eq_spontMag htrans_state a
      unfold plusExpect at hx ha
      rw [hx] at htx
      rw [ha] at hta
      have htc : Tendsto (fun n => plusBoxCov β (cube n) x a) atTop (𝓝 (truncPair β x a)) := by
        unfold truncPair; rw [sq]; exact htxy.sub (htx.mul hta)
      exact htc.const_mul _
    have ht_rhs_n : Tendsto rhs_n atTop
        (𝓝 ((∑ a ∈ S_cov, ∑ v ∈ islandSites K₀ r L, V_isl v *
          ∑ x ∈ closedCube 0 r, π x * H_cov β a x v) +
          ∑ k ∈ cube M_cov, tail_lim k)) := by
      refine (tendsto_finset_sum S_cov fun a _ =>
        tendsto_finset_sum _ fun v _ =>
          Tendsto.const_mul _ (tendsto_finset_sum _ fun x _ =>
            (ht_cov3 a x v).const_mul _)).add (tendsto_finset_sum _ fun k _ => ?_)
      obtain ⟨hc_π, M_π, _, hbdd_π⟩ := continuous_and_bounded_of_dependsOn_finset
        (closedCube 0 r) (fun τ => X_π τ ^ 4)
        (fun τ₁ τ₂ hEq => by
          dsimp [X_π]
          congr 1; exact Finset.sum_congr rfl fun x hx => by rw [hEq x hx])
      obtain ⟨hc_k, M_k, _, hbdd_k⟩ := continuous_and_bounded_of_dependsOn_finset
        (unitCubeCell r k) (fun τ => X_cell k τ ^ 4)
        (fun τ₁ τ₂ hEq => by
          dsimp [X_cell]
          congr 1; exact Finset.sum_congr rfl fun a ha => by rw [hEq a ha])
      obtain ⟨hc_SL, M_SL, _, hbdd_SL⟩ := continuous_and_bounded_of_dependsOn_finset
        (islandSites K₀ r L) (fun τ => islandSpin K₀ r L τ ^ 4)
        (fun τ₁ τ₂ hEq => by
          unfold islandSpin
          congr 1; exact Finset.sum_congr rfl fun v hv => by rw [hEq v hv])
      obtain ⟨hc_ind, M_ind, _, hbdd_ind⟩ := continuous_and_bounded_of_dependsOn_finset
        (islandSites K₀ r L) ind_SL
        (fun τ₁ τ₂ hEq => by
          dsimp [ind_SL]
          have heq_s : islandSpin K₀ r L τ₁ = islandSpin K₀ r L τ₂ :=
            Finset.sum_congr rfl fun v hv => by rw [hEq v hv]
          rw [heq_s])
      have ht1 := tendsto_integral_of_bounded hplus_β hc_π hbdd_π
      have ht2 := tendsto_integral_of_bounded hplus_β hc_k hbdd_k
      have ht3 := tendsto_integral_of_bounded hplus_β hc_SL hbdd_SL
      have ht4 := tendsto_integral_of_bounded hplus_β hc_ind hbdd_ind
      simp_rw [integral_plusBoxLaw_eq] at ht1 ht2 ht3 ht4
      exact ((((ht1.div_const (N₁ ^ 4)).add (ht2.div_const (N₂ ^ 4))).add
        (((tendsto_const_nhds (x := m ^ 4)).add ht3).const_mul 8 |>.div_const (N₃ ^ 4))).add
          ((ht4.const_mul 2).div_const (N₄ ^ 4))).const_mul (2 * (N₁ * N₂ * N₃ * N₄) * (1 / 4 : ℝ))
    refine le_of_tendsto_of_tendsto ht_lhs_n ht_rhs_n ?_
    let N_split : ℕ := max (S_cov.sup supNorm) ((islandSites K₀ r L).sup supNorm) + r + 5
    filter_upwards [Filter.eventually_ge_atTop N_split] with n hn_sp
    set Λ := cube n with hΛ
    have hcube_eq : ∀ q : ℕ, cube q = closedCube 0 q := fun q => by unfold cube closedCube; simp
    have hScov_Λ : S_cov ⊆ Λ := by
      rw [hΛ, hcube_eq]; intro a ha
      refine (mem_closedCube_iff_supDist 0 a n).mpr ?_
      have h1 : supNorm a ≤ S_cov.sup supNorm := Finset.le_sup ha
      have hd : supDist a 0 = supNorm a := by simp [supDist]
      dsimp [N_split] at hn_sp; omega
    have hisl_Λ : islandSites K₀ r L ⊆ Λ := by
      rw [hΛ, hcube_eq]; intro v hv
      refine (mem_closedCube_iff_supDist 0 v n).mpr ?_
      have h1 : supNorm v ≤ (islandSites K₀ r L).sup supNorm := Finset.le_sup hv
      have hd : supDist v 0 = supNorm v := by simp [supDist]
      dsimp [N_split] at hn_sp; omega
    have hQ0_Λ : closedCube 0 r ⊆ Λ := by
      rw [hΛ, hcube_eq]; exact AppA1Local261GProof.closedCube_mono 0 (by dsimp [N_split] at hn_sp; omega)
    let J_Λ (u w : Λ) : ℝ := coupling β u.1 w.1
    let g_Λ (u : Λ) : ℝ := boundaryField β Λ (fun _ => 1) u.1
    have hJ_Λ_nn : ∀ u w : Λ, 0 ≤ J_Λ u w := fun u w => by
      dsimp [J_Λ]; unfold coupling; split_ifs; exact hβ_nn; exact le_rfl
    have hg_Λ_nn : ∀ u : Λ, 0 ≤ g_Λ u := fun u => by
      dsimp [g_Λ]; unfold boundaryField
      exact mul_nonneg hβ_nn (Finset.sum_nonneg fun _ _ => zero_le_one)
    obtain ⟨_, htc_split, htc_cov⟩ := two_copy_pq_split_finite J_Λ hJ_Λ_nn g_Λ hg_Λ_nn
    let π_Λ (u : Λ) : ℝ := if u.1 ∈ closedCube 0 r then π u.1 else 0
    let V_Λ (u : Λ) : ℝ := if u.1 ∈ islandSites K₀ r L then V_isl u.1 else 0
    have hπ_Λ_nn : ∀ u : Λ, 0 ≤ π_Λ u := fun u => by
      dsimp [π_Λ]; split_ifs; exact hπ_nn u.1; exact le_rfl
    let Ω₂ := (Λ → Bool) × (Λ → Bool)
    let Y (x : Site) (ξ : Λ → Bool) : ℝ := spin (extend Λ ξ x)
    let D (p : Ω₂) (x : Site) : ℝ := (Y x p.1 - Y x p.2) / 2
    let dπ (p : Ω₂) : ℝ := ∑ u : Λ, π_Λ u * pqQ p.1 p.2 u
    let sV (p : Ω₂) : ℝ := ∑ w : Λ, V_Λ w * pqP p.1 p.2 w
    let Z (p : Ω₂) : ℝ := max (m / 2 - sV p) 0
    let B (a v : Site) : ℝ :=
      ∑ x ∈ closedCube 0 r, π x *
        gibbsCov J_Λ g_Λ (Y a) (fun ξ => Y x ξ * Y v ξ)
    have hY (x : Site) (hx : x ∈ Λ) :
        Y x = (fun ξ : Λ → Bool => spin (ξ ⟨x, hx⟩)) := by
      funext ξ
      simp [Y, extend, hx]
    have hD (x : Site) (hx : x ∈ Λ) (p : Ω₂) :
        D p x = pqQ p.1 p.2 ⟨x, hx⟩ := by
      simp only [D, hY x hx, pqQ]
    -- Transfer a restricted weight to a sum over sites, using total observables.
    have hrestrict (S : Finset Site) (hS : S ⊆ Λ) (c : Site → ℝ)
        (f : Λ → ℝ) (g : Site → ℝ) (he : ∀ u : Λ, f u = g u.1) :
        (∑ u : Λ, (if u.1 ∈ S then c u.1 else 0) * f u) =
          ∑ x ∈ S, c x * g x := by
      simp only [ite_mul, zero_mul]
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun (u : Λ) _ => u.1) ?_ ?_ ?_ ?_
      · intro u hu
        exact (Finset.mem_filter.mp hu).2
      · intro u _ v _ huv
        exact Subtype.ext huv
      · intro x hx
        exact ⟨⟨x, hS hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
      · intro u _
        exact congrArg (fun z : ℝ => c u.1 * z) (he u)
    have hlin : linearSpin π_Λ =
        (fun ξ : Λ → Bool => ∑ x ∈ closedCube 0 r, π x * Y x ξ) := by
      funext ξ
      exact hrestrict (closedCube 0 r) hQ0_Λ π
        (fun u => spin (ξ u)) (fun x => Y x ξ)
        (fun u => by simp only [hY u.1 u.2])
    have hπD (p : Ω₂) :
        dπ p = ∑ x ∈ closedCube 0 r, π x * D p x :=
      hrestrict (closedCube 0 r) hQ0_Λ π (pqQ p.1 p.2) (D p)
        (fun u => (hD u.1 u.2 p).symm)
    have hV_Λ_nn (w : Λ) : 0 ≤ V_Λ w := by
      dsimp only [V_Λ]
      split_ifs
      · exact hprop_L.2.2.2.2.2.2.1 w.1
      · exact le_rfl
    -- Independent copies as iterated normalized finite Gibbs means.
    have hiter (F : Ω₂ → ℝ) :
        twoCopyMean J_Λ g_Λ F =
          gibbsMean J_Λ g_Λ
            (fun ξ => gibbsMean J_Λ g_Λ (fun η => F (ξ, η))) := by
      unfold twoCopyMean gibbsMean
      rw [Fintype.sum_prod_type]
      simp only [← mul_div_assoc, ← Finset.sum_div, div_div, Finset.mul_sum, mul_assoc]
    have hper_a : ∀ (a : Site) (ha : a ∈ S_cov),
        (m / 2) * (∑ x ∈ closedCube 0 r, π x * plusBoxCov β Λ x a) ≤
        (∑ v ∈ islandSites K₀ r L, V_isl v *
          ∑ x ∈ closedCube 0 r, π x *
            (plusBoxExpect β Λ (fun τ => spin (τ a) * (spin (τ x) * spin (τ v))) -
              plusBoxExpect β Λ (fun τ => spin (τ a)) *
                plusBoxExpect β Λ (fun τ => spin (τ x) * spin (τ v)))) +
        2 * twoCopyMean J_Λ g_Λ
          (fun p => (∑ u : Λ, π_Λ u * pqQ p.1 p.2 u) * pqQ p.1 p.2 ⟨a, hScov_Λ ha⟩ *
            max (m / 2 - ∑ w : Λ, V_Λ w * pqP p.1 p.2 w) 0) := by
      intro a ha
      let a₀ : Λ := ⟨a, hScov_Λ ha⟩
      have hsp_a := htc_split π_Λ V_Λ a₀ m hπ_Λ_nn
      have hlin_π :
          gibbsCov J_Λ g_Λ (linearSpin π_Λ) (fun ξ => spin (ξ a₀)) =
            ∑ x ∈ closedCube 0 r, π x * plusBoxCov β Λ x a := by
        change gibbsCov J_Λ g_Λ (linearSpin π_Λ) (fun ξ => spin (ξ a₀)) =
          ∑ x ∈ closedCube 0 r, π x * gibbsCov J_Λ g_Λ (Y x) (Y a)
        rw [hlin, hY a (hScov_Λ ha)]
        unfold gibbsCov
        simp only [Finset.sum_mul, mul_assoc, gibbsMean_sum, gibbsMean_const_mul,
          mul_sub, Finset.sum_sub_distrib]
        rfl
      rw [hlin_π] at hsp_a
      refine hsp_a.trans (add_le_add ?_ le_rfl)
      have hVsum :
          (∑ w : Λ, V_Λ w * B a w.1) =
            ∑ v ∈ islandSites K₀ r L, V_isl v * B a v :=
        hrestrict (islandSites K₀ r L) hisl_Λ V_isl
          (fun w => B a w.1) (B a) (fun _ => rfl)
      change _ ≤ ∑ v ∈ islandSites K₀ r L, V_isl v * B a v
      rw [← hVsum]
      refine Finset.sum_le_sum fun w _ =>
        mul_le_mul_of_nonneg_left ?_ (hV_Λ_nn w)
      change 2 * twoCopyMean J_Λ g_Λ
        (fun p => dπ p * pqQ p.1 p.2 a₀ * pqP p.1 p.2 w) ≤ B a w.1
      let F (x : Site) (p : Ω₂) : ℝ :=
        D p x * pqQ p.1 p.2 a₀ * pqP p.1 p.2 w
      have hexp_tc :
          2 * twoCopyMean J_Λ g_Λ
            (fun p => dπ p * pqQ p.1 p.2 a₀ * pqP p.1 p.2 w) =
          ∑ x ∈ closedCube 0 r, π x * (2 * twoCopyMean J_Λ g_Λ (F x)) := by
        have hf (p : Ω₂) :
            dπ p * pqQ p.1 p.2 a₀ * pqP p.1 p.2 w =
              ∑ x ∈ closedCube 0 r, π x * F x p := by
          rw [hπD]
          simp only [Finset.sum_mul, mul_assoc, F]
        simp only [hf, hiter, gibbsMean_sum, gibbsMean_const_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => mul_left_comm _ _ _
      rw [hexp_tc]
      dsimp only [B]
      refine Finset.sum_le_sum fun x hx =>
        mul_le_mul_of_nonneg_left ?_ (hπ_nn x)
      let u : Λ := ⟨x, hQ0_Λ hx⟩
      simp only [F, hD x (hQ0_Λ hx), hY a (hScov_Λ ha), hY x (hQ0_Λ hx),
        hY w.1 w.2]
      exact (le_add_of_nonneg_right (htc_cov w a₀ u).1).trans_eq
        (htc_cov u a₀ w).2
    -- Express the three linear observables in terms of the two extended copies.
    let S (ξ : Λ → Bool) : ℝ := islandSpin K₀ r L (extend Λ ξ)
    let dCell (k : Site) (p : Ω₂) : ℝ := ∑ a ∈ unitCubeCell r k, D p a
    have hdπ (p : Ω₂) :
        dπ p = (X_π (extend Λ p.1) - X_π (extend Λ p.2)) / 2 := by
      rw [hπD]
      simp only [D, Y, X_π, ← mul_div_assoc, ← Finset.sum_div, mul_sub,
        Finset.sum_sub_distrib]
    have hdCell (k : Site) (p : Ω₂) :
        dCell k p = (X_cell k (extend Λ p.1) - X_cell k (extend Λ p.2)) / 2 := by
      simp only [dCell, D, Y, X_cell, one_mul, ← Finset.sum_div,
        Finset.sum_sub_distrib]
    have hsV (p : Ω₂) : sV p = (S p.1 + S p.2) / 2 := by
      calc
        sV p = ∑ v ∈ islandSites K₀ r L, V_isl v * ((Y v p.1 + Y v p.2) / 2) :=
          hrestrict (islandSites K₀ r L) hisl_Λ V_isl (pqP p.1 p.2)
            (fun v => (Y v p.1 + Y v p.2) / 2)
            (fun w => by simp only [pqP, hY w.1 w.2])
        _ = (S p.1 + S p.2) / 2 := by
          simp only [S, islandSpin, V_isl, Y, ← mul_div_assoc, ← Finset.sum_div,
            mul_add, Finset.sum_add_distrib]
    -- Fourth powers of half-differences and of the positive part.
    have heven4 : Even (4 : ℕ) := ⟨2, rfl⟩
    have hsub4 (x y : ℝ) : (x - y) ^ 4 ≤ 8 * (x ^ 4 + y ^ 4) := by
      have hxy := heven4.add_pow_le (a := x) (b := -y)
      rw [heven4.neg_pow y, show (2 : ℝ) ^ (4 - 1 : ℕ) = 8 by norm_num] at hxy
      simpa only [sub_eq_add_neg] using hxy
    have hhalf4 (x y : ℝ) :
        ((x - y) / 2) ^ 4 ≤ (x ^ 4 + y ^ 4) / 2 := by
      rw [div_pow]
      refine (div_le_div_of_nonneg_right (hsub4 x y)
        (by norm_num : (0 : ℝ) ≤ 2 ^ 4)).trans_eq ?_
      ring
    have hZ4 (p : Ω₂) :
        Z p ^ 4 ≤ 8 * (m ^ 4 + (S p.1 ^ 4 + S p.2 ^ 4) / 2) := by
      dsimp only [Z]
      rcases le_total (m / 2 - sV p) 0 with hp | hp
      · rw [max_eq_right hp, zero_pow (by decide : (4 : ℕ) ≠ 0)]
        positivity
      · rw [max_eq_left hp]
        refine (hsub4 (m / 2) (sV p)).trans
          (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num))
        · have hm : 0 < m := hm_pos
          exact pow_le_pow_left₀ (by positivity) (by linarith only [hm]) 4
        · rw [hsV]
          simpa only [sub_neg_eq_add, heven4.neg_pow] using hhalf4 (S p.1) (-S p.2)
    -- The positive part vanishes unless at least one copy has low island spin.
    let Ibad (p : Ω₂) : ℝ := if sV p ≤ m / 2 then 1 else 0
    have hZI (p : Ω₂) : Z p * Ibad p = Z p := by
      dsimp only [Z, Ibad]
      split_ifs with hp
      · exact mul_one _
      · rw [max_eq_right (sub_nonpos.mpr (lt_of_not_ge hp).le), zero_mul]
    have hI4 (p : Ω₂) :
        Ibad p ^ 4 ≤ ind_SL (extend Λ p.1) + ind_SL (extend Λ p.2) := by
      dsimp only [Ibad, ind_SL]
      rw [hsV]
      dsimp only [S]
      split_ifs <;> norm_num
      all_goals
        rename_i h₁ h₂ h₃
        linarith only [h₁, h₂, h₃]
    -- Average the normalized fourth-moment bounds of the two copies.
    let C4 : ℝ := (N₁ * N₂ * N₃ * N₄) * (1 / 4 : ℝ)
    let R (k : Site) (ξ : Λ → Bool) : ℝ :=
      X_π (extend Λ ξ) ^ 4 / N₁ ^ 4 +
      X_cell k (extend Λ ξ) ^ 4 / N₂ ^ 4 +
      8 * (m ^ 4 + S ξ ^ 4) / N₃ ^ 4 +
      2 * ind_SL (extend Λ ξ) / N₄ ^ 4
    have hC4 : 0 ≤ C4 := by dsimp only [C4]; positivity
    have htail_pt (k : Site) (p : Ω₂) :
        dπ p * dCell k p * Z p ≤ C4 * ((R k p.1 + R k p.2) / 2) := by
      have h1 : dπ p ^ 4 ≤
          (X_π (extend Λ p.1) ^ 4 + X_π (extend Λ p.2) ^ 4) / 2 := by
        rw [hdπ]
        exact hhalf4 _ _
      have h2 : dCell k p ^ 4 ≤
          (X_cell k (extend Λ p.1) ^ 4 + X_cell k (extend Λ p.2) ^ 4) / 2 := by
        rw [hdCell]
        exact hhalf4 _ _
      rw [← hZI p, ← mul_assoc]
      refine (le_abs_self _).trans
        ((abs_mul_four_le_normalized hN₁_pos hN₂_pos hN₃_pos hN₄_pos
          (dπ p) (dCell k p) (Z p) (Ibad p)).trans ?_)
      refine mul_le_mul_of_nonneg_left ?_ hC4
      refine (add_le_add
        (add_le_add
          (add_le_add
            (div_le_div_of_nonneg_right h1 (pow_nonneg hN₁_pos.le 4))
            (div_le_div_of_nonneg_right h2 (pow_nonneg hN₂_pos.le 4)))
          (div_le_div_of_nonneg_right (hZ4 p) (pow_nonneg hN₃_pos.le 4)))
        (div_le_div_of_nonneg_right (hI4 p) (pow_nonneg hN₄_pos.le 4))).trans_eq ?_
      dsimp only [R]
      ring
    have hmean_add (f g : (Λ → Bool) → ℝ) :
        gibbsMean J_Λ g_Λ (fun ξ => f ξ + g ξ) =
          gibbsMean J_Λ g_Λ f + gibbsMean J_Λ g_Λ g := by
      unfold gibbsMean
      simp only [mul_add, Finset.sum_add_distrib, add_div]
    have hmean_div (f : (Λ → Bool) → ℝ) (c : ℝ) :
        gibbsMean J_Λ g_Λ (fun ξ => f ξ / c) =
          gibbsMean J_Λ g_Λ f / c := by
      simp only [div_eq_inv_mul, gibbsMean_const_mul]
    have havg (f : (Λ → Bool) → ℝ) :
        twoCopyMean J_Λ g_Λ (fun p => C4 * ((f p.1 + f p.2) / 2)) =
          C4 * gibbsMean J_Λ g_Λ f := by
      rw [hiter]
      simp only [gibbsMean_const_mul, hmean_div, hmean_add, gibbsMean_const]
      ring
    have hR (k : Site) :
        2 * twoCopyMean J_Λ g_Λ (fun p => C4 * ((R k p.1 + R k p.2) / 2)) =
          tail_n n k := by
      rw [havg (R k)]
      simp only [R, hmean_add, hmean_div, gibbsMean_const_mul, gibbsMean_const]
      dsimp only [C4, tail_n]
      rw [← mul_assoc (2 : ℝ), ← mul_assoc (2 : ℝ)] <;> rfl
    -- Sum the signed differences within each cell before estimating the tail.
    let tail (a : Site) : ℝ :=
      2 * twoCopyMean J_Λ g_Λ (fun p => dπ p * D p a * Z p)
    have hcell (k : Site) :
        (∑ a ∈ unitCubeCell r k, tail a) ≤ tail_n n k := by
      have hgroup :
          (∑ a ∈ unitCubeCell r k, tail a) =
            2 * twoCopyMean J_Λ g_Λ (fun p => dπ p * dCell k p * Z p) := by
        have hsum (p : Ω₂) :
            dπ p * dCell k p * Z p =
              ∑ a ∈ unitCubeCell r k, dπ p * D p a * Z p := by
          dsimp only [dCell]
          rw [Finset.mul_sum, Finset.sum_mul]
        dsimp only [tail]
        rw [← Finset.mul_sum]
        simp only [hsum, hiter, gibbsMean_sum]
      rw [hgroup, ← hR k]
      refine mul_le_mul_of_nonneg_left ?_ zero_le_two
      rw [hiter, hiter]
      exact gibbsMean_mono J_Λ g_Λ fun ξ =>
        gibbsMean_mono J_Λ g_Λ fun η => htail_pt k (ξ, η)
    have htail_sum :
        (∑ a ∈ S_cov, tail a) ≤ ∑ k ∈ cube M_cov, tail_n n k := by
      have hpw : Set.PairwiseDisjoint (cube M_cov : Set Site) (unitCubeCell r) :=
        fun i _ j _ hij => huc_disj i j hij
      dsimp only [S_cov]
      rw [Finset.sum_biUnion hpw]
      exact Finset.sum_le_sum fun k _ => hcell k
    -- This is the eventual finite-box inequality required by the limit step.
    change (m / 2) * (∑ a ∈ S_cov, ∑ x ∈ closedCube 0 r, π x * plusBoxCov β Λ x a) ≤
      (∑ a ∈ S_cov, ∑ v ∈ islandSites K₀ r L, V_isl v * B a v) +
        ∑ k ∈ cube M_cov, tail_n n k
    rw [Finset.mul_sum]
    refine le_trans ?_ (add_le_add le_rfl htail_sum)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a ha => ?_
    simp only [tail, hD a (hScov_Λ ha)]
    exact hper_a a ha
  classical
  have hbounds := hH_ge
  simp only [H₀, max_le_iff] at hbounds
  obtain ⟨⟨_, hH_join, hH_comb⟩, _, hH_fl, hH_tail⟩ := hbounds
  have hm : 0 < m := hm_pos
  have hCtp_pos : 0 < C_tp := lt_of_lt_of_le zero_lt_one hC_tp
  have hL1 : 1 ≤ L := one_le_pow₀ hH_ge1
  have hL2 : 2 ≤ L := by
    calc
      2 ≤ H := hH_ge2
      _ ≤ H * H := le_mul_of_one_le_right hH_pos.le hH_ge1
      _ = L := (sq H).symm
  have hL10 : L ≤ H ^ (10 : ℝ) := by
    calc
      L = H ^ (2 : ℝ) := (Real.rpow_two H).symm
      _ ≤ H ^ (10 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hH_ge1 (by norm_num)
  have hH10 : 2 ≤ H ^ (10 : ℝ) := hL2.trans hL10
  have hR4 : 4 * r ≤ R_chi := by
    refine Nat.le_floor ?_
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hH10 hr_pos.le]
  have hRchi_le : (R_chi : ℝ) ≤ 2 * H ^ (10 : ℝ) * (r : ℝ) :=
    Nat.floor_le (by positivity)
  have hcube_eq (j : ℕ) : cube j = closedCube 0 j := by
    unfold cube closedCube
    simp
  have hzero (x : Site) : supDist x 0 = supNorm x := by
    simp [supDist]
  have hmem0 (x : Site) (j : ℕ) :
      x ∈ closedCube 0 j ↔ supNorm x ≤ j := by
    rw [mem_closedCube_iff_supDist, hzero]
  have hnorm_add (x y : Site) :
      supNorm (x + y) ≤ supNorm x + supNorm y := by
    simpa [supDist] using supDist_triangle (x + y) y 0
  have hH_nn (a x y : Site) : 0 ≤ H_cov β a x y :=
    (hhilb_β a x y y).1
  let Z : ℝ := (r : ℝ) ^ 3 * A * m
  let C_near : ℝ := 2 * 29 ^ 3 * (1 + 2 * C_tp)
  let C_err : ℝ := 1331 * 27 * (1 + 2 * C_tp)
  let C_step : ℝ := C_near + C_join + C_err
  have hZ : 0 < Z := by dsimp only [Z]; positivity
  have hCn : 0 < C_near := by dsimp only [C_near]; positivity
  have hCe : 0 < C_err := by dsimp only [C_err]; positivity
  have hCs : 0 < C_step := by dsimp only [C_step]; positivity

  -- Both the original cover and the enlarged translated cover have
  -- at most 1331 H^30 cells.
  have hcount (R : ℕ) (hR : R ≤ 3 * R_chi) :
      ((cube (R / (2 * r + 1) + 1)).card : ℝ) ≤
        1331 * H ^ (30 : ℝ) := by
    let j : ℕ := R / (2 * r + 1)
    have hj : j * (2 * r + 1) ≤ R := Nat.div_mul_le_self _ _
    have hj' : (j : ℝ) * (2 * (r : ℝ) + 1) ≤ (R : ℝ) := by
      exact_mod_cast hj
    have hR' : (R : ℝ) ≤ 3 * (R_chi : ℝ) := by
      exact_mod_cast hR
    have hj_le : (j : ℝ) ≤ 3 * H ^ (10 : ℝ) := by
      apply le_of_mul_le_mul_right _ (show 0 < 2 * (r : ℝ) + 1 by positivity)
      linarith only [hj', hR', hRchi_le, hH10]
    change ((cube (j + 1)).card : ℝ) ≤ _
    rw [hcube_eq, card_closedCube_eq]
    push_cast
    calc
      (2 * ((j : ℝ) + 1) + 1) ^ 3
          ≤ (11 * H ^ (10 : ℝ)) ^ 3 :=
        pow_le_pow_left₀ (by positivity) (by linarith only [hj_le, hH10]) 3
      _ = 1331 * H ^ (30 : ℝ) := by
        rw [Real.rpow_ofNat H 10, Real.rpow_ofNat H 30]
        ring
  have hdecay (p : ℝ) (hp : p ≤ -30) :
      H ^ (30 : ℝ) * H ^ p ≤ 1 := by
    rw [← Real.rpow_add hH_pos]
    exact (Real.rpow_le_rpow_of_exponent_le hH_ge1
      (show (30 : ℝ) + p ≤ 0 by linarith only [hp])).trans_eq
        (Real.rpow_zero H)

  -- The normalized fourth-moment error is C_tail_0 Z H^(-50) per cell.
  have htail :
      ((cube M_cov).card : ℝ) * (2 * (N₁ * N₂ * N₃ * N₄)) ≤ Z := by
    let D : ℝ :=
      (48 * Real.exp (1 / 2 : ℝ) * (1 + C_D_1) ^ 2) *
      (48 * Real.exp (1 / 2 : ℝ) * (729 * (1 + C_D_1)) ^ 2) *
      (8 * (1 + 48 * Real.exp (1 / 2 : ℝ) * (1 + C_D_V) ^ 2)) * 2
    have hD : 0 < D := by dsimp only [D]; positivity
    have hCt : C_tail_0 = 2 * D ^ (1 / 4 : ℝ) := rfl
    have hCt_pos : 0 < C_tail_0 := by rw [hCt]; positivity
    have h50 : (H ^ (-(50 : ℝ))) ^ 4 = H ^ (-(200 : ℝ)) := by
      rw [← Real.rpow_mul_natCast hH_pos.le,
        show (-(50 : ℝ)) * ((4 : ℕ) : ℝ) = -(200 : ℝ) by norm_num]
    have hprod :
        2 * (N₁ * N₂ * N₃ * N₄) =
          C_tail_0 * Z * H ^ (-(50 : ℝ)) := by
      refine (pow_left_inj₀ (by positivity) (by positivity)
        (show (4 : ℕ) ≠ 0 by decide)).mp ?_
      rw [hCt]
      simp only [N₁, N₂, N₃, N₄, mul_pow, hNi_pow4 hM₁_pos,
        hNi_pow4 hM₂_pos, hNi_pow4 hM₃_pos, hNi_pow4 hM₄_pos,
        hNi_pow4 hD, h50]
      dsimp only [M₁, M₂, M₃, M₄, D, Z]
      ring
    have hcard : ((cube M_cov).card : ℝ) ≤ 1331 * H ^ (30 : ℝ) :=
      hcount R_chi (by omega)
    have hCt_le : 1331 * C_tail_0 ≤ H := by
      linarith only [hH_tail]
    rw [hprod]
    calc
      _ ≤ (1331 * H ^ (30 : ℝ)) * (C_tail_0 * Z * H ^ (-(50 : ℝ))) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (1331 * C_tail_0) * (H ^ (30 : ℝ) * H ^ (-(50 : ℝ)) * Z) := by
        ring
      _ ≤ H * (H ^ (30 : ℝ) * H ^ (-(50 : ℝ)) * Z) :=
        mul_le_mul_of_nonneg_right hCt_le (by positivity)
      _ = (H ^ (30 : ℝ) * H ^ ((1 : ℝ) + -(50 : ℝ))) * Z := by
        rw [Real.rpow_add hH_pos, Real.rpow_one]
        ring
      _ ≤ Z := mul_le_of_le_one_left hZ.le (hdecay _ (by norm_num))

  -- Geometry of S_cov and the cover after translating a path step.
  have hScov_norm (a : Site) (ha : a ∈ S_cov) :
      supNorm a ≤ 2 * R_chi := by
    obtain ⟨k, hk, hak⟩ := Finset.mem_biUnion.mp ha
    have hk0 : k ∈ closedCube 0 M_cov := by
      rw [← hcube_eq]
      exact hk
    have hk' := (hmem0 k M_cov).mp hk0
    have hcenter :
        supNorm (unitCubeCenter r k) ≤ (2 * r + 1) * M_cov := by
      unfold supNorm
      refine Finset.sup_le fun i _ => ?_
      have hki : (k i).natAbs ≤ M_cov :=
        (Finset.le_sup (f := fun j : Fin 3 => (k j).natAbs)
          (Finset.mem_univ i)).trans hk'
      have heq : unitCubeCenter r k i =
          ((2 * r + 1 : ℕ) : ℤ) * k i := by
        simp [unitCubeCenter]
      rw [heq, Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul_left _ hki
    have hM : (2 * r + 1) * M_cov ≤ R_chi + (2 * r + 1) := by
      rw [Nat.mul_comm (2 * r + 1) M_cov]
      dsimp only [M_cov]
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add (Nat.div_mul_le_self _ _) le_rfl
    have had := (mem_closedCube_iff_supDist (unitCubeCenter r k) a r).mp hak
    have ht := supDist_triangle a (unitCubeCenter r k) 0
    simp only [hzero] at ht
    have hc := hcenter.trans hM
    omega
  let B_near := closedCube 0 (14 * r)
  let M_far : ℕ := 3 * R_chi / (2 * r + 1) + 1
  let I_far : Finset Site := (cube M_far).filter fun k =>
    Disjoint (unitCubeCell r k) (closedCube 0 (10 * r))
  let S_far : Finset Site := I_far.biUnion (unitCubeCell r)
  have hfar_disj : Set.PairwiseDisjoint (↑I_far) (unitCubeCell r) :=
    fun k _ l _ hkl => huc_disj k l hkl
  have hfar_card : (I_far.card : ℝ) ≤ 1331 * H ^ (30 : ℝ) := by
    have hsub : I_far ⊆ cube M_far := Finset.filter_subset _ _
    have hle : (I_far.card : ℝ) ≤ ((cube M_far).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub)
    exact hle.trans (hcount (3 * R_chi) le_rfl)
  have hcover (a : Site) (ha : supNorm a ≤ 3 * R_chi) :
      a ∈ B_near ∪ S_far := by
    have ha' : a ∈ (cube M_far).biUnion (unitCubeCell r) :=
      (unitCubeCell_partition r (3 * R_chi)).2.2
        ((hmem0 a (3 * R_chi)).mpr ha)
    obtain ⟨k, hk, hak⟩ := Finset.mem_biUnion.mp ha'
    by_cases hdj : Disjoint (unitCubeCell r k) (closedCube 0 (10 * r))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
        ⟨k, Finset.mem_filter.mpr ⟨hk, hdj⟩, hak⟩))
    · obtain ⟨b, hbk, hb⟩ := Finset.not_disjoint_iff.mp hdj
      have ha_d := (mem_closedCube_iff_supDist (unitCubeCenter r k) a r).mp hak
      have hb_d := (mem_closedCube_iff_supDist (unitCubeCenter r k) b r).mp hbk
      have hb0 := (mem_closedCube_iff_supDist 0 b (10 * r)).mp hb
      have ht := supDist_triangle a (unitCubeCenter r k) b
      rw [supDist_symm (unitCubeCenter r k) b] at ht
      refine Finset.mem_union.mpr (Or.inl ?_)
      exact (mem_closedCube_iff_supDist 0 a (14 * r)).mpr
        ((supDist_triangle a b 0).trans (by omega))

  -- Density-one versions of the estimates needed for the unit-cube join.
  have hfc_one (S : Finset Site) (w : Site → ℝ)
      (hw : ∀ y, 0 ≤ w y) (hs : ∑ y ∈ S, w y = 1)
      (hd : ∀ y ∈ S, w y ≤ 1 / (r : ℝ) ^ 3) :
      ∑ x ∈ S, ∑ y ∈ S, w x * w y * truncPair β x y ≤ C_D_1 * A := by
    have ht := (hfc1_β r 1 S w hr1 hr_le_N le_rfl hw hs
      (by simpa only [one_mul] using hd)).2
    simpa only [div_one] using ht
  have htp_one (S : Finset Site) (w : Site → ℝ)
      (hw : ∀ y, 0 ≤ w y) (hs : ∑ y ∈ S, w y = 1)
      (hd : ∀ y ∈ S, w y ≤ 1 / (r : ℝ) ^ 3) (x : Site) :
      ∑ y ∈ S, w y * truncPair β x y ≤ C_tp * 2 * A := by
    simpa only [one_add_one_eq_two] using
      htp_β r S w 1 hr1 hr_le_N zero_le_one hw hs hd x
  have hunif_nn (S : Finset Site) (x : Site) : 0 ≤ uniformWeight S x := by
    unfold uniformWeight
    split
    · exact inv_nonneg.mpr (Nat.cast_nonneg _)
    · exact le_rfl
  have hunif_sum (S : Finset Site) (hS : 0 < (S.card : ℝ)) :
      ∑ x ∈ S, uniformWeight S x = 1 := by
    calc
      _ = ∑ _x ∈ S, (S.card : ℝ)⁻¹ :=
        Finset.sum_congr rfl fun x hx => by simp only [uniformWeight, if_pos hx]
      _ = 1 := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hS.ne']

  -- The nearby sites are contained in Q_{14r}. The bound is uniform
  -- in both endpoints of the translated short step.
  have hBcard : (r : ℝ) ^ 3 ≤ (B_near.card : ℝ) ∧
      (B_near.card : ℝ) ≤ (29 * (r : ℝ)) ^ 3 := by
    dsimp only [B_near]
    rw [card_closedCube_eq]
    push_cast
    have hr' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
    exact ⟨pow_le_pow_left₀ hr_pos.le (by linarith only [hr']) 3,
      pow_le_pow_left₀ (by positivity) (by linarith only [hr']) 3⟩
  have hBpos : 0 < (B_near.card : ℝ) :=
    lt_of_lt_of_le (pow_pos hr_pos 3) hBcard.1
  have hBdens : ∀ a ∈ B_near,
      uniformWeight B_near a ≤ 1 / (r : ℝ) ^ 3 := by
    intro a ha
    unfold uniformWeight
    rw [if_pos ha, one_div]
    exact inv_anti₀ (pow_pos hr_pos 3) hBcard.1
  have hpair_near (x : Site) :
      ∑ a ∈ B_near, plusPair β a x ≤
        29 ^ 3 * (1 + 2 * C_tp) * (r : ℝ) ^ 3 * A := by
    have htp := htp_one B_near (uniformWeight B_near) (hunif_nn B_near)
      (hunif_sum B_near hBpos) hBdens x
    have hm2A : m ^ 2 ≤ A := by
      rw [hm_sq]
      exact div_le_self hA_pos.le hH_ge1
    have heq : (∑ a ∈ B_near, plusPair β a x) =
        (B_near.card : ℝ) *
          (m ^ 2 + ∑ a ∈ B_near, uniformWeight B_near a * truncPair β x a) := by
      have hconst : (B_near.card : ℝ) * m ^ 2 = ∑ _a ∈ B_near, m ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
      rw [mul_add, hconst, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a ha => ?_
      have hcomm : plusPair β a x = plusPair β x a := by
        unfold plusPair
        exact congrArg (plusExpect β) (funext fun σ => mul_comm _ _)
      unfold uniformWeight
      rw [if_pos ha, ← mul_assoc, mul_inv_cancel₀ hBpos.ne', one_mul, hcomm]
      change plusPair β x a = m ^ 2 + (plusPair β x a - m ^ 2)
      ring
    rw [heq]
    calc
      _ ≤ (B_near.card : ℝ) * (A + C_tp * 2 * A) :=
        mul_le_mul_of_nonneg_left (add_le_add hm2A htp) hBpos.le
      _ ≤ (29 * (r : ℝ)) ^ 3 * (A + C_tp * 2 * A) :=
        mul_le_mul_of_nonneg_right hBcard.2 (by positivity)
      _ = _ := by ring
  have hnear (x y : Site) :
      ∑ a ∈ B_near, H_cov β a x y ≤ C_near * Z := by
    calc
      _ ≤ ∑ a ∈ B_near, (plusPair β a x + plusPair β a y) * m :=
        Finset.sum_le_sum fun a _ => hH_pair h.appA1.exists_rc_model a x y
      _ ≤ C_near * Z := by
        rw [← Finset.sum_mul, Finset.sum_add_distrib]
        refine (mul_le_mul_of_nonneg_right
          (add_le_add (hpair_near x) (hpair_near y)) hm.le).trans_eq ?_
        dsimp only [C_near, Z]
        ring

  -- Translate the first endpoint p to x and the second endpoint q to y.
  have hmove (p q x y : Site) (hp : supNorm p ≤ R_10)
      (hx : supNorm x ≤ r) (hy : x + (q - p) = y) :
      ∑ a ∈ S_cov, H_cov β a p q ≤
        C_near * Z + ∑ a ∈ S_far, H_cov β a x y := by
    let z : Site := x - p
    have hz : supNorm z ≤ R_chi := by
      change supDist x p ≤ R_chi
      refine (supDist_triangle x 0 p).trans ?_
      rw [supDist_symm 0 p]
      simp only [hzero]
      omega
    have hpz : p + z = x := by dsimp only [z]; abel
    have hqz : q + z = y := by rw [← hy]; dsimp only [z]; abel
    have hinj : Set.InjOn (fun a : Site => a + z) (↑S_cov : Set Site) := by
      intro a _ b _ hab
      exact add_right_cancel hab
    have hsub : S_cov.image (fun a => a + z) ⊆ B_near ∪ S_far := by
      refine Finset.image_subset_iff.mpr fun a ha => hcover (a + z) ?_
      have ha' := hScov_norm a ha
      exact (hnorm_add a z).trans (by omega)
    calc
      _ = ∑ a ∈ S_cov.image (fun a => a + z), H_cov β a x y := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun a _ => ?_
        simpa only [hpz, hqz] using (hH_tr a p q z).symm
      _ ≤ ∑ a ∈ B_near ∪ S_far, H_cov β a x y :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun a _ _ => hH_nn a x y
      _ ≤ (∑ a ∈ B_near, H_cov β a x y) +
            ∑ a ∈ S_far, H_cov β a x y := by
        rw [← Finset.sum_union_inter]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun a _ => hH_nn a x y)
      _ ≤ _ := add_le_add (hnear x y) le_rfl

  -- Sum the bond term over the disjoint far cells before using the
  -- derivative bound. The joining error is summable over these cells.
  let edgeCov (a : Site) : ℝ :=
    ProbabilityTheory.covariance (fun σ : Site → Bool => spin (σ a))
      (edgeSpin (0, 0)) (plusState β : Measure (Site → Bool))
  let err_cell : ℝ :=
    H ^ (-(40 : ℝ)) * (27 * (1 + 2 * C_tp) * (r : ℝ) ^ 3 * A * m)
  have hbond_far :
      ∑ a ∈ S_far, edgeCov a ≤ (r : ℝ) ^ 3 * d * m * H :=
    ((hbond_β hβJ).2 (0, 0) S_far).trans hderiv_ub
  have hbond_main :
      C_join * (A / d) * (∑ a ∈ S_far, edgeCov a) ≤ C_join * (H * Z) := by
    refine (mul_le_mul_of_nonneg_left hbond_far
      (show 0 ≤ C_join * (A / d) by positivity)).trans_eq ?_
    dsimp only [Z]
    field_simp [hd_pos.ne'] <;> ring
  have herr_far : (I_far.card : ℝ) * err_cell ≤ C_err * Z := by
    have herr_nn : 0 ≤ err_cell := by dsimp only [err_cell]; positivity
    calc
      _ ≤ (1331 * H ^ (30 : ℝ)) * err_cell :=
        mul_le_mul_of_nonneg_right hfar_card herr_nn
      _ = (H ^ (30 : ℝ) * H ^ (-(40 : ℝ))) * (C_err * Z) := by
        dsimp only [err_cell, C_err, Z]
        ring
      _ ≤ C_err * Z :=
        mul_le_of_le_one_left (mul_nonneg hCe.le hZ.le) (hdecay _ (by norm_num))
  have hadj : Adjacent 0 (Pi.single 0 1) := by
    unfold Adjacent
    rw [Finset.sum_eq_single 0 (fun j _ hj => by simp [hj])
      (fun h0 => absurd (Finset.mem_univ _) h0)]
    simp

  -- Couple a uniform endpoint u in Q_w with u + (q - p).
  let U := closedCube 0 w_cell
  let R_100 : ℕ := ⌊100 * ϱ * (r : ℝ)⌋₊
  let Q := closedCube 0 R_100
  have h2w : 2 * w_cell ≤ R_100 := by
    refine Nat.le_floor ?_
    push_cast
    linarith only [hw_cell_ub, mul_pos hϱ_pos hr_pos]
  have hUQ : U ⊆ Q :=
    AppA1Local261GProof.closedCube_mono 0 (by omega)
  have hUcard : (ϱ * (r : ℝ)) ^ 3 ≤ (U.card : ℝ) := by
    dsimp only [U]
    rw [card_closedCube_eq]
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith only [hw_cell_lb]) 3
  have hUpos : 0 < (U.card : ℝ) :=
    lt_of_lt_of_le (pow_pos (mul_pos hϱ_pos hr_pos) 3) hUcard
  have hUdensity (x : Site) :
      uniformWeight U x ≤ 64 / (ϱ * (r : ℝ)) ^ 3 := by
    unfold uniformWeight
    split_ifs
    · rw [← one_div]
      exact (one_div_le_one_div_of_le (by positivity) hUcard).trans
        (div_le_div_of_nonneg_right (by norm_num) (by positivity))
    · positivity

  have hstep (p q : Site) (hp : supNorm p ≤ R_10)
      (hpq : supDist p q ≤ w_cell) :
      ∑ a ∈ S_cov, H_cov β a p q ≤ C_step * (H * Z) := by
    let b : Site := q - p
    have hb : supNorm b ≤ w_cell := by
      change supDist q p ≤ w_cell
      rw [supDist_symm]
      exact hpq
    have hUb (x : Site) (hx : x ∈ U) : x + b ∈ Q := by
      have hx' := (hmem0 x w_cell).mp hx
      exact (hmem0 (x + b) R_100).mpr ((hnorm_add x b).trans (by omega))
    let η (x y : Site) : ℝ := if x + b = y then uniformWeight U x else 0
    have hη_nn (x y : Site) : 0 ≤ η x y := by
      dsimp only [η]
      split_ifs
      · exact hunif_nn U x
      · exact le_rfl
    have hη_rel (x y : Site) (hne : η x y ≠ 0) : x ∈ U ∧ x + b = y := by
      by_cases he : x + b = y
      · refine ⟨?_, he⟩
        by_contra hx
        exact hne (by simp [η, he, uniformWeight, hx])
      · exact (hne (by simp [η, he])).elim
    have hη_supp (x y : Site) (hne : η x y ≠ 0) : x ∈ Q ∧ y ∈ Q := by
      obtain ⟨hx, he⟩ := hη_rel x y hne
      refine ⟨hUQ hx, ?_⟩
      rw [← he]
      exact hUb x hx
    have hrow (x : Site) : (∑ y ∈ Q, η x y) = uniformWeight U x := by
      dsimp only [η]
      rw [Finset.sum_ite_eq Q (x + b) (fun _ => uniformWeight U x)]
      by_cases hx : x ∈ U
      · exact if_pos (hUb x hx)
      · simp [uniformWeight, hx]
    have hη_sum : ∑ x ∈ Q, ∑ y ∈ Q, η x y = 1 := by
      simp_rw [hrow]
      exact (Finset.sum_subset (f := uniformWeight U) hUQ
        (fun x _ hx => by simp [uniformWeight, hx])).symm.trans (hunif_sum U hUpos)
    have hη₁ (x : Site) (_hx : x ∈ Q) :
        (∑ y ∈ Q, η x y) ≤ 64 / (ϱ * (r : ℝ)) ^ 3 :=
      (hrow x).trans_le (hUdensity x)
    have hη₂ (y : Site) (_hy : y ∈ Q) :
        (∑ x ∈ Q, η x y) ≤ 64 / (ϱ * (r : ℝ)) ^ 3 := by
      have he (x : Site) :
          η x y = if x = y - b then uniformWeight U x else 0 := by
        simp only [η, eq_sub_iff_add_eq]
      simp_rw [he]
      rw [Finset.sum_ite_eq']
      split_ifs
      · exact hUdensity _
      · positivity
    let F (a : Site) : ℝ :=
      ∑ x ∈ Q, ∑ y ∈ Q, η x y * H_cov β a x y

    -- Apply Part (1) of the join at the origin to each far cell.
    have hcell (k : Site) (hk : k ∈ I_far) :
        (∑ a ∈ unitCubeCell r k, F a) ≤
          C_join * (A / d) * (∑ a ∈ unitCubeCell r k, edgeCov a) + err_cell := by
      have hdj : Disjoint (unitCubeCell r k) (closedCube 0 (10 * r)) :=
        (Finset.mem_filter.mp hk).2
      refine prop_A_9_unitCube_plusState hβ_nn hr1 hK₀_join
        hC_join hCD1 hC_tp hplus_β htrans_state hT_nn hm_pos hA_pos hd_pos
        hfc_one htp_one H rfl hH_ge2 hH_fl ?_
        η hη_nn hη_supp hη_sum hη₁ hη₂ (unitCubeCenter r k) hdj
      intro V _ _ G ι vz vz' hhom hι0 hι1
      exact fun η' hn hs ht h₁ h₂ =>
        (hjoin_β_all G ι 0 (Pi.single 0 1) vz vz' r H
          hH_join hHC5 hr_c₀_join hadj hhom hι0 hι1
          η' hn hs ht h₁ h₂).1
    have hfar :
        (∑ a ∈ S_far, F a) ≤ C_join * (H * Z) + C_err * Z := by
      have hsum := Finset.sum_le_sum hcell
      rw [Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul] at hsum
      refine le_trans ?_ (add_le_add hbond_main herr_far)
      dsimp only [S_far]
      rw [Finset.sum_biUnion hfar_disj, Finset.sum_biUnion hfar_disj]
      exact hsum

    -- Average the translated inequality over the coupling η.
    have hmean (c : ℝ) : (∑ x ∈ Q, ∑ y ∈ Q, η x y * c) = c := by
      simp_rw [← Finset.sum_mul]
      rw [hη_sum, one_mul]
    have havg :
        ∑ a ∈ S_cov, H_cov β a p q ≤
          C_near * Z + ∑ a ∈ S_far, F a := by
      calc
        _ = ∑ x ∈ Q, ∑ y ∈ Q, η x y *
              (∑ a ∈ S_cov, H_cov β a p q) := (hmean _).symm
        _ ≤ ∑ x ∈ Q, ∑ y ∈ Q, η x y *
              (C_near * Z + ∑ a ∈ S_far, H_cov β a x y) := by
          refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
          by_cases hxy : η x y = 0
          · rw [hxy, zero_mul, zero_mul]
          · obtain ⟨hx, he⟩ := hη_rel x y hxy
            have hx' : supNorm x ≤ r :=
              ((hmem0 x w_cell).mp hx).trans hw_le_r
            exact mul_le_mul_of_nonneg_left (hmove p q x y hp hx' he) (hη_nn x y)
        _ = C_near * Z + ∑ a ∈ S_far, F a := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          rw [hmean (C_near * Z)]
          refine congrArg (fun c : ℝ => C_near * Z + c) ?_
          simp_rw [Finset.mul_sum]
          exact Finset.sum_comm_cycle
    have hZ_H : Z ≤ H * Z := le_mul_of_one_le_left hZ.le hH_ge1
    calc
      _ ≤ C_near * Z + ∑ a ∈ S_far, F a := havg
      _ ≤ C_near * (H * Z) + (C_join * (H * Z) + C_err * Z) :=
        add_le_add (mul_le_mul_of_nonneg_left hZ_H hCn.le) hfar
      _ ≤ C_near * (H * Z) + (C_join * (H * Z) + C_err * (H * Z)) :=
        add_le_add le_rfl (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hZ_H hCe.le))
      _ = C_step * (H * Z) := by
        dsimp only [C_step]
        ring

  -- A common path length works for every x in Q_r and every island site v.
  let n : ℕ := ⌈4 * L / ϱ⌉₊
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hϱL : ϱ ≤ L := by linarith only [h100ϱ_le1, hL1]
  have hnlo : 4 * L ≤ (n : ℝ) * ϱ :=
    (div_le_iff₀ hϱ_pos).mp (Nat.le_ceil _)
  have hn1 : 1 ≤ n := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by
      apply le_of_mul_le_mul_right _ hϱ_pos
      linarith only [hnlo, hϱL, hL1]
    exact_mod_cast h1
  have hnle : (n : ℝ) ≤ 5 * L / ϱ := by
    have hc : (n : ℝ) < 4 * L / ϱ + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    refine hc.le.trans ((le_div_iff₀ hϱ_pos).mpr ?_)
    rw [add_mul, div_mul_cancel₀ _ hϱ_pos.ne', one_mul]
    linarith only [hϱL]
  have hnreach : 2 * ⌊L * (r : ℝ)⌋₊ ≤ n * w_cell := by
    have hfl : (⌊L * (r : ℝ)⌋₊ : ℝ) ≤ L * (r : ℝ) :=
      Nat.floor_le (by positivity)
    have h₁ := mul_le_mul_of_nonneg_right hnlo hr_pos.le
    have h₂ := mul_le_mul_of_nonneg_left hw_cell_lb
      (show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg _)
    apply (Nat.cast_le (α := ℝ)).mp
    push_cast
    linarith only [hfl, h₁, h₂]
  have hr_L : r ≤ ⌊L * (r : ℝ)⌋₊ :=
    Nat.le_floor (le_mul_of_one_le_left hr_pos.le hL1)
  have hL_R10 : ⌊L * (r : ℝ)⌋₊ ≤ R_10 :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right hL10 hr_pos.le)
  have hisl_sub : islandSites K₀ r L ⊆ cube ⌊L * (r : ℝ)⌋₊ :=
    hprop_L.2.2.2.2.2.1

  -- Hilbert telescoping costs one factor n, and summing the n short
  -- steps costs the second factor n.
  have hpath (x v : Site) (hx : x ∈ closedCube 0 r)
      (hv : v ∈ islandSites K₀ r L) :
      ∑ a ∈ S_cov, H_cov β a x v ≤
        (n : ℝ) ^ 2 * (C_step * (H * Z)) := by
    have hx' : supNorm x ≤ ⌊L * (r : ℝ)⌋₊ :=
      ((hmem0 x r).mp hx).trans hr_L
    have hv' : supNorm v ≤ ⌊L * (r : ℝ)⌋₊ := by
      apply (hmem0 v _).mp
      rw [← hcube_eq]
      exact hisl_sub hv
    have hdist : supDist v x ≤ n * w_cell := by
      refine (supDist_triangle v 0 x).trans ?_
      rw [supDist_symm 0 x]
      simp only [hzero]
      omega
    let p : ℕ → Site := fun k i => stepCoord (x i) (v i) w_cell k
    obtain ⟨hp0, hpn, hpstep, hpnorm⟩ := stepCoord_props x v hdist
    have hp0' : p 0 = x := hp0
    have hpn' : p n = v := hpn
    have hpk (k : ℕ) : supNorm (p k) ≤ R_10 :=
      (hpnorm k).trans ((max_le hx' hv').trans hL_R10)
    have hper (a : Site) :
        H_cov β a x v ≤
          (n : ℝ) * ∑ k ∈ Finset.range n, H_cov β a (p k) (p (k + 1)) := by
      have ht := AppA2BlockChiCore.prop_A_13_hilbert_path_bound_of_pos
        (H_cov β a) (hH_nn a)
        (fun u w z => (hhilb_β a u w z).2) n hn1 p
      rw [hp0', hpn'] at ht
      exact ht
    calc
      _ ≤ ∑ a ∈ S_cov, (n : ℝ) *
            ∑ k ∈ Finset.range n, H_cov β a (p k) (p (k + 1)) :=
        Finset.sum_le_sum fun a _ => hper a
      _ = (n : ℝ) * ∑ k ∈ Finset.range n,
            ∑ a ∈ S_cov, H_cov β a (p k) (p (k + 1)) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ (n : ℝ) * ∑ _k ∈ Finset.range n, C_step * (H * Z) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun k _ =>
            hstep (p k) (p (k + 1)) (hpk k) (hpstep k))
          (Nat.cast_nonneg _)
      _ = (n : ℝ) ^ 2 * (C_step * (H * Z)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

  -- Average the path bound against π and V_isl.
  have hprob_le (S : Finset Site) (w : Site → ℝ)
      (hw : ∀ x, 0 ≤ w x) (hs : ∑ x ∈ S, w x = 1)
      (f : Site → ℝ) (c : ℝ) (hf : ∀ x ∈ S, f x ≤ c) :
      ∑ x ∈ S, w x * f x ≤ c := by
    calc
      _ ≤ ∑ x ∈ S, w x * c :=
        Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hf x hx) (hw x)
      _ = c := by rw [← Finset.sum_mul, hs, one_mul]
  have hV_nn : ∀ v, 0 ≤ V_isl v := hprop_L.2.2.2.2.2.2.1
  have hV_sum : ∑ v ∈ islandSites K₀ r L, V_isl v = 1 :=
    hprop_L.2.2.2.2.2.2.2.2.1
  have hmain :
      (∑ a ∈ S_cov, ∑ v ∈ islandSites K₀ r L, V_isl v *
        ∑ x ∈ closedCube 0 r, π x * H_cov β a x v) ≤
      C₃_main * L ^ 2 * ϱ ^ (-(2 : ℝ)) * H * (r : ℝ) ^ 3 * A * m := by
    calc
      _ = ∑ v ∈ islandSites K₀ r L, V_isl v *
            ∑ x ∈ closedCube 0 r, π x *
              ∑ a ∈ S_cov, H_cov β a x v := by
        simp_rw [Finset.mul_sum]
        exact (Finset.sum_comm_cycle
          (s := islandSites K₀ r L) (t := closedCube 0 r) (u := S_cov)
          (f := fun v x a => V_isl v * (π x * H_cov β a x v))).symm
      _ ≤ (n : ℝ) ^ 2 * (C_step * (H * Z)) := by
        refine hprob_le (islandSites K₀ r L) V_isl hV_nn hV_sum _ _ ?_
        intro v hv
        exact hprob_le (closedCube 0 r) π hπ_nn hπ_sum _ _
          (fun x hx => hpath x v hx hv)
      _ ≤ (5 * L / ϱ) ^ 2 * (C_step * (H * Z)) :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (Nat.cast_nonneg n) hnle 2) (by positivity)
      _ = C₃_main * L ^ 2 * ϱ ^ (-(2 : ℝ)) * H * (r : ℝ) ^ 3 * A * m := by
        rw [show C₃_main = 25 * C_step from rfl,
          Real.rpow_neg hϱ_pos.le, Real.rpow_two, div_pow, div_eq_mul_inv]
        dsimp only [Z]
        ring

  -- Combine the two-copy split, the path estimate and the fourth-moment tail.
  refine hchi_comb H (r : ℝ) A m
    (∑ a ∈ closedCube 0 R_10, truncPair β 0 a)
    hH_comb hr_pos hA_pos hm ?_
  simp only [zero_mul, zero_add, neg_div]
  exact (mul_le_mul_of_nonneg_left hT_le_Scov
    (show 0 ≤ m / 2 by positivity)).trans
      (hsplit_inf.trans (add_le_add hmain htail))

end AppA2OrderPropA14
end IsingOrderedGap
