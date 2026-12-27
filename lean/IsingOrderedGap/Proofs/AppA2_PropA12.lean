-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Earlier material and modification notices are listed in NOTICE.
module

public import IsingOrderedGap.Proofs.AppA2_ThreeSpinSum

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators ENNReal

namespace IsingOrderedGap

namespace AppA2OrderPropA14

private lemma continuous_and_bounded_of_dependsOn_finset (S : Finset Site)
    (F : (Site → Bool) → ℝ)
    (hdep : ∀ τ₁ τ₂ : Site → Bool, (∀ x ∈ S, τ₁ x = τ₂ x) → F τ₁ = F τ₂) :
    Continuous F ∧ ∃ M_F : ℝ, 0 ≤ M_F ∧ ∀ σ : Site → Bool, |F σ| ≤ M_F := by
  have hcont : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro σ
    have hopen : IsOpen {τ : Site → Bool | ∀ x ∈ S, τ x = σ x} := by
      have hEq : {τ : Site → Bool | ∀ x ∈ S, τ x = σ x} =
          ⋂ x ∈ S, (fun τ : Site → Bool => τ x) ⁻¹' {σ x} := by ext τ; simp
      rw [hEq]
      exact isOpen_biInter_finset fun x _ => (isOpen_discrete {σ x}).preimage (continuous_apply x)
    have hmem : σ ∈ {τ : Site → Bool | ∀ x ∈ S, τ x = σ x} := fun _ _ => rfl
    have hconst : (fun _ : Site → Bool => F σ) =ᶠ[𝓝 σ] F :=
      Filter.eventually_of_mem (hopen.mem_nhds hmem) fun τ hτ => (hdep τ σ hτ).symm
    exact continuousAt_const.congr hconst
  let M_F : ℝ := ∑ α : S → Bool, |F (extend S α)|
  refine ⟨hcont, M_F, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun σ => ?_⟩
  let α₀ : S → Bool := fun x => σ x.1
  rw [hdep σ (extend S α₀) fun x hx => by simp [extend, hx, α₀]]
  exact Finset.single_le_sum (f := fun α : S → Bool => |F (extend S α)|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ α₀)

private lemma closedCube_neighbours_subset (z : Site) (u : ℕ) {x : Site}
    (hx : x ∈ closedCube z u) :
    neighbours x ⊆ closedCube z (u + 1) := by
  intro y hy
  have hadj := (AppA1Local261GProof.mem_neighbours_iff_adjacent x y).mp hy
  exact AppA1Local261GProof.adjacent_mem_closedCube_of_pred (by omega) (by simpa using hx) hadj

private lemma supDist_triangle (x y z : Site) :
    supDist x z ≤ supDist x y + supDist y z := by
  unfold supDist supNorm
  refine Finset.sup_le fun i _ => ?_
  have h1 : ((x - y) i).natAbs ≤ supDist x y :=
    Finset.le_sup (f := fun j : Fin 3 => ((x - y) j).natAbs) (Finset.mem_univ i)
  have h2 : ((y - z) i).natAbs ≤ supDist y z :=
    Finset.le_sup (f := fun j : Fin 3 => ((y - z) j).natAbs) (Finset.mem_univ i)
  have heq : (x - z) i = (x - y) i + (y - z) i := by simp
  rw [heq]
  exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add h1 h2)


private lemma supDist_symm (x y : Site) : supDist x y = supDist y x := by
  unfold supDist supNorm
  refine le_antisymm (Finset.sup_le fun i _ => ?_) (Finset.sup_le fun i _ => ?_)
  · have : (x - y) i = -((y - x) i) := by simp
    rw [this, Int.natAbs_neg]
    exact Finset.le_sup (f := fun j : Fin 3 => ((y - x) j).natAbs) (Finset.mem_univ i)
  · have : (y - x) i = -((x - y) i) := by simp
    rw [this, Int.natAbs_neg]
    exact Finset.le_sup (f := fun j : Fin 3 => ((x - y) j).natAbs) (Finset.mem_univ i)

private lemma mvt_le_of_deriv_le {f f' B B' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hB : ∀ x ∈ Icc a b, HasDerivAt B (B' x) x)
    (hfa : f a ≤ B a)
    (hle : ∀ x ∈ Icc a b, f' x ≤ B' x) :
    f b ≤ B b :=
  image_le_of_deriv_right_le_deriv_boundary
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hf x (Ico_subset_Icc_self hx)).hasDerivWithinAt)
    hfa
    (fun x hx => (hB x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hB x (Ico_subset_Icc_self hx)).hasDerivWithinAt)
    (fun x hx => hle x (Ico_subset_Icc_self hx))
    ⟨hab, le_rfl⟩

private lemma mvt_sub_le {f f' : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hle : ∀ x ∈ Icc a b, f' x ≤ M) :
    f b - f a ≤ M * (b - a) := by
  have h1 := mvt_le_of_deriv_le hab hf
    (B := fun x => f a + M * (x - a)) (B' := fun _ => M)
    (fun x _ => by
      have hd := (hasDerivAt_const x (f a)).add (((hasDerivAt_id x).sub_const a).const_mul M)
      exact hd.congr_deriv (by ring))
    (by ring_nf; exact le_rfl)
    hle
  linarith

private lemma mvt_le_sub {f f' : ℝ → ℝ} {a b m : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hge : ∀ x ∈ Icc a b, m ≤ f' x) :
    m * (b - a) ≤ f b - f a := by
  have h1 := mvt_sub_le (f := fun x => -f x) (f' := fun x => -f' x) (M := -m) hab
    (fun x hx => (hf x hx).neg) (fun x hx => neg_le_neg (hge x hx))
  linarith

private lemma mvt_abs_sub_le {f f' : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hbnd : ∀ x ∈ Icc a b, |f' x| ≤ M) :
    |f b - f a| ≤ M * (b - a) := by
  rw [abs_le]
  refine ⟨?_, mvt_sub_le hab hf fun x hx => (abs_le.mp (hbnd x hx)).2⟩
  have h1 := mvt_le_sub hab hf (m := -M) fun x hx => (abs_le.mp (hbnd x hx)).1
  linarith

/-! #### 5.3 Proposition A.12 (`order:block`) Step 3 Local Comparison & Full Proof -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
/-- **Proposition A.12 (`order:block`, version 3 TeX lines 770–855):**
For `K₀` from `prop_A_9_order_join` and small `c_cap > 0`, for every `P ≥ 1` there exists
`c₁ > 0` (independent of `c₀` and `H₀`) such that for every `c₀ ∈ (0, c_cap]` there exists
`H₀ ≥ 2` such that eventually as `t ↓ 0`, at `r = ⌊c₀ * N(β_c + 2 t)⌋₊`, every `c₁`-regular
`β ∈ [β_c + t, β_c + 2 t]` with `H = A_r / m(β)² ≥ H₀` satisfies
  `P^+_β(S_{H^2} ≤ m(β) / 2) ≤ H ^ (-P)`. -/
theorem prop_A_12_order_block {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ)
    (hA1 : ThmA1JoinOne δ)
    (hA2 : ThmA2JoinTwo δ) :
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
                    H ^ (-P) := by
  obtain ⟨c₀_join, K₀, hc₀_join, hK₀, hjoin_all⟩ := prop_A_9_order_join h hA1 hA2
  obtain ⟨c₀_own, C_cov, hc₀_own, hC_cov, hown_ev⟩ :=
    lem_A_11_order_own_cov_box h (by omega : 4 ≤ K₀) zero_lt_one
  obtain ⟨K_N, hKN1, hsetting⟩ := order_setting_on_J h
  obtain ⟨C_D, hC_D, hfactc_ev⟩ :=
    fact_c_lowtemp_weighted_cov h (D_dens := (20 * (K₀ : ℝ)) ^ 3) (by positivity)
  obtain ⟨C_tp, hC_tp, htp_ev⟩ := weighted_truncPair_le_of_density h
  let c_cap : ℝ :=
    min (1 / (2 * K_N))
      (min (c₀_join / K_N) ((c₀_own / ((12 * K₀ : ℕ) : ℝ)) / K_N))
  have hc_cap_pos : 0 < c_cap := by
    dsimp [c_cap]
    exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hc_cap_le1 : c_cap ≤ 1 :=
    (min_le_left _ _).trans (div_le_one_of_le₀ (by linarith) (by positivity))
  refine ⟨K₀, c_cap, hK₀, hc_cap_pos, hc_cap_le1, ?_⟩
  intro P hP
  -- `c₁` depends ONLY on `P`, chosen so `c₁ / log H = η / 2`!
  let c₁ : ℝ := 1 / (8 * 10 ^ 9 * P)
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; positivity
  refine ⟨c₁, hc₁_pos, ?_⟩
  intro c₀ hc₀ hc₀_le
  -- Instantiate `prop_A_9_order_join` at `q = 6 * P + 21` and `C₀_dens = 25600`:
  obtain ⟨C_join, C₅, H₀_join, hC_join, hC₅, hH₀_join, hjoin_ev⟩ :=
    hjoin_all (6 * P + 21) 25600 (by linarith) (by norm_num)
  have hc₀_KN : c₀ ≤ 1 / (2 * K_N) := hc₀_le.trans (min_le_left _ _)
  obtain ⟨c_W, _, hc_W, _, hset_ev⟩ := hsetting c₀ C₅ 10 hc₀ hc₀_KN (by linarith) (by norm_num)
  -- Constants for Step 3, Steps 4–5, and `AppA2OrderCutAndBlock`:
  let C₁_surf : ℝ := 8 * (C_join + 2 * C_cov)
  have hC₁_surf_pos : 0 < C₁_surf := by dsimp [C₁_surf]; positivity
  let c_cell : ℝ := (1 / 1600 : ℝ) * (20 * (K₀ : ℝ)) ^ (-(3 : ℝ))
  let c₂_surf : ℝ :=
    min ((1 / 4000 : ℝ) * c_cell) ((1 / 36000 : ℝ) * (c_cell / 2) ^ ((2 : ℝ) / 3))
  have hc₂_surf_pos : 0 < c₂_surf := by dsimp [c₂_surf, c_cell]; positivity
  obtain ⟨H₀_surf, _, hsurf_gain⟩ :=
    AppA2OrderCutAndBlock.prop_A_12_surface_to_gain hC₁_surf_pos (half_pos hc₂_surf_pos) hc_W
  obtain ⟨H₀_phi, hH₀_phi2, hgain_phi⟩ :=
    AppA2OrderCutAndBlock.prop_A_12_gain_implies_phi hP
  -- Choose `H₀` large enough for all quantitative thresholds in Steps 1–5:
  let C_3spin : ℝ := 4 * (6 * (C_tp * 204801 + 4) + (C_tp * 204801 + 4))
  let C_err_tot : ℝ := 8 * (11 * (K₀ : ℝ)) ^ 3 * (C_3spin + 8 * C_join * C_cov)
  obtain ⟨H₀, hH₀_join_le, hH₀_surf_le, hH₀_phi_le, hH₀_9600_le, hH₀_40K_le, hH₀_32CD_le, hH₀_4e9_le, hH₀_err_le⟩ :
      ∃ H₀ : ℝ,
        H₀_join ≤ H₀ ∧ H₀_surf ≤ H₀ ∧ H₀_phi ≤ H₀ ∧
        (9600 : ℝ) ^ (200 : ℝ) ≤ H₀ ∧ 40 * (K₀ : ℝ) ≤ H₀ ∧
        32 * 10 ^ 18 * C_D * P ^ 2 ≤ H₀ ∧
        (4 * 10 ^ 9 * P * (2 + 8 * C_D * (4 * 10 ^ 8 * P ^ 2 + 10 * P))) ^ (4 : ℝ) ≤ H₀ ∧
        (32 * C_err_tot * (4 * 10 ^ 8 * P ^ 2 + 10 * P) + 1) ^ (4 : ℝ) ≤ H₀ := by
    refine ⟨max (max H₀_join (max H₀_surf H₀_phi))
      (max (max ((9600 : ℝ) ^ (200 : ℝ)) (40 * (K₀ : ℝ)))
        (max (32 * 10 ^ 18 * C_D * P ^ 2)
          (max ((4 * 10 ^ 9 * P * (2 + 8 * C_D * (4 * 10 ^ 8 * P ^ 2 + 10 * P))) ^ (4 : ℝ))
            ((32 * C_err_tot * (4 * 10 ^ 8 * P ^ 2 + 10 * P) + 1) ^ (4 : ℝ))))),
      (le_max_left _ _).trans (le_max_left _ _),
      ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _),
      ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _),
      ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _),
      ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _),
      ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _),
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _),
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)⟩
  have hH₀_ge2 : 2 ≤ H₀ := hH₀_join.trans hH₀_join_le
  refine ⟨H₀, hH₀_ge2, ?_⟩
  have hev_all := eventually_Icc_of_nhdsWithin
    (h.upstream.plus_state_exists.and
      (h.upstream.plus_state_trans_inv.and
        (h.upstream.truncPair_nonneg.and
          (hfactc_ev.and (htp_ev.and (hown_ev.and hjoin_ev))))))
  filter_upwards [self_mem_nhdsWithin, hset_ev, hev_all] with t ht_pos hset hJ_all
  have ht0 : 0 < t := ht_pos
  intro r β hβJ H hreg hH_ge
  obtain ⟨hr10, hc_W_le, _, hset_J⟩ := hset
  have hr1 : 1 ≤ r := by omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨hβ_gt, hmβ_pos, _, hr_le_Nβ, _⟩ := hset_J β hβJ
  obtain ⟨hplus_β, htrans_β, hT_nn_β, hfactc_β, _, _, _⟩ := hJ_all β hβJ
  set A := criticalA r
  set d := bondNorm (r : ℝ)
  have hA_pos : 0 < A := h.critical.criticalA_pos r
  have hd_pos : 0 < d := h.critical.bondNorm_pos (r : ℝ) (by exact_mod_cast hr1)
  have hP_pos : 0 < P := lt_of_lt_of_le zero_lt_one hP
  have hH_ge2 : 2 ≤ H := hH₀_ge2.trans hH_ge
  have hH_pos : 0 < H := lt_of_lt_of_le zero_lt_two hH_ge2
  have hH_ge1 : 1 ≤ H := by linarith
  have hH_40K : 40 * (K₀ : ℝ) ≤ H :=
    hH₀_40K_le.trans hH_ge
  -- Auxiliary `log H ≤ 8 * H ^ (1/8)`:
  have hlogH_pos : 0 < Real.log H := Real.log_pos (by linarith)
  have hlogH_ge1 : 1 ≤ Real.log H := by
    have he1 : Real.exp 1 ≤ H := by
      have hexp4 : Real.exp 1 ≤ 4 := by
        have hm1 : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
          have := Real.add_one_le_exp (-(3 / 4 : ℝ))
          have hle := Real.exp_le_exp.mpr (show (-1 : ℝ) ≤ -(3 / 4 : ℝ) by norm_num)
          -- even simpler: `Real.exp (-1 / 2) ≥ 1 / 2`, so `Real.exp (-1) = (Real.exp (-1 / 2))^2 ≥ 1 / 4`!
          have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
            linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
          have hmul : (1 / 2 : ℝ) * (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) * Real.exp (-(1 / 2 : ℝ)) :=
            mul_le_mul hhalf hhalf (by norm_num) (Real.exp_pos _).le
          rw [← Real.exp_add] at hmul
          linarith
        have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 4) hm1
        rw [Real.exp_neg, inv_inv] at hinv
        linarith
      have hK_r : (1000 : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast hK₀
      linarith
    exact (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) he1)
  have hlogH_le_H8 : Real.log H ≤ 8 * H ^ (1 / 8 : ℝ) := by
    have h1 : Real.log (H ^ (1 / 8 : ℝ)) = (1 / 8 : ℝ) * Real.log H := Real.log_rpow hH_pos _
    have h2 : Real.log (H ^ (1 / 8 : ℝ)) ≤ H ^ (1 / 8 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hH_pos _)
    linarith
  have hlogH_sq_le_H4 : (Real.log H) ^ 2 ≤ 64 * H ^ (1 / 4 : ℝ) := by
    calc (Real.log H) ^ 2 ≤ (8 * H ^ (1 / 8 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ hlogH_pos.le hlogH_le_H8 2
      _ = 64 * (H ^ (1 / 8 : ℝ) * H ^ (1 / 8 : ℝ)) := by ring
      _ = 64 * H ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_add hH_pos]; norm_num
  -- Parameters of Proposition A.12:
  let θ : ℝ := 1 / 100
  let θ' : ℝ := 1 / 2000
  let Λ_p : ℝ := 10 * P * Real.log H
  let Λ'_p : ℝ := (2000 : ℝ) ^ 2 * Λ_p ^ 2
  let η : ℝ := (1 / 100 : ℝ) * Λ_p / Λ'_p
  let L : ℝ := H ^ 2
  let L' : ℝ := H ^ (2 * P + 4)
  let lam : ℝ := Λ_p / spontMag β
  let lam' : ℝ := Λ'_p / spontMag β
  have hPlog1 : 1 ≤ P * Real.log H := by
    simpa only [mul_one] using mul_le_mul hP hlogH_ge1 zero_le_one hP_pos.le
  have hΛ_ge10 : 10 ≤ Λ_p := by
    change 10 ≤ 10 * P * Real.log H
    linarith only [hPlog1]
  have hΛ_pos : 0 < Λ_p := by linarith only [hΛ_ge10]
  have hΛ'_pos : 0 < Λ'_p := by dsimp [Λ'_p]; positivity
  have hη_eq : η = 1 / (4 * 10 ^ 9 * P * Real.log H) := by
    dsimp [η, Λ'_p, Λ_p]
    rw [div_eq_div_iff (by positivity) (by positivity)]
    ring
  have hc₁_eq_η2 : c₁ / Real.log H = η / 2 := by
    rw [hη_eq]; dsimp [c₁]
    field_simp [hlogH_pos.ne', hP_pos.ne']; ring
  have hη_pos : 0 < η := by rw [hη_eq]; positivity
  have hη_le_θ'16 : η ≤ θ' / 16 := by
    rw [hη_eq]; dsimp [θ']
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h1 : (32000 : ℝ) ≤ 4 * 10 ^ 9 * (P * Real.log H) := by linarith only [hPlog1]
    linarith only [h1]
  have hlam_pos : 0 < lam := div_pos hΛ_pos hmβ_pos
  have hlam'_pos : 0 < lam' := div_pos hΛ'_pos hmβ_pos
  have hL_40K : 40 * (K₀ : ℝ) ≤ L := by
    dsimp [L]
    calc 40 * (K₀ : ℝ) ≤ H := hH_40K
      _ ≤ H * H := le_mul_of_one_le_right hH_pos.le hH_ge1
      _ = H ^ 2 := (sq H).symm
  have hLL' : L ≤ L' := by
    dsimp [L, L']
    rw [← Real.rpow_natCast H 2]
    exact Real.rpow_le_rpow_of_exponent_le hH_ge1 (by push_cast; linarith)
  have hL'_40K : 40 * (K₀ : ℝ) ≤ L' := hL_40K.trans hLL'
  have hprop_L := islandGrid_properties (r := r) hK₀ hr1 hL_40K
  have hprop_L' := islandGrid_properties (r := r) hK₀ hr1 hL'_40K
  -- Split `{S_L ≤ m(β) / 2}` into Chebyshev `{S_{L'} < (1 - η) m(β)}` + Chernoff:
  let μ_β : Measure (Site → Bool) := (plusState β : Measure (Site → Bool))
  let E_main : Set (Site → Bool) := {σ | islandSpin K₀ r L σ ≤ spontMag β / 2}
  let E_cheb : Set (Site → Bool) := {σ | islandSpin K₀ r L' σ < (1 - η) * spontMag β}
  let E_chern : Set (Site → Bool) :=
    {σ | islandSpin K₀ r L σ ≤ spontMag β / 2 ∧ (1 - η) * spontMag β ≤ islandSpin K₀ r L' σ}
  have hcont_SL : Continuous (islandSpin K₀ r L) :=
    continuous_finsetSum _ fun x _ => continuous_const.mul (continuous_spin_at x)
  have hcont_SL' : Continuous (islandSpin K₀ r L') :=
    continuous_finsetSum _ fun x _ => continuous_const.mul (continuous_spin_at x)
  have hsub_events : E_main ⊆ E_cheb ∪ E_chern := fun σ hσ => by
    rcases lt_or_ge (islandSpin K₀ r L' σ) ((1 - η) * spontMag β) with hlt | hge
    · exact Or.inl hlt
    · exact Or.inr ⟨hσ, hge⟩
  have hreal_split : μ_β.real E_main ≤ μ_β.real E_cheb + μ_β.real E_chern :=
    (measureReal_mono hsub_events).trans (measureReal_union_le E_cheb E_chern)
  -- 1. Chebyshev bound on `μ_β.real E_cheb ≤ (1 / 2) * H ^ (-P)`:
  have hcheb_le : μ_β.real E_cheb ≤ (1 / 2 : ℝ) * H ^ (-P) := by
    have hbdd_SL' : ∀ σ : Site → Bool, |islandSpin K₀ r L' σ| ≤ 1 := fun σ => by
      unfold islandSpin
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hpt : ∀ x ∈ islandSites K₀ r L',
          |islandWeight K₀ r L' x * spin (σ x)| = islandWeight K₀ r L' x := fun x _ => by
        rw [abs_mul, abs_of_nonneg (hprop_L'.2.2.2.2.2.2.1 x), abs_spin_eq_one, mul_one]
      rw [Finset.sum_congr rfl hpt, hprop_L'.2.2.2.2.2.2.2.2.1]
    have hsq_cont : Continuous (fun σ : Site → Bool => (islandSpin K₀ r L' σ - spontMag β) ^ 2) :=
      (hcont_SL'.sub continuous_const).pow 2
    have hsq_int : Integrable (fun σ : Site → Bool => (islandSpin K₀ r L' σ - spontMag β) ^ 2) μ_β :=
      Integrable.of_bound hsq_cont.aestronglyMeasurable ((1 + spontMag β) ^ 2)
        (Eventually.of_forall fun σ => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have h1 : |islandSpin K₀ r L' σ - spontMag β| ≤ 1 + spontMag β :=
            (abs_sub _ _).trans (add_le_add (hbdd_SL' σ) (abs_of_pos hmβ_pos).le)
          exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) h1 2))
    have hvar_eq :
        ∫ σ, (islandSpin K₀ r L' σ - spontMag β) ^ 2 ∂μ_β =
        ∑ x ∈ islandSites K₀ r L', ∑ y ∈ islandSites K₀ r L',
          islandWeight K₀ r L' x * islandWeight K₀ r L' y * truncPair β x y := by
      have hpt_exp : ∀ σ : Site → Bool,
          (islandSpin K₀ r L' σ - spontMag β) ^ 2 =
          ∑ x ∈ islandSites K₀ r L', ∑ y ∈ islandSites K₀ r L',
            islandWeight K₀ r L' x * islandWeight K₀ r L' y *
              (spin (σ x) * spin (σ y) - spontMag β * spin (σ x) -
                spontMag β * spin (σ y) + spontMag β ^ 2) := by
        intro σ
        have h1 : islandSpin K₀ r L' σ - spontMag β =
            ∑ x ∈ islandSites K₀ r L', islandWeight K₀ r L' x * (spin (σ x) - spontMag β) := by
          unfold islandSpin
          simp_rw [mul_sub]
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hprop_L'.2.2.2.2.2.2.2.2.1, one_mul]
        rw [h1, sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring
      simp_rw [hpt_exp]
      have hint_term : ∀ x y : Site,
          Integrable (fun σ : Site → Bool =>
            (islandWeight K₀ r L' x * islandWeight K₀ r L' y) *
              (spin (σ x) * spin (σ y) - spontMag β * spin (σ x) -
                spontMag β * spin (σ y) + spontMag β ^ 2)) μ_β := by
        intro x y
        obtain ⟨hc, M_xy, _, hbdd⟩ := continuous_and_bounded_of_dependsOn_finset {x, y}
          (fun σ : Site → Bool =>
            (islandWeight K₀ r L' x * islandWeight K₀ r L' y) *
              (spin (σ x) * spin (σ y) - spontMag β * spin (σ x) -
                spontMag β * spin (σ y) + spontMag β ^ 2))
          (fun τ₁ τ₂ hEq => by
            have hx_eq := hEq x (Finset.mem_insert_self x {y})
            have hy_eq := hEq y (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
            rw [hx_eq, hy_eq])
        exact Integrable.of_bound hc.aestronglyMeasurable M_xy (Eventually.of_forall hbdd)
      rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hint_term x y]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [integral_finsetSum _ fun y _ => hint_term x y]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [integral_const_mul]
      congr 1
      have hi_xy : Integrable (fun σ : Site → Bool => spin (σ x) * spin (σ y)) μ_β :=
        Integrable.of_bound ((continuous_spin_at x).mul (continuous_spin_at y)).aestronglyMeasurable 1
          (Eventually.of_forall fun σ => by rw [Real.norm_eq_abs, abs_mul, abs_spin_eq_one, abs_spin_eq_one, mul_one])
      have hi_x : Integrable (fun σ : Site → Bool => spontMag β * spin (σ x)) μ_β :=
        Integrable.of_bound (continuous_const.mul (continuous_spin_at x)).aestronglyMeasurable (spontMag β)
          (Eventually.of_forall fun σ => by rw [Real.norm_eq_abs, abs_mul, abs_of_pos hmβ_pos, abs_spin_eq_one, mul_one])
      have hi_y : Integrable (fun σ : Site → Bool => spontMag β * spin (σ y)) μ_β :=
        Integrable.of_bound (continuous_const.mul (continuous_spin_at y)).aestronglyMeasurable (spontMag β)
          (Eventually.of_forall fun σ => by rw [Real.norm_eq_abs, abs_mul, abs_of_pos hmβ_pos, abs_spin_eq_one, mul_one])
      rw [integral_add (f := fun (σ : Site → Bool) => spin (σ x) * spin (σ y) - spontMag β * spin (σ x) - spontMag β * spin (σ y))
          (g := fun (_ : Site → Bool) => spontMag β ^ 2) ((hi_xy.sub hi_x).sub hi_y) (integrable_const _),
        integral_sub (f := fun (σ : Site → Bool) => spin (σ x) * spin (σ y) - spontMag β * spin (σ x))
          (g := fun (σ : Site → Bool) => spontMag β * spin (σ y)) (hi_xy.sub hi_x) hi_y,
        integral_sub (f := fun (σ : Site → Bool) => spin (σ x) * spin (σ y))
          (g := fun (σ : Site → Bool) => spontMag β * spin (σ x)) hi_xy hi_x,
        integral_const_mul, integral_const_mul, integral_const, smul_eq_mul]
      have hmx : (∫ σ, spin (σ x) ∂μ_β) = spontMag β := plusExpect_spin_eq_spontMag htrans_β x
      have hmy : (∫ σ, spin (σ y) ∂μ_β) = spontMag β := plusExpect_spin_eq_spontMag htrans_β y
      have hprob1 : μ_β.real Set.univ = 1 := probReal_univ
      rw [hmx, hmy, hprob1]
      unfold truncPair plusPair plusExpect; dsimp [μ_β]; ring
    have hvar_le : ∫ σ, (islandSpin K₀ r L' σ - spontMag β) ^ 2 ∂μ_β ≤ C_D * A / L' := by
      rw [hvar_eq]
      exact (hfactc_β r L' (islandSites K₀ r L') (islandWeight K₀ r L') hr1 hr_le_Nβ
        (by linarith [hL'_40K, show (1000 : ℝ) ≤ (K₀ : ℝ) by exact_mod_cast hK₀])
        hprop_L'.2.2.2.2.2.2.1 hprop_L'.2.2.2.2.2.2.2.2.1
        (fun y _ => hprop_L'.2.2.2.2.2.2.2.2.2.1 y)).2
    have hE_cheb_meas : MeasurableSet E_cheb :=
      measurableSet_lt hcont_SL'.measurable measurable_const
    have hmarkov : (η * spontMag β) ^ 2 * μ_β.real E_cheb ≤
        ∫ σ, (islandSpin K₀ r L' σ - spontMag β) ^ 2 ∂μ_β := by
      have h1 : ∫ σ, E_cheb.indicator (fun _ => (η * spontMag β) ^ 2) σ ∂μ_β ≤
          ∫ σ, (islandSpin K₀ r L' σ - spontMag β) ^ 2 ∂μ_β := by
        refine integral_mono ((integrable_const _).indicator hE_cheb_meas) hsq_int fun σ => ?_
        by_cases hσ : σ ∈ E_cheb
        · rw [Set.indicator_of_mem hσ]
          have hlt : islandSpin K₀ r L' σ < (1 - η) * spontMag β := hσ
          have hdiff : η * spontMag β ≤ spontMag β - islandSpin K₀ r L' σ := by linarith only [hlt]
          calc (η * spontMag β) ^ 2 ≤ (spontMag β - islandSpin K₀ r L' σ) ^ 2 :=
                pow_le_pow_left₀ (by positivity) hdiff 2
            _ = (islandSpin K₀ r L' σ - spontMag β) ^ 2 := by ring
        · rw [Set.indicator_of_notMem hσ]; exact sq_nonneg _
      rwa [integral_indicator_const _ hE_cheb_meas, smul_eq_mul, mul_comm] at h1
    have hlog_le_H : Real.log H ≤ H := (Real.log_le_sub_one_of_pos hH_pos).trans (by linarith)
    have hη_inv : η⁻¹ ≤ 4 * 10 ^ 9 * P * H := by
      rw [hη_eq, one_div, inv_inv]
      exact mul_le_mul_of_nonneg_left hlog_le_H (by positivity)
    have hAm2 : A / spontMag β ^ 2 = H := rfl
    have hcheb1 : μ_β.real E_cheb ≤ C_D * (η⁻¹) ^ 2 * (H / L') := by
      have hpos_ηm : 0 < (η * spontMag β) ^ 2 := sq_pos_of_pos (mul_pos hη_pos hmβ_pos)
      rw [← le_div_iff₀' hpos_ηm] at hmarkov
      refine hmarkov.trans ((div_le_div_of_nonneg_right hvar_le hpos_ηm.le).trans_eq ?_)
      rw [← hAm2]
      field_simp [hη_pos.ne', hmβ_pos.ne', (Real.rpow_pos_of_pos hH_pos (2 * P + 4)).ne']
    refine hcheb1.trans ?_
    have hHL' : H / L' = H ^ (-(2 * P + 3)) := by
      dsimp [L']
      rw [div_eq_mul_inv, ← Real.rpow_neg hH_pos.le]
      conv_lhs => arg 1; rw [← Real.rpow_one H]
      rw [← Real.rpow_add hH_pos]
      congr 1; ring
    rw [hHL']
    calc C_D * (η⁻¹) ^ 2 * H ^ (-(2 * P + 3))
        ≤ C_D * (4 * 10 ^ 9 * P * H) ^ 2 * H ^ (-(2 * P + 3)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hη_inv 2) hC_D.le)
            (Real.rpow_nonneg hH_pos.le _)
      _ = (16 * 10 ^ 18 * C_D * P ^ 2) * (H ^ (2 : ℝ) * H ^ (-(2 * P + 3))) := by
          rw [Real.rpow_two]; ring
      _ = ((16 * 10 ^ 18 * C_D * P ^ 2) * H ^ (-P - 1)) * H ^ (-P) := by
          have hp : H ^ (2 : ℝ) * H ^ (-(2 * P + 3)) = H ^ (-P - 1) * H ^ (-P) := by
            rw [← Real.rpow_add hH_pos, ← Real.rpow_add hH_pos]
            congr 1; ring
          rw [hp]; ring
      _ ≤ ((16 * 10 ^ 18 * C_D * P ^ 2) * H ^ (-(1 : ℝ))) * H ^ (-P) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hH_ge1 (by linarith))
              (by positivity))
            (Real.rpow_nonneg hH_pos.le _)
      _ ≤ (1 / 2 : ℝ) * H ^ (-P) := by
          have hH_cheb : 32 * 10 ^ 18 * C_D * P ^ 2 ≤ H :=
            hH₀_32CD_le.trans hH_ge
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hH_pos.le _)
          rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ hH_pos]
          linarith only [hH_cheb]
  -- 2. Chernoff bound on `μ_β.real E_chern ≤ (1 / 2) * H ^ (-P)`:
  -- Reduce via `M_box → ∞` limit of `plusBoxExpect β (cube M_box) (exp(-lam * S_L + lam' * S_{L'}))`!
  suffices hchern_le : μ_β.real E_chern ≤ (1 / 2 : ℝ) * H ^ (-P) by
    calc μ_β.real E_main ≤ μ_β.real E_cheb + μ_β.real E_chern := hreal_split
      _ ≤ (1 / 2 : ℝ) * H ^ (-P) + (1 / 2 : ℝ) * H ^ (-P) := add_le_add hcheb_le hchern_le
      _ = H ^ (-P) := by ring
  let Ψ_exp : (Site → Bool) → ℝ :=
    fun σ => Real.exp (-lam * islandSpin K₀ r L σ + lam' * islandSpin K₀ r L' σ)
  have hΨ_cont : Continuous Ψ_exp :=
    Real.continuous_exp.comp
      ((continuous_const.mul hcont_SL).add (continuous_const.mul hcont_SL'))
  have hΨ_bdd : ∀ σ : Site → Bool, |Ψ_exp σ| ≤ Real.exp (lam + lam') := fun σ => by
    dsimp [Ψ_exp]
    rw [abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr ?_
    have hbL : |islandSpin K₀ r L σ| ≤ 1 := by
      unfold islandSpin
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_congr rfl fun x _ => by
        rw [abs_mul, abs_of_nonneg (hprop_L.2.2.2.2.2.2.1 x), abs_spin_eq_one, mul_one],
        hprop_L.2.2.2.2.2.2.2.2.1]
    have hbL' : |islandSpin K₀ r L' σ| ≤ 1 := by
      unfold islandSpin
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_congr rfl fun x _ => by
        rw [abs_mul, abs_of_nonneg (hprop_L'.2.2.2.2.2.2.1 x), abs_spin_eq_one, mul_one],
        hprop_L'.2.2.2.2.2.2.2.2.1]
    calc -lam * islandSpin K₀ r L σ + lam' * islandSpin K₀ r L' σ
        ≤ |-lam * islandSpin K₀ r L σ| + |lam' * islandSpin K₀ r L' σ| :=
          (le_abs_self _).trans (abs_add_le _ _)
      _ = lam * |islandSpin K₀ r L σ| + lam' * |islandSpin K₀ r L' σ| := by
          rw [abs_mul, abs_neg, abs_of_pos hlam_pos, abs_mul, abs_of_pos hlam'_pos]
      _ ≤ lam * 1 + lam' * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hbL hlam_pos.le)
            (mul_le_mul_of_nonneg_left hbL' hlam'_pos.le)
      _ = lam + lam' := by ring
  have hchern_markov :
      μ_β.real E_chern ≤
      Real.exp ((1 / 2 : ℝ) * Λ_p - (1 - η) * Λ'_p) * ∫ σ, Ψ_exp σ ∂μ_β := by
    have hE_meas : MeasurableSet E_chern :=
      (measurableSet_le hcont_SL.measurable measurable_const).inter
        (measurableSet_le measurable_const hcont_SL'.measurable)
    have hΨ_int : Integrable Ψ_exp μ_β :=
      Integrable.of_bound hΨ_cont.aestronglyMeasurable (Real.exp (lam + lam'))
        (Eventually.of_forall hΨ_bdd)
    have h1 : ∫ σ, E_chern.indicator (fun _ => (1 : ℝ)) σ ∂μ_β ≤
        ∫ σ, Real.exp ((1 / 2 : ℝ) * Λ_p - (1 - η) * Λ'_p) * Ψ_exp σ ∂μ_β := by
      refine integral_mono ((integrable_const 1).indicator hE_meas) (hΨ_int.const_mul _) fun σ => ?_
      by_cases hσ : σ ∈ E_chern
      · rw [Set.indicator_of_mem hσ]; dsimp [Ψ_exp]
        rw [← Real.exp_add]
        refine Real.one_le_exp ?_
        obtain ⟨hL_le, hL'_ge⟩ := hσ
        have h1 : (1 / 2 : ℝ) * Λ_p = lam * (spontMag β / 2) := by
          dsimp [lam]
          rw [div_mul_div_comm, mul_comm (spontMag β) 2, mul_div_mul_right _ _ hmβ_pos.ne']
          ring
        have h2 : (1 - η) * Λ'_p = lam' * ((1 - η) * spontMag β) := by
          dsimp [lam']; field_simp [hmβ_pos.ne']
        rw [h1, h2]
        linarith only [mul_le_mul_of_nonneg_left hL_le hlam_pos.le,
          mul_le_mul_of_nonneg_left hL'_ge hlam'_pos.le]
      · rw [Set.indicator_of_notMem hσ]
        exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
    rw [integral_indicator_const _ hE_meas, smul_eq_mul, mul_one, integral_const_mul] at h1
    exact h1
  -- Show `∫ Ψ_exp dμ_β ≤ Real.exp (Λ'_p - (4 / 5) * Λ_p)` by choosing ONE large `M_box`:
  suffices hΨ_int_ub : ∫ σ, Ψ_exp σ ∂μ_β ≤ Real.exp (Λ'_p - (4 / 5 : ℝ) * Λ_p) by
    calc μ_β.real E_chern
        ≤ Real.exp ((1 / 2 : ℝ) * Λ_p - (1 - η) * Λ'_p) *
            Real.exp (Λ'_p - (4 / 5 : ℝ) * Λ_p) :=
          hchern_markov.trans (mul_le_mul_of_nonneg_left hΨ_int_ub (Real.exp_pos _).le)
      _ = Real.exp ((1 / 2 : ℝ) * Λ_p - (1 - η) * Λ'_p + (Λ'_p - (4 / 5 : ℝ) * Λ_p)) :=
          (Real.exp_add _ _).symm
      _ ≤ (1 / 2 : ℝ) * H ^ (-P) :=
          AppA2BlockChiCore.prop_A_12_chernoff_step hP hH_ge2 rfl
            (by dsimp [η]; exact div_mul_cancel₀ _ hΛ'_pos.ne') le_rfl
  -- Pass to large finite boxes `Λ_box = cube M_box` (`plus_state_exists` at `β`):
  let ϱ : ℝ := H ^ (-(1 : ℝ) / 200)
  have hϱ_pos : 0 < ϱ := Real.rpow_pos_of_pos hH_pos _
  have h3ϱ_small : 3 * ϱ ≤ (1 / 3200 : ℝ) := by
    have hH_9600 : (9600 : ℝ) ^ (200 : ℝ) ≤ H :=
      hH₀_9600_le.trans hH_ge
    have h1 := Real.rpow_le_rpow (by positivity) hH_9600 (by norm_num : (0 : ℝ) ≤ 1 / 200)
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 9600),
      show (200 : ℝ) * (1 / 200 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
    have hm := mul_le_mul_of_nonneg_right h1 hϱ_pos.le
    have hcancel : H ^ (1 / 200 : ℝ) * ϱ = 1 := by
      dsimp [ϱ]; rw [← Real.rpow_add hH_pos]; norm_num
    rw [hcancel] at hm
    linarith
  obtain ⟨_, _, _, _, hHC5_β⟩ := hset_J β hβJ
  have hr_ge_H2 : H ^ (2 : ℝ) ≤ (r : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hH_ge1 hC₅).trans hHC5_β
  let w_cell : ℕ := ⌊ϱ * (r : ℝ)⌋₊
  have hϱr_ge2 : 2 ≤ ϱ * (r : ℝ) := by
    have h1 : H ^ (399 / 200 : ℝ) ≤ ϱ * (r : ℝ) := by
      calc H ^ (399 / 200 : ℝ) = ϱ * H ^ (2 : ℝ) := by
            dsimp [ϱ]; rw [← Real.rpow_add hH_pos]; norm_num
        _ ≤ ϱ * (r : ℝ) := mul_le_mul_of_nonneg_left hr_ge_H2 hϱ_pos.le
    have h2 : (2 : ℝ) ≤ H ^ (399 / 200 : ℝ) :=
      (by simpa using hH_ge2 : (2 : ℝ) ≤ H ^ (1 : ℝ)).trans
        (Real.rpow_le_rpow_of_exponent_le hH_ge1 (by norm_num))
    linarith
  have hw_cell_ge2 : 2 ≤ w_cell := Nat.le_floor hϱr_ge2
  have hw_cell_ge1 : 1 ≤ w_cell := by omega
  have hw_cell_ub : (w_cell : ℝ) ≤ ϱ * (r : ℝ) := Nat.floor_le (by positivity)
  have hw_cell_lb : (1 / 2 : ℝ) * (ϱ * (r : ℝ)) ≤ (w_cell : ℝ) := by
    have hlt := Nat.lt_floor_add_one (ϱ * (r : ℝ))
    linarith
  have hw_le_r2 : 2 * w_cell ≤ r := by
    have hreal : ((2 * w_cell : ℕ) : ℝ) ≤ (r : ℝ) := by
      push_cast
      calc 2 * (w_cell : ℝ) ≤ 2 * (ϱ * (r : ℝ)) := mul_le_mul_of_nonneg_left hw_cell_ub zero_le_two
        _ = (2 * ϱ) * (r : ℝ) := by ring
        _ ≤ 1 * (r : ℝ) := mul_le_mul_of_nonneg_right (by linarith [h3ϱ_small]) hr_pos.le
        _ = (r : ℝ) := one_mul _
    exact_mod_cast hreal
  let M_half : ℕ := ⌈L' * (r : ℝ) / (w_cell : ℝ)⌉₊ + 2
  have hM_half_ge2 : 2 ≤ M_half := Nat.le_add_left 2 _
  have hM_half_ge1 : 1 ≤ M_half := by omega
  let R_big : ℕ := 2 * ⌊L' * (r : ℝ)⌋₊ + 20 * K₀ * r + 4 * M_half * w_cell + 20
  have ht_Ψ := tendsto_integral_of_bounded hplus_β hΨ_cont hΨ_bdd
  simp_rw [integral_plusBoxLaw_eq] at ht_Ψ
  have hev_mean_β : ∀ᶠ M_box : ℕ in atTop,
      R_big + 10 ≤ M_box ∧
      ∀ x ∈ cube R_big, plusBoxExpect β (cube M_box) (fun σ => spin (σ x)) ≤
        (1 + η) * spontMag β := by
    refine (Filter.eventually_ge_atTop (R_big + 10)).and ?_
    rw [Filter.eventually_all_finset]
    intro x _
    have ht_x := tendsto_integral_of_bounded hplus_β (continuous_spin_at x)
      (fun σ => by rw [abs_spin_eq_one])
    simp_rw [integral_plusBoxLaw_eq] at ht_x
    rw [show (∫ σ, spin (σ x) ∂μ_β) = spontMag β from
      plusExpect_spin_eq_spontMag htrans_β x] at ht_x
    exact ht_x.eventually (ge_mem_nhds (by linarith only [mul_pos hη_pos hmβ_pos]))
  refine le_of_tendsto ht_Ψ ?_
  filter_upwards [hev_mean_β] with M_box ⟨hM_box_big, hmean_β_ub⟩
  -- Fix `Λ_box := cube M_box` and prove `φ β (-lam) lam' ≤ Λ'_p - (4 / 5) * Λ_p`!
  set Λ_box := cube M_box
  have hcube_mono : ∀ {a b : ℕ}, a ≤ b → cube a ⊆ cube b := fun {a b} hab x hx => by
    simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc] at hx ⊢
    intro d; exact ⟨by linarith [(hx d).1, Int.ofNat_le.mpr hab],
      by linarith [(hx d).2, Int.ofNat_le.mpr hab]⟩
  have hR_big_Λ : cube R_big ⊆ Λ_box := hcube_mono (by omega)
  have hisl_L_sub_Rbig : islandSites K₀ r L ⊆ cube R_big :=
    hprop_L.2.2.2.2.2.1.trans (hcube_mono (by
      have hfl : ⌊L * (r : ℝ)⌋₊ ≤ ⌊L' * (r : ℝ)⌋₊ :=
        Nat.floor_mono (mul_le_mul_of_nonneg_right hLL' hr_pos.le)
      omega))
  have hisl_L'_sub_Rbig : islandSites K₀ r L' ⊆ cube R_big :=
    hprop_L'.2.2.2.2.2.1.trans (hcube_mono (by omega))
  have hisl_L_Λ : islandSites K₀ r L ⊆ Λ_box := hisl_L_sub_Rbig.trans hR_big_Λ
  have hisl_L'_Λ : islandSites K₀ r L' ⊆ Λ_box := hisl_L'_sub_Rbig.trans hR_big_Λ
  let J_box (β' : ℝ) (u w : Λ_box) : ℝ := coupling β' u.1 w.1
  let g_ab (β' a b : ℝ) (u : Λ_box) : ℝ :=
    boundaryField β' Λ_box (fun _ => 1) u.1 + a * islandWeight K₀ r L u.1 +
      b * islandWeight K₀ r L' u.1
  have hJ_symm : ∀ (β' : ℝ) (u w : Λ_box), J_box β' u w = J_box β' w u := fun β' u w => by
    dsimp [J_box]; unfold coupling
    have hadj : Adjacent u.1 w.1 ↔ Adjacent w.1 u.1 := by
      unfold Adjacent
      rw [show (∑ i : Fin 3, |u.1 i - w.1 i|) = ∑ i : Fin 3, |w.1 i - u.1 i| from
        Finset.sum_congr rfl fun _ _ => abs_sub_comm _ _]
    exact if_congr hadj rfl rfl
  have hJ_diag : ∀ (β' : ℝ) (u : Λ_box), J_box β' u u = 0 := fun _ _ => by
    dsimp [J_box]; unfold coupling Adjacent; simp
  have hSL_lin : ∀ ξ : Λ_box → Bool,
      islandSpin K₀ r L (extend Λ_box ξ) =
      linearSpin (fun u : Λ_box => islandWeight K₀ r L u.1) ξ := by
    intro ξ; unfold islandSpin linearSpin
    symm
    rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun u : Λ_box => u.1 ∈ islandSites K₀ r L)
      (s₂ := Finset.univ) (Finset.subset_univ _)]
    · refine Finset.sum_bij (fun (u : Λ_box) _ => u.1)
        (fun u hu => (Finset.mem_filter.mp hu).2)
        (fun u₁ _ u₂ _ h => Subtype.ext h)
        (fun x hx => ⟨⟨x, hisl_L_Λ hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩)
        (fun u _ => by simp [extend, u.2])
    · intro u _ hu_not
      have hnot : u.1 ∉ islandSites K₀ r L := fun h1 =>
        hu_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      dsimp only
      rw [hprop_L.2.2.2.2.2.2.2.1 u.1 hnot, zero_mul]
  have hSL'_lin : ∀ ξ : Λ_box → Bool,
      islandSpin K₀ r L' (extend Λ_box ξ) =
      linearSpin (fun u : Λ_box => islandWeight K₀ r L' u.1) ξ := by
    intro ξ; unfold islandSpin linearSpin
    symm
    rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun u : Λ_box => u.1 ∈ islandSites K₀ r L')
      (s₂ := Finset.univ) (Finset.subset_univ _)]
    · refine Finset.sum_bij (fun (u : Λ_box) _ => u.1)
        (fun u hu => (Finset.mem_filter.mp hu).2)
        (fun u₁ _ u₂ _ h => Subtype.ext h)
        (fun x hx => ⟨⟨x, hisl_L'_Λ hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩)
        (fun u _ => by simp [extend, u.2])
    · intro u _ hu_not
      have hnot : u.1 ∉ islandSites K₀ r L' := fun h1 =>
        hu_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      dsimp only
      rw [hprop_L'.2.2.2.2.2.2.2.1 u.1 hnot, zero_mul]
  have hw_gab : ∀ (β' a b : ℝ) (ξ : Λ_box → Bool),
      weight (J_box β') (g_ab β' a b) ξ =
      weight (J_box β') (fun u => boundaryField β' Λ_box (fun _ => 1) u.1) ξ *
        Real.exp (a * islandSpin K₀ r L (extend Λ_box ξ) +
          b * islandSpin K₀ r L' (extend Λ_box ξ)) := by
    intro β' a b ξ
    rw [weight, weight, ← Real.exp_add]
    congr 1; unfold interaction
    rw [hSL_lin ξ, hSL'_lin ξ]; unfold linearSpin
    rw [Finset.mul_sum, Finset.mul_sum]
    have hsum_g :
        (∑ u : Λ_box, g_ab β' a b u * spin (ξ u)) =
        (∑ u : Λ_box, boundaryField β' Λ_box (fun _ => 1) u.1 * spin (ξ u)) +
        (∑ u : Λ_box, a * ((fun u : Λ_box => islandWeight K₀ r L u.1) u * spin (ξ u))) +
        (∑ u : Λ_box, b * ((fun u : Λ_box => islandWeight K₀ r L' u.1) u * spin (ξ u))) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ => by dsimp [g_ab]; ring
    dsimp only
    rw [hsum_g]
    simp only [Finset.mul_sum, add_assoc]
  let φ (β' a b : ℝ) : ℝ :=
    Real.log (plusBoxExpect β' Λ_box (fun σ =>
      Real.exp (a * islandSpin K₀ r L σ + b * islandSpin K₀ r L' σ)))
  have hplus_exp_eq_Z : ∀ (β' a b : ℝ),
      plusBoxExpect β' Λ_box (fun σ =>
        Real.exp (a * islandSpin K₀ r L σ + b * islandSpin K₀ r L' σ)) =
      partitionFn (J_box β') (g_ab β' a b) /
        partitionFn (J_box β') (fun u => boundaryField β' Λ_box (fun _ => 1) u.1) := by
    intro β' a b
    unfold plusBoxExpect boxExpect gibbsMean partitionFn
    congr 1
    exact Finset.sum_congr rfl fun ξ _ => (hw_gab β' a b ξ).symm
  have hφ_eq_logZ : ∀ (β' a b : ℝ),
      φ β' a b = Real.log (partitionFn (J_box β') (g_ab β' a b)) -
        Real.log (partitionFn (J_box β') (fun u => boundaryField β' Λ_box (fun _ => 1) u.1)) := by
    intro β' a b
    dsimp [φ]
    rw [hplus_exp_eq_Z, Real.log_div (partitionFn_pos _ _).ne' (partitionFn_pos _ _).ne']
  -- Enough to prove `φ β (-lam) lam' ≤ Λ'_p - (4 / 5) * Λ_p`:
  suffices hφ_target : φ β (-lam) lam' ≤ Λ'_p - (4 / 5 : ℝ) * Λ_p by
    have hpos_p : 0 < plusBoxExpect β Λ_box Ψ_exp := by
      dsimp [Ψ_exp]; rw [hplus_exp_eq_Z]
      exact div_pos (partitionFn_pos _ _) (partitionFn_pos _ _)
    rw [← Real.exp_log hpos_p]
    exact Real.exp_le_exp.mpr hφ_target
  -- Partial derivatives of `φ` in `a` and `b`:
  have hd_φ_a : ∀ (β' a₀ b : ℝ),
      HasDerivAt (fun a => φ β' a b)
        (gibbsMean (J_box β') (g_ab β' a₀ b)
          (linearSpin (fun u : Λ_box => islandWeight K₀ r L u.1))) a₀ := by
    intro β' a₀ b
    have hfun : (fun a => φ β' a b) =
        fun a => Real.log (partitionFn (J_box β') (g_ab β' a b)) -
          Real.log (partitionFn (J_box β') (fun u => boundaryField β' Λ_box (fun _ => 1) u.1)) :=
      funext fun a => hφ_eq_logZ β' a b
    rw [hfun]
    have hZ_d : HasDerivAt (fun a => partitionFn (J_box β') (g_ab β' a b))
        (∑ ξ : Λ_box → Bool, weight (J_box β') (g_ab β' a₀ b) ξ *
          linearSpin (fun u : Λ_box => islandWeight K₀ r L u.1) ξ) a₀ := by
      unfold partitionFn
      refine HasDerivAt.fun_sum fun ξ _ => ?_
      have hw_a : ∀ a : ℝ, weight (J_box β') (g_ab β' a b) ξ =
          weight (J_box β') (g_ab β' 0 b) ξ *
            Real.exp (a * linearSpin (fun u : Λ_box => islandWeight K₀ r L u.1) ξ) := by
        intro a; rw [weight, weight, ← Real.exp_add]; congr 1
        unfold interaction linearSpin; rw [Finset.mul_sum]
        have hsum_a :
            (∑ u : Λ_box, g_ab β' a b u * spin (ξ u)) =
            (∑ u : Λ_box, g_ab β' 0 b u * spin (ξ u)) +
            (∑ u : Λ_box, a * ((fun u : Λ_box => islandWeight K₀ r L u.1) u * spin (ξ u))) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun u _ => by dsimp [g_ab]; ring
        dsimp only
        rw [hsum_a]
        simp only [Finset.mul_sum, add_assoc]
      have hfn_a : (fun a => weight (J_box β') (g_ab β' a b) ξ) =
          (fun a => weight (J_box β') (g_ab β' 0 b) ξ *
            Real.exp (a * linearSpin (fun u : Λ_box => islandWeight K₀ r L u.1) ξ)) :=
        funext hw_a
      rw [hfn_a]
      have hexp := (((hasDerivAt_id a₀).mul_const
        (linearSpin (fun u : Λ_box => islandWeight K₀ r L u.1) ξ)).exp).const_mul
        (weight (J_box β') (g_ab β' 0 b) ξ)
      refine hexp.congr_deriv ?_
      dsimp only [id]; rw [hw_a a₀]; ring
    exact ((hZ_d.log (partitionFn_pos _ _).ne').sub_const _).congr_deriv
      (by unfold gibbsMean; ring)
  have hd_φ_b : ∀ (β' a b₀ : ℝ),
      HasDerivAt (fun b => φ β' a b)
        (gibbsMean (J_box β') (g_ab β' a b₀)
          (linearSpin (fun u : Λ_box => islandWeight K₀ r L' u.1))) b₀ := by
    intro β' a b₀
    have hfun : (fun b => φ β' a b) =
        fun b => Real.log (partitionFn (J_box β') (g_ab β' a b)) -
          Real.log (partitionFn (J_box β') (fun u => boundaryField β' Λ_box (fun _ => 1) u.1)) :=
      funext fun b => hφ_eq_logZ β' a b
    rw [hfun]
    have hZ_d : HasDerivAt (fun b => partitionFn (J_box β') (g_ab β' a b))
        (∑ ξ : Λ_box → Bool, weight (J_box β') (g_ab β' a b₀) ξ *
          linearSpin (fun u : Λ_box => islandWeight K₀ r L' u.1) ξ) b₀ := by
      unfold partitionFn
      refine HasDerivAt.fun_sum fun ξ _ => ?_
      have hw_b : ∀ b : ℝ, weight (J_box β') (g_ab β' a b) ξ =
          weight (J_box β') (g_ab β' a 0) ξ *
            Real.exp (b * linearSpin (fun u : Λ_box => islandWeight K₀ r L' u.1) ξ) := by
        intro b; rw [weight, weight, ← Real.exp_add]; congr 1
        unfold interaction linearSpin; rw [Finset.mul_sum]
        have hsum_b :
            (∑ u : Λ_box, g_ab β' a b u * spin (ξ u)) =
            (∑ u : Λ_box, g_ab β' a 0 u * spin (ξ u)) +
            (∑ u : Λ_box, b * ((fun u : Λ_box => islandWeight K₀ r L' u.1) u * spin (ξ u))) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun u _ => by dsimp [g_ab]; ring
        dsimp only
        rw [hsum_b]
        simp only [Finset.mul_sum, add_assoc]
      have hfn_b : (fun b => weight (J_box β') (g_ab β' a b) ξ) =
          (fun b => weight (J_box β') (g_ab β' a 0) ξ *
            Real.exp (b * linearSpin (fun u : Λ_box => islandWeight K₀ r L' u.1) ξ)) :=
        funext hw_b
      rw [hfn_b]
      have hexp := (((hasDerivAt_id b₀).mul_const
        (linearSpin (fun u : Λ_box => islandWeight K₀ r L' u.1) ξ)).exp).const_mul
        (weight (J_box β') (g_ab β' a 0) ξ)
      refine hexp.congr_deriv ?_
      dsimp only [id]; rw [hw_b b₀]; ring
    exact ((hZ_d.log (partitionFn_pos _ _).ne').sub_const _).congr_deriv
      (by unfold gibbsMean; ring)
  -- Regularity on `J' = [β - H ^ (-2) * t, β] ⊆ J`:
  set β_lo := β - H ^ (-(2 : ℝ)) * t
  have hβ_lo_J : β_lo ∈ Icc (criticalCoupling + t) (criticalCoupling + 2 * t) := hreg.1
  have hβ_lo_le : β_lo ≤ β := by
    dsimp [β_lo]; linarith [mul_pos (Real.rpow_pos_of_pos hH_pos (-(2 : ℝ))) ht0]
  have hJ'_sub_J : Icc β_lo β ⊆ Icc (criticalCoupling + t) (criticalCoupling + 2 * t) :=
    fun β' hβ' => ⟨hβ_lo_J.1.trans hβ'.1, hβ'.2.trans hβJ.2⟩
  have hm_cmp_J' : ∀ β' ∈ Icc β_lo β,
      spontMag β' ≤ spontMag β ∧
      spontMag β ≤ (1 + η / 2) * spontMag β' ∧
      (1 - η) * spontMag β ≤ spontMag β' := by
    intro β' hβ'
    have hβ'_J := hJ'_sub_J hβ'
    have hgt_lo : criticalCoupling < β_lo := by linarith [hβ_lo_J.1]
    have hgt' : criticalCoupling < β' := by linarith [hβ'_J.1]
    have hmono1 : spontMag β_lo ≤ spontMag β' := h.upstream.mag_monotone hgt_lo hgt' hβ'.1
    have hmono2 : spontMag β' ≤ spontMag β := h.upstream.mag_monotone hgt' hβ_gt hβ'.2
    have hreg2 : spontMag β ≤ (1 + η / 2) * spontMag β_lo := by
      have h1 := hreg.2
      change spontMag β ≤ (1 + c₁ / Real.log H) * spontMag β_lo at h1
      rwa [hc₁_eq_η2] at h1
    have hm_lo_nn : 0 ≤ spontMag β_lo := (hset_J β_lo hβ_lo_J).2.1.le
    have hub : spontMag β ≤ (1 + η / 2) * spontMag β' :=
      hreg2.trans (mul_le_mul_of_nonneg_left hmono1 (by linarith))
    have hlb : (1 - η) * spontMag β ≤ spontMag β' := by
      have h1 := mul_le_mul_of_nonneg_left hub (by linarith [hη_le_θ'16] : 0 ≤ 1 - η)
      have h2 : (1 - η) * ((1 + η / 2) * spontMag β') ≤ spontMag β' := by
        have hm'_nn : 0 ≤ spontMag β' := (hset_J β' hβ'_J).2.1.le
        linarith only [mul_nonneg (sq_nonneg η) hm'_nn, mul_nonneg hη_pos.le hm'_nn]
      exact h1.trans h2
    exact ⟨hmono2, hub, hlb⟩
  -- Key quantitative helper: `C_D * (lam + lam') * A / L ≤ η * spontMag β`:
  have hCD_lam_le : C_D * (lam + lam') * A / L ≤ η * spontMag β := by
    have hAm2 : A = H * spontMag β ^ 2 := by
      change A = (A / spontMag β ^ 2) * spontMag β ^ 2
      exact (div_mul_cancel₀ _ (sq_pos_of_pos hmβ_pos).ne').symm
    have hlhs_eq : C_D * (lam + lam') * A / L =
        (C_D * (Λ_p + Λ'_p) / H) * spontMag β := by
      dsimp [lam, lam', L]; rw [hAm2]
      field_simp [hmβ_pos.ne', hH_pos.ne']
    rw [hlhs_eq]
    refine mul_le_mul_of_nonneg_right ?_ hmβ_pos.le
    rw [div_le_iff₀ hH_pos, hη_eq]
    rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
    have hΛ_sum : Λ_p + Λ'_p ≤ (4 * 10 ^ 8 * P ^ 2 + 10 * P) * (Real.log H) ^ 2 := by
      dsimp [Λ'_p, Λ_p]
      have hlog_le_sq : Real.log H ≤ (Real.log H) ^ 2 := by nlinarith only [hlogH_ge1]
      have h1 : 10 * P * Real.log H ≤ 10 * P * (Real.log H) ^ 2 :=
        mul_le_mul_of_nonneg_left hlog_le_sq (by positivity)
      have h2 : (2000 : ℝ) ^ 2 * (10 * P * Real.log H) ^ 2 =
          4 * 10 ^ 8 * P ^ 2 * (Real.log H) ^ 2 := by ring
      linarith only [h1, h2]
    have h4pow : 4 * 10 ^ 9 * P * (2 + 8 * C_D * (4 * 10 ^ 8 * P ^ 2 + 10 * P)) ≤
        H ^ (1 / 4 : ℝ) := by
      have hH_eta : (4 * 10 ^ 9 * P * (2 + 8 * C_D * (4 * 10 ^ 8 * P ^ 2 + 10 * P))) ^ (4 : ℝ) ≤ H :=
        hH₀_4e9_le.trans hH_ge
      have h1 := Real.rpow_le_rpow (by positivity) hH_eta (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rwa [← Real.rpow_mul (by positivity),
        show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
    calc C_D * (Λ_p + Λ'_p) * (4 * 10 ^ 9 * P * Real.log H)
        ≤ C_D * ((4 * 10 ^ 8 * P ^ 2 + 10 * P) * (Real.log H) ^ 2) *
            (4 * 10 ^ 9 * P * Real.log H) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΛ_sum hC_D.le) (by positivity)
      _ = (4 * 10 ^ 9 * P * C_D * (4 * 10 ^ 8 * P ^ 2 + 10 * P)) *
            ((Real.log H) ^ 2 * Real.log H) := by ring
      _ ≤ (4 * 10 ^ 9 * P * C_D * (4 * 10 ^ 8 * P ^ 2 + 10 * P)) *
            ((64 * H ^ (1 / 4 : ℝ)) * (8 * H ^ (1 / 8 : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hlogH_sq_le_H4 hlogH_le_H8 hlogH_pos.le (by positivity))
            (by positivity)
      _ = 64 * (4 * 10 ^ 9 * P * (8 * C_D * (4 * 10 ^ 8 * P ^ 2 + 10 * P))) *
            H ^ (3 / 8 : ℝ) := by
          have hp : H ^ (1 / 4 : ℝ) * H ^ (1 / 8 : ℝ) = H ^ (3 / 8 : ℝ) := by
            rw [← Real.rpow_add hH_pos]; norm_num
          calc (4 * 10 ^ 9 * P * C_D * (4 * 10 ^ 8 * P ^ 2 + 10 * P)) *
                  ((64 * H ^ (1 / 4 : ℝ)) * (8 * H ^ (1 / 8 : ℝ)))
              = 64 * (4 * 10 ^ 9 * P * (8 * C_D * (4 * 10 ^ 8 * P ^ 2 + 10 * P))) *
                  (H ^ (1 / 4 : ℝ) * H ^ (1 / 8 : ℝ)) := by ring
            _ = _ := by rw [hp]
      _ ≤ H ^ (3 / 8 : ℝ) * H ^ (1 / 4 : ℝ) * H ^ (3 / 8 : ℝ) := by
          have h64 : (64 : ℝ) ≤ H ^ (3 / 8 : ℝ) := by
            have hH_9600 : (9600 : ℝ) ^ (200 : ℝ) ≤ H :=
              hH₀_9600_le.trans hH_ge
            have h96 : (9600 : ℝ) ≤ H ^ (1 / 200 : ℝ) := by
              have h1 := Real.rpow_le_rpow (by positivity) hH_9600 (by norm_num : (0 : ℝ) ≤ 1 / 200)
              rwa [← Real.rpow_mul (by norm_num),
                show (200 : ℝ) * (1 / 200 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
            have h2 := Real.rpow_le_rpow_of_exponent_le hH_ge1
              (show (1 / 200 : ℝ) ≤ (3 / 8 : ℝ) by norm_num)
            linarith only [h96, h2]
          have hmid : 4 * 10 ^ 9 * P * (8 * C_D * (4 * 10 ^ 8 * P ^ 2 + 10 * P)) ≤ H ^ (1 / 4 : ℝ) := by
            have hle_m : 4 * 10 ^ 9 * P * (8 * C_D * (4 * 10 ^ 8 * P ^ 2 + 10 * P)) ≤
                4 * 10 ^ 9 * P * (2 + 8 * C_D * (4 * 10 ^ 8 * P ^ 2 + 10 * P)) :=
              mul_le_mul_of_nonneg_left (by linarith only) (by positivity)
            exact hle_m.trans h4pow
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul h64 hmid (by positivity) (by positivity))
            (Real.rpow_nonneg hH_pos.le _)
      _ = H := by
          rw [← Real.rpow_add hH_pos, ← Real.rpow_add hH_pos]
          norm_num
  -- Equation `(A.19)` (`order:means`): for every `β' ∈ J'`, `0 ≤ a ≤ lam`, `0 ≤ b ≤ lam'`,
  -- and every `u : Λ_box` with `u.1 ∈ cube R_big`:
  -- `spontMag β' ≤ spinMean (J_box β') (g_ab β' a b) u ≤ (1 + 2 * η) * spontMag β ≤ (1 + 4 * η) * spontMag β'`!
  have hmeans_A19 : ∀ β' ∈ Icc β_lo β, ∀ {a b : ℝ},
      0 ≤ a → a ≤ lam → 0 ≤ b → b ≤ lam' →
      ∀ u : Λ_box, u.1 ∈ cube R_big →
        spontMag β' ≤ spinMean (J_box β') (g_ab β' a b) u ∧
        spinMean (J_box β') (g_ab β' a b) u ≤ (1 + 2 * η) * spontMag β ∧
        spinMean (J_box β') (g_ab β' a b) u ≤ (1 + 4 * η) * spontMag β' := by
    intro β' hβ' a b ha0 ha_ub hb0 hb_ub u hu_R
    have hβ'_J := hJ'_sub_J hβ'
    obtain ⟨hβ'_gt, hmβ'_pos, _, hr_le_N', _⟩ := hset_J β' hβ'_J
    obtain ⟨hplus_β', htrans_β', _, hfactc_β', _, _, _⟩ := hJ_all β' hβ'_J
    have hβ'_nn : 0 ≤ β' := criticalCoupling_nonneg.trans hβ'_gt.le
    have hJ'_nn : ∀ v₁ v₂ : Λ_box, 0 ≤ J_box β' v₁ v₂ := fun v₁ v₂ => by
      dsimp [J_box]; unfold coupling; split_ifs; exact hβ'_nn; exact le_rfl
    have hg0_nn : ∀ v : Λ_box, 0 ≤ boundaryField β' Λ_box (fun _ => 1) v.1 := fun v => by
      unfold boundaryField; exact mul_nonneg hβ'_nn (Finset.sum_nonneg fun _ _ => zero_le_one)
    -- Lower bound `spontMag β' ≤ plusBoxMean β' Λ_box u ≤ spinMean (J_box β') (g_ab β' a b) u`:
    have hplus_lb : spontMag β' ≤ spinMean (J_box β') (g_ab β' 0 0) u := by
      have ht_u := tendsto_integral_of_bounded hplus_β' (continuous_spin_at u.1)
        (fun σ => by rw [abs_spin_eq_one])
      simp_rw [integral_plusBoxLaw_eq] at ht_u
      rw [show (∫ σ, spin (σ u.1) ∂(plusState β' : Measure (Site → Bool))) = spontMag β' from
        plusExpect_spin_eq_spontMag htrans_β' u.1] at ht_u
      refine le_of_tendsto ht_u ?_
      filter_upwards [Filter.eventually_ge_atTop (M_box + 2)] with n hn
      have hcube_eq : ∀ m : ℕ, cube m = closedCube 0 m := fun m => by unfold cube closedCube; simp
      have hsub_n : Λ_box ⊆ cube n := hcube_mono (by omega)
      have hnb_n : ∀ q ∈ Λ_box, neighbours q ⊆ cube n := by
        intro q hq; rw [hcube_eq]
        have h1 := closedCube_neighbours_subset 0 M_box (by rwa [← hcube_eq])
        exact h1.trans (AppA1Local261GProof.closedCube_mono 0 (by omega))
      have hanti := (plusBox_pair_and_mean_antitone hβ'_nn hsub_n hnb_n).2 u.1 u.2
      refine hanti.2.trans_eq ?_
      unfold boxMean boxExpect spinMean
      simp [g_ab, J_box, extend, u.2]
    have hmono_00 : spinMean (J_box β') (g_ab β' 0 0) u ≤ spinMean (J_box β') (g_ab β' a b) u :=
      spinMean_mono _ hJ'_nn (fun v => by
        dsimp [g_ab]
        linarith [mul_nonneg ha0 (hprop_L.2.2.2.2.2.2.1 v.1),
          mul_nonneg hb0 (hprop_L'.2.2.2.2.2.2.1 v.1)]) u
    -- Upper bound on `spinMean (J_box β') (g_ab β' 0 0) u ≤ (1 + η) * spontMag β` via `β' ≤ β`:
    have hplus_ub : spinMean (J_box β') (g_ab β' 0 0) u ≤ (1 + η) * spontMag β := by
      have hsp : (spinProd (Pi.single u 1) : (Λ_box → Bool) → ℝ) = (fun ξ => spin (ξ u)) :=
        funext (spinProd_single u)
      have hmono_β := gibbsMean_spinProd_mono (J_box β') (J_box β) hJ'_nn
        (fun v₁ v₂ => by dsimp [J_box]; unfold coupling; split_ifs; exact hβ'.2; exact le_rfl)
        (g_ab β' 0 0) (g_ab β 0 0)
        (fun v => by dsimp [g_ab]; simp only [zero_mul, add_zero]; exact hg0_nn v)
        (fun v => by
          dsimp [g_ab]; simp only [zero_mul, add_zero]; unfold boundaryField
          exact mul_le_mul_of_nonneg_right hβ'.2 (Finset.sum_nonneg fun _ _ => zero_le_one))
        (Pi.single u 1)
      rw [hsp] at hmono_β
      refine hmono_β.trans ?_
      have heq_p : gibbsMean (J_box β) (g_ab β 0 0) (fun ξ => spin (ξ u)) =
          plusBoxExpect β Λ_box (fun σ => spin (σ u.1)) := by
        unfold plusBoxExpect boxExpect
        simp [g_ab, J_box, extend, u.2]
      rw [heq_p]
      exact hmean_β_ub u.1 hu_R
    -- Increment from `(0, 0)` to `(a, b)` via MVT + `ghs_cov_antitone_field` + `plusBoxCov_le_truncPair`:
    let h_tilt (v : Λ_box) : ℝ := a * islandWeight K₀ r L v.1 + b * islandWeight K₀ r L' v.1
    have hh_tilt_nn : ∀ v : Λ_box, 0 ≤ h_tilt v := fun v =>
      add_nonneg (mul_nonneg ha0 (hprop_L.2.2.2.2.2.2.1 v.1))
        (mul_nonneg hb0 (hprop_L'.2.2.2.2.2.2.1 v.1))
    have hinc :
        spinMean (J_box β') (g_ab β' a b) u - spinMean (J_box β') (g_ab β' 0 0) u ≤
        C_D * (lam + lam') * A / L := by
      let f_s (s : ℝ) : ℝ :=
        gibbsMean (J_box β') (fun v => boundaryField β' Λ_box (fun _ => 1) v.1 + s * h_tilt v)
          (fun ξ => spin (ξ u))
      have hdf : ∀ s ∈ Icc (0 : ℝ) 1,
          HasDerivAt f_s
            (gibbsCov (J_box β')
              (fun v => boundaryField β' Λ_box (fun _ => 1) v.1 + s * h_tilt v)
              (fun ξ => spin (ξ u)) (linearSpin h_tilt)) s :=
        fun s _ => hasDerivAt_gibbsMean_add_field (J_box β') _ h_tilt _ s
      have hderiv_ub : ∀ s ∈ Icc (0 : ℝ) 1,
          gibbsCov (J_box β')
            (fun v => boundaryField β' Λ_box (fun _ => 1) v.1 + s * h_tilt v)
            (fun ξ => spin (ξ u)) (linearSpin h_tilt) ≤
          C_D * (lam + lam') * A / L := by
        intro s hs
        have hlin_c :
            gibbsCov (J_box β')
              (fun v => boundaryField β' Λ_box (fun _ => 1) v.1 + s * h_tilt v)
              (fun ξ => spin (ξ u)) (linearSpin h_tilt) =
            ∑ v : Λ_box, h_tilt v *
              gibbsCov (J_box β')
                (fun w => boundaryField β' Λ_box (fun _ => 1) w.1 + s * h_tilt w)
                (fun ξ => spin (ξ u)) (fun ξ => spin (ξ v)) := by
          unfold gibbsCov
          have h1 : gibbsMean (J_box β')
              (fun w => boundaryField β' Λ_box (fun _ => 1) w.1 + s * h_tilt w)
              (fun ξ => spin (ξ u) * linearSpin h_tilt ξ) =
              ∑ v : Λ_box, h_tilt v * gibbsMean (J_box β')
                (fun w => boundaryField β' Λ_box (fun _ => 1) w.1 + s * h_tilt w)
                (fun ξ => spin (ξ u) * spin (ξ v)) := by
            have hf : (fun ξ : Λ_box → Bool => spin (ξ u) * linearSpin h_tilt ξ) =
                fun ξ => ∑ v : Λ_box, h_tilt v * (spin (ξ u) * spin (ξ v)) := by
              funext ξ; unfold linearSpin; rw [Finset.mul_sum]; congr 1; ext v; ring
            rw [hf, gibbsMean_sum]
            exact Finset.sum_congr rfl fun v _ => gibbsMean_const_mul _ _ _ _
          have h2 := gibbsMean_linearSpin (J_box β')
            (fun w => boundaryField β' Λ_box (fun _ => 1) w.1 + s * h_tilt w) h_tilt
          unfold spinMean at h2
          rw [h1, h2, Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ => by ring
        rw [hlin_c]
        have hstep_v : ∀ v : Λ_box,
            gibbsCov (J_box β')
              (fun w => boundaryField β' Λ_box (fun _ => 1) w.1 + s * h_tilt w)
              (fun ξ => spin (ξ u)) (fun ξ => spin (ξ v)) ≤ truncPair β' u.1 v.1 := by
          intro v
          have hghs := ghs_cov_antitone_field (J_box β') hJ'_nn
            (fun w => boundaryField β' Λ_box (fun _ => 1) w.1)
            (fun w => s * h_tilt w) hg0_nn (fun w => mul_nonneg hs.1 (hh_tilt_nn w)) u v
          have hpbc : gibbsCov (J_box β') (fun w => boundaryField β' Λ_box (fun _ => 1) w.1)
              (fun ξ => spin (ξ u)) (fun ξ => spin (ξ v)) = plusBoxCov β' Λ_box u.1 v.1 := by
            unfold plusBoxCov plusBoxExpect boxExpect gibbsCov
            simp [J_box, extend, u.2, v.2]
          rw [hpbc] at hghs
          exact hghs.trans (plusBoxCov_le_truncPair hβ'_nn hplus_β' htrans_β' Λ_box u.2 v.2)
        calc ∑ v : Λ_box, h_tilt v *
                gibbsCov (J_box β')
                  (fun w => boundaryField β' Λ_box (fun _ => 1) w.1 + s * h_tilt w)
                  (fun ξ => spin (ξ u)) (fun ξ => spin (ξ v))
            ≤ ∑ v : Λ_box, h_tilt v * truncPair β' u.1 v.1 :=
              Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hstep_v v) (hh_tilt_nn v)
          _ = a * (∑ v : Λ_box, islandWeight K₀ r L v.1 * truncPair β' u.1 v.1) +
              b * (∑ v : Λ_box, islandWeight K₀ r L' v.1 * truncPair β' u.1 v.1) := by
              dsimp [h_tilt]
              simp_rw [add_mul, mul_assoc]
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          _ = a * (∑ y ∈ islandSites K₀ r L, islandWeight K₀ r L y * truncPair β' u.1 y) +
              b * (∑ y ∈ islandSites K₀ r L', islandWeight K₀ r L' y * truncPair β' u.1 y) := by
              have hsubL : (∑ v : Λ_box, islandWeight K₀ r L v.1 * truncPair β' u.1 v.1) =
                  ∑ y ∈ islandSites K₀ r L, islandWeight K₀ r L y * truncPair β' u.1 y := by
                rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun v : Λ_box => v.1 ∈ islandSites K₀ r L)
                  (s₂ := Finset.univ) (Finset.subset_univ _)]
                · exact Finset.sum_bij (fun (v : Λ_box) _ => v.1)
                    (fun v hv => (Finset.mem_filter.mp hv).2)
                    (fun v₁ _ v₂ _ h => Subtype.ext h)
                    (fun y hy => ⟨⟨y, hisl_L_Λ hy⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩)
                    (fun _ _ => rfl)
                · intro v _ hv_not
                  rw [hprop_L.2.2.2.2.2.2.2.1 v.1 fun hy =>
                    hv_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩), zero_mul]
              have hsubL' : (∑ v : Λ_box, islandWeight K₀ r L' v.1 * truncPair β' u.1 v.1) =
                  ∑ y ∈ islandSites K₀ r L', islandWeight K₀ r L' y * truncPair β' u.1 y := by
                rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun v : Λ_box => v.1 ∈ islandSites K₀ r L')
                  (s₂ := Finset.univ) (Finset.subset_univ _)]
                · exact Finset.sum_bij (fun (v : Λ_box) _ => v.1)
                    (fun v hv => (Finset.mem_filter.mp hv).2)
                    (fun v₁ _ v₂ _ h => Subtype.ext h)
                    (fun y hy => ⟨⟨y, hisl_L'_Λ hy⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩)
                    (fun _ _ => rfl)
                · intro v _ hv_not
                  rw [hprop_L'.2.2.2.2.2.2.2.1 v.1 fun hy =>
                    hv_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩), zero_mul]
              rw [hsubL, hsubL']
          _ ≤ a * (C_D * A / L) + b * (C_D * A / L') := by
              have hcL := (hfactc_β' r L (islandSites K₀ r L) (islandWeight K₀ r L) hr1 hr_le_N'
                (by linarith [hL_40K, show (1000 : ℝ) ≤ (K₀ : ℝ) by exact_mod_cast hK₀])
                hprop_L.2.2.2.2.2.2.1 hprop_L.2.2.2.2.2.2.2.2.1
                (fun y _ => hprop_L.2.2.2.2.2.2.2.2.2.1 y)).1 u.1
              have hcL' := (hfactc_β' r L' (islandSites K₀ r L') (islandWeight K₀ r L') hr1 hr_le_N'
                (by linarith [hL'_40K, show (1000 : ℝ) ≤ (K₀ : ℝ) by exact_mod_cast hK₀])
                hprop_L'.2.2.2.2.2.2.1 hprop_L'.2.2.2.2.2.2.2.2.1
                (fun y _ => hprop_L'.2.2.2.2.2.2.2.2.2.1 y)).1 u.1
              exact add_le_add (mul_le_mul_of_nonneg_left hcL ha0)
                (mul_le_mul_of_nonneg_left hcL' hb0)
          _ ≤ lam * (C_D * A / L) + lam' * (C_D * A / L) := by
              have hL_pos : 0 < L := by dsimp [L]; positivity
              exact add_le_add (mul_le_mul_of_nonneg_right ha_ub (by positivity))
                (mul_le_mul hb_ub (div_le_div_of_nonneg_left (by positivity) hL_pos hLL')
                  (by positivity) hlam'_pos.le)
          _ = C_D * (lam + lam') * A / L := by ring
      have hmvt := mvt_sub_le zero_le_one hdf hderiv_ub
      have hf1 : f_s 1 = spinMean (J_box β') (g_ab β' a b) u := by
        dsimp [f_s, spinMean]; congr 1; funext v; dsimp [g_ab, h_tilt]; ring
      have hf0 : f_s 0 = spinMean (J_box β') (g_ab β' 0 0) u := by
        dsimp [f_s, spinMean]; congr 1; funext v; dsimp [g_ab, h_tilt]; ring
      rw [hf1, hf0] at hmvt
      linarith
    have hub_β : spinMean (J_box β') (g_ab β' a b) u ≤ (1 + 2 * η) * spontMag β := by
      linarith [hplus_ub, hinc, hCD_lam_le]
    have hub_β' : spinMean (J_box β') (g_ab β' a b) u ≤ (1 + 4 * η) * spontMag β' := by
      have hreg' := (hm_cmp_J' β' hβ').2.1
      have hm'_nn : 0 ≤ spontMag β' := hmβ'_pos.le
      have h1 := hub_β.trans (mul_le_mul_of_nonneg_left hreg' (by linarith))
      have h2 : (1 + 2 * η) * ((1 + η / 2) * spontMag β') ≤ (1 + 4 * η) * spontMag β' := by
        have hη1 : η ≤ 1 := by linarith only [hη_le_θ'16]
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hm'_nn
        linarith only [hη_pos, mul_le_mul_of_nonneg_left hη1 hη_pos.le]
      exact h1.trans h2
    exact ⟨hplus_lb.trans hmono_00, hub_β, hub_β'⟩
  -- Equation `(A.20)` (`order:phiplus`) and `D(β') ≥ 0` for all `β' ∈ J'`:
  have hφ00 : ∀ β' : ℝ, φ β' 0 0 = 0 := fun β' => by
    rw [hφ_eq_logZ]
    have hg00 : g_ab β' 0 0 = fun u => boundaryField β' Λ_box (fun _ => 1) u.1 := by
      funext u; dsimp [g_ab]; ring
    rw [hg00, sub_self]
  have hφ_bounds_A20 : ∀ β' ∈ Icc β_lo β,
      (1 - η) * (Λ_p + Λ'_p) ≤ φ β' lam lam' ∧
      φ β' lam lam' ≤ (1 + 2 * η) * (Λ_p + Λ'_p) ∧
      φ β' 0 lam' ≤ (1 + 2 * η) * Λ'_p ∧
      0 ≤ φ β' lam lam' - φ β' (-lam) lam' := by
    intro β' hβ'
    have hβ'_J := hJ'_sub_J hβ'
    have hβ'_nn : 0 ≤ β' := criticalCoupling_nonneg.trans (hset_J β' hβ'_J).1.le
    have hJ'_nn : ∀ v₁ v₂ : Λ_box, 0 ≤ J_box β' v₁ v₂ := fun v₁ v₂ => by
      dsimp [J_box]; unfold coupling; split_ifs; exact hβ'_nn; exact le_rfl
    -- Bounds on `E_{a, b}[S_L]` and `E_{a, b}[S_{L'}]` for `0 ≤ a ≤ lam`, `0 ≤ b ≤ lam'`:
    have hEL_bounds : ∀ {a b : ℝ}, 0 ≤ a → a ≤ lam → 0 ≤ b → b ≤ lam' →
        spontMag β' ≤ gibbsMean (J_box β') (g_ab β' a b)
          (linearSpin (fun u : Λ_box => islandWeight K₀ r L u.1)) ∧
        gibbsMean (J_box β') (g_ab β' a b)
          (linearSpin (fun u : Λ_box => islandWeight K₀ r L u.1)) ≤ (1 + 2 * η) * spontMag β := by
      intro a b ha0 ha1 hb0 hb1
      rw [gibbsMean_linearSpin]
      have hsum_V : ∑ u : Λ_box, islandWeight K₀ r L u.1 = 1 := by
        rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun u : Λ_box => u.1 ∈ islandSites K₀ r L)
          (s₂ := Finset.univ) (Finset.subset_univ _)]
        · exact (Finset.sum_bij (fun (u : Λ_box) _ => u.1)
            (fun u hu => (Finset.mem_filter.mp hu).2)
            (fun u₁ _ u₂ _ h => Subtype.ext h)
            (fun x hx => ⟨⟨x, hisl_L_Λ hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩)
            (fun _ _ => rfl)).trans hprop_L.2.2.2.2.2.2.2.2.1
        · intro u _ hu_not
          exact hprop_L.2.2.2.2.2.2.2.1 u.1 fun hx =>
            hu_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
      refine ⟨?_, ?_⟩
      · calc spontMag β' = (∑ u : Λ_box, islandWeight K₀ r L u.1) * spontMag β' := by
              rw [hsum_V, one_mul]
          _ = ∑ u : Λ_box, islandWeight K₀ r L u.1 * spontMag β' := Finset.sum_mul _ _ _
          _ ≤ ∑ u : Λ_box, islandWeight K₀ r L u.1 * spinMean (J_box β') (g_ab β' a b) u := by
              refine Finset.sum_le_sum fun u _ => ?_
              by_cases hu : u.1 ∈ islandSites K₀ r L
              · exact mul_le_mul_of_nonneg_left
                  (hmeans_A19 β' hβ' ha0 ha1 hb0 hb1 u (hisl_L_sub_Rbig hu)).1
                  (hprop_L.2.2.2.2.2.2.1 u.1)
              · rw [hprop_L.2.2.2.2.2.2.2.1 u.1 hu, zero_mul, zero_mul]
      · calc ∑ u : Λ_box, islandWeight K₀ r L u.1 * spinMean (J_box β') (g_ab β' a b) u
            ≤ ∑ u : Λ_box, islandWeight K₀ r L u.1 * ((1 + 2 * η) * spontMag β) := by
              refine Finset.sum_le_sum fun u _ => ?_
              by_cases hu : u.1 ∈ islandSites K₀ r L
              · exact mul_le_mul_of_nonneg_left
                  (hmeans_A19 β' hβ' ha0 ha1 hb0 hb1 u (hisl_L_sub_Rbig hu)).2.1
                  (hprop_L.2.2.2.2.2.2.1 u.1)
              · rw [hprop_L.2.2.2.2.2.2.2.1 u.1 hu, zero_mul, zero_mul]
          _ = (∑ u : Λ_box, islandWeight K₀ r L u.1) * ((1 + 2 * η) * spontMag β) :=
              (Finset.sum_mul _ _ _).symm
          _ = (1 + 2 * η) * spontMag β := by rw [hsum_V, one_mul]
    have hEL'_bounds : ∀ {a b : ℝ}, 0 ≤ a → a ≤ lam → 0 ≤ b → b ≤ lam' →
        spontMag β' ≤ gibbsMean (J_box β') (g_ab β' a b)
          (linearSpin (fun u : Λ_box => islandWeight K₀ r L' u.1)) ∧
        gibbsMean (J_box β') (g_ab β' a b)
          (linearSpin (fun u : Λ_box => islandWeight K₀ r L' u.1)) ≤ (1 + 2 * η) * spontMag β := by
      intro a b ha0 ha1 hb0 hb1
      rw [gibbsMean_linearSpin]
      have hsum_V' : ∑ u : Λ_box, islandWeight K₀ r L' u.1 = 1 := by
        rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun u : Λ_box => u.1 ∈ islandSites K₀ r L')
          (s₂ := Finset.univ) (Finset.subset_univ _)]
        · exact (Finset.sum_bij (fun (u : Λ_box) _ => u.1)
            (fun u hu => (Finset.mem_filter.mp hu).2)
            (fun u₁ _ u₂ _ h => Subtype.ext h)
            (fun x hx => ⟨⟨x, hisl_L'_Λ hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩)
            (fun _ _ => rfl)).trans hprop_L'.2.2.2.2.2.2.2.2.1
        · intro u _ hu_not
          exact hprop_L'.2.2.2.2.2.2.2.1 u.1 fun hx =>
            hu_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
      refine ⟨?_, ?_⟩
      · calc spontMag β' = (∑ u : Λ_box, islandWeight K₀ r L' u.1) * spontMag β' := by
              rw [hsum_V', one_mul]
          _ = ∑ u : Λ_box, islandWeight K₀ r L' u.1 * spontMag β' := Finset.sum_mul _ _ _
          _ ≤ ∑ u : Λ_box, islandWeight K₀ r L' u.1 * spinMean (J_box β') (g_ab β' a b) u := by
              refine Finset.sum_le_sum fun u _ => ?_
              by_cases hu : u.1 ∈ islandSites K₀ r L'
              · exact mul_le_mul_of_nonneg_left
                  (hmeans_A19 β' hβ' ha0 ha1 hb0 hb1 u (hisl_L'_sub_Rbig hu)).1
                  (hprop_L'.2.2.2.2.2.2.1 u.1)
              · rw [hprop_L'.2.2.2.2.2.2.2.1 u.1 hu, zero_mul, zero_mul]
      · calc ∑ u : Λ_box, islandWeight K₀ r L' u.1 * spinMean (J_box β') (g_ab β' a b) u
            ≤ ∑ u : Λ_box, islandWeight K₀ r L' u.1 * ((1 + 2 * η) * spontMag β) := by
              refine Finset.sum_le_sum fun u _ => ?_
              by_cases hu : u.1 ∈ islandSites K₀ r L'
              · exact mul_le_mul_of_nonneg_left
                  (hmeans_A19 β' hβ' ha0 ha1 hb0 hb1 u (hisl_L'_sub_Rbig hu)).2.1
                  (hprop_L'.2.2.2.2.2.2.1 u.1)
              · rw [hprop_L'.2.2.2.2.2.2.2.1 u.1 hu, zero_mul, zero_mul]
          _ = (∑ u : Λ_box, islandWeight K₀ r L' u.1) * ((1 + 2 * η) * spontMag β) :=
              (Finset.sum_mul _ _ _).symm
          _ = (1 + 2 * η) * spontMag β := by rw [hsum_V', one_mul]
    have h0_lam'_ub : φ β' 0 lam' ≤ (1 + 2 * η) * Λ'_p := by
      have hmvt := mvt_sub_le hlam'_pos.le (fun b _ => hd_φ_b β' 0 b)
        (fun b hb => (hEL'_bounds le_rfl hlam_pos.le hb.1 hb.2).2)
      rw [hφ00 β', sub_zero, sub_zero] at hmvt
      have hprod : (1 + 2 * η) * spontMag β * lam' = (1 + 2 * η) * Λ'_p := by
        dsimp [lam']; field_simp [hmβ_pos.ne']
      linarith
    have h0_lam'_lb : spontMag β' * lam' ≤ φ β' 0 lam' := by
      have hmvt := mvt_le_sub hlam'_pos.le (fun b _ => hd_φ_b β' 0 b)
        (fun b hb => (hEL'_bounds le_rfl hlam_pos.le hb.1 hb.2).1)
      rw [hφ00 β', sub_zero, sub_zero] at hmvt
      exact hmvt
    have hlam_lam'_ub : φ β' lam lam' ≤ (1 + 2 * η) * (Λ_p + Λ'_p) := by
      have hmvt := mvt_sub_le hlam_pos.le (fun a _ => hd_φ_a β' a lam')
        (fun a ha => (hEL_bounds ha.1 ha.2 hlam'_pos.le le_rfl).2)
      rw [sub_zero] at hmvt
      have hprod : (1 + 2 * η) * spontMag β * lam = (1 + 2 * η) * Λ_p := by
        dsimp [lam]; field_simp [hmβ_pos.ne']
      linarith
    have hlam_lam'_lb : (1 - η) * (Λ_p + Λ'_p) ≤ φ β' lam lam' := by
      have hmvt := mvt_le_sub hlam_pos.le (fun a _ => hd_φ_a β' a lam')
        (fun a ha => (hEL_bounds ha.1 ha.2 hlam'_pos.le le_rfl).1)
      rw [sub_zero] at hmvt
      have hm_lb := (hm_cmp_J' β' hβ').2.2
      have hprod : (1 - η) * spontMag β * (lam + lam') = (1 - η) * (Λ_p + Λ'_p) := by
        dsimp [lam, lam']; field_simp [hmβ_pos.ne']
      rw [← hprod]
      refine (mul_le_mul_of_nonneg_right hm_lb (add_nonneg hlam_pos.le hlam'_pos.le)).trans ?_
      rw [mul_add]
      exact (add_le_add hmvt h0_lam'_lb).trans_eq (sub_add_cancel _ _)
    -- Nonnegativity of `D(β') = φ β' lam lam' - φ β' (-lam) lam'` via `ginibre_abs_one_two_three_le`:
    have hD_nn : 0 ≤ φ β' lam lam' - φ β' (-lam) lam' := by
      let f_D (a : ℝ) : ℝ := φ β' a lam' - φ β' (-a) lam'
      have hdf_D : ∀ a ∈ Icc (0 : ℝ) lam,
          HasDerivAt f_D
            (gibbsMean (J_box β') (g_ab β' a lam')
              (linearSpin (fun u : Λ_box => islandWeight K₀ r L u.1)) +
             gibbsMean (J_box β') (g_ab β' (-a) lam')
              (linearSpin (fun u : Λ_box => islandWeight K₀ r L u.1))) a := by
        intro a _
        have h1 := hd_φ_a β' a lam'
        have h2 : HasDerivAt (fun s : ℝ => φ β' (-s) lam')
            (gibbsMean (J_box β') (g_ab β' (-a) lam')
              (linearSpin (fun u : Λ_box => islandWeight K₀ r L u.1)) * (-1)) a :=
          (hd_φ_a β' (-a) lam').comp a (hasDerivAt_id a).neg
        exact (h1.sub h2).congr_deriv (by ring)
      have hderiv_nn : ∀ a ∈ Icc (0 : ℝ) lam,
          0 ≤ gibbsMean (J_box β') (g_ab β' a lam')
              (linearSpin (fun u : Λ_box => islandWeight K₀ r L u.1)) +
             gibbsMean (J_box β') (g_ab β' (-a) lam')
              (linearSpin (fun u : Λ_box => islandWeight K₀ r L u.1)) := by
        intro a ha
        rw [gibbsMean_linearSpin, gibbsMean_linearSpin, ← Finset.sum_add_distrib]
        refine Finset.sum_nonneg fun u _ => ?_
        rw [← mul_add]
        refine mul_nonneg (hprop_L.2.2.2.2.2.2.1 u.1) ?_
        have hgin := (ginibre_abs_one_two_three_le (J_box β') hJ'_nn
          (g_ab β' a lam') (g_ab β' (-a) lam')
          (fun v => by
            dsimp [g_ab]
            have h0 : 0 ≤ boundaryField β' Λ_box (fun _ => 1) v.1 +
                lam' * islandWeight K₀ r L' v.1 := by
              unfold boundaryField
              exact add_nonneg (mul_nonneg hβ'_nn (Finset.sum_nonneg fun _ _ => zero_le_one))
                (mul_nonneg hlam'_pos.le (hprop_L'.2.2.2.2.2.2.1 v.1))
            have h1 : 0 ≤ a * islandWeight K₀ r L v.1 :=
              mul_nonneg ha.1 (hprop_L.2.2.2.2.2.2.1 v.1)
            rw [abs_le]; constructor <;> linarith) u u u).1
        linarith [(abs_le.mp hgin).1]
      have hmvt := mvt_le_sub hlam_pos.le hdf_D hderiv_nn
      have hf0 : f_D 0 = 0 := by dsimp [f_D]; simp
      rw [hf0, zero_mul, sub_zero] at hmvt
      exact hmvt
    exact ⟨hlam_lam'_lb, hlam_lam'_ub, h0_lam'_ub, hD_nn⟩
  -- Case split on eq. `(A.22)` (`order:one`):
  by_cases hone_good : ∃ β' ∈ Icc β_lo β, φ β' (-lam) lam' ≤ Λ'_p - (9 / 10 : ℝ) * Λ_p
  · obtain ⟨β', hβ', hφ_one⟩ := hone_good
    obtain ⟨hφ'_lb, _, _, _⟩ := hφ_bounds_A20 β' hβ'
    obtain ⟨_, hφβ_ub, _, _⟩ := hφ_bounds_A20 β ⟨hβ_lo_le, le_rfl⟩
    have hD_β'_le : φ β lam lam' - φ β' lam lam' ≤ 3 * η * (Λ_p + Λ'_p) := by linarith
    -- Wait: `φ β (-lam) lam' = φ β lam lam' - D(β)`, and `D(β') ≤ D(β)` because `D' ≥ 0`!
    -- Let's prove `D(β') ≤ D(β)` directly from `D'(s) ≥ 0` on `[β', β]`!
    let E_energy (ξ : Λ_box → Bool) : ℝ :=
      (1 / 2 : ℝ) * (∑ u : Λ_box, ∑ w : Λ_box,
        if Adjacent u.1 w.1 then spin (ξ u) * spin (ξ w) else 0) +
      ∑ u : Λ_box, (∑ _y ∈ neighbours u.1 \ Λ_box, (1 : ℝ)) * spin (ξ u)
    let D_fn (s : ℝ) : ℝ := φ s lam lam' - φ s (-lam) lam'
    have hD_deriv : ∀ s : ℝ,
        HasDerivAt D_fn
          (gibbsMean (J_box s) (g_ab s lam lam') E_energy -
           gibbsMean (J_box s) (g_ab s (-lam) lam') E_energy) s := by
      intro s
      have hlogZ_d : ∀ a_c : ℝ,
          HasDerivAt (fun s' => Real.log (partitionFn (J_box s') (g_ab s' a_c lam')))
            (gibbsMean (J_box s) (g_ab s a_c lam') E_energy) s := by
        intro a_c
        let H_fix (ξ : Λ_box → Bool) : ℝ :=
          ∑ u : Λ_box, (a_c * islandWeight K₀ r L u.1 + lam' * islandWeight K₀ r L' u.1) * spin (ξ u)
        have hw_s : ∀ (s' : ℝ) (ξ : Λ_box → Bool),
            weight (J_box s') (g_ab s' a_c lam') ξ =
            Real.exp (s' * E_energy ξ + H_fix ξ) := by
          intro s' ξ; rw [weight]; congr 1
          unfold interaction
          dsimp only [E_energy, H_fix, J_box, g_ab]
          have h1 : (∑ u : Λ_box, ∑ w : Λ_box, coupling s' u.1 w.1 * (spin (ξ u) * spin (ξ w))) =
              s' * ∑ u : Λ_box, ∑ w : Λ_box,
                if Adjacent u.1 w.1 then spin (ξ u) * spin (ξ w) else 0 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun w _ => ?_
            unfold coupling; split_ifs <;> ring
          have h2 : (∑ u : Λ_box,
              (boundaryField s' Λ_box (fun _ => 1) u.1 + a_c * islandWeight K₀ r L u.1 +
                lam' * islandWeight K₀ r L' u.1) * spin (ξ u)) =
              s' * (∑ u : Λ_box, (∑ _y ∈ neighbours u.1 \ Λ_box, (1 : ℝ)) * spin (ξ u)) +
              ∑ u : Λ_box, (a_c * islandWeight K₀ r L u.1 + lam' * islandWeight K₀ r L' u.1) *
                spin (ξ u) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun u _ => ?_
            unfold boundaryField; ring
          rw [h1, h2]; ring
        have hZ_d : HasDerivAt (fun s' => partitionFn (J_box s') (g_ab s' a_c lam'))
            (∑ ξ : Λ_box → Bool, weight (J_box s) (g_ab s a_c lam') ξ * E_energy ξ) s := by
          unfold partitionFn
          refine HasDerivAt.fun_sum fun ξ _ => ?_
          have hfn_s : (fun s' => weight (J_box s') (g_ab s' a_c lam') ξ) =
              (fun s' => Real.exp (s' * E_energy ξ + H_fix ξ)) :=
            funext fun s' => hw_s s' ξ
          rw [hfn_s]
          have hexp := (((hasDerivAt_id s).mul_const (E_energy ξ)).add_const (H_fix ξ)).exp
          exact hexp.congr_deriv (by simp only [id, one_mul, hw_s s ξ])
        exact (hZ_d.log (partitionFn_pos _ _).ne').congr_deriv (by unfold gibbsMean; rfl)
      have hD_eq : D_fn = fun s' =>
          Real.log (partitionFn (J_box s') (g_ab s' lam lam')) -
          Real.log (partitionFn (J_box s') (g_ab s' (-lam) lam')) := by
        funext s'; dsimp [D_fn]; rw [hφ_eq_logZ, hφ_eq_logZ]; ring
      rw [hD_eq]
      exact (hlogZ_d lam).sub (hlogZ_d (-lam))
    have hD'_nn : ∀ s ∈ Icc β' β,
        0 ≤ gibbsMean (J_box s) (g_ab s lam lam') E_energy -
            gibbsMean (J_box s) (g_ab s (-lam) lam') E_energy := by
      intro s hs
      have hs_J : s ∈ Icc (criticalCoupling + t) (criticalCoupling + 2 * t) :=
        hJ'_sub_J ⟨hβ'.1.trans hs.1, hs.2⟩
      have hs_nn : 0 ≤ s := criticalCoupling_nonneg.trans (hset_J s hs_J).1.le
      have hJs_nn : ∀ v₁ v₂ : Λ_box, 0 ≤ J_box s v₁ v₂ := fun v₁ v₂ => by
        dsimp [J_box]; unfold coupling; split_ifs; exact hs_nn; exact le_rfl
      have hfield_abs : ∀ v : Λ_box, |g_ab s (-lam) lam' v| ≤ g_ab s lam lam' v := fun v => by
        dsimp [g_ab]
        have h0 : 0 ≤ boundaryField s Λ_box (fun _ => 1) v.1 + lam' * islandWeight K₀ r L' v.1 := by
          unfold boundaryField
          exact add_nonneg (mul_nonneg hs_nn (Finset.sum_nonneg fun _ _ => zero_le_one))
            (mul_nonneg hlam'_pos.le (hprop_L'.2.2.2.2.2.2.1 v.1))
        have h1 : 0 ≤ lam * islandWeight K₀ r L v.1 :=
          mul_nonneg hlam_pos.le (hprop_L.2.2.2.2.2.2.1 v.1)
        rw [abs_le]; constructor <;> linarith
      have hexp_E : ∀ g_f : Λ_box → ℝ,
          gibbsMean (J_box s) g_f E_energy =
          (1 / 2 : ℝ) * (∑ u : Λ_box, ∑ w : Λ_box,
            if Adjacent u.1 w.1 then
              gibbsMean (J_box s) g_f (fun ξ => spin (ξ u) * spin (ξ w))
            else 0) +
          ∑ u : Λ_box, (∑ _y ∈ neighbours u.1 \ Λ_box, (1 : ℝ)) *
            spinMean (J_box s) g_f u := by
        intro g_f
        dsimp [E_energy]
        have hadd_m : ∀ A_f B_f : (Λ_box → Bool) → ℝ,
            gibbsMean (J_box s) g_f (fun ξ => A_f ξ + B_f ξ) =
            gibbsMean (J_box s) g_f A_f + gibbsMean (J_box s) g_f B_f := fun A_f B_f => by
          unfold gibbsMean; simp_rw [mul_add]; rw [Finset.sum_add_distrib, add_div]
        rw [hadd_m, gibbsMean_const_mul, gibbsMean_sum, gibbsMean_sum]
        congr 2
        · refine Finset.sum_congr rfl fun u _ => ?_
          rw [gibbsMean_sum]
          refine Finset.sum_congr rfl fun w _ => ?_
          split_ifs
          · rfl
          · exact gibbsMean_const _ _ 0
        · funext u
          exact gibbsMean_const_mul (J_box s) g_f _ (fun ξ => spin (ξ u))
      rw [hexp_E, hexp_E]
      have h1 : 0 ≤ ∑ u : Λ_box, ∑ w : Λ_box,
          ((if Adjacent u.1 w.1 then
            gibbsMean (J_box s) (g_ab s lam lam') (fun ξ => spin (ξ u) * spin (ξ w)) else 0) -
           (if Adjacent u.1 w.1 then
            gibbsMean (J_box s) (g_ab s (-lam) lam') (fun ξ => spin (ξ u) * spin (ξ w)) else 0)) := by
        refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun w _ => ?_
        split_ifs
        · exact (abs_nonneg _).trans
            (lebowitz_pfister_proof (J_box s) hJs_nn _ _ hfield_abs u w)
        · simp
      have h2 : 0 ≤ ∑ u : Λ_box, (∑ _y ∈ neighbours u.1 \ Λ_box, (1 : ℝ)) *
          (spinMean (J_box s) (g_ab s lam lam') u - spinMean (J_box s) (g_ab s (-lam) lam') u) := by
        refine Finset.sum_nonneg fun u _ => mul_nonneg (Finset.sum_nonneg fun _ _ => zero_le_one) ?_
        exact sub_nonneg.mpr (spinMean_mono (J_box s) hJs_nn
          (fun v => (le_abs_self _).trans (hfield_abs v)) u)
      simp only [mul_sub, Finset.sum_sub_distrib] at h1 h2
      exact sub_nonneg.mpr (add_le_add
        (mul_le_mul_of_nonneg_left (sub_nonneg.mp h1) (by norm_num : (0 : ℝ) ≤ 1 / 2))
        (sub_nonneg.mp h2))
    have hD_mono := mvt_le_sub hβ'.2 (fun s _ => hD_deriv s) hD'_nn
    rw [zero_mul] at hD_mono
    -- `φ β (-lam) lam' = φ β lam lam' - D_fn β ≤ φ β lam lam' - D_fn β'`:
    have hηΛ'_eq : η * Λ'_p = (1 / 100 : ℝ) * Λ_p := by
      dsimp [η]; exact div_mul_cancel₀ _ hΛ'_pos.ne'
    have hηΛ_le : η * Λ_p ≤ (1 / 100 : ℝ) * Λ_p := by
      have h1 : η ≤ 1 / 100 := by linarith [hη_le_θ'16]
      exact mul_le_mul_of_nonneg_right h1 hΛ_pos.le
    dsimp [D_fn] at hD_mono
    linarith [hD_mono, hD_β'_le, hφ_one, hηΛ'_eq, hηΛ_le]
  · -- Opposite case: for EVERY `β' ∈ J'`, `Λ'_p - (9 / 10) * Λ_p < φ β' (-lam) lam'`!
    push Not at hone_good
    let E_energy (ξ : Λ_box → Bool) : ℝ :=
      (1 / 2 : ℝ) * (∑ u : Λ_box, ∑ w : Λ_box,
        if Adjacent u.1 w.1 then spin (ξ u) * spin (ξ w) else 0) +
      ∑ u : Λ_box, (∑ _y ∈ neighbours u.1 \ Λ_box, (1 : ℝ)) * spin (ξ u)
    let D_fn (s : ℝ) : ℝ := φ s lam lam' - φ s (-lam) lam'
    have hD_deriv : ∀ s : ℝ,
        HasDerivAt D_fn
          (gibbsMean (J_box s) (g_ab s lam lam') E_energy -
           gibbsMean (J_box s) (g_ab s (-lam) lam') E_energy) s := by
      intro s
      have hlogZ_d : ∀ a_c : ℝ,
          HasDerivAt (fun s' => Real.log (partitionFn (J_box s') (g_ab s' a_c lam')))
            (gibbsMean (J_box s) (g_ab s a_c lam') E_energy) s := by
        intro a_c
        let H_fix (ξ : Λ_box → Bool) : ℝ :=
          ∑ u : Λ_box, (a_c * islandWeight K₀ r L u.1 + lam' * islandWeight K₀ r L' u.1) * spin (ξ u)
        have hw_s : ∀ (s' : ℝ) (ξ : Λ_box → Bool),
            weight (J_box s') (g_ab s' a_c lam') ξ =
            Real.exp (s' * E_energy ξ + H_fix ξ) := by
          intro s' ξ; rw [weight]; congr 1
          unfold interaction
          dsimp only [E_energy, H_fix, J_box, g_ab]
          have h1 : (∑ u : Λ_box, ∑ w : Λ_box, coupling s' u.1 w.1 * (spin (ξ u) * spin (ξ w))) =
              s' * ∑ u : Λ_box, ∑ w : Λ_box,
                if Adjacent u.1 w.1 then spin (ξ u) * spin (ξ w) else 0 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun w _ => ?_
            unfold coupling; split_ifs <;> ring
          have h2 : (∑ u : Λ_box,
              (boundaryField s' Λ_box (fun _ => 1) u.1 + a_c * islandWeight K₀ r L u.1 +
                lam' * islandWeight K₀ r L' u.1) * spin (ξ u)) =
              s' * (∑ u : Λ_box, (∑ _y ∈ neighbours u.1 \ Λ_box, (1 : ℝ)) * spin (ξ u)) +
              ∑ u : Λ_box, (a_c * islandWeight K₀ r L u.1 + lam' * islandWeight K₀ r L' u.1) *
                spin (ξ u) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun u _ => ?_
            unfold boundaryField; ring
          rw [h1, h2]; ring
        have hZ_d : HasDerivAt (fun s' => partitionFn (J_box s') (g_ab s' a_c lam'))
            (∑ ξ : Λ_box → Bool, weight (J_box s) (g_ab s a_c lam') ξ * E_energy ξ) s := by
          unfold partitionFn
          refine HasDerivAt.fun_sum fun ξ _ => ?_
          have hfn_s : (fun s' => weight (J_box s') (g_ab s' a_c lam') ξ) =
              (fun s' => Real.exp (s' * E_energy ξ + H_fix ξ)) :=
            funext fun s' => hw_s s' ξ
          rw [hfn_s]
          have hexp := (((hasDerivAt_id s).mul_const (E_energy ξ)).add_const (H_fix ξ)).exp
          exact hexp.congr_deriv (by simp only [id, one_mul, hw_s s ξ])
        exact (hZ_d.log (partitionFn_pos _ _).ne').congr_deriv (by unfold gibbsMean; rfl)
      have hD_eq : D_fn = fun s' =>
          Real.log (partitionFn (J_box s') (g_ab s' lam lam')) -
          Real.log (partitionFn (J_box s') (g_ab s' (-lam) lam')) := by
        funext s'; dsimp [D_fn]; rw [hφ_eq_logZ, hφ_eq_logZ]; ring
      rw [hD_eq]
      exact (hlogZ_d lam).sub (hlogZ_d (-lam))
    -- Prove eq. `(A.25)` (`order:gain`): `H ^ (5 / 2) / t ≤ D'(β')` for ALL `β' ∈ Icc β_lo β`!
    have hgain_J' : ∀ β' ∈ Icc β_lo β,
        H ^ ((5 : ℝ) / 2) / t ≤
          gibbsMean (J_box β') (g_ab β' lam lam') E_energy -
          gibbsMean (J_box β') (g_ab β' (-lam) lam') E_energy := by
      intro β' hβ'
      have hφ_gt := hone_good β' hβ'
      have hβ'_J := hJ'_sub_J hβ'
      obtain ⟨hβ'_gt, hmβ'_pos, hr_cKN, hr_le_N', hHC5_β'⟩ := hset_J β' hβ'_J
      obtain ⟨hplus_β', htrans_β', hT_nn_β', hfactc_β', htp_β', hown_β', hjoin_β'⟩ := hJ_all β' hβ'_J
      have hβ'_nn : 0 ≤ β' := criticalCoupling_nonneg.trans hβ'_gt.le
      have hJ'_nn : ∀ v₁ v₂ : Λ_box, 0 ≤ J_box β' v₁ v₂ := fun v₁ v₂ => by
        dsimp [J_box]; unfold coupling; split_ifs; exact hβ'_nn; exact le_rfl
      set m' := spontMag β'
      let E_plus (F : (Λ_box → Bool) → ℝ) : ℝ := gibbsMean (J_box β') (g_ab β' lam lam') F
      let E_minus (F : (Λ_box → Bool) → ℝ) : ℝ := gibbsMean (J_box β') (g_ab β' (-lam) lam') F
      let Δ_pm (F : (Λ_box → Bool) → ℝ) : ℝ := E_plus F - E_minus F
      have hfield_abs : ∀ v : Λ_box, |g_ab β' (-lam) lam' v| ≤ g_ab β' lam lam' v := fun v => by
        dsimp [g_ab]
        have h0 : 0 ≤ boundaryField β' Λ_box (fun _ => 1) v.1 + lam' * islandWeight K₀ r L' v.1 := by
          unfold boundaryField
          exact add_nonneg (mul_nonneg hβ'_nn (Finset.sum_nonneg fun _ _ => zero_le_one))
            (mul_nonneg hlam'_pos.le (hprop_L'.2.2.2.2.2.2.1 v.1))
        have h1 : 0 ≤ lam * islandWeight K₀ r L v.1 :=
          mul_nonneg hlam_pos.le (hprop_L.2.2.2.2.2.2.1 v.1)
        rw [abs_le]; constructor <;> linarith
      -- Step 1: `E_minus (S_L) ≤ (1 - θ) * m'` and `(1 - θ') * m' ≤ E_minus (S_{L'})`!
      have hvar_nn : ∀ (g_f w_f : Λ_box → ℝ),
          0 ≤ gibbsCov (J_box β') g_f (linearSpin w_f) (linearSpin w_f) := by
        intro g_f w_f
        rw [gibbsCov, sub_nonneg]
        simpa only [sq, mul_one, gibbsMean_const] using
          gibbsMean_mul_sq_le (J_box β') g_f (linearSpin w_f) (fun _ => 1)
      have hstep1_L :
          E_minus (linearSpin (fun u : Λ_box => islandWeight K₀ r L u.1)) ≤ (1 - θ) * m' := by
        by_contra hgt; push Not at hgt
        -- Monotonicity of `a ↦ E_{a, lam'}[S_L]` on `[-lam, 0]`:
        have hmono_a : ∀ a ∈ Icc (-lam) 0,
            E_minus (linearSpin (fun u : Λ_box => islandWeight K₀ r L u.1)) ≤
              gibbsMean (J_box β') (g_ab β' a lam')
                (linearSpin (fun u : Λ_box => islandWeight K₀ r L u.1)) := by
          intro a ha
          let g_base (v : Λ_box) : ℝ := g_ab β' (-lam) lam' v
          let h_dir (v : Λ_box) : ℝ := islandWeight K₀ r L v.1
          have hd_m : ∀ s ∈ Icc (0 : ℝ) (a - (-lam)),
              HasDerivAt
                (fun s' => gibbsMean (J_box β') (fun v => g_base v + s' * h_dir v) (linearSpin h_dir))
                (gibbsCov (J_box β') (fun v => g_base v + s * h_dir v) (linearSpin h_dir) (linearSpin h_dir)) s :=
            fun s _ => hasDerivAt_gibbsMean_add_field _ _ _ _ s
          have hmvt := mvt_le_sub (sub_nonneg.mpr ha.1) hd_m fun s _ => hvar_nn _ _
          rw [zero_mul] at hmvt
          have h0_eq : (fun v : Λ_box => g_base v + (0 : ℝ) * h_dir v) = g_ab β' (-lam) lam' := by
            funext v; dsimp [g_base, h_dir]; ring
          have h1_eq : (fun v : Λ_box => g_base v + (a - -lam) * h_dir v) = g_ab β' a lam' := by
            funext v; dsimp [g_base, h_dir, g_ab]; ring
          rw [h0_eq, h1_eq] at hmvt
          dsimp [E_minus]; linarith
        have hmvt_φ := mvt_le_sub (by linarith : -lam ≤ 0)
          (fun a _ => hd_φ_a β' a lam')
          (fun a ha => (hgt.le).trans (hmono_a a ha))
        have h0_ub := (hφ_bounds_A20 β' hβ').2.2.1
        have hm'_lb := (hm_cmp_J' β' hβ').2.2
        have hηΛ'_eq : η * Λ'_p = (1 / 100 : ℝ) * Λ_p := by
          dsimp [η]; exact div_mul_cancel₀ _ hΛ'_pos.ne'
        have hprod : (1 - θ) * ((1 - η) * spontMag β) * (0 - -lam) =
            (99 / 100 : ℝ) * (1 - η) * Λ_p := by
          dsimp only [θ, lam]
          rw [sub_neg_eq_add, zero_add, mul_assoc, mul_assoc (1 - η),
            mul_div_cancel₀ Λ_p hmβ_pos.ne']
          ring
        have hmul_lb : (99 / 100 : ℝ) * (1 - η) * Λ_p ≤ (1 - θ) * m' * (0 - -lam) := by
          rw [← hprod]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hm'_lb (by dsimp [θ]; norm_num))
            (by linarith)
        have hη_small : η ≤ 1 / 100 := by linarith [hη_le_θ'16]
        have hgap : (92 / 100 : ℝ) * Λ_p ≤ φ β' 0 lam' - φ β' (-lam) lam' := by
          refine le_trans ?_ (hmul_lb.trans hmvt_φ)
          refine mul_le_mul_of_nonneg_right ?_ hΛ_pos.le
          linarith only [hη_small]
        have htop := (le_sub_iff_add_le.mp hgap).trans h0_ub
        rw [add_mul, one_mul, mul_assoc (2 : ℝ), hηΛ'_eq] at htop
        linarith only [htop, hφ_gt]
      have hstep1_L' :
          (1 - θ') * m' ≤ E_minus (linearSpin (fun u : Λ_box => islandWeight K₀ r L' u.1)) := by
        by_contra hlt; push Not at hlt
        -- 1. Bound `φ β' (-lam) 0 ≤ Λ_p ^ 2` using `dss_var_linearSpin_le_zero_field`:
        have hsec_VL_le : secondMoment (J_box β') (fun u : Λ_box => islandWeight K₀ r L u.1) ≤
            2 * m' ^ 2 := by
          unfold secondMoment
          -- `E_{J, 0}[(linearSpin V_L)^2] ≤ E_{J, boundaryField}[(linearSpin V_L)^2]`:
          have hsq_exp : ∀ g_f : Λ_box → ℝ,
              gibbsMean (J_box β') g_f
                (fun ξ => linearSpin (fun u : Λ_box => islandWeight K₀ r L u.1) ξ ^ 2) =
              ∑ u : Λ_box, ∑ w : Λ_box,
                (islandWeight K₀ r L u.1 * islandWeight K₀ r L w.1) *
                  gibbsMean (J_box β') g_f (fun ξ => spin (ξ u) * spin (ξ w)) := by
            intro g_f
            have hf : (fun ξ : Λ_box → Bool =>
                linearSpin (fun u : Λ_box => islandWeight K₀ r L u.1) ξ ^ 2) =
                fun ξ => ∑ u : Λ_box, ∑ w : Λ_box,
                  (islandWeight K₀ r L u.1 * islandWeight K₀ r L w.1) * (spin (ξ u) * spin (ξ w)) := by
              funext ξ; unfold linearSpin; rw [sq, Finset.sum_mul]
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ => by ring
            rw [hf, gibbsMean_sum]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [gibbsMean_sum]
            exact Finset.sum_congr rfl fun w _ => gibbsMean_const_mul _ _ _ _
          have hle_plus :
              gibbsMean (J_box β') (fun _ => 0)
                (fun ξ => linearSpin (fun u : Λ_box => islandWeight K₀ r L u.1) ξ ^ 2) ≤
              gibbsMean (J_box β') (g_ab β' 0 0)
                (fun ξ => linearSpin (fun u : Λ_box => islandWeight K₀ r L u.1) ξ ^ 2) := by
            rw [hsq_exp, hsq_exp]
            refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun w _ =>
              mul_le_mul_of_nonneg_left ?_
                (mul_nonneg (hprop_L.2.2.2.2.2.2.1 u.1) (hprop_L.2.2.2.2.2.2.1 w.1))
            have hsp : (spinProd (Pi.single u 1 + Pi.single w 1) : (Λ_box → Bool) → ℝ) =
                fun ξ => spin (ξ u) * spin (ξ w) := by
              funext ξ; rw [spinProd_add, spinProd_single, spinProd_single]
            rw [← hsp]
            exact gibbsMean_spinProd_mono (J_box β') (J_box β') hJ'_nn (fun _ _ => le_rfl)
              (fun _ => 0) (g_ab β' 0 0) (fun _ => le_rfl)
              (fun v => by
                dsimp [g_ab]; simp only [zero_mul, add_zero]; unfold boundaryField
                exact mul_nonneg hβ'_nn (Finset.sum_nonneg fun _ _ => zero_le_one))
              _
          -- Decompose `E_{0, 0}[S_L^2] = (E_{0, 0}[S_L])^2 + Var_{0, 0}(S_L)`:
          have hcov_id :
              gibbsMean (J_box β') (g_ab β' 0 0)
                (fun ξ => linearSpin (fun u : Λ_box => islandWeight K₀ r L u.1) ξ ^ 2) =
              (gibbsMean (J_box β') (g_ab β' 0 0)
                (linearSpin (fun u : Λ_box => islandWeight K₀ r L u.1))) ^ 2 +
              gibbsCov (J_box β') (g_ab β' 0 0)
                (linearSpin (fun u : Λ_box => islandWeight K₀ r L u.1))
                (linearSpin (fun u : Λ_box => islandWeight K₀ r L u.1)) := by
            simp only [gibbsCov, sq]
            ring
          have hmean00_ub :
              gibbsMean (J_box β') (g_ab β' 0 0)
                (linearSpin (fun u : Λ_box => islandWeight K₀ r L u.1)) ≤ (1 + 4 * η) * m' := by
            rw [gibbsMean_linearSpin]
            have hsum_V : ∑ u : Λ_box, islandWeight K₀ r L u.1 = 1 := by
              rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun u : Λ_box => u.1 ∈ islandSites K₀ r L)
                (s₂ := Finset.univ) (Finset.subset_univ _)]
              · exact (Finset.sum_bij (fun (u : Λ_box) _ => u.1)
                  (fun u hu => (Finset.mem_filter.mp hu).2)
                  (fun u₁ _ u₂ _ h => Subtype.ext h)
                  (fun x hx => ⟨⟨x, hisl_L_Λ hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩)
                  (fun _ _ => rfl)).trans hprop_L.2.2.2.2.2.2.2.2.1
              · intro u _ hu_not
                exact hprop_L.2.2.2.2.2.2.2.1 u.1 fun hx =>
                  hu_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
            calc ∑ u : Λ_box, islandWeight K₀ r L u.1 * spinMean (J_box β') (g_ab β' 0 0) u
                ≤ ∑ u : Λ_box, islandWeight K₀ r L u.1 * ((1 + 4 * η) * m') := by
                  refine Finset.sum_le_sum fun u _ => ?_
                  by_cases hu : u.1 ∈ islandSites K₀ r L
                  · exact mul_le_mul_of_nonneg_left
                      (hmeans_A19 β' hβ' le_rfl hlam_pos.le le_rfl hlam'_pos.le u (hisl_L_sub_Rbig hu)).2.2
                      (hprop_L.2.2.2.2.2.2.1 u.1)
                  · rw [hprop_L.2.2.2.2.2.2.2.1 u.1 hu, zero_mul, zero_mul]
              _ = (1 + 4 * η) * m' := by rw [← Finset.sum_mul, hsum_V, one_mul]
          have hmean00_nn : 0 ≤ gibbsMean (J_box β') (g_ab β' 0 0)
              (linearSpin (fun u : Λ_box => islandWeight K₀ r L u.1)) := by
            rw [gibbsMean_linearSpin]
            refine Finset.sum_nonneg fun u _ => ?_
            by_cases hu : u.1 ∈ islandSites K₀ r L
            · exact mul_nonneg (hprop_L.2.2.2.2.2.2.1 u.1)
                (hmβ'_pos.le.trans
                  (hmeans_A19 β' hβ' le_rfl hlam_pos.le le_rfl hlam'_pos.le u (hisl_L_sub_Rbig hu)).1)
            · rw [hprop_L.2.2.2.2.2.2.2.1 u.1 hu, zero_mul]
          have hvar00_ub :
              gibbsCov (J_box β') (g_ab β' 0 0)
                (linearSpin (fun u : Λ_box => islandWeight K₀ r L u.1))
                (linearSpin (fun u : Λ_box => islandWeight K₀ r L u.1)) ≤ C_D * A / L := by
            have hbilin :
                gibbsCov (J_box β') (g_ab β' 0 0)
                  (linearSpin (fun u : Λ_box => islandWeight K₀ r L u.1))
                  (linearSpin (fun u : Λ_box => islandWeight K₀ r L u.1)) =
                ∑ x ∈ islandSites K₀ r L, ∑ y ∈ islandSites K₀ r L,
                  islandWeight K₀ r L x * islandWeight K₀ r L y * plusBoxCov β' Λ_box x y := by
              rw [← sub_eq_iff_eq_add'.mpr hcov_id, hsq_exp, gibbsMean_linearSpin]
              unfold spinMean
              rw [sq, Finset.sum_mul_sum]
              simp only [← Finset.sum_sub_distrib]
              have hsub_xy : ∀ u : Λ_box,
                  (∑ w : Λ_box,
                    (islandWeight K₀ r L u.1 * islandWeight K₀ r L w.1 *
                      gibbsMean (J_box β') (g_ab β' 0 0) (fun ξ => spin (ξ u) * spin (ξ w)) -
                     islandWeight K₀ r L u.1 *
                      gibbsMean (J_box β') (g_ab β' 0 0) (fun ξ => spin (ξ u)) *
                      (islandWeight K₀ r L w.1 *
                        gibbsMean (J_box β') (g_ab β' 0 0) (fun ξ => spin (ξ w))))) =
                  ∑ y ∈ islandSites K₀ r L,
                    islandWeight K₀ r L u.1 * islandWeight K₀ r L y * plusBoxCov β' Λ_box u.1 y := by
                intro u
                rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun w : Λ_box => w.1 ∈ islandSites K₀ r L)
                  (s₂ := Finset.univ) (Finset.subset_univ _)]
                · refine Finset.sum_bij (fun (w : Λ_box) _ => w.1)
                    (fun w hw => (Finset.mem_filter.mp hw).2)
                    (fun w₁ _ w₂ _ h => Subtype.ext h)
                    (fun y hy => ⟨⟨y, hisl_L_Λ hy⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩)
                    (fun w _ => ?_)
                  unfold plusBoxCov plusBoxExpect boxExpect
                  dsimp [g_ab, J_box]
                  simp only [zero_mul, add_zero, extend, u.2, w.2, ↓reduceDIte]
                  ring
                · intro w _ hw_not
                  have h0 := hprop_L.2.2.2.2.2.2.2.1 w.1 fun hy =>
                    hw_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩)
                  rw [h0]; ring
              simp_rw [hsub_xy]
              rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun u : Λ_box => u.1 ∈ islandSites K₀ r L)
                (s₂ := Finset.univ) (Finset.subset_univ _)]
              · exact Finset.sum_bij (fun (u : Λ_box) _ => u.1)
                  (fun u hu => (Finset.mem_filter.mp hu).2)
                  (fun u₁ _ u₂ _ h => Subtype.ext h)
                  (fun x hx => ⟨⟨x, hisl_L_Λ hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩)
                  (fun _ _ => rfl)
              · intro u _ hu_not
                have h0 := hprop_L.2.2.2.2.2.2.2.1 u.1 fun hx =>
                  hu_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
                exact Finset.sum_eq_zero fun _ _ => by rw [h0]; ring
            rw [hbilin]
            refine (Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy =>
              mul_le_mul_of_nonneg_left
                (plusBoxCov_le_truncPair hβ'_nn hplus_β' htrans_β' Λ_box
                  (hisl_L_Λ hx) (hisl_L_Λ hy))
                (mul_nonneg (hprop_L.2.2.2.2.2.2.1 x) (hprop_L.2.2.2.2.2.2.1 y))).trans ?_
            exact (hfactc_β' r L (islandSites K₀ r L) (islandWeight K₀ r L) hr1 hr_le_N'
              (by linarith [hL_40K, show (1000 : ℝ) ≤ (K₀ : ℝ) by exact_mod_cast hK₀])
              hprop_L.2.2.2.2.2.2.1 hprop_L.2.2.2.2.2.2.2.2.1
              (fun y _ => hprop_L.2.2.2.2.2.2.2.2.2.1 y)).2
          -- Combine `(1 + 4 η)^2 m'^2 + C_D A / L ≤ 2 m'^2`:
          have hCD_m2 : C_D * A / L ≤ (1 / 2 : ℝ) * m' ^ 2 := by
            have hAm2 : A = H * spontMag β ^ 2 :=
              (div_mul_cancel₀ _ (sq_pos_of_pos hmβ_pos).ne').symm
            have h1 : C_D * A / L = (C_D / H) * spontMag β ^ 2 := by
              dsimp [L]; rw [hAm2]; field_simp [hH_pos.ne']
            rw [h1]
            have hCD_H : C_D / H ≤ 1 / 4 := by
              have hH_cheb : 32 * 10 ^ 18 * C_D * P ^ 2 ≤ H :=
                hH₀_32CD_le.trans hH_ge
              rw [div_le_iff₀ hH_pos]
              have hP1 : (1 : ℝ) ≤ P ^ 2 := by nlinarith only [hP]
              have h1 : 4 * C_D ≤ 32 * 10 ^ 18 * C_D * P ^ 2 := by
                have h2 : C_D * 1 ≤ C_D * P ^ 2 := mul_le_mul_of_nonneg_left hP1 hC_D.le
                linarith only [h2, hC_D]
              linarith only [h1, hH_cheb]
            have hm_rat : spontMag β ^ 2 ≤ 2 * m' ^ 2 := by
              have h2 := (hm_cmp_J' β' hβ').2.1
              have hη_sm : 1 + η / 2 ≤ (6 / 5 : ℝ) := by linarith [hη_le_θ'16]
              have h3 : spontMag β ≤ (6 / 5 : ℝ) * m' :=
                h2.trans (mul_le_mul_of_nonneg_right hη_sm hmβ'_pos.le)
              calc spontMag β ^ 2 ≤ ((6 / 5 : ℝ) * m') ^ 2 := pow_le_pow_left₀ hmβ_pos.le h3 2
                _ = (36 / 25 : ℝ) * m' ^ 2 := by ring
                _ ≤ 2 * m' ^ 2 := by linarith only [sq_nonneg m']
            calc (C_D / H) * spontMag β ^ 2 ≤ (1 / 4 : ℝ) * (2 * m' ^ 2) :=
                  mul_le_mul hCD_H hm_rat (sq_nonneg _) (by norm_num)
              _ = (1 / 2 : ℝ) * m' ^ 2 := by ring
          have h14_sq : ((1 + 4 * η) * m') ^ 2 ≤ (3 / 2 : ℝ) * m' ^ 2 := by
            have h14 : 1 + 4 * η ≤ (6 / 5 : ℝ) := by linarith [hη_le_θ'16]
            calc ((1 + 4 * η) * m') ^ 2 ≤ ((6 / 5 : ℝ) * m') ^ 2 :=
                  pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right h14 hmβ'_pos.le) 2
              _ ≤ (3 / 2 : ℝ) * m' ^ 2 := by nlinarith only [sq_nonneg m']
          calc gibbsMean (J_box β') (fun _ => 0)
                (fun ξ => linearSpin (fun u : Λ_box => islandWeight K₀ r L u.1) ξ ^ 2)
              ≤ ((1 + 4 * η) * m') ^ 2 + C_D * A / L :=
                hle_plus.trans (hcov_id.trans_le
                  (add_le_add (pow_le_pow_left₀ hmean00_nn hmean00_ub 2) hvar00_ub))
            _ ≤ 2 * m' ^ 2 := by linarith [h14_sq, hCD_m2]
        have hφ_neg0_ub : φ β' (-lam) 0 ≤ Λ_p ^ 2 := by
          let g_s (s : ℝ) : ℝ := φ β' (-s) 0
          let m_s (s : ℝ) : ℝ :=
            gibbsMean (J_box β') (g_ab β' (-s) 0)
              (linearSpin (fun u : Λ_box => islandWeight K₀ r L u.1))
          have hdg : ∀ s ∈ Icc (0 : ℝ) lam, HasDerivAt g_s (-m_s s) s := fun s _ => by
            have hc := (hd_φ_a β' (-s) 0).comp s (hasDerivAt_id s).neg
            exact hc.congr_deriv (by dsimp [m_s]; ring)
          have hms_lb : ∀ s ∈ Icc (0 : ℝ) lam, m' - 2 * m' ^ 2 * s ≤ m_s s := by
            intro s hs
            let h_dir (v : Λ_box) : ℝ := islandWeight K₀ r L v.1
            have hdm : ∀ u_s ∈ Icc (0 : ℝ) s,
                HasDerivAt m_s
                  (-gibbsCov (J_box β') (g_ab β' (-u_s) 0) (linearSpin h_dir) (linearSpin h_dir)) u_s := by
              intro u_s _
              have hfun : m_s = fun u' =>
                  gibbsMean (J_box β')
                    (fun v => boundaryField β' Λ_box (fun _ => 1) v.1 + (-u') * h_dir v)
                    (linearSpin h_dir) := by
                funext u'; dsimp [m_s, g_ab, h_dir]; congr 1; funext v; ring
              rw [hfun]
              have hd1 := (hasDerivAt_gibbsMean_add_field (J_box β')
                (fun v => boundaryField β' Λ_box (fun _ => 1) v.1) h_dir (linearSpin h_dir) (-u_s)).comp
                u_s (hasDerivAt_id u_s).neg
              refine hd1.congr_deriv ?_
              have hg_eq : (fun v : Λ_box => boundaryField β' Λ_box (fun _ => 1) v.1 + -u_s * h_dir v) =
                  g_ab β' (-u_s) 0 := by funext v; dsimp [g_ab, h_dir]; ring
              rw [hg_eq]; ring
            have hmvt_m := mvt_le_sub (m := -(2 * m' ^ 2)) hs.1 hdm fun u_s _ => by
              have hdss := dss_var_linearSpin_le_zero_field (J_box β') (hJ_symm β') (hJ_diag β')
                hJ'_nn (g_ab β' (-u_s) 0) h_dir (fun v => hprop_L.2.2.2.2.2.2.1 v.1)
              exact neg_le_neg (hdss.trans hsec_VL_le)
            rw [sub_zero] at hmvt_m
            have hm0_lb : m' ≤ m_s 0 := by
              dsimp [m_s]; rw [neg_zero, gibbsMean_linearSpin]
              have hsum_V : ∑ u : Λ_box, islandWeight K₀ r L u.1 = 1 := by
                rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun u : Λ_box => u.1 ∈ islandSites K₀ r L)
                  (s₂ := Finset.univ) (Finset.subset_univ _)]
                · exact (Finset.sum_bij (fun (u : Λ_box) _ => u.1)
                    (fun u hu => (Finset.mem_filter.mp hu).2)
                    (fun u₁ _ u₂ _ h => Subtype.ext h)
                    (fun x hx => ⟨⟨x, hisl_L_Λ hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩)
                    (fun _ _ => rfl)).trans hprop_L.2.2.2.2.2.2.2.2.1
                · intro u _ hu_not
                  exact hprop_L.2.2.2.2.2.2.2.1 u.1 fun hx =>
                    hu_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
              calc m' = ∑ u : Λ_box, islandWeight K₀ r L u.1 * m' := by
                    rw [← Finset.sum_mul, hsum_V, one_mul]
                _ ≤ ∑ u : Λ_box, islandWeight K₀ r L u.1 * spinMean (J_box β') (g_ab β' 0 0) u := by
                    refine Finset.sum_le_sum fun u _ => ?_
                    by_cases hu : u.1 ∈ islandSites K₀ r L
                    · exact mul_le_mul_of_nonneg_left
                        (hmeans_A19 β' hβ' le_rfl hlam_pos.le le_rfl hlam'_pos.le u (hisl_L_sub_Rbig hu)).1
                        (hprop_L.2.2.2.2.2.2.1 u.1)
                    · rw [hprop_L.2.2.2.2.2.2.2.1 u.1 hu, zero_mul, zero_mul]
            linarith
          have hmvt_g := mvt_le_of_deriv_le hlam_pos.le hdg
            (B := fun s => -m' * s + m' ^ 2 * s ^ 2)
            (B' := fun s => -m' + 2 * m' ^ 2 * s)
            (fun s _ => by
              have h1 := ((hasDerivAt_id s).const_mul (-m')).add
                (((hasDerivAt_pow 2 s).const_mul (m' ^ 2)))
              exact h1.congr_deriv (by ring))
            (by dsimp [g_s]; rw [neg_zero, hφ00 β']; ring_nf; exact le_rfl)
            (fun s hs => by linarith [hms_lb s hs])
          have hm'_le_mβ : m' ≤ spontMag β := (hm_cmp_J' β' hβ').1
          have hlam_m' : m' * lam ≤ Λ_p := by
            dsimp [lam]; rw [mul_div_assoc', div_le_iff₀ hmβ_pos]; linarith [mul_le_mul_of_nonneg_left hm'_le_mβ hΛ_pos.le]
          have hsq_le : m' ^ 2 * lam ^ 2 ≤ Λ_p ^ 2 := by
            calc m' ^ 2 * lam ^ 2 = (m' * lam) ^ 2 := (mul_pow _ _ 2).symm
              _ ≤ Λ_p ^ 2 := pow_le_pow_left₀ (by positivity) hlam_m' 2
          have hneg_nn : 0 ≤ m' * lam := by positivity
          dsimp [g_s] at hmvt_g
          linarith
        -- 2. Convexity in `b ∈ [0, lam']` (`b ↦ E_{-lam, b}[S_{L'}]` is monotone):
        have hmono_b : ∀ b ∈ Icc (0 : ℝ) lam',
            gibbsMean (J_box β') (g_ab β' (-lam) b)
              (linearSpin (fun u : Λ_box => islandWeight K₀ r L' u.1)) ≤
            E_minus (linearSpin (fun u : Λ_box => islandWeight K₀ r L' u.1)) := by
          intro b hb
          let g_base (v : Λ_box) : ℝ := g_ab β' (-lam) b v
          let h_dir (v : Λ_box) : ℝ := islandWeight K₀ r L' v.1
          have hd_b : ∀ s ∈ Icc (0 : ℝ) (lam' - b),
              HasDerivAt
                (fun s' => gibbsMean (J_box β') (fun v => g_base v + s' * h_dir v) (linearSpin h_dir))
                (gibbsCov (J_box β') (fun v => g_base v + s * h_dir v) (linearSpin h_dir) (linearSpin h_dir)) s :=
            fun s _ => hasDerivAt_gibbsMean_add_field _ _ _ _ s
          have hmvt := mvt_le_sub (sub_nonneg.mpr hb.2) hd_b fun s _ => hvar_nn _ _
          rw [zero_mul] at hmvt
          have h0_eq : (fun v : Λ_box => g_base v + (0 : ℝ) * h_dir v) = g_ab β' (-lam) b := by
            funext v; dsimp [g_base, h_dir]; ring
          have h1_eq : (fun v : Λ_box => g_base v + (lam' - b) * h_dir v) = g_ab β' (-lam) lam' := by
            funext v; dsimp [g_base, h_dir, g_ab]; ring
          rw [h0_eq, h1_eq] at hmvt
          dsimp [E_minus]; linarith
        have hmvt_b := mvt_sub_le hlam'_pos.le (fun b _ => hd_φ_b β' (-lam) b)
          (fun b hb => (hmono_b b hb).trans hlt.le)
        rw [sub_zero] at hmvt_b
        have hm'_le_mβ : m' ≤ spontMag β := (hm_cmp_J' β' hβ').1
        have hprod_b : (1 - θ') * m' * lam' ≤ (1 - θ') * Λ'_p := by
          dsimp [lam']
          calc (1 - θ') * m' * (Λ'_p / spontMag β)
              ≤ (1 - θ') * spontMag β * (Λ'_p / spontMag β) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hm'_le_mβ (by dsimp [θ']; norm_num))
                  (by positivity)
            _ = (1 - θ') * Λ'_p := by field_simp [hmβ_pos.ne']
        have hθ'Λ'_eq : θ' * Λ'_p = 2000 * Λ_p ^ 2 := by dsimp [θ', Λ'_p]; ring
        have hΛ2_ge : Λ_p ≤ Λ_p ^ 2 := by nlinarith only [hΛ_ge10]
        linarith only [hmvt_b, hφ_neg0_ub, hprod_b, hθ'Λ'_eq, hΛ2_ge, hφ_gt, hΛ_ge10]
      -- Step 2: Apply `AppA2BlockChiCore.prop_A_12_step2_density` on `Λ_box`:
      let a_site (x : Site) : ℝ :=
        if hx : x ∈ cube R_big then
          spinMean (J_box β') (g_ab β' lam lam') ⟨x, hR_big_Λ hx⟩
        else m'
      let ρ_site (x : Site) : ℝ :=
        if hx : x ∈ cube R_big then
          spinMean (J_box β') (g_ab β' (-lam) lam') ⟨x, hR_big_Λ hx⟩ / a_site x
        else 1
      have ha_lb_all : ∀ x : Site, m' ≤ a_site x := fun x => by
        dsimp [a_site]; split_ifs with hx
        · exact (hmeans_A19 β' hβ' hlam_pos.le le_rfl hlam'_pos.le le_rfl ⟨x, hR_big_Λ hx⟩ hx).1
        · exact le_rfl
      have ha_ub_all : ∀ x : Site, a_site x ≤ (1 + 4 * η) * m' := fun x => by
        dsimp [a_site]; split_ifs with hx
        · exact (hmeans_A19 β' hβ' hlam_pos.le le_rfl hlam'_pos.le le_rfl ⟨x, hR_big_Λ hx⟩ hx).2.2
        · linarith only [mul_pos hη_pos hmβ'_pos]
      have hρ_abs_all : ∀ x : Site, |ρ_site x| ≤ 1 := fun x => by
        dsimp [ρ_site]; split_ifs with hx
        · have ha_pos : 0 < a_site x := lt_of_lt_of_le hmβ'_pos (ha_lb_all x)
          rw [abs_div, abs_of_pos ha_pos, div_le_one ha_pos]
          have hgin := (ginibre_abs_one_two_three_le (J_box β') hJ'_nn
            (g_ab β' lam lam') (g_ab β' (-lam) lam') hfield_abs
            ⟨x, hR_big_Λ hx⟩ ⟨x, hR_big_Λ hx⟩ ⟨x, hR_big_Λ hx⟩).1
          simpa [a_site, hx] using hgin
        · norm_num
      have haρ_eq : ∀ (x : Site) (hx : x ∈ cube R_big),
          a_site x * ρ_site x = spinMean (J_box β') (g_ab β' (-lam) lam') ⟨x, hR_big_Λ hx⟩ := by
        intro x hx
        have ha_pos : 0 < a_site x := lt_of_lt_of_le hmβ'_pos (ha_lb_all x)
        dsimp [ρ_site]; simp only [hx, ↓reduceDIte]
        exact mul_div_cancel₀ _ ha_pos.ne'
      have hsum_VL_Λ : ∑ u : Λ_box, islandWeight K₀ r L u.1 = 1 := by
        rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun u : Λ_box => u.1 ∈ islandSites K₀ r L)
          (s₂ := Finset.univ) (Finset.subset_univ _)]
        · exact (Finset.sum_bij (fun (u : Λ_box) _ => u.1)
            (fun u hu => (Finset.mem_filter.mp hu).2)
            (fun u₁ _ u₂ _ h => Subtype.ext h)
            (fun x hx => ⟨⟨x, hisl_L_Λ hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩)
            (fun _ _ => rfl)).trans hprop_L.2.2.2.2.2.2.2.2.1
        · intro u _ hu_not
          exact hprop_L.2.2.2.2.2.2.2.1 u.1 fun hx =>
            hu_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
      have hsum_VL'_Λ : ∑ u : Λ_box, islandWeight K₀ r L' u.1 = 1 := by
        rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun u : Λ_box => u.1 ∈ islandSites K₀ r L')
          (s₂ := Finset.univ) (Finset.subset_univ _)]
        · exact (Finset.sum_bij (fun (u : Λ_box) _ => u.1)
            (fun u hu => (Finset.mem_filter.mp hu).2)
            (fun u₁ _ u₂ _ h => Subtype.ext h)
            (fun x hx => ⟨⟨x, hisl_L'_Λ hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩)
            (fun _ _ => rfl)).trans hprop_L'.2.2.2.2.2.2.2.2.1
        · intro u _ hu_not
          exact hprop_L'.2.2.2.2.2.2.2.1 u.1 fun hx =>
            hu_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
      have hstep2 := AppA2BlockChiCore.prop_A_12_step2_density
        (fun u : Λ_box => islandWeight K₀ r L u.1)
        (fun u : Λ_box => islandWeight K₀ r L' u.1)
        (fun u : Λ_box => a_site u.1)
        (fun u : Λ_box => ρ_site u.1)
        (m := m') (θ := θ) (θ' := θ') (η := η)
        hmβ'_pos (by norm_num [θ]) (by norm_num [θ])
        (by norm_num [θ']) (by norm_num [θ, θ'])
        hη_pos.le hη_le_θ'16
        (fun u => hprop_L.2.2.2.2.2.2.1 u.1) hsum_VL_Λ
        (fun u => hprop_L'.2.2.2.2.2.2.1 u.1) hsum_VL'_Λ
        (fun u => ha_lb_all u.1) (fun u => ha_ub_all u.1) (fun u => hρ_abs_all u.1)
        (by
          refine (le_of_eq ?_).trans hstep1_L
          dsimp [E_minus]; rw [gibbsMean_linearSpin]
          refine Finset.sum_congr rfl fun u _ => ?_
          by_cases hu : u.1 ∈ islandSites K₀ r L
          · rw [haρ_eq u.1 (hisl_L_sub_Rbig hu)]
          · rw [hprop_L.2.2.2.2.2.2.2.1 u.1 hu, zero_mul, zero_mul])
        (by
          refine hstep1_L'.trans (le_of_eq ?_)
          dsimp [E_minus]; rw [gibbsMean_linearSpin]
          refine Finset.sum_congr rfl fun u _ => ?_
          by_cases hu : u.1 ∈ islandSites K₀ r L'
          · rw [haρ_eq u.1 (hisl_L'_sub_Rbig hu)]
          · rw [hprop_L'.2.2.2.2.2.2.2.1 u.1 hu, zero_mul, zero_mul])
      have hdens_L_sites :
          (1 / 800 : ℝ) ≤
          ∑ x ∈ (islandSites K₀ r L).filter (fun x => ρ_site x ≤ 1 - (1 / 200 : ℝ)),
            islandWeight K₀ r L x := by
        have h1 : θ / 8 = (1 / 800 : ℝ) := by dsimp [θ]; norm_num
        have h2 : 1 - θ / 2 = 1 - (1 / 200 : ℝ) := by dsimp [θ]; norm_num
        rw [h1, h2] at hstep2
        refine hstep2.1.trans (le_of_eq ?_)
        rw [← Finset.sum_subset
          (s₁ := Finset.univ.filter fun u : Λ_box =>
            u.1 ∈ islandSites K₀ r L ∧ ρ_site u.1 ≤ 1 - (1 / 200 : ℝ))
          (s₂ := Finset.univ.filter fun u : Λ_box => ρ_site u.1 ≤ 1 - (1 / 200 : ℝ))
          (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.2⟩)]
        · exact Finset.sum_bij (fun (u : Λ_box) _ => u.1)
            (fun u hu => Finset.mem_filter.mpr (Finset.mem_filter.mp hu).2)
            (fun u₁ _ u₂ _ h => Subtype.ext h)
            (fun x hx => ⟨⟨x, hisl_L_Λ (Finset.mem_filter.mp hx).1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).1,
                (Finset.mem_filter.mp hx).2⟩, rfl⟩)
            (fun _ _ => rfl)
        · intro u hu hnot
          exact hprop_L.2.2.2.2.2.2.2.1 u.1 fun hx =>
            hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, (Finset.mem_filter.mp hu).2⟩)
      have hdens_L'_sites :
          (1 / 3 : ℝ) ≤
          ∑ x ∈ (islandSites K₀ r L').filter (fun x => 1 - (1 / 1000 : ℝ) ≤ ρ_site x),
            islandWeight K₀ r L' x := by
        have h2 : 1 - 2 * θ' = 1 - (1 / 1000 : ℝ) := by dsimp [θ']; norm_num
        rw [h2] at hstep2
        refine hstep2.2.trans (le_of_eq ?_)
        rw [← Finset.sum_subset
          (s₁ := Finset.univ.filter fun u : Λ_box =>
            u.1 ∈ islandSites K₀ r L' ∧ 1 - (1 / 1000 : ℝ) ≤ ρ_site u.1)
          (s₂ := Finset.univ.filter fun u : Λ_box => 1 - (1 / 1000 : ℝ) ≤ ρ_site u.1)
          (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.2⟩)]
        · exact Finset.sum_bij (fun (u : Λ_box) _ => u.1)
            (fun u hu => Finset.mem_filter.mpr (Finset.mem_filter.mp hu).2)
            (fun u₁ _ u₂ _ h => Subtype.ext h)
            (fun x hx => ⟨⟨x, hisl_L'_Λ (Finset.mem_filter.mp hx).1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).1,
                (Finset.mem_filter.mp hx).2⟩, rfl⟩)
            (fun _ _ => rfl)
        · intro u hu hnot
          exact hprop_L'.2.2.2.2.2.2.2.1 u.1 fun hx =>
            hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, (Finset.mem_filter.mp hu).2⟩)
      -- Step 3: Local comparison `(A.22)` (`order:local`) for every cell `p : Fin 3 → Fin (2 * M_half)`!
      obtain ⟨hcell_basic, hcell_disj, hcell_adj_dist, _, _⟩ :=
        cellSet_properties hM_half_ge1 hw_cell_ge1
      have hgrid_L_sub_L' : islandGrid K₀ L ⊆ islandGrid K₀ L' :=
        hcube_mono (Nat.floor_mono (div_le_div_of_nonneg_right hLL' (by positivity)))
      -- Per-island weight `lam_i m_i` for `m_i ∈ islandGrid K₀ L'`:
      let lam_L_i (m_i : Site) : ℝ :=
        if m_i ∈ islandGrid K₀ L then lam / ((islandGrid K₀ L).card : ℝ) else 0
      let lam_L'_i (m_i : Site) : ℝ :=
        if m_i ∈ islandGrid K₀ L' then lam' / ((islandGrid K₀ L').card : ℝ) else 0
      let lam_i (m_i : Site) : ℝ := lam_L_i m_i + lam_L'_i m_i
      have hlam_i_nn : ∀ m_i, 0 ≤ lam_i m_i := fun m_i => by
        dsimp [lam_i, lam_L_i, lam_L'_i]
        exact add_nonneg (by split_ifs <;> positivity) (by split_ifs <;> positivity)
      have hlam_i_sum : ∑ m_i ∈ islandGrid K₀ L', lam_i m_i = lam + lam' := by
        dsimp [lam_i, lam_L_i, lam_L'_i]
        rw [Finset.sum_add_distrib]
        have h1 : (∑ m_i ∈ islandGrid K₀ L',
            if m_i ∈ islandGrid K₀ L then lam / ((islandGrid K₀ L).card : ℝ) else 0) = lam := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.mpr hgrid_L_sub_L', Finset.sum_const, nsmul_eq_mul]
          exact mul_div_cancel₀ _ (Nat.cast_pos.mpr (Finset.card_pos.mpr hprop_L.1)).ne'
        have h2 : (∑ m_i ∈ islandGrid K₀ L',
            if m_i ∈ islandGrid K₀ L' then lam' / ((islandGrid K₀ L').card : ℝ) else 0) = lam' := by
          rw [Finset.sum_congr rfl fun m_i hm => if_pos hm, Finset.sum_const, nsmul_eq_mul]
          exact mul_div_cancel₀ _ (Nat.cast_pos.mpr (Finset.card_pos.mpr hprop_L'.1)).ne'
        rw [h1, h2]
      -- Also `(lam + lam') * √A = (Λ_p + Λ'_p) * √H`, and `lam_i m_i * √A ≤ 1`:
      have hlam_sqrtA : (lam + lam') * √A = (Λ_p + Λ'_p) * √H := by
        have hsqrtH : √A / spontMag β = √H := by
          change √A / spontMag β = √(A / spontMag β ^ 2)
          rw [Real.sqrt_div hA_pos.le, Real.sqrt_sq hmβ_pos.le]
        dsimp [lam, lam']
        calc (Λ_p / spontMag β + Λ'_p / spontMag β) * √A
            = (Λ_p + Λ'_p) * (√A / spontMag β) := by ring
          _ = (Λ_p + Λ'_p) * √H := by rw [hsqrtH]
      have hlam_i_sqrtA_le1 : ∀ m_i : Site, lam_i m_i * √A ≤ 1 := by
        intro m_i
        have hcard_L_ge1 : (1 : ℝ) ≤ ((islandGrid K₀ L).card : ℝ) := by
          have h1 := hprop_L.2.2.2.1
          have h2 : (2 : ℝ) ≤ L / (20 * (K₀ : ℝ)) := by
            rw [le_div_iff₀ (by positivity)]; linarith only [hL_40K]
          exact (one_le_pow₀ (n := 3) (one_le_two.trans h2)).trans h1
        have hlam_i_ub : lam_i m_i ≤ (20 * (K₀ : ℝ)) ^ 3 * (lam + lam') / L ^ 3 := by
          have hL_card := hprop_L.2.2.2.1
          have hL'_card : (L / (20 * (K₀ : ℝ))) ^ 3 ≤ ((islandGrid K₀ L').card : ℝ) :=
            (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hLL' (by positivity)) 3).trans
              hprop_L'.2.2.2.1
          have h1 : lam_L_i m_i ≤ lam / (L / (20 * (K₀ : ℝ))) ^ 3 := by
            dsimp [lam_L_i]; split_ifs
            · exact div_le_div_of_nonneg_left hlam_pos.le (by positivity) hL_card
            · positivity
          have h2 : lam_L'_i m_i ≤ lam' / (L / (20 * (K₀ : ℝ))) ^ 3 := by
            dsimp [lam_L'_i]; split_ifs
            · exact div_le_div_of_nonneg_left hlam'_pos.le (by positivity) hL'_card
            · positivity
          calc lam_i m_i ≤ lam / (L / (20 * (K₀ : ℝ))) ^ 3 + lam' / (L / (20 * (K₀ : ℝ))) ^ 3 :=
                add_le_add h1 h2
            _ = (20 * (K₀ : ℝ)) ^ 3 * (lam + lam') / L ^ 3 := by
                rw [div_pow, ← add_div, div_div_eq_mul_div]; ring
        -- `(20 * K₀)^3 * (Λ_p + Λ'_p) * √H ≤ H ^ 6 = L ^ 3`:
        calc lam_i m_i * √A
            ≤ ((20 * (K₀ : ℝ)) ^ 3 * (lam + lam') / L ^ 3) * √A :=
              mul_le_mul_of_nonneg_right hlam_i_ub (Real.sqrt_nonneg A)
          _ = (20 * (K₀ : ℝ)) ^ 3 * ((lam + lam') * √A) / H ^ 6 := by
              dsimp [L]; ring
          _ = (20 * (K₀ : ℝ)) ^ 3 * ((Λ_p + Λ'_p) * √H) / H ^ 6 := by rw [hlam_sqrtA]
          _ ≤ 1 := by
              rw [div_le_one (pow_pos hH_pos 6)]
              have h20K : (20 * (K₀ : ℝ)) ^ 3 ≤ H ^ 3 :=
                pow_le_pow_left₀ (by positivity) (by linarith only [hH_40K, hH_pos]) 3
              have hΛ_H2 : (Λ_p + Λ'_p) * √H ≤ H ^ 3 := by
                have hΛ_sum : Λ_p + Λ'_p ≤ (4 * 10 ^ 8 * P ^ 2 + 10 * P) * (Real.log H) ^ 2 := by
                  dsimp [Λ'_p, Λ_p]
                  have hlog_le_sq : Real.log H ≤ (Real.log H) ^ 2 := by nlinarith only [hlogH_ge1]
                  have h1 : 10 * P * Real.log H ≤ 10 * P * (Real.log H) ^ 2 :=
                    mul_le_mul_of_nonneg_left hlog_le_sq (by positivity)
                  have h2 : (2000 : ℝ) ^ 2 * (10 * P * Real.log H) ^ 2 =
                      4 * 10 ^ 8 * P ^ 2 * (Real.log H) ^ 2 := by ring
                  linarith only [h1, h2]
                have hcoef : (4 * 10 ^ 8 * P ^ 2 + 10 * P) ≤ H ^ (1 / 4 : ℝ) := by
                  have hH_err : (32 * C_err_tot * (4 * 10 ^ 8 * P ^ 2 + 10 * P) + 1) ^ (4 : ℝ) ≤ H :=
                    hH₀_err_le.trans hH_ge
                  have h2 := Real.rpow_le_rpow (by positivity) hH_err (by norm_num : (0 : ℝ) ≤ 1 / 4)
                  rw [← Real.rpow_mul (by positivity),
                    show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at h2
                  have hCerr1 : 1 ≤ C_err_tot := by
                    dsimp [C_err_tot, C_3spin]
                    have hK1 : (1000 : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast hK₀
                    have hnn_j : 0 ≤ C_join * C_cov := mul_nonneg hC_join.le (zero_le_one.trans hC_cov)
                    have hK3 : (1 : ℝ) ≤ (11 * (K₀ : ℝ)) ^ 3 :=
                      one_le_pow₀ (by linarith only [hK1])
                    nlinarith only [hK3, hC_tp, hnn_j]
                  have hmul1 : 1 * (4 * 10 ^ 8 * P ^ 2 + 10 * P) ≤
                      (32 * C_err_tot) * (4 * 10 ^ 8 * P ^ 2 + 10 * P) :=
                    mul_le_mul_of_nonneg_right (by linarith only [hCerr1]) (by positivity)
                  linarith only [hmul1, h2]
                calc (Λ_p + Λ'_p) * √H
                    ≤ (H ^ (1 / 4 : ℝ) * (64 * H ^ (1 / 4 : ℝ))) * H ^ (1 / 2 : ℝ) := by
                      rw [Real.sqrt_eq_rpow]
                      exact mul_le_mul_of_nonneg_right
                        (hΛ_sum.trans (mul_le_mul hcoef hlogH_sq_le_H4 (sq_nonneg _) (by positivity)))
                        (Real.rpow_nonneg hH_pos.le _)
                  _ = 64 * H := by
                      have hp : H ^ (1 / 4 : ℝ) * H ^ (1 / 4 : ℝ) * H ^ (1 / 2 : ℝ) = H := by
                        rw [← Real.rpow_add hH_pos, ← Real.rpow_add hH_pos]; norm_num
                      calc (H ^ (1 / 4 : ℝ) * (64 * H ^ (1 / 4 : ℝ))) * H ^ (1 / 2 : ℝ)
                          = 64 * (H ^ (1 / 4 : ℝ) * H ^ (1 / 4 : ℝ) * H ^ (1 / 2 : ℝ)) := by ring
                        _ = 64 * H := by rw [hp]
                  _ ≤ H ^ 2 * H := by
                      have hK1 : (1000 : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast hK₀
                      have h64 : (64 : ℝ) ≤ H ^ 2 := by nlinarith only [hH_40K, hK1]
                      exact mul_le_mul_of_nonneg_right h64 hH_pos.le
                  _ = H ^ 3 := by ring
              calc (20 * (K₀ : ℝ)) ^ 3 * ((Λ_p + Λ'_p) * √H)
                  ≤ H ^ 3 * H ^ 3 := mul_le_mul h20K hΛ_H2 (by positivity) (by positivity)
                _ = H ^ 6 := by ring
      -- For each cell `p : Fin 3 → Fin (2 * M_half)`, check whether there exists `m_i ∈ islandGrid K₀ L'`
      -- within `supDist (cellCorner p) (islandCenter K₀ r m_i) ≤ 4 * K₀ * r`:
      let nearIsl (p : Fin 3 → Fin (2 * M_half)) : Finset Site :=
        (islandGrid K₀ L').filter fun m_i =>
          supDist (cellCorner M_half w_cell p) (islandCenter K₀ r m_i) ≤ 4 * K₀ * r
      have hnear_subsingleton : ∀ (p : Fin 3 → Fin (2 * M_half)) {m₁ m₂ : Site},
          m₁ ∈ nearIsl p → m₂ ∈ nearIsl p → m₁ = m₂ := by
        intro p m₁ m₂ hm₁ hm₂
        by_contra hne
        have hd1 := (Finset.mem_filter.mp hm₁).2
        have hd2 := (Finset.mem_filter.mp hm₂).2
        have hsep := islandCenter_sep (K₀ := K₀) (r := r) hne
        have htri := supDist_triangle (islandCenter K₀ r m₁) (cellCorner M_half w_cell p)
          (islandCenter K₀ r m₂)
        rw [supDist_symm (islandCenter K₀ r m₁) (cellCorner M_half w_cell p)] at htri
        have hKr : 0 < K₀ * r := Nat.mul_pos (by omega) hr1
        have hbad := hsep.trans (htri.trans (Nat.add_le_add hd1 hd2))
        simp only [Nat.mul_assoc] at hbad
        omega
      let ε_cell (p : Fin 3 → Fin (2 * M_half)) : ℝ :=
        (C_3spin + 8 * C_join * C_cov) * ϱ ^ (-(3 : ℝ)) *
          (∑ m_i ∈ nearIsl p, lam_i m_i) * √A +
        H ^ (-(6 * P + 20))
      have hε_nn : ∀ p, 0 ≤ ε_cell p := fun p => by
        dsimp [ε_cell]
        refine add_nonneg ?_ (Real.rpow_nonneg hH_pos.le _)
        exact mul_nonneg
          (mul_nonneg (mul_nonneg (by dsimp [C_3spin]; positivity) (by positivity))
            (Finset.sum_nonneg fun m_i _ => hlam_i_nn m_i))
          (Real.sqrt_nonneg A)
      let q_cell (p : Fin 3 → Fin (2 * M_half)) : ℝ :=
        (C₁_surf * A / ((ϱ * (r : ℝ)) ^ 3 * d)) *
          (∑ z ∈ cellSet M_half w_cell p,
            Δ_pm (fun ξ => edgeSpin (z, 0) (extend Λ_box ξ))) +
        ε_cell p * A
      -- Every bond `edgeSpin (z, 0)` for `z ∈ cellSet M_half w_cell p` has `0 ≤ Δ_pm`:
      have hcell_in_Rbig : ∀ (p : Fin 3 → Fin (2 * M_half)) (x : Site),
          supDist x (cellCorner M_half w_cell p) ≤ 2 * K₀ * r → x ∈ cube R_big := by
        intro p x hdist
        simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc]
        intro d
        have hc_abs : |cellCorner M_half w_cell p d| ≤ ((M_half * w_cell : ℕ) : ℤ) := by
          have hp_lt : (p d).val < 2 * M_half := (p d).2
          simp only [cellCorner, Nat.cast_mul, abs_mul,
            abs_of_nonneg (show (0 : ℤ) ≤ (w_cell : ℤ) by positivity)]
          exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by omega, by omega⟩) (by positivity)
        have hxd_abs : |x d - cellCorner M_half w_cell p d| ≤ ((2 * K₀ * r : ℕ) : ℤ) := by
          have h1 : ((x - cellCorner M_half w_cell p) d).natAbs ≤ 2 * K₀ * r :=
            (Finset.le_sup (f := fun i : Fin 3 =>
              ((x - cellCorner M_half w_cell p) i).natAbs) (Finset.mem_univ d)).trans hdist
          exact (Int.abs_eq_natAbs _).trans_le (Int.ofNat_le.mpr h1)
        have htot : |x d| ≤ (R_big : ℤ) := by
          have htri : |x d| ≤ |x d - cellCorner M_half w_cell p d| + |cellCorner M_half w_cell p d| := by
            have : x d = (x d - cellCorner M_half w_cell p d) + cellCorner M_half w_cell p d := by ring
            conv_lhs => rw [this]
            exact abs_add_le _ _
          have hR : 2 * K₀ * r + M_half * w_cell ≤ R_big := by
            simp only [R_big, Nat.mul_assoc]
            omega
          refine htri.trans ((add_le_add hxd_abs hc_abs).trans ?_)
          exact_mod_cast hR
        exact abs_le.mp htot
      have hΔ_edge_nn : ∀ (p : Fin 3 → Fin (2 * M_half)) (z : Site),
          z ∈ cellSet M_half w_cell p →
          0 ≤ Δ_pm (fun ξ => edgeSpin (z, 0) (extend Λ_box ξ)) := by
        intro p z hz
        have hz_d : supDist z (cellCorner M_half w_cell p) ≤ w_cell := (hcell_basic p).2.2 z hz
        have hz_R : z ∈ cube R_big := hcell_in_Rbig p z (by nlinarith only [hz_d, hw_le_r2, hK₀, hr1])
        have hz1_R : z + Pi.single 0 1 ∈ cube R_big := by
          refine hcell_in_Rbig p _ ?_
          have h1 : supDist (z + Pi.single 0 1) z ≤ 1 := by
            unfold supDist supNorm
            refine Finset.sup_le fun d _ => ?_
            fin_cases d <;> simp
          exact (supDist_triangle _ z _).trans (by nlinarith only [h1, hz_d, hw_le_r2, hK₀, hr1])
        have hz_Λ : z ∈ Λ_box := hR_big_Λ hz_R
        have hz1_Λ : z + Pi.single 0 1 ∈ Λ_box := hR_big_Λ hz1_R
        have heq_e : (fun ξ : Λ_box → Bool => edgeSpin (z, 0) (extend Λ_box ξ)) =
            fun ξ => spin (ξ ⟨z, hz_Λ⟩) * spin (ξ ⟨z + Pi.single 0 1, hz1_Λ⟩) := by
          funext ξ; unfold edgeSpin; simp [extend, hz_Λ, hz1_Λ]
        dsimp [Δ_pm, E_plus, E_minus]
        rw [heq_e]
        exact (abs_nonneg _).trans
          (lebowitz_pfister_proof (J_box β') hJ'_nn _ _ hfield_abs ⟨z, hz_Λ⟩ ⟨z + Pi.single 0 1, hz1_Λ⟩)
      have hq_nn : ∀ p, 0 ≤ q_cell p := fun p => by
        dsimp [q_cell]
        exact add_nonneg
          (mul_nonneg (by positivity) (Finset.sum_nonneg fun z hz => hΔ_edge_nn p z hz))
          (mul_nonneg (hε_nn p) hA_pos.le)
      -- Bound `∑ p, ε_cell p ≤ H`:
      have hsum_ε_le_H : ∑ p : Fin 3 → Fin (2 * M_half), ε_cell p ≤ H := by
        dsimp [ε_cell]
        rw [Finset.sum_add_distrib]
        -- 1. First sum: each `m_i ∈ islandGrid K₀ L'` belongs to `nearIsl p` for `≤ 8 * (11 * K₀)^3 * ϱ⁻³` cells `p`!
        have hcount_p_per_m : ∀ m_i ∈ islandGrid K₀ L',
            (((Finset.univ.filter fun p : Fin 3 → Fin (2 * M_half) => m_i ∈ nearIsl p).card : ℕ) : ℝ) ≤
              8 * (11 * (K₀ : ℝ)) ^ 3 * ϱ ^ (-(3 : ℝ)) := by
          intro m_i _
          let P_m := Finset.univ.filter fun p : Fin 3 → Fin (2 * M_half) => m_i ∈ nearIsl p
          have hbi_sub : P_m.biUnion (cellSet M_half w_cell) ⊆
              closedCube (islandCenter K₀ r m_i) (5 * K₀ * r) := by
            intro x hx
            obtain ⟨p, hp, hxp⟩ := Finset.mem_biUnion.mp hx
            have hm_near : m_i ∈ nearIsl p := (Finset.mem_filter.mp hp).2
            have hd_c := (Finset.mem_filter.mp hm_near).2
            have hd_x := (hcell_basic p).2.2 x hxp
            refine (mem_closedCube_iff_supDist _ x (5 * K₀ * r)).mpr ?_
            exact (supDist_triangle x (cellCorner M_half w_cell p) _).trans (by nlinarith only [hd_x, hd_c, hw_le_r2, hK₀, hr1])
          have hcard_bi : (P_m.biUnion (cellSet M_half w_cell)).card = P_m.card * w_cell ^ 3 := by
            rw [Finset.card_biUnion (fun p₁ _ p₂ _ hne => hcell_disj p₁ p₂ hne),
              Finset.sum_congr rfl fun p _ => (hcell_basic p).1, Finset.sum_const, smul_eq_mul]
          have hvol_nat : P_m.card * w_cell ^ 3 ≤ (10 * K₀ * r + 1) ^ 3 := by
            rw [← hcard_bi, show 10 * K₀ * r + 1 = 2 * (5 * K₀ * r) + 1 by ring,
              ← card_closedCube_eq (islandCenter K₀ r m_i) (5 * K₀ * r)]
            exact Finset.card_le_card hbi_sub
          have hvol_r : (P_m.card : ℝ) * (w_cell : ℝ) ^ 3 ≤ (11 * (K₀ : ℝ) * (r : ℝ)) ^ 3 := by
            have h1 : (P_m.card : ℝ) * (w_cell : ℝ) ^ 3 ≤ ((10 * K₀ * r + 1 : ℕ) : ℝ) ^ 3 := by
              exact_mod_cast hvol_nat
            refine h1.trans (pow_le_pow_left₀ (by positivity) ?_ 3)
            push_cast
            have hK1 : (1 : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ K₀)
            have hr1_r : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
            nlinarith only [hK1, hr1_r]
          have hw3_lb : ((1 / 2 : ℝ) * (ϱ * (r : ℝ))) ^ 3 ≤ (w_cell : ℝ) ^ 3 :=
            pow_le_pow_left₀ (by positivity) hw_cell_lb 3
          have hcomb : (P_m.card : ℝ) * ((1 / 8 : ℝ) * ϱ ^ 3 * (r : ℝ) ^ 3) ≤
              (11 * (K₀ : ℝ)) ^ 3 * (r : ℝ) ^ 3 := by
            calc (P_m.card : ℝ) * ((1 / 8 : ℝ) * ϱ ^ 3 * (r : ℝ) ^ 3)
                = (P_m.card : ℝ) * ((1 / 2 : ℝ) * (ϱ * (r : ℝ))) ^ 3 := by ring
              _ ≤ (P_m.card : ℝ) * (w_cell : ℝ) ^ 3 :=
                  mul_le_mul_of_nonneg_left hw3_lb (Nat.cast_nonneg _)
              _ ≤ (11 * (K₀ : ℝ)) ^ 3 * (r : ℝ) ^ 3 := by
                  refine hvol_r.trans_eq (by ring)
          have hcancel_r : (P_m.card : ℝ) * ((1 / 8 : ℝ) * ϱ ^ 3) ≤ (11 * (K₀ : ℝ)) ^ 3 :=
            le_of_mul_le_mul_right (by simpa only [mul_assoc] using hcomb) (pow_pos hr_pos 3)
          rw [Real.rpow_neg hϱ_pos.le, Real.rpow_ofNat, ← div_eq_mul_inv,
            le_div_iff₀ (pow_pos hϱ_pos 3)]
          linarith
        have hsum1_le :
            (∑ p : Fin 3 → Fin (2 * M_half),
              (C_3spin + 8 * C_join * C_cov) * ϱ ^ (-(3 : ℝ)) *
                (∑ m_i ∈ nearIsl p, lam_i m_i) * √A) ≤ (1 / 2 : ℝ) * H := by
          have hexch :
              (∑ p : Fin 3 → Fin (2 * M_half), ∑ m_i ∈ nearIsl p, lam_i m_i) =
              ∑ m_i ∈ islandGrid K₀ L',
                (((Finset.univ.filter fun p : Fin 3 → Fin (2 * M_half) => m_i ∈ nearIsl p).card : ℕ) : ℝ) *
                  lam_i m_i := by
            have h1 : ∀ p : Fin 3 → Fin (2 * M_half),
                ∑ m_i ∈ nearIsl p, lam_i m_i =
                ∑ m_i ∈ islandGrid K₀ L', if m_i ∈ nearIsl p then lam_i m_i else 0 :=
              fun p => by
                have hsub : nearIsl p ⊆ islandGrid K₀ L' := Finset.filter_subset _ _
                rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
                  Finset.inter_eq_right.mpr hsub]
            simp_rw [h1]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m_i _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have hsum_lam_near :
              (∑ p : Fin 3 → Fin (2 * M_half), ∑ m_i ∈ nearIsl p, lam_i m_i) ≤
              8 * (11 * (K₀ : ℝ)) ^ 3 * ϱ ^ (-(3 : ℝ)) * (lam + lam') := by
            rw [hexch]
            calc ∑ m_i ∈ islandGrid K₀ L',
                  (((Finset.univ.filter fun p => m_i ∈ nearIsl p).card : ℕ) : ℝ) * lam_i m_i
                ≤ ∑ m_i ∈ islandGrid K₀ L',
                    (8 * (11 * (K₀ : ℝ)) ^ 3 * ϱ ^ (-(3 : ℝ))) * lam_i m_i :=
                  Finset.sum_le_sum fun m_i hm =>
                    mul_le_mul_of_nonneg_right (hcount_p_per_m m_i hm) (hlam_i_nn m_i)
              _ = 8 * (11 * (K₀ : ℝ)) ^ 3 * ϱ ^ (-(3 : ℝ)) * (lam + lam') := by
                  rw [← Finset.mul_sum, hlam_i_sum]
          have hpull :
              (∑ p : Fin 3 → Fin (2 * M_half),
                (C_3spin + 8 * C_join * C_cov) * ϱ ^ (-(3 : ℝ)) *
                  (∑ m_i ∈ nearIsl p, lam_i m_i) * √A) =
              ((C_3spin + 8 * C_join * C_cov) * ϱ ^ (-(3 : ℝ)) * √A) *
                (∑ p : Fin 3 → Fin (2 * M_half), ∑ m_i ∈ nearIsl p, lam_i m_i) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by ring
          rw [hpull]
          have hϱ6_le16 : ϱ ^ (-(3 : ℝ)) * ϱ ^ (-(3 : ℝ)) ≤ H ^ (1 / 16 : ℝ) := by
            rw [← Real.rpow_add hϱ_pos]
            dsimp [ϱ]
            rw [← Real.rpow_mul hH_pos.le]
            exact Real.rpow_le_rpow_of_exponent_le hH_ge1 (by norm_num)
          have hlog32 : Real.log H ≤ 32 * H ^ (1 / 32 : ℝ) := by
            have h1 : Real.log (H ^ (1 / 32 : ℝ)) = (1 / 32 : ℝ) * Real.log H :=
              Real.log_rpow hH_pos _
            have h2 : Real.log (H ^ (1 / 32 : ℝ)) ≤ H ^ (1 / 32 : ℝ) - 1 :=
              Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hH_pos _)
            linarith only [h1, h2]
          have hlog_sq16 : (Real.log H) ^ 2 ≤ 1024 * H ^ (1 / 16 : ℝ) := by
            calc (Real.log H) ^ 2 ≤ (32 * H ^ (1 / 32 : ℝ)) ^ 2 :=
                  pow_le_pow_left₀ hlogH_pos.le hlog32 2
              _ = 1024 * (H ^ (1 / 32 : ℝ) * H ^ (1 / 32 : ℝ)) := by ring
              _ = 1024 * H ^ (1 / 16 : ℝ) := by
                  rw [← Real.rpow_add hH_pos]; norm_num
          have hΛ_sum : Λ_p + Λ'_p ≤ (4 * 10 ^ 8 * P ^ 2 + 10 * P) * (Real.log H) ^ 2 := by
            dsimp [Λ'_p, Λ_p]
            have hlog_le_sq : Real.log H ≤ (Real.log H) ^ 2 := by nlinarith only [hlogH_ge1]
            have h1 : 10 * P * Real.log H ≤ 10 * P * (Real.log H) ^ 2 :=
              mul_le_mul_of_nonneg_left hlog_le_sq (by positivity)
            have h2 : (2000 : ℝ) ^ 2 * (10 * P * Real.log H) ^ 2 =
                4 * 10 ^ 8 * P ^ 2 * (Real.log H) ^ 2 := by ring
            linarith only [h1, h2]
          have hCerr_H4 : 32 * C_err_tot * (4 * 10 ^ 8 * P ^ 2 + 10 * P) ≤ H ^ (1 / 4 : ℝ) := by
            have hH_err : (32 * C_err_tot * (4 * 10 ^ 8 * P ^ 2 + 10 * P) + 1) ^ (4 : ℝ) ≤ H :=
              hH₀_err_le.trans hH_ge
            have h1 := Real.rpow_le_rpow (by positivity) hH_err (by norm_num : (0 : ℝ) ≤ 1 / 4)
            rw [← Real.rpow_mul (by positivity),
              show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
            linarith only [h1]
          have h64_H8 : (64 : ℝ) ≤ H ^ (1 / 8 : ℝ) := by
            have hH_9600 : (9600 : ℝ) ^ (200 : ℝ) ≤ H :=
              hH₀_9600_le.trans hH_ge
            have h96 : (9600 : ℝ) ≤ H ^ (1 / 200 : ℝ) := by
              have h1 := Real.rpow_le_rpow (by positivity) hH_9600 (by norm_num : (0 : ℝ) ≤ 1 / 200)
              rwa [← Real.rpow_mul (by norm_num),
                show (200 : ℝ) * (1 / 200 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
            have h2 := Real.rpow_le_rpow_of_exponent_le hH_ge1
              (show (1 / 200 : ℝ) ≤ (1 / 8 : ℝ) by norm_num)
            linarith only [h96, h2]
          calc ((C_3spin + 8 * C_join * C_cov) * ϱ ^ (-(3 : ℝ)) * √A) *
                (∑ p, ∑ m_i ∈ nearIsl p, lam_i m_i)
              ≤ ((C_3spin + 8 * C_join * C_cov) * ϱ ^ (-(3 : ℝ)) * √A) *
                  (8 * (11 * (K₀ : ℝ)) ^ 3 * ϱ ^ (-(3 : ℝ)) * (lam + lam')) :=
                mul_le_mul_of_nonneg_left hsum_lam_near
                  (by dsimp [C_3spin]; positivity)
            _ = C_err_tot * (ϱ ^ (-(3 : ℝ)) * ϱ ^ (-(3 : ℝ))) * ((lam + lam') * √A) := by
                dsimp [C_err_tot]; ring
            _ = C_err_tot * (ϱ ^ (-(3 : ℝ)) * ϱ ^ (-(3 : ℝ))) * ((Λ_p + Λ'_p) * √H) := by
                rw [hlam_sqrtA]
            _ ≤ C_err_tot * H ^ (1 / 16 : ℝ) *
                  (((4 * 10 ^ 8 * P ^ 2 + 10 * P) * (1024 * H ^ (1 / 16 : ℝ))) * H ^ (1 / 2 : ℝ)) := by
                rw [Real.sqrt_eq_rpow]
                exact mul_le_mul
                  (mul_le_mul_of_nonneg_left hϱ6_le16 (by dsimp [C_err_tot, C_3spin]; positivity))
                  (mul_le_mul_of_nonneg_right
                    (hΛ_sum.trans (mul_le_mul_of_nonneg_left hlog_sq16 (by positivity)))
                    (Real.rpow_nonneg hH_pos.le _))
                  (by positivity) (by dsimp [C_err_tot, C_3spin]; positivity)
            _ = (1 / 2 : ℝ) * (64 * (32 * C_err_tot * (4 * 10 ^ 8 * P ^ 2 + 10 * P))) *
                  H ^ (5 / 8 : ℝ) := by
                have hp : H ^ (1 / 16 : ℝ) * H ^ (1 / 16 : ℝ) * H ^ (1 / 2 : ℝ) = H ^ (5 / 8 : ℝ) := by
                  rw [← Real.rpow_add hH_pos, ← Real.rpow_add hH_pos]; norm_num
                calc C_err_tot * H ^ (1 / 16 : ℝ) *
                      (((4 * 10 ^ 8 * P ^ 2 + 10 * P) * (1024 * H ^ (1 / 16 : ℝ))) * H ^ (1 / 2 : ℝ))
                    = (1 / 2 : ℝ) * (64 * (32 * C_err_tot * (4 * 10 ^ 8 * P ^ 2 + 10 * P))) *
                        (H ^ (1 / 16 : ℝ) * H ^ (1 / 16 : ℝ) * H ^ (1 / 2 : ℝ)) := by ring
                  _ = _ := by rw [hp]
            _ ≤ (1 / 2 : ℝ) * (H ^ (1 / 8 : ℝ) * H ^ (1 / 4 : ℝ)) * H ^ (5 / 8 : ℝ) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left
                    (mul_le_mul h64_H8 hCerr_H4 (by dsimp [C_err_tot, C_3spin]; positivity) (by positivity))
                    (by norm_num))
                  (Real.rpow_nonneg hH_pos.le _)
            _ = (1 / 2 : ℝ) * H := by
                rw [mul_assoc, ← Real.rpow_add hH_pos, ← Real.rpow_add hH_pos]
                norm_num
        -- 2. Second sum: `((2 * M_half)^3 : ℝ) * H ^ (-(6 * P + 20)) ≤ (1 / 2) * H`:
        have hsum2_le :
            (∑ _p : Fin 3 → Fin (2 * M_half), H ^ (-(6 * P + 20))) ≤ (1 / 2 : ℝ) * H := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul]
          have h2M_ub : ((2 * M_half : ℕ) : ℝ) ≤ 8 * H ^ (2 * P + 5) := by
            have hdiv_ub : L' * (r : ℝ) / (w_cell : ℝ) ≤ 2 * H ^ (2 * P + 5) := by
              calc L' * (r : ℝ) / (w_cell : ℝ)
                  ≤ L' * (r : ℝ) / ((1 / 2 : ℝ) * (ϱ * (r : ℝ))) :=
                    div_le_div_of_nonneg_left (by dsimp [L']; positivity)
                      (by positivity) hw_cell_lb
                _ = 2 * L' * ϱ⁻¹ := by
                    rw [div_eq_iff (by positivity), div_eq_mul_inv]
                    have hcancel : ϱ⁻¹ * ϱ = 1 := inv_mul_cancel₀ hϱ_pos.ne'
                    calc L' * (r : ℝ) = L' * 1 * (r : ℝ) := by ring
                      _ = L' * (ϱ⁻¹ * ϱ) * (r : ℝ) := by rw [hcancel]
                      _ = 2 * L' * ϱ⁻¹ * ((1 / 2 : ℝ) * (ϱ * (r : ℝ))) := by ring
                _ = 2 * H ^ (2 * P + 4 + 1 / 200) := by
                    dsimp [L', ϱ]
                    rw [← Real.rpow_neg hH_pos.le, neg_div, neg_neg, mul_assoc,
                      ← Real.rpow_add hH_pos]
                _ ≤ 2 * H ^ (2 * P + 5) :=
                    mul_le_mul_of_nonneg_left
                      (Real.rpow_le_rpow_of_exponent_le hH_ge1 (by linarith)) zero_le_two
            have hceil_lt : (⌈L' * (r : ℝ) / (w_cell : ℝ)⌉₊ : ℝ) <
                L' * (r : ℝ) / (w_cell : ℝ) + 1 :=
              Nat.ceil_lt_add_one (by dsimp [L']; positivity)
            have h2_le_Hpow : (2 : ℝ) ≤ H ^ (2 * P + 5) :=
              hH_ge2.trans (Real.self_le_rpow_of_one_le hH_ge1 (by linarith only [hP]))
            dsimp [M_half]
            push_cast
            linarith only [hceil_lt, hdiv_ub, h2_le_Hpow]
          have hcube_ub : (((2 * M_half) ^ 3 : ℕ) : ℝ) ≤ 512 * H ^ (6 * P + 15) := by
            rw [Nat.cast_pow]
            calc ((2 * M_half : ℕ) : ℝ) ^ 3
                ≤ (8 * H ^ (2 * P + 5)) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) h2M_ub 3
              _ = 512 * (H ^ (2 * P + 5)) ^ (3 : ℕ) := by ring
              _ = 512 * H ^ (6 * P + 15) := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul hH_pos.le]
                  congr 2; push_cast; ring
          calc (((2 * M_half) ^ 3 : ℕ) : ℝ) * H ^ (-(6 * P + 20))
              ≤ (512 * H ^ (6 * P + 15)) * H ^ (-(6 * P + 20)) :=
                mul_le_mul_of_nonneg_right hcube_ub (Real.rpow_nonneg hH_pos.le _)
            _ = 512 * H ^ (-(5 : ℝ)) := by
                rw [mul_assoc, ← Real.rpow_add hH_pos]; congr 2; ring
            _ ≤ 512 * 1 := mul_le_mul_of_nonneg_left
                ((Real.rpow_le_rpow_of_exponent_le hH_ge1 (by norm_num : -(5 : ℝ) ≤ 0)).trans_eq
                  (Real.rpow_zero H))
                (by norm_num)
            _ ≤ (1 / 2 : ℝ) * H := by
                have hK_r : (1000 : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast hK₀
                linarith [hH_40K]
        linarith [hsum1_le, hsum2_le]
      -- General Step 3 local comparison `(A.22)` for any `S₁, S₂ ⊆ closedCube (cellCorner p) (2 * w_cell)`
      -- and probability weights `U₁, U₂` of density `≤ 25600 / (ϱ * r) ^ 3`:
      have hloc_pair : ∀ (p : Fin 3 → Fin (2 * M_half)) (S₁ S₂ : Finset Site) (U₁ U₂ : Site → ℝ),
          S₁ ⊆ closedCube (cellCorner M_half w_cell p) (2 * w_cell) →
          S₂ ⊆ closedCube (cellCorner M_half w_cell p) (2 * w_cell) →
          (∀ x, 0 ≤ U₁ x) → (∀ x, x ∉ S₁ → U₁ x = 0) → (∑ x ∈ S₁, U₁ x = 1) →
          (∀ x ∈ S₁, U₁ x ≤ 25600 / (ϱ * (r : ℝ)) ^ 3) →
          (∀ y, 0 ≤ U₂ y) → (∀ y, y ∉ S₂ → U₂ y = 0) → (∑ y ∈ S₂, U₂ y = 1) →
          (∀ y ∈ S₂, U₂ y ≤ 25600 / (ϱ * (r : ℝ)) ^ 3) →
          m' ^ 2 * |(∑ x ∈ S₁, U₁ x * ρ_site x) - (∑ y ∈ S₂, U₂ y * ρ_site y)| ≤ q_cell p := by
        intro p S₁ S₂ U₁ U₂ hS₁_sub hS₂_sub hU₁_nn hU₁_supp hU₁_sum hU₁_dens
          hU₂_nn hU₂_supp hU₂_sum hU₂_dens
        have hS₁_Rbig : S₁ ⊆ cube R_big := fun x hx =>
          hcell_in_Rbig p x ((mem_closedCube_iff_supDist _ x (2 * w_cell)).mp (hS₁_sub hx) |>.trans
            (by nlinarith only [hw_le_r2, hK₀, hr1]))
        have hS₂_Rbig : S₂ ⊆ cube R_big := fun y hy =>
          hcell_in_Rbig p y ((mem_closedCube_iff_supDist _ y (2 * w_cell)).mp (hS₂_sub hy) |>.trans
            (by nlinarith only [hw_le_r2, hK₀, hr1]))
        -- 1. First inequality of `(A.22)` via Lebowitz–Pfister (`lebowitz_pfister_proof`):
        have hlp_ext :
            m' ^ 2 * |(∑ x ∈ S₁, U₁ x * ρ_site x) - (∑ y ∈ S₂, U₂ y * ρ_site y)| ≤
            ∑ x ∈ S₁, ∑ y ∈ S₂, U₁ x * U₂ y *
              Δ_pm (fun ξ => spin (extend Λ_box ξ x) * spin (extend Λ_box ξ y)) := by
          have hdiff_eq :
              (∑ x ∈ S₁, U₁ x * ρ_site x) - (∑ y ∈ S₂, U₂ y * ρ_site y) =
              ∑ x ∈ S₁, ∑ y ∈ S₂, U₁ x * U₂ y * (ρ_site x - ρ_site y) := by
            simp_rw [mul_sub]
            rw [Finset.sum_comm]
            simp_rw [Finset.sum_sub_distrib]
            have h1 : (∑ y ∈ S₂, ∑ x ∈ S₁, U₁ x * U₂ y * ρ_site x) =
                ∑ x ∈ S₁, U₁ x * ρ_site x := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun x _ => ?_
              have : (∑ y ∈ S₂, U₁ x * U₂ y * ρ_site x) =
                  (U₁ x * ρ_site x) * ∑ y ∈ S₂, U₂ y := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
              rw [this, hU₂_sum, mul_one]
            have h2 : (∑ y ∈ S₂, ∑ x ∈ S₁, U₁ x * U₂ y * ρ_site y) =
                ∑ y ∈ S₂, U₂ y * ρ_site y := by
              refine Finset.sum_congr rfl fun y _ => ?_
              have : (∑ x ∈ S₁, U₁ x * U₂ y * ρ_site y) =
                  (U₂ y * ρ_site y) * ∑ x ∈ S₁, U₁ x := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
              rw [this, hU₁_sum, mul_one]
            rw [h1, h2]
          rw [hdiff_eq]
          calc m' ^ 2 * |∑ x ∈ S₁, ∑ y ∈ S₂, U₁ x * U₂ y * (ρ_site x - ρ_site y)|
              ≤ m' ^ 2 * ∑ x ∈ S₁, ∑ y ∈ S₂, U₁ x * U₂ y * |ρ_site x - ρ_site y| := by
                refine mul_le_mul_of_nonneg_left
                  ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ =>
                    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)))
                  (sq_nonneg m')
                rw [abs_mul, abs_of_nonneg (mul_nonneg (hU₁_nn x) (hU₂_nn y))]
            _ = ∑ x ∈ S₁, ∑ y ∈ S₂, U₁ x * U₂ y * (m' ^ 2 * |ρ_site x - ρ_site y|) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun x _ => ?_
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun y _ => by ring
            _ ≤ ∑ x ∈ S₁, ∑ y ∈ S₂, U₁ x * U₂ y *
                  Δ_pm (fun ξ => spin (extend Λ_box ξ x) * spin (extend Λ_box ξ y)) := by
                refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy =>
                  mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hU₁_nn x) (hU₂_nn y))
                have hxR := hS₁_Rbig hx
                have hyR := hS₂_Rbig hy
                have hxΛ := hR_big_Λ hxR
                have hyΛ := hR_big_Λ hyR
                have hlp := lebowitz_pfister_proof (J_box β') hJ'_nn
                  (g_ab β' lam lam') (g_ab β' (-lam) lam') hfield_abs ⟨x, hxΛ⟩ ⟨y, hyΛ⟩
                have hlhs_lp :
                    |gibbsMean (J_box β') (g_ab β' lam lam') (fun ξ => spin (ξ ⟨x, hxΛ⟩)) *
                      gibbsMean (J_box β') (g_ab β' (-lam) lam') (fun ξ => spin (ξ ⟨y, hyΛ⟩)) -
                     gibbsMean (J_box β') (g_ab β' lam lam') (fun ξ => spin (ξ ⟨y, hyΛ⟩)) *
                      gibbsMean (J_box β') (g_ab β' (-lam) lam') (fun ξ => spin (ξ ⟨x, hxΛ⟩))| =
                    a_site x * a_site y * |ρ_site x - ρ_site y| := by
                  have hax : gibbsMean (J_box β') (g_ab β' lam lam') (fun ξ => spin (ξ ⟨x, hxΛ⟩)) = a_site x := by
                    dsimp [a_site, spinMean]; simp [hxR]
                  have hay : gibbsMean (J_box β') (g_ab β' lam lam') (fun ξ => spin (ξ ⟨y, hyΛ⟩)) = a_site y := by
                    dsimp [a_site, spinMean]; simp [hyR]
                  have hbx : gibbsMean (J_box β') (g_ab β' (-lam) lam') (fun ξ => spin (ξ ⟨x, hxΛ⟩)) =
                      a_site x * ρ_site x := (haρ_eq x hxR).symm
                  have hby : gibbsMean (J_box β') (g_ab β' (-lam) lam') (fun ξ => spin (ξ ⟨y, hyΛ⟩)) =
                      a_site y * ρ_site y := (haρ_eq y hyR).symm
                  rw [hax, hay, hbx, hby]
                  have heq : a_site x * (a_site y * ρ_site y) - a_site y * (a_site x * ρ_site x) =
                      -(a_site x * a_site y) * (ρ_site x - ρ_site y) := by ring
                  rw [heq, abs_mul, abs_neg, abs_of_pos
                    (mul_pos (lt_of_lt_of_le hmβ'_pos (ha_lb_all x))
                      (lt_of_lt_of_le hmβ'_pos (ha_lb_all y)))]
                have hrhs_lp :
                    gibbsMean (J_box β') (g_ab β' lam lam')
                      (fun ξ => spin (ξ ⟨x, hxΛ⟩) * spin (ξ ⟨y, hyΛ⟩)) -
                    gibbsMean (J_box β') (g_ab β' (-lam) lam')
                      (fun ξ => spin (ξ ⟨x, hxΛ⟩) * spin (ξ ⟨y, hyΛ⟩)) =
                    Δ_pm (fun ξ => spin (extend Λ_box ξ x) * spin (extend Λ_box ξ y)) := by
                  dsimp [Δ_pm, E_plus, E_minus]; simp [extend, hxΛ, hyΛ]
                rw [hlhs_lp, hrhs_lp] at hlp
                calc m' ^ 2 * |ρ_site x - ρ_site y|
                    = (m' * m') * |ρ_site x - ρ_site y| := by ring
                  _ ≤ (a_site x * a_site y) * |ρ_site x - ρ_site y| :=
                      mul_le_mul_of_nonneg_right
                        (mul_le_mul (ha_lb_all x) (ha_lb_all y) hmβ'_pos.le
                          (lt_of_lt_of_le hmβ'_pos (ha_lb_all x)).le)
                        (abs_nonneg _)
                  _ ≤ _ := hlp
        -- 2. Remove `nearIsl p` from the field (`g_rem_plus`, `g_rem_minus`, `Δ_rem`):
        let V_L_rem (x : Site) : ℝ :=
          if ∃ m_i ∈ nearIsl p, x ∈ islandCube K₀ r m_i then 0 else islandWeight K₀ r L x
        let V_L'_rem (x : Site) : ℝ :=
          if ∃ m_i ∈ nearIsl p, x ∈ islandCube K₀ r m_i then 0 else islandWeight K₀ r L' x
        let g_rem_plus (u : Λ_box) : ℝ :=
          boundaryField β' Λ_box (fun _ => 1) u.1 + lam * V_L_rem u.1 + lam' * V_L'_rem u.1
        let g_rem_minus (u : Λ_box) : ℝ :=
          boundaryField β' Λ_box (fun _ => 1) u.1 - lam * V_L_rem u.1 + lam' * V_L'_rem u.1
        let Δ_rem (F : (Λ_box → Bool) → ℝ) : ℝ :=
          gibbsMean (J_box β') g_rem_plus F - gibbsMean (J_box β') g_rem_minus F
        -- Bound `|Δ_pm - Δ_rem|` for `U₁ ⊗ U₂` and for `edgeSpin (z, 0)` (`z ∈ cellSet p`):
        have hrem_diff :
            (∑ x ∈ S₁, ∑ y ∈ S₂, U₁ x * U₂ y *
              Δ_pm (fun ξ => spin (extend Λ_box ξ x) * spin (extend Λ_box ξ y))) -
            (∑ x ∈ S₁, ∑ y ∈ S₂, U₁ x * U₂ y *
              Δ_rem (fun ξ => spin (extend Λ_box ξ x) * spin (extend Λ_box ξ y))) ≤
              C_3spin * ϱ ^ (-(3 : ℝ)) * (∑ m_i ∈ nearIsl p, lam_i m_i) * √A * A ∧
            ∀ z ∈ cellSet M_half w_cell p,
              Δ_rem (fun ξ => edgeSpin (z, 0) (extend Λ_box ξ)) ≤
                Δ_pm (fun ξ => edgeSpin (z, 0) (extend Λ_box ξ)) +
                2 * C_cov * (∑ m_i ∈ nearIsl p, lam_i m_i) * √A * d := by
          by_cases hnear_ne : (nearIsl p).Nonempty
          · obtain ⟨m₁, hm₁_near⟩ := hnear_ne
            have hnear_eq : nearIsl p = {m₁} := by
              ext m₂; rw [Finset.mem_singleton]
              exact ⟨fun hm₂ => hnear_subsingleton p hm₂ hm₁_near,
                fun hEq => hEq ▸ hm₁_near⟩
            have hm₁_grid : m₁ ∈ islandGrid K₀ L' := (Finset.mem_filter.mp hm₁_near).1
            have hm₁_dist : supDist (cellCorner M_half w_cell p) (islandCenter K₀ r m₁) ≤ 4 * K₀ * r :=
              (Finset.mem_filter.mp hm₁_near).2
            let c₁_isl : Site := islandCenter K₀ r m₁
            let w_m₁ : Site → ℝ := uniformWeight (islandCube K₀ r m₁)
            have hwm₁_nn : ∀ x, 0 ≤ w_m₁ x := fun x => by
              unfold w_m₁ uniformWeight
              split
              · exact inv_nonneg.mpr (Nat.cast_nonneg _)
              · exact le_rfl
            have hwm₁_supp : ∀ x, x ∉ closedCube c₁_isl r → w_m₁ x = 0 := fun x hx => by
              unfold w_m₁ uniformWeight
              exact ite_eq_right (show x ∉ islandCube K₀ r m₁ from hx)
            have hwm₁_sum : ∑ x ∈ closedCube c₁_isl r, w_m₁ x = 1 := by
              dsimp [w_m₁, islandCube, c₁_isl]; unfold uniformWeight
              rw [Finset.sum_congr rfl fun x hx => ite_eq_left hx, Finset.sum_const, nsmul_eq_mul,
                card_closedCube_eq]
              exact mul_inv_cancel₀ (by positivity)
            have hwm₁_dens : ∀ x, w_m₁ x ≤ 1 / (r : ℝ) ^ 3 := fun x => by
              dsimp [w_m₁, islandCube]; unfold uniformWeight
              split_ifs with hx
              · rw [card_closedCube_eq, one_div]; push_cast
                exact inv_anti₀ (pow_pos hr_pos 3)
                  (pow_le_pow_left₀ hr_pos.le (by linarith only [hr_pos]) 3)
              · positivity
            -- Exact field split `g_ab β' (±lam) lam' = g_rem_± + a_± * w_m₁`:
            let a_plus : ℝ := lam_L_i m₁ + lam_L'_i m₁
            let a_minus : ℝ := -lam_L_i m₁ + lam_L'_i m₁
            have hap_abs : |a_plus| ≤ lam_i m₁ := (abs_of_nonneg (hlam_i_nn m₁)).le
            have ham_abs : |a_minus| ≤ lam_i m₁ := by
              have h1 : 0 ≤ lam_L_i m₁ := by
                unfold lam_L_i
                split
                · exact div_nonneg hlam_pos.le (Nat.cast_nonneg _)
                · exact le_rfl
              have h2 : 0 ≤ lam_L'_i m₁ := by
                unfold lam_L'_i
                rw [ite_eq_left hm₁_grid]
                exact div_nonneg hlam'_pos.le (Nat.cast_nonneg _)
              exact (abs_add_le (-(lam_L_i m₁)) (lam_L'_i m₁)).trans
                (add_le_add ((abs_neg (lam_L_i m₁)).trans (abs_of_nonneg h1)).le (abs_of_nonneg h2).le)
            have hK1 : 1 ≤ K₀ := Nat.le_trans (by decide : 1 ≤ 1000) hK₀
            have hr6 : r ≤ 6 * K₀ * r := Nat.le_mul_of_pos_left r (Nat.mul_pos (by decide : 0 < 6) hK1)
            have hcard_m₁ : (islandCube K₀ r m₁).card = (2 * r + 1) ^ 3 :=
              card_closedCube_eq c₁_isl r
            have hV_split (B a : ℝ)
                (hc : (islandSites K₀ r B).card = (islandGrid K₀ B).card * (2 * r + 1) ^ 3)
                (x : Site) :
                a * islandWeight K₀ r B x =
                  a * (if ∃ m ∈ nearIsl p, x ∈ islandCube K₀ r m then 0 else islandWeight K₀ r B x) +
                  (if m₁ ∈ islandGrid K₀ B then a / ((islandGrid K₀ B).card : ℝ) else 0) * w_m₁ x := by
              by_cases hx : ∃ m ∈ nearIsl p, x ∈ islandCube K₀ r m
              · rw [ite_eq_left hx, mul_zero, zero_add]
                obtain ⟨m, hm, hxm⟩ := hx
                have hx1 : x ∈ islandCube K₀ r m₁ := (hnear_subsingleton p hm hm₁_near) ▸ hxm
                by_cases hmB : m₁ ∈ islandGrid K₀ B
                · have hxin : x ∈ islandSites K₀ r B := Finset.mem_biUnion.mpr ⟨m₁, hmB, hx1⟩
                  rw [ite_eq_left hmB]
                  unfold islandWeight w_m₁ uniformWeight
                  rw [ite_eq_left hxin, ite_eq_left hx1, hc, hcard_m₁, Nat.cast_mul, mul_inv, div_eq_mul_inv]
                  exact (mul_assoc a _ _).symm
                · have hxnot : x ∉ islandSites K₀ r B := by
                    intro hxin
                    obtain ⟨m₂, hm₂, hx2⟩ := Finset.mem_biUnion.mp hxin
                    have hne : m₂ ≠ m₁ := fun he => hmB (he ▸ hm₂)
                    exact Finset.disjoint_left.mp (islandCube_disjoint_of_ne hK1 hr1 hne) hx2
                      (AppA1Local261GProof.closedCube_mono c₁_isl hr6 hx1)
                  rw [ite_eq_right hmB, zero_mul]
                  unfold islandWeight uniformWeight
                  rw [ite_eq_right hxnot, mul_zero]
              · have hx1 : x ∉ closedCube c₁_isl r := fun hmem => hx ⟨m₁, hm₁_near, hmem⟩
                rw [ite_eq_right hx, hwm₁_supp x hx1, mul_zero, add_zero]
            have hV_L_split : ∀ x : Site,
                lam * islandWeight K₀ r L x = lam * V_L_rem x + lam_L_i m₁ * w_m₁ x :=
              hV_split L lam hprop_L.2.2.1
            have hV_L'_split : ∀ x : Site,
                lam' * islandWeight K₀ r L' x = lam' * V_L'_rem x + lam_L'_i m₁ * w_m₁ x :=
              hV_split L' lam' hprop_L'.2.2.1
            have hg_plus_eq : ∀ u : Λ_box, g_ab β' lam lam' u = g_rem_plus u + a_plus * w_m₁ u.1 := by
              intro u; dsimp [g_ab, g_rem_plus, a_plus]
              rw [hV_L_split u.1, hV_L'_split u.1]
              exact (show ∀ b t v p q w : ℝ,
                b + (t + p * w) + (v + q * w) = b + t + v + (p + q) * w by
                intros; ring) _ _ _ _ _ _
            have hg_minus_eq : ∀ u : Λ_box, g_ab β' (-lam) lam' u = g_rem_minus u + a_minus * w_m₁ u.1 := by
              intro u; dsimp [g_ab, g_rem_minus, a_minus]
              rw [neg_mul, hV_L_split u.1, hV_L'_split u.1]
              exact (show ∀ b t v p q w : ℝ,
                b + -(t + p * w) + (v + q * w) = b - t + v + (-p + q) * w by
                intros; ring) _ _ _ _ _ _
            -- Check `closedCube c₁_isl (6 * K₀ * r + 1) ⊆ Λ_box` and `g_rem_± = 0` on `closedCube c₁_isl (6 * K₀ * r)`:
            have hc1_6K1_Rbig : closedCube c₁_isl (6 * K₀ * r + 1) ⊆ cube R_big := by
              intro x hx
              simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc]
              intro d
              have h1 : ((x - c₁_isl) d).natAbs ≤ 6 * K₀ * r + 1 :=
                (Finset.le_sup (f := fun i : Fin 3 => ((x - c₁_isl) i).natAbs)
                  (Finset.mem_univ d)).trans ((mem_closedCube_iff_supDist _ x _).mp hx)
              have h2 : ((cellCorner M_half w_cell p - c₁_isl) d).natAbs ≤ 4 * K₀ * r :=
                (Finset.le_sup (f := fun i : Fin 3 =>
                  ((cellCorner M_half w_cell p - c₁_isl) i).natAbs)
                  (Finset.mem_univ d)).trans hm₁_dist
              have hc_abs : |cellCorner M_half w_cell p d| ≤ ((M_half * w_cell : ℕ) : ℤ) := by
                have hp_lt : (p d).val < 2 * M_half := (p d).2
                simp only [cellCorner, Nat.cast_mul, abs_mul,
                  abs_of_nonneg (show (0 : ℤ) ≤ (w_cell : ℤ) by positivity)]
                exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by omega, by omega⟩) (by positivity)
              have hxd : |x d - c₁_isl d| ≤ ((6 * K₀ * r + 1 : ℕ) : ℤ) :=
                (Int.abs_eq_natAbs _).trans_le (Int.ofNat_le.mpr h1)
              have hcd : |cellCorner M_half w_cell p d - c₁_isl d| ≤ ((4 * K₀ * r : ℕ) : ℤ) :=
                (Int.abs_eq_natAbs _).trans_le (Int.ofNat_le.mpr h2)
              have htot : |x d| ≤ (R_big : ℤ) := by
                have htri1 : |x d| ≤ |x d - c₁_isl d| +
                    (|c₁_isl d - cellCorner M_half w_cell p d| + |cellCorner M_half w_cell p d|) := by
                  have hxc : |x d| ≤ |x d - c₁_isl d| + |c₁_isl d| :=
                    sub_le_iff_le_add.mp (abs_sub_abs_le_abs_sub (x d) (c₁_isl d))
                  exact hxc.trans (add_le_add le_rfl (sub_le_iff_le_add.mp
                    (abs_sub_abs_le_abs_sub (c₁_isl d) (cellCorner M_half w_cell p d))))
                rw [abs_sub_comm (c₁_isl d)] at htri1
                refine htri1.trans ((add_le_add hxd (add_le_add hcd hc_abs)).trans ?_)
                exact_mod_cast (show 6 * K₀ * r + 1 + (4 * K₀ * r + M_half * w_cell) ≤ R_big by
                  simp only [R_big, Nat.mul_assoc]
                  omega)
              exact abs_le.mp htot
            have hc1_6K1_Λ : closedCube c₁_isl (6 * K₀ * r + 1) ⊆ Λ_box :=
              hc1_6K1_Rbig.trans hR_big_Λ
            have hg_out_zero_6K : ∀ x ∈ closedCube c₁_isl (6 * K₀ * r),
                boundaryField β' Λ_box (fun _ => 1) x = 0 ∧ V_L_rem x = 0 ∧ V_L'_rem x = 0 := by
              intro x hx
              have hbf0 : boundaryField β' Λ_box (fun _ => 1) x = 0 := by
                unfold boundaryField
                have hnb : neighbours x ⊆ Λ_box :=
                  (closedCube_neighbours_subset c₁_isl (6 * K₀ * r) hx).trans hc1_6K1_Λ
                rw [Finset.sdiff_eq_empty_iff_subset.mpr hnb, Finset.sum_empty, mul_zero]
              have hzero (B : ℝ) :
                  (if ∃ m ∈ nearIsl p, x ∈ islandCube K₀ r m then 0 else islandWeight K₀ r B x) = 0 := by
                split
                · rfl
                · rename_i hnone
                  have hxout : x ∉ islandSites K₀ r B := by
                    intro hxin
                    obtain ⟨m₂, _, hx2⟩ := Finset.mem_biUnion.mp hxin
                    have hne : m₂ ≠ m₁ := fun he => hnone ⟨m₁, hm₁_near, he ▸ hx2⟩
                    exact Finset.disjoint_left.mp (islandCube_disjoint_of_ne hK1 hr1 hne) hx2 hx
                  unfold islandWeight uniformWeight
                  rw [ite_eq_right hxout]
              exact ⟨hbf0, hzero L, hzero L'⟩
            have hc1_r_Λ : closedCube c₁_isl r ⊆ Λ_box :=
              (AppA1Local261GProof.closedCube_mono c₁_isl (Nat.le_succ_of_le hr6)).trans hc1_6K1_Λ
            have hlin_wm1 : ∀ ξ : Λ_box → Bool,
                linearSpin (fun u : Λ_box => w_m₁ u.1) ξ =
                ∑ x ∈ closedCube c₁_isl r, w_m₁ x * spin (extend Λ_box ξ x) := by
              intro ξ; unfold linearSpin
              rw [← Finset.sum_subset
                (s₁ := Finset.univ.filter fun u : Λ_box => u.1 ∈ closedCube c₁_isl r)
                (s₂ := Finset.univ) (Finset.subset_univ _)]
              · exact Finset.sum_bij (fun (u : Λ_box) _ => u.1)
                  (fun u hu => (Finset.mem_filter.mp hu).2)
                  (fun u₁ _ u₂ _ h => Subtype.ext h)
                  (fun x hx => ⟨⟨x, hc1_r_Λ hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩)
                  (fun u _ => by
                    change w_m₁ u.1 * spin (ξ u) = w_m₁ u.1 * spin (extend Λ_box ξ u.1)
                    simp only [extend, dif_pos u.2])
              · intro u _ hu_not
                change w_m₁ u.1 * spin (ξ u) = 0
                exact (congrArg (fun a : ℝ => a * spin (ξ u))
                  (hwm₁_supp u.1 fun hx =>
                    hu_not (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hx⟩))).trans (zero_mul _)
            -- Intermediate field bound `|g_rem_± u + s * a_± * w_m₁ u.1| ≤ g_ab β' lam lam' u` for `s ∈ [0, 1]`:
            have hinter_abs : ∀ (s : ℝ), s ∈ Icc (0 : ℝ) 1 → ∀ u : Λ_box,
                |g_rem_plus u + s * a_plus * w_m₁ u.1| ≤ g_ab β' lam lam' u ∧
                |g_rem_minus u + s * a_minus * w_m₁ u.1| ≤ g_ab β' lam lam' u := by
              intro s hs u
              have hbf_nn : 0 ≤ boundaryField β' Λ_box (fun _ => 1) u.1 := by
                unfold boundaryField
                exact mul_nonneg hβ'_nn (Finset.sum_nonneg fun _ _ => zero_le_one)
              have hVLr_nn : 0 ≤ lam * V_L_rem u.1 := by
                dsimp [V_L_rem]; split_ifs
                · exact mul_nonneg hlam_pos.le le_rfl
                · exact mul_nonneg hlam_pos.le (hprop_L.2.2.2.2.2.2.1 u.1)
              have hVL'r_nn : 0 ≤ lam' * V_L'_rem u.1 := by
                dsimp [V_L'_rem]; split_ifs
                · exact mul_nonneg hlam'_pos.le le_rfl
                · exact mul_nonneg hlam'_pos.le (hprop_L'.2.2.2.2.2.2.1 u.1)
              have hsap : |s * a_plus * w_m₁ u.1| ≤ a_plus * w_m₁ u.1 := by
                have hap_nn : 0 ≤ a_plus := hlam_i_nn m₁
                rw [abs_mul, abs_mul, abs_of_nonneg hs.1, abs_of_nonneg hap_nn,
                  abs_of_nonneg (hwm₁_nn u.1)]
                exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hap_nn hs.2) (hwm₁_nn u.1)
              have hsam : |s * a_minus * w_m₁ u.1| ≤ a_plus * w_m₁ u.1 := by
                rw [abs_mul, abs_mul, abs_of_nonneg hs.1, abs_of_nonneg (hwm₁_nn u.1)]
                have h1 : s * |a_minus| ≤ a_plus := by
                  calc s * |a_minus| ≤ 1 * lam_i m₁ :=
                        mul_le_mul hs.2 ham_abs (abs_nonneg _) zero_le_one
                    _ = a_plus := one_mul _
                exact mul_le_mul_of_nonneg_right h1 (hwm₁_nn u.1)
              rw [hg_plus_eq u]
              constructor
              · refine (abs_add_le _ _).trans ?_
                have hgr_nn : 0 ≤ g_rem_plus u := add_nonneg (add_nonneg hbf_nn hVLr_nn) hVL'r_nn
                rw [abs_of_nonneg hgr_nn]; exact add_le_add le_rfl hsap
              · refine (abs_add_le _ _).trans ?_
                have hgm_abs : |g_rem_minus u| ≤ g_rem_plus u := by
                  dsimp [g_rem_minus, g_rem_plus]; rw [abs_le]; constructor <;> linarith only [hbf_nn, hVLr_nn, hVL'r_nn]
                exact add_le_add hgm_abs hsam
            -- Bound 1 of `(A.23)`: 3-spin covariance bound for `U₁ ⊗ U₂`:
            have hcov_3spin_ub : ∀ (g_s : Λ_box → ℝ),
                (∀ u : Λ_box, |g_s u| ≤ g_ab β' lam lam' u) →
                |gibbsCov (J_box β') g_s
                  (fun ξ => ∑ x ∈ S₁, ∑ y ∈ S₂, U₁ x * U₂ y *
                    (spin (extend Λ_box ξ x) * spin (extend Λ_box ξ y)))
                  (linearSpin (fun u : Λ_box => w_m₁ u.1))| ≤
                (C_3spin / 2) * ϱ ^ (-(3 : ℝ)) * √A * A := by
              intro g_s hgs_abs
              -- Express covariance bilinearly over `x ∈ S₁`, `y ∈ S₂`, `z ∈ closedCube c₁_isl r`:
              have hbilin_c :
                  gibbsCov (J_box β') g_s
                    (fun ξ => ∑ x ∈ S₁, ∑ y ∈ S₂, U₁ x * U₂ y *
                      (spin (extend Λ_box ξ x) * spin (extend Λ_box ξ y)))
                    (linearSpin (fun u : Λ_box => w_m₁ u.1)) =
                  ∑ x ∈ S₁, ∑ y ∈ S₂, ∑ z ∈ closedCube c₁_isl r,
                    U₁ x * U₂ y * w_m₁ z *
                      gibbsCov (J_box β') g_s
                        (fun ξ => spin (extend Λ_box ξ x) * spin (extend Λ_box ξ y))
                        (fun ξ => spin (extend Λ_box ξ z)) := by
                have hlhs_rw :
                    gibbsCov (J_box β') g_s
                      (fun ξ => ∑ x ∈ S₁, ∑ y ∈ S₂, U₁ x * U₂ y *
                        (spin (extend Λ_box ξ x) * spin (extend Λ_box ξ y)))
                      (linearSpin (fun u : Λ_box => w_m₁ u.1)) =
                    gibbsCov (J_box β') g_s
                      (fun ξ => ∑ x ∈ S₁, ∑ y ∈ S₂, U₁ x * U₂ y *
                        (spin (extend Λ_box ξ x) * spin (extend Λ_box ξ y)))
                      (fun ξ => ∑ z ∈ closedCube c₁_isl r, w_m₁ z * spin (extend Λ_box ξ z)) := by
                  exact congrArg (gibbsCov (J_box β') g_s _) (funext hlin_wm1)
                rw [hlhs_rw]; unfold gibbsCov
                have hm_prod :
                    gibbsMean (J_box β') g_s
                      (fun ξ => (∑ x ∈ S₁, ∑ y ∈ S₂, U₁ x * U₂ y *
                        (spin (extend Λ_box ξ x) * spin (extend Λ_box ξ y))) *
                        (∑ z ∈ closedCube c₁_isl r, w_m₁ z * spin (extend Λ_box ξ z))) =
                    ∑ x ∈ S₁, ∑ y ∈ S₂, ∑ z ∈ closedCube c₁_isl r,
                      (U₁ x * U₂ y * w_m₁ z) *
                        gibbsMean (J_box β') g_s
                          (fun ξ => (spin (extend Λ_box ξ x) * spin (extend Λ_box ξ y)) *
                            spin (extend Λ_box ξ z)) := by
                  have hf : (fun ξ : Λ_box → Bool =>
                      (∑ x ∈ S₁, ∑ y ∈ S₂, U₁ x * U₂ y *
                        (spin (extend Λ_box ξ x) * spin (extend Λ_box ξ y))) *
                        (∑ z ∈ closedCube c₁_isl r, w_m₁ z * spin (extend Λ_box ξ z))) =
                      fun ξ => ∑ x ∈ S₁, ∑ y ∈ S₂, ∑ z ∈ closedCube c₁_isl r,
                        (U₁ x * U₂ y * w_m₁ z) *
                          ((spin (extend Λ_box ξ x) * spin (extend Λ_box ξ y)) *
                            spin (extend Λ_box ξ z)) := by
                    funext ξ; rw [Finset.sum_mul]
                    refine Finset.sum_congr rfl fun x _ => ?_
                    rw [Finset.sum_mul]
                    refine Finset.sum_congr rfl fun y _ => ?_
                    rw [Finset.mul_sum]
                    exact Finset.sum_congr rfl fun z _ => mul_mul_mul_comm (U₁ x * U₂ y) _ (w_m₁ z) _
                  rw [hf, gibbsMean_sum]
                  refine Finset.sum_congr rfl fun x _ => ?_
                  rw [gibbsMean_sum]
                  refine Finset.sum_congr rfl fun y _ => ?_
                  rw [gibbsMean_sum]
                  exact Finset.sum_congr rfl fun z _ => gibbsMean_const_mul _ _ _ _
                have hm1 :
                    gibbsMean (J_box β') g_s
                      (fun ξ => ∑ x ∈ S₁, ∑ y ∈ S₂, U₁ x * U₂ y *
                        (spin (extend Λ_box ξ x) * spin (extend Λ_box ξ y))) =
                    ∑ x ∈ S₁, ∑ y ∈ S₂, (U₁ x * U₂ y) *
                      gibbsMean (J_box β') g_s
                        (fun ξ => spin (extend Λ_box ξ x) * spin (extend Λ_box ξ y)) := by
                  rw [gibbsMean_sum]
                  refine Finset.sum_congr rfl fun x _ => ?_
                  rw [gibbsMean_sum]
                  exact Finset.sum_congr rfl fun y _ => gibbsMean_const_mul _ _ _ _
                have hm2 :
                    gibbsMean (J_box β') g_s
                      (fun ξ => ∑ z ∈ closedCube c₁_isl r, w_m₁ z * spin (extend Λ_box ξ z)) =
                    ∑ z ∈ closedCube c₁_isl r, w_m₁ z *
                      gibbsMean (J_box β') g_s (fun ξ => spin (extend Λ_box ξ z)) := by
                  rw [gibbsMean_sum]
                  exact Finset.sum_congr rfl fun z _ => gibbsMean_const_mul _ _ _ _
                rw [hm_prod, hm1, hm2, Finset.sum_mul]
                simp_rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
                exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
                  Finset.sum_congr rfl fun z _ => by ring
              -- Under `h_plus = g_ab β' lam lam'`, every `q ∈ cube R_big` has `0 ≤ ⟨σ_q⟩ ≤ 2 * √A`
              -- and `⟨σ_{q₁} σ_{q₂}⟩ ≤ truncPair β' q₁ q₂ + 4 * A`:
              have hm_2sqrtA : ∀ (q : Site) (hq : q ∈ cube R_big),
                  spinMean (J_box β') (g_ab β' lam lam') ⟨q, hR_big_Λ hq⟩ ≤ 2 * √A := by
                intro q hq
                have hub := (hmeans_A19 β' hβ' hlam_pos.le le_rfl hlam'_pos.le le_rfl
                  ⟨q, hR_big_Λ hq⟩ hq).2.1
                have hmβ_le_sqrtA : spontMag β ≤ √A := by
                  have hsq : spontMag β ^ 2 ≤ A := by
                    have hAm2 : A = H * spontMag β ^ 2 :=
                      (div_mul_cancel₀ _ (sq_pos_of_pos hmβ_pos).ne').symm
                    nlinarith only [hAm2, sq_nonneg (spontMag β), hH_ge1]
                  exact (Real.sqrt_sq hmβ_pos.le).symm.trans_le (Real.sqrt_le_sqrt hsq)
                have h12 : 1 + 2 * η ≤ 2 := by linarith only [hη_le_θ'16]
                calc spinMean (J_box β') (g_ab β' lam lam') ⟨q, hR_big_Λ hq⟩
                    ≤ (1 + 2 * η) * spontMag β := hub
                  _ ≤ 2 * √A := mul_le_mul h12 hmβ_le_sqrtA hmβ_pos.le zero_le_two
              have hpair_hplus : ∀ (q₁ : Site) (hq₁ : q₁ ∈ cube R_big) (q₂ : Site) (hq₂ : q₂ ∈ cube R_big),
                  gibbsMean (J_box β') (g_ab β' lam lam')
                    (fun ξ => spin (ξ ⟨q₁, hR_big_Λ hq₁⟩) *
                      spin (ξ ⟨q₂, hR_big_Λ hq₂⟩)) ≤
                  truncPair β' q₁ q₂ + 4 * A := by
                intro q₁ hq₁ q₂ hq₂
                set u₁ : Λ_box := ⟨q₁, hR_big_Λ hq₁⟩
                set u₂ : Λ_box := ⟨q₂, hR_big_Λ hq₂⟩
                have hcov_id :
                    gibbsMean (J_box β') (g_ab β' lam lam') (fun ξ => spin (ξ u₁) * spin (ξ u₂)) =
                    gibbsCov (J_box β') (g_ab β' lam lam') (fun ξ => spin (ξ u₁)) (fun ξ => spin (ξ u₂)) +
                    spinMean (J_box β') (g_ab β' lam lam') u₁ *
                      spinMean (J_box β') (g_ab β' lam lam') u₂ := by
                  unfold gibbsCov spinMean; ring
                have hghs := ghs_cov_antitone_field (J_box β') hJ'_nn
                  (fun v => boundaryField β' Λ_box (fun _ => 1) v.1)
                  (fun v => lam * islandWeight K₀ r L v.1 + lam' * islandWeight K₀ r L' v.1)
                  (fun v => by unfold boundaryField; exact mul_nonneg hβ'_nn (Finset.sum_nonneg fun _ _ => zero_le_one))
                  (fun v => add_nonneg (mul_nonneg hlam_pos.le (hprop_L.2.2.2.2.2.2.1 v.1))
                    (mul_nonneg hlam'_pos.le (hprop_L'.2.2.2.2.2.2.1 v.1)))
                  u₁ u₂
                have hg_eq : (fun v : Λ_box => boundaryField β' Λ_box (fun _ => 1) v.1 +
                    (lam * islandWeight K₀ r L v.1 + lam' * islandWeight K₀ r L' v.1)) =
                    g_ab β' lam lam' := funext fun v => by dsimp [g_ab]; ring
                rw [hg_eq] at hghs
                have hpbc : gibbsCov (J_box β') (fun v => boundaryField β' Λ_box (fun _ => 1) v.1)
                    (fun ξ => spin (ξ u₁)) (fun ξ => spin (ξ u₂)) = plusBoxCov β' Λ_box q₁ q₂ := by
                  unfold plusBoxCov plusBoxExpect boxExpect gibbsCov
                  simp [J_box, extend, u₁, u₂, hR_big_Λ hq₁, hR_big_Λ hq₂]
                rw [hpbc] at hghs
                have hcov_tp := hghs.trans (plusBoxCov_le_truncPair hβ'_nn hplus_β' htrans_β'
                  Λ_box (hR_big_Λ hq₁) (hR_big_Λ hq₂))
                have hm1_nn : 0 ≤ spinMean (J_box β') (g_ab β' lam lam') u₁ :=
                  hmβ'_pos.le.trans (hmeans_A19 β' hβ' hlam_pos.le le_rfl hlam'_pos.le le_rfl u₁ hq₁).1
                have hm2_nn : 0 ≤ spinMean (J_box β') (g_ab β' lam lam') u₂ :=
                  hmβ'_pos.le.trans (hmeans_A19 β' hβ' hlam_pos.le le_rfl hlam'_pos.le le_rfl u₂ hq₂).1
                have hprod_4A :
                    spinMean (J_box β') (g_ab β' lam lam') u₁ *
                      spinMean (J_box β') (g_ab β' lam lam') u₂ ≤ 4 * A := by
                  calc spinMean (J_box β') (g_ab β' lam lam') u₁ *
                        spinMean (J_box β') (g_ab β' lam lam') u₂
                      ≤ (2 * √A) * (2 * √A) :=
                        mul_le_mul (hm_2sqrtA q₁ hq₁) (hm_2sqrtA q₂ hq₂) hm2_nn (by positivity)
                    _ = 4 * (√A * √A) := by ring
                    _ = 4 * A := by rw [Real.mul_self_sqrt hA_pos.le]
                rw [hcov_id]
                exact add_le_add hcov_tp hprod_4A
              -- Pointwise bound on `|gibbsCov (J_box β') g_s (σ_x σ_y) σ_z|`:
              have hpt_3 : ∀ x ∈ S₁, ∀ y ∈ S₂, ∀ z ∈ closedCube c₁_isl r,
                  |gibbsCov (J_box β') g_s
                    (fun ξ => spin (extend Λ_box ξ x) * spin (extend Λ_box ξ y))
                    (fun ξ => spin (extend Λ_box ξ z))| ≤
                  (2 * √A) * (2 * (truncPair β' x y + 4 * A) +
                    (truncPair β' x z + 4 * A) + (truncPair β' y z + 4 * A)) := by
                intro x hx y hy z hz
                have hxR := hS₁_Rbig hx
                have hyR := hS₂_Rbig hy
                have hzR : z ∈ cube R_big :=
                  hc1_6K1_Rbig (AppA1Local261GProof.closedCube_mono c₁_isl (by nlinarith only [hK₀, hr1]) hz)
                set ux : Λ_box := ⟨x, hR_big_Λ hxR⟩
                set uy : Λ_box := ⟨y, hR_big_Λ hyR⟩
                set uz : Λ_box := ⟨z, hR_big_Λ hzR⟩
                have hext_eq :
                    gibbsCov (J_box β') g_s
                      (fun ξ => spin (extend Λ_box ξ x) * spin (extend Λ_box ξ y))
                      (fun ξ => spin (extend Λ_box ξ z)) =
                    gibbsMean (J_box β') g_s (fun ξ => spin (ξ ux) * spin (ξ uy) * spin (ξ uz)) -
                    gibbsMean (J_box β') g_s (fun ξ => spin (ξ ux) * spin (ξ uy)) *
                      spinMean (J_box β') g_s uz := by
                  unfold gibbsCov spinMean
                  simp [extend, ux, uy, uz, hR_big_Λ hxR, hR_big_Λ hyR, hR_big_Λ hzR]
                rw [hext_eq]
                obtain ⟨hgin1, hgin2, hgin3⟩ :=
                  ginibre_abs_one_two_three_le (J_box β') hJ'_nn (g_ab β' lam lam') g_s hgs_abs ux uy uz
                have hg_nn : ∀ v : Λ_box, 0 ≤ g_ab β' lam lam' v :=
                  fun v => (abs_nonneg _).trans (hgs_abs v)
                have hghs3 := ghs_three_spin_le_sum_pair_mean (J_box β') hJ'_nn
                  (g_ab β' lam lam') hg_nn ux uy uz
                have h1_nn : 0 ≤ gibbsMean (J_box β') (g_ab β' lam lam') (fun ξ => spin (ξ ux) * spin (ξ uy)) :=
                  (abs_nonneg _).trans hgin2
                have h2_nn : 0 ≤ gibbsMean (J_box β') (g_ab β' lam lam') (fun ξ => spin (ξ ux) * spin (ξ uz)) :=
                  (abs_nonneg _).trans
                    (ginibre_abs_one_two_three_le (J_box β') hJ'_nn (g_ab β' lam lam') g_s hgs_abs ux uz uz).2.1
                have h3_nn : 0 ≤ gibbsMean (J_box β') (g_ab β' lam lam') (fun ξ => spin (ξ uy) * spin (ξ uz)) :=
                  (abs_nonneg _).trans
                    (ginibre_abs_one_two_three_le (J_box β') hJ'_nn (g_ab β' lam lam') g_s hgs_abs uy uz uz).2.1
                have hmx_ub : spinMean (J_box β') (g_ab β' lam lam') ux ≤ 2 * √A := hm_2sqrtA x hxR
                have hmy_ub : spinMean (J_box β') (g_ab β' lam lam') uy ≤ 2 * √A := hm_2sqrtA y hyR
                have hmz_ub : spinMean (J_box β') (g_ab β' lam lam') uz ≤ 2 * √A := hm_2sqrtA z hzR
                have hpxy := hpair_hplus x hxR y hyR
                have hpxz := hpair_hplus x hxR z hzR
                have hpyz := hpair_hplus y hyR z hzR
                calc |gibbsMean (J_box β') g_s (fun ξ => spin (ξ ux) * spin (ξ uy) * spin (ξ uz)) -
                      gibbsMean (J_box β') g_s (fun ξ => spin (ξ ux) * spin (ξ uy)) *
                        spinMean (J_box β') g_s uz|
                    ≤ |gibbsMean (J_box β') g_s (fun ξ => spin (ξ ux) * spin (ξ uy) * spin (ξ uz))| +
                      |gibbsMean (J_box β') g_s (fun ξ => spin (ξ ux) * spin (ξ uy))| *
                        |spinMean (J_box β') g_s uz| :=
                      (abs_sub _ _).trans (by rw [abs_mul])
                  _ ≤ gibbsMean (J_box β') (g_ab β' lam lam')
                        (fun ξ => spin (ξ ux) * spin (ξ uy) * spin (ξ uz)) +
                      gibbsMean (J_box β') (g_ab β' lam lam')
                        (fun ξ => spin (ξ ux) * spin (ξ uy)) *
                        spinMean (J_box β') (g_ab β' lam lam') uz :=
                      add_le_add hgin3 (mul_le_mul hgin2 hgin1 (abs_nonneg _) h1_nn)
                  _ ≤ 2 * gibbsMean (J_box β') (g_ab β' lam lam')
                        (fun ξ => spin (ξ ux) * spin (ξ uy)) *
                        spinMean (J_box β') (g_ab β' lam lam') uz +
                      gibbsMean (J_box β') (g_ab β' lam lam')
                        (fun ξ => spin (ξ ux) * spin (ξ uz)) *
                        spinMean (J_box β') (g_ab β' lam lam') uy +
                      gibbsMean (J_box β') (g_ab β' lam lam')
                        (fun ξ => spin (ξ uy) * spin (ξ uz)) *
                        spinMean (J_box β') (g_ab β' lam lam') ux := by linarith only [hghs3]
                  _ ≤ 2 * (truncPair β' x y + 4 * A) * (2 * √A) +
                      (truncPair β' x z + 4 * A) * (2 * √A) +
                      (truncPair β' y z + 4 * A) * (2 * √A) :=
                      add_le_add
                        (add_le_add
                          (mul_le_mul (mul_le_mul_of_nonneg_left hpxy zero_le_two) hmz_ub
                            ((abs_nonneg _).trans hgin1) (by linarith only [hA_pos, hT_nn_β' x y]))
                          (mul_le_mul hpxz hmy_ub ((abs_nonneg _).trans
                            (ginibre_abs_one_two_three_le (J_box β') hJ'_nn _ g_s hgs_abs ux uy uy).1)
                            (by linarith only [hA_pos, hT_nn_β' x z])))
                        (mul_le_mul hpyz hmx_ub ((abs_nonneg _).trans
                          (ginibre_abs_one_two_three_le (J_box β') hJ'_nn _ g_s hgs_abs ux ux ux).1)
                          (by linarith only [hA_pos, hT_nn_β' y z]))
                  _ = (2 * √A) * (2 * (truncPair β' x y + 4 * A) +
                        (truncPair β' x z + 4 * A) + (truncPair β' y z + 4 * A)) := by ring
              -- Average `hpt_3` over `x ~ U₁, y ~ U₂, z ~ w_m₁` using `htp_β'`:
              have hϱ_inv3_ge1 : (1 : ℝ) ≤ ϱ ^ (-(3 : ℝ)) := by
                rw [Real.rpow_neg hϱ_pos.le, Real.rpow_ofNat, one_le_inv₀ (pow_pos hϱ_pos 3)]
                exact pow_le_one₀ hϱ_pos.le (by linarith only [h3ϱ_small])
              have hU₂_tp : ∀ x : Site,
                  ∑ y ∈ S₂, U₂ y * truncPair β' x y ≤ C_tp * 204801 * ϱ ^ (-(3 : ℝ)) * A := by
                intro x
                have hCU : ∀ y ∈ S₂, U₂ y ≤ (25600 * ϱ ^ (-(3 : ℝ))) / (r : ℝ) ^ 3 := fun y hy => by
                  refine (hU₂_dens y hy).trans_eq ?_
                  rw [Real.rpow_neg hϱ_pos.le, Real.rpow_ofNat, mul_pow]
                  field_simp [hϱ_pos.ne', hr_pos.ne']
                have h1 := htp_β' r S₂ U₂ (25600 * ϱ ^ (-(3 : ℝ))) hr1 hr_le_N'
                  (by positivity) hU₂_nn hU₂_sum hCU x
                refine h1.trans ?_
                have h2 : 1 + 25600 * ϱ ^ (-(3 : ℝ)) ≤ 204801 * ϱ ^ (-(3 : ℝ)) := by
                  linarith only [hϱ_inv3_ge1]
                calc C_tp * (1 + 25600 * ϱ ^ (-(3 : ℝ))) * A
                    ≤ C_tp * (204801 * ϱ ^ (-(3 : ℝ))) * A :=
                      mul_le_mul_of_nonneg_right
                        (mul_le_mul_of_nonneg_left h2 (zero_le_one.trans hC_tp)) hA_pos.le
                  _ = C_tp * 204801 * ϱ ^ (-(3 : ℝ)) * A := by ring
              have hwm₁_tp : ∀ q : Site,
                  ∑ z ∈ closedCube c₁_isl r, w_m₁ z * truncPair β' q z ≤
                  C_tp * 204801 * ϱ ^ (-(3 : ℝ)) * A := by
                intro q
                have h1 := htp_β' r (closedCube c₁_isl r) w_m₁ 1 hr1 hr_le_N'
                  zero_le_one hwm₁_nn hwm₁_sum (fun z _ => hwm₁_dens z) q
                refine h1.trans ?_
                have h2 : (1 + 1 : ℝ) ≤ 204801 * ϱ ^ (-(3 : ℝ)) := by linarith only [hϱ_inv3_ge1]
                calc C_tp * (1 + 1) * A
                    ≤ C_tp * (204801 * ϱ ^ (-(3 : ℝ))) * A :=
                      mul_le_mul_of_nonneg_right
                        (mul_le_mul_of_nonneg_left h2 (zero_le_one.trans hC_tp)) hA_pos.le
                  _ = C_tp * 204801 * ϱ ^ (-(3 : ℝ)) * A := by ring
              exact island_triple_covariance Λ_box (J_box β') g_s S₁ S₂
                (closedCube c₁_isl r) U₁ U₂ w_m₁ β' A ϱ C_tp hA_pos hC_tp
                hϱ_inv3_ge1 hU₁_nn hU₂_nn hwm₁_nn hU₁_sum hU₂_sum hwm₁_sum
                hU₂_tp hwm₁_tp hbilin_c hpt_3
            -- Apply MVT (`mvt_abs_sub_le`) to `+` and `-` for `U₁ ⊗ U₂`:
            have hU_diff :
                (∑ x ∈ S₁, ∑ y ∈ S₂, U₁ x * U₂ y *
                  Δ_pm (fun ξ => spin (extend Λ_box ξ x) * spin (extend Λ_box ξ y))) -
                (∑ x ∈ S₁, ∑ y ∈ S₂, U₁ x * U₂ y *
                  Δ_rem (fun ξ => spin (extend Λ_box ξ x) * spin (extend Λ_box ξ y))) ≤
                C_3spin * ϱ ^ (-(3 : ℝ)) * (∑ m_i ∈ nearIsl p, lam_i m_i) * √A * A := by
              let F_U (ξ : Λ_box → Bool) : ℝ :=
                ∑ x ∈ S₁, ∑ y ∈ S₂, U₁ x * U₂ y *
                  (spin (extend Λ_box ξ x) * spin (extend Λ_box ξ y))
              have hFU_mean : ∀ g_f : Λ_box → ℝ,
                  gibbsMean (J_box β') g_f F_U =
                  ∑ x ∈ S₁, ∑ y ∈ S₂, U₁ x * U₂ y *
                    gibbsMean (J_box β') g_f (fun ξ => spin (extend Λ_box ξ x) * spin (extend Λ_box ξ y)) := by
                intro g_f; dsimp [F_U]
                rw [gibbsMean_sum]
                refine Finset.sum_congr rfl fun x _ => ?_
                rw [gibbsMean_sum]
                exact Finset.sum_congr rfl fun y _ => gibbsMean_const_mul _ _ _ _
              have hmvt_p :
                  |gibbsMean (J_box β') (g_ab β' lam lam') F_U -
                   gibbsMean (J_box β') g_rem_plus F_U| ≤
                  |a_plus| * ((C_3spin / 2) * ϱ ^ (-(3 : ℝ)) * √A * A) := by
                let f_p (s : ℝ) : ℝ :=
                  gibbsMean (J_box β') (fun u => g_rem_plus u + s * (a_plus * w_m₁ u.1)) F_U
                have hdf_p : ∀ s ∈ Icc (0 : ℝ) 1,
                    HasDerivAt f_p
                      (a_plus * gibbsCov (J_box β')
                        (fun u => g_rem_plus u + s * a_plus * w_m₁ u.1)
                        F_U (linearSpin (fun u : Λ_box => w_m₁ u.1))) s := by
                  intro s _
                  have hd1 := hasDerivAt_gibbsMean_add_field (J_box β') g_rem_plus
                    (fun u => a_plus * w_m₁ u.1) F_U s
                  refine hd1.congr_deriv ?_
                  have hlin_a : linearSpin (fun u : Λ_box => a_plus * w_m₁ u.1) =
                      fun ξ => a_plus * linearSpin (fun u : Λ_box => w_m₁ u.1) ξ := by
                    funext ξ; unfold linearSpin; rw [Finset.mul_sum]
                    exact Finset.sum_congr rfl fun _ _ => by ring
                  have hfield_a : (fun u : Λ_box => g_rem_plus u + s * (a_plus * w_m₁ u.1)) =
                      fun u => g_rem_plus u + s * a_plus * w_m₁ u.1 :=
                    funext fun _ => by ring
                  rw [hlin_a, hfield_a]
                  unfold gibbsCov
                  have hm_a : gibbsMean (J_box β') (fun u => g_rem_plus u + s * a_plus * w_m₁ u.1)
                      (fun ξ => F_U ξ * (a_plus * linearSpin (fun u : Λ_box => w_m₁ u.1) ξ)) =
                      a_plus * gibbsMean (J_box β') (fun u => g_rem_plus u + s * a_plus * w_m₁ u.1)
                        (fun ξ => F_U ξ * linearSpin (fun u : Λ_box => w_m₁ u.1) ξ) := by
                    have : (fun ξ : Λ_box → Bool => F_U ξ * (a_plus * linearSpin (fun u : Λ_box => w_m₁ u.1) ξ)) =
                        fun ξ => a_plus * (F_U ξ * linearSpin (fun u : Λ_box => w_m₁ u.1) ξ) :=
                      funext fun _ => by ring
                    rw [this, gibbsMean_const_mul]
                  rw [hm_a, gibbsMean_const_mul]; ring
                have hm := mvt_abs_sub_le zero_le_one hdf_p fun s hs => by
                  rw [abs_mul]
                  exact mul_le_mul_of_nonneg_left
                    (hcov_3spin_ub _ fun u => (hinter_abs s hs u).1) (abs_nonneg _)
                have hf1 : f_p 1 = gibbsMean (J_box β') (g_ab β' lam lam') F_U := by
                  dsimp [f_p]; congr 1; funext u; rw [one_mul, hg_plus_eq u]
                have hf0 : f_p 0 = gibbsMean (J_box β') g_rem_plus F_U := by
                  dsimp [f_p]; congr 1; funext u; ring
                rw [hf1, hf0, sub_zero, mul_one] at hm
                exact hm
              have hmvt_m :
                  |gibbsMean (J_box β') (g_ab β' (-lam) lam') F_U -
                   gibbsMean (J_box β') g_rem_minus F_U| ≤
                  |a_minus| * ((C_3spin / 2) * ϱ ^ (-(3 : ℝ)) * √A * A) := by
                let f_m (s : ℝ) : ℝ :=
                  gibbsMean (J_box β') (fun u => g_rem_minus u + s * (a_minus * w_m₁ u.1)) F_U
                have hdf_m : ∀ s ∈ Icc (0 : ℝ) 1,
                    HasDerivAt f_m
                      (a_minus * gibbsCov (J_box β')
                        (fun u => g_rem_minus u + s * a_minus * w_m₁ u.1)
                        F_U (linearSpin (fun u : Λ_box => w_m₁ u.1))) s := by
                  intro s _
                  have hd1 := hasDerivAt_gibbsMean_add_field (J_box β') g_rem_minus
                    (fun u => a_minus * w_m₁ u.1) F_U s
                  refine hd1.congr_deriv ?_
                  have hlin_a : linearSpin (fun u : Λ_box => a_minus * w_m₁ u.1) =
                      fun ξ => a_minus * linearSpin (fun u : Λ_box => w_m₁ u.1) ξ := by
                    funext ξ; unfold linearSpin; rw [Finset.mul_sum]
                    exact Finset.sum_congr rfl fun _ _ => by ring
                  have hfield_a : (fun u : Λ_box => g_rem_minus u + s * (a_minus * w_m₁ u.1)) =
                      fun u => g_rem_minus u + s * a_minus * w_m₁ u.1 :=
                    funext fun _ => by ring
                  rw [hlin_a, hfield_a]
                  unfold gibbsCov
                  have hm_a : gibbsMean (J_box β') (fun u => g_rem_minus u + s * a_minus * w_m₁ u.1)
                      (fun ξ => F_U ξ * (a_minus * linearSpin (fun u : Λ_box => w_m₁ u.1) ξ)) =
                      a_minus * gibbsMean (J_box β') (fun u => g_rem_minus u + s * a_minus * w_m₁ u.1)
                        (fun ξ => F_U ξ * linearSpin (fun u : Λ_box => w_m₁ u.1) ξ) := by
                    have : (fun ξ : Λ_box → Bool => F_U ξ * (a_minus * linearSpin (fun u : Λ_box => w_m₁ u.1) ξ)) =
                        fun ξ => a_minus * (F_U ξ * linearSpin (fun u : Λ_box => w_m₁ u.1) ξ) :=
                      funext fun _ => by ring
                    rw [this, gibbsMean_const_mul]
                  rw [hm_a, gibbsMean_const_mul]; ring
                have hm := mvt_abs_sub_le zero_le_one hdf_m fun s hs => by
                  rw [abs_mul]
                  exact mul_le_mul_of_nonneg_left
                    (hcov_3spin_ub _ fun u => (hinter_abs s hs u).2) (abs_nonneg _)
                have hf1 : f_m 1 = gibbsMean (J_box β') (g_ab β' (-lam) lam') F_U := by
                  dsimp [f_m]; congr 1; funext u; rw [one_mul, hg_minus_eq u]
                have hf0 : f_m 0 = gibbsMean (J_box β') g_rem_minus F_U := by
                  dsimp [f_m]; congr 1; funext u; ring
                rw [hf1, hf0, sub_zero, mul_one] at hm
                exact hm
              have hsum_Δ :
                  (∑ x ∈ S₁, ∑ y ∈ S₂, U₁ x * U₂ y *
                    Δ_pm (fun ξ => spin (extend Λ_box ξ x) * spin (extend Λ_box ξ y))) -
                  (∑ x ∈ S₁, ∑ y ∈ S₂, U₁ x * U₂ y *
                    Δ_rem (fun ξ => spin (extend Λ_box ξ x) * spin (extend Λ_box ξ y))) =
                  (gibbsMean (J_box β') (g_ab β' lam lam') F_U - gibbsMean (J_box β') g_rem_plus F_U) -
                  (gibbsMean (J_box β') (g_ab β' (-lam) lam') F_U - gibbsMean (J_box β') g_rem_minus F_U) := by
                rw [hFU_mean, hFU_mean, hFU_mean, hFU_mean]
                dsimp [Δ_pm, E_plus, E_minus, Δ_rem]
                simp_rw [mul_sub, Finset.sum_sub_distrib]
                ring
              rw [hsum_Δ, hnear_eq, Finset.sum_singleton]
              have hB_nn : 0 ≤ (C_3spin / 2) * ϱ ^ (-(3 : ℝ)) * √A * A := by
                dsimp [C_3spin]; positivity
              have habs_sum : |a_plus| + |a_minus| ≤ 2 * lam_i m₁ := by linarith only [hap_abs, ham_abs]
              calc (gibbsMean (J_box β') (g_ab β' lam lam') F_U - gibbsMean (J_box β') g_rem_plus F_U) -
                    (gibbsMean (J_box β') (g_ab β' (-lam) lam') F_U - gibbsMean (J_box β') g_rem_minus F_U)
                  ≤ |gibbsMean (J_box β') (g_ab β' lam lam') F_U - gibbsMean (J_box β') g_rem_plus F_U| +
                    |gibbsMean (J_box β') (g_ab β' (-lam) lam') F_U - gibbsMean (J_box β') g_rem_minus F_U| := (le_abs_self _).trans (abs_sub _ _)
                _ ≤ (|a_plus| + |a_minus|) * ((C_3spin / 2) * ϱ ^ (-(3 : ℝ)) * √A * A) := by
                    linarith only [hmvt_p, hmvt_m]
                _ ≤ (2 * lam_i m₁) * ((C_3spin / 2) * ϱ ^ (-(3 : ℝ)) * √A * A) :=
                    mul_le_mul_of_nonneg_right habs_sum hB_nn
                _ = C_3spin * ϱ ^ (-(3 : ℝ)) * lam_i m₁ * √A * A := by ring
            -- Bound 2 of `(A.23)`: `lem_A_11_order_own_cov_box` (`hown_β'`) for `edgeSpin (z, 0)`:
            have h12Kr_N' : ((12 * K₀ * r : ℕ) : ℝ) ≤ c₀_own * (firstExcessScale β' δ : ℝ) := by
              have h1 : c₀ ≤ (c₀_own / ((12 * K₀ : ℕ) : ℝ)) / K_N :=
                hc₀_le.trans ((min_le_right _ _).trans (min_le_right _ _))
              have h2 : ((12 * K₀ : ℕ) : ℝ) * (c₀ * K_N) ≤ c₀_own := by
                have hm := (le_div_iff₀ (lt_of_lt_of_le zero_lt_one hKN1)).mp h1
                exact (le_div_iff₀' (by positivity)).mp hm
              calc ((12 * K₀ * r : ℕ) : ℝ)
                  = ((12 * K₀ : ℕ) : ℝ) * (r : ℝ) := by push_cast; ring
                _ ≤ ((12 * K₀ : ℕ) : ℝ) * ((c₀ * K_N) * (firstExcessScale β' δ : ℝ)) :=
                    mul_le_mul_of_nonneg_left hr_cKN (by positivity)
                _ = (((12 * K₀ : ℕ) : ℝ) * (c₀ * K_N)) * (firstExcessScale β' δ : ℝ) := by ring
                _ ≤ c₀_own * (firstExcessScale β' δ : ℝ) :=
                    mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)
            refine ⟨hU_diff, fun z hz => ?_⟩
            have hz_in_5K : z ∈ closedCube c₁_isl (5 * K₀ * r + 1) := by
              refine (mem_closedCube_iff_supDist c₁_isl z (5 * K₀ * r + 1)).mpr ?_
              have hzd := (hcell_basic p).2.2 z hz
              exact (supDist_triangle z (cellCorner M_half w_cell p) c₁_isl).trans
                ((Nat.add_le_add hzd hm₁_dist).trans (by
                  have hrK : r ≤ K₀ * r :=
                    Nat.le_mul_of_pos_left r (Nat.lt_of_lt_of_le (by decide) hK₀)
                  rw [Nat.mul_assoc 4, Nat.mul_assoc 5]
                  linarith only [hw_le_r2, hrK, hr1]))
            let g_out_p_site (x : Site) : ℝ :=
              boundaryField β' Λ_box (fun _ => 1) x + lam * V_L_rem x + lam' * V_L'_rem x
            let g_out_m_site (x : Site) : ℝ :=
              boundaryField β' Λ_box (fun _ => 1) x - lam * V_L_rem x + lam' * V_L'_rem x
            have hmvt_ep :
                |gibbsMean (J_box β') (g_ab β' lam lam') (fun ξ => edgeSpin (z, 0) (extend Λ_box ξ)) -
                 gibbsMean (J_box β') g_rem_plus (fun ξ => edgeSpin (z, 0) (extend Λ_box ξ))| ≤
                |a_plus| * (C_cov * √A * d) := by
              let f_ep (s : ℝ) : ℝ :=
                gibbsMean (J_box β')
                  (fun u => g_rem_plus u + s * (a_plus * w_m₁ u.1))
                  (fun ξ => edgeSpin (z, 0) (extend Λ_box ξ))
              have hdf_ep : ∀ s ∈ Icc (0 : ℝ) 1,
                  HasDerivAt f_ep
                    (a_plus * gibbsCov (J_box β')
                      (fun u => g_out_p_site u.1 + (s * a_plus) * w_m₁ u.1)
                      (fun ξ => edgeSpin (z, 0) (extend Λ_box ξ))
                      (fun ξ => ∑ x ∈ closedCube c₁_isl r, w_m₁ x * spin (extend Λ_box ξ x))) s := by
                intro s _
                have hd1 := hasDerivAt_gibbsMean_add_field (J_box β') g_rem_plus
                  (fun u => a_plus * w_m₁ u.1) (fun ξ => edgeSpin (z, 0) (extend Λ_box ξ)) s
                refine hd1.congr_deriv ?_
                have hlin_a : linearSpin (fun u : Λ_box => a_plus * w_m₁ u.1) =
                    fun ξ => a_plus * ∑ x ∈ closedCube c₁_isl r, w_m₁ x * spin (extend Λ_box ξ x) := by
                  funext ξ; rw [← hlin_wm1 ξ]; unfold linearSpin; rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl fun _ _ => by ring
                have hfield_a : (fun u : Λ_box => g_rem_plus u + s * (a_plus * w_m₁ u.1)) =
                    fun u => g_out_p_site u.1 + (s * a_plus) * w_m₁ u.1 :=
                  funext fun _ => by dsimp [g_rem_plus, g_out_p_site]; ring
                rw [hlin_a, hfield_a]; unfold gibbsCov
                have hm_a : gibbsMean (J_box β') (fun u => g_out_p_site u.1 + (s * a_plus) * w_m₁ u.1)
                    (fun ξ => edgeSpin (z, 0) (extend Λ_box ξ) *
                      (a_plus * ∑ x ∈ closedCube c₁_isl r, w_m₁ x * spin (extend Λ_box ξ x))) =
                    a_plus * gibbsMean (J_box β') (fun u => g_out_p_site u.1 + (s * a_plus) * w_m₁ u.1)
                      (fun ξ => edgeSpin (z, 0) (extend Λ_box ξ) *
                        ∑ x ∈ closedCube c₁_isl r, w_m₁ x * spin (extend Λ_box ξ x)) := by
                  have : (fun ξ : Λ_box → Bool => edgeSpin (z, 0) (extend Λ_box ξ) *
                      (a_plus * ∑ x ∈ closedCube c₁_isl r, w_m₁ x * spin (extend Λ_box ξ x))) =
                      fun ξ => a_plus * (edgeSpin (z, 0) (extend Λ_box ξ) *
                        ∑ x ∈ closedCube c₁_isl r, w_m₁ x * spin (extend Λ_box ξ x)) :=
                    funext fun _ => by ring
                  rw [this, gibbsMean_const_mul]
                rw [hm_a, gibbsMean_const_mul]; ring
              have hm := mvt_abs_sub_le (M := |a_plus| * (C_cov * √A * d)) zero_le_one hdf_ep fun s hs => by
                rw [abs_mul]
                refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
                exact hown_β' Λ_box c₁_isl r w_m₁ g_out_p_site (z, 0) (s * a_plus)
                  hr1 h12Kr_N' hc1_6K1_Λ hz_in_5K hwm₁_nn hwm₁_supp hwm₁_dens
                  (fun x hx => by
                    obtain ⟨h1, h2, h3⟩ := hg_out_zero_6K x hx
                    dsimp [g_out_p_site]; rw [h1, h2, h3]; ring)
                  (by
                    rw [abs_mul, abs_of_nonneg hs.1]
                    calc s * |a_plus| * √A ≤ 1 * lam_i m₁ * √A :=
                          mul_le_mul_of_nonneg_right
                            (mul_le_mul hs.2 hap_abs (abs_nonneg _) zero_le_one)
                            (Real.sqrt_nonneg A)
                      _ = lam_i m₁ * √A := by ring
                      _ ≤ 1 := hlam_i_sqrtA_le1 m₁)
              have hf1 : f_ep 1 = gibbsMean (J_box β') (g_ab β' lam lam')
                  (fun ξ => edgeSpin (z, 0) (extend Λ_box ξ)) := by
                dsimp [f_ep]; congr 1; funext u; rw [one_mul, hg_plus_eq u]
              have hf0 : f_ep 0 = gibbsMean (J_box β') g_rem_plus
                  (fun ξ => edgeSpin (z, 0) (extend Λ_box ξ)) := by
                dsimp [f_ep]; congr 1; funext u; ring
              rw [hf1, hf0, sub_zero, mul_one] at hm
              exact hm
            have hmvt_em :
                |gibbsMean (J_box β') (g_ab β' (-lam) lam') (fun ξ => edgeSpin (z, 0) (extend Λ_box ξ)) -
                 gibbsMean (J_box β') g_rem_minus (fun ξ => edgeSpin (z, 0) (extend Λ_box ξ))| ≤
                |a_minus| * (C_cov * √A * d) := by
              let f_em (s : ℝ) : ℝ :=
                gibbsMean (J_box β')
                  (fun u => g_rem_minus u + s * (a_minus * w_m₁ u.1))
                  (fun ξ => edgeSpin (z, 0) (extend Λ_box ξ))
              have hdf_em : ∀ s ∈ Icc (0 : ℝ) 1,
                  HasDerivAt f_em
                    (a_minus * gibbsCov (J_box β')
                      (fun u => g_out_m_site u.1 + (s * a_minus) * w_m₁ u.1)
                      (fun ξ => edgeSpin (z, 0) (extend Λ_box ξ))
                      (fun ξ => ∑ x ∈ closedCube c₁_isl r, w_m₁ x * spin (extend Λ_box ξ x))) s := by
                intro s _
                have hd1 := hasDerivAt_gibbsMean_add_field (J_box β') g_rem_minus
                  (fun u => a_minus * w_m₁ u.1) (fun ξ => edgeSpin (z, 0) (extend Λ_box ξ)) s
                refine hd1.congr_deriv ?_
                have hlin_a : linearSpin (fun u : Λ_box => a_minus * w_m₁ u.1) =
                    fun ξ => a_minus * ∑ x ∈ closedCube c₁_isl r, w_m₁ x * spin (extend Λ_box ξ x) := by
                  funext ξ; rw [← hlin_wm1 ξ]; unfold linearSpin; rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl fun _ _ => by ring
                have hfield_a : (fun u : Λ_box => g_rem_minus u + s * (a_minus * w_m₁ u.1)) =
                    fun u => g_out_m_site u.1 + (s * a_minus) * w_m₁ u.1 :=
                  funext fun _ => by dsimp [g_rem_minus, g_out_m_site]; ring
                rw [hlin_a, hfield_a]; unfold gibbsCov
                have hm_a : gibbsMean (J_box β') (fun u => g_out_m_site u.1 + (s * a_minus) * w_m₁ u.1)
                    (fun ξ => edgeSpin (z, 0) (extend Λ_box ξ) *
                      (a_minus * ∑ x ∈ closedCube c₁_isl r, w_m₁ x * spin (extend Λ_box ξ x))) =
                    a_minus * gibbsMean (J_box β') (fun u => g_out_m_site u.1 + (s * a_minus) * w_m₁ u.1)
                      (fun ξ => edgeSpin (z, 0) (extend Λ_box ξ) *
                        ∑ x ∈ closedCube c₁_isl r, w_m₁ x * spin (extend Λ_box ξ x)) := by
                  have : (fun ξ : Λ_box → Bool => edgeSpin (z, 0) (extend Λ_box ξ) *
                      (a_minus * ∑ x ∈ closedCube c₁_isl r, w_m₁ x * spin (extend Λ_box ξ x))) =
                      fun ξ => a_minus * (edgeSpin (z, 0) (extend Λ_box ξ) *
                        ∑ x ∈ closedCube c₁_isl r, w_m₁ x * spin (extend Λ_box ξ x)) :=
                    funext fun _ => by ring
                  rw [this, gibbsMean_const_mul]
                rw [hm_a, gibbsMean_const_mul]; ring
              have hm := mvt_abs_sub_le (M := |a_minus| * (C_cov * √A * d)) zero_le_one hdf_em fun s hs => by
                rw [abs_mul]
                refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
                exact hown_β' Λ_box c₁_isl r w_m₁ g_out_m_site (z, 0) (s * a_minus)
                  hr1 h12Kr_N' hc1_6K1_Λ hz_in_5K hwm₁_nn hwm₁_supp hwm₁_dens
                  (fun x hx => by
                    obtain ⟨h1, h2, h3⟩ := hg_out_zero_6K x hx
                    dsimp [g_out_m_site]; rw [h1, h2, h3]; ring)
                  (by
                    rw [abs_mul, abs_of_nonneg hs.1]
                    calc s * |a_minus| * √A ≤ 1 * lam_i m₁ * √A :=
                          mul_le_mul_of_nonneg_right
                            (mul_le_mul hs.2 ham_abs (abs_nonneg _) zero_le_one)
                            (Real.sqrt_nonneg A)
                      _ = lam_i m₁ * √A := by ring
                      _ ≤ 1 := hlam_i_sqrtA_le1 m₁)
              have hf1 : f_em 1 = gibbsMean (J_box β') (g_ab β' (-lam) lam')
                  (fun ξ => edgeSpin (z, 0) (extend Λ_box ξ)) := by
                dsimp [f_em]; congr 1; funext u; rw [one_mul, hg_minus_eq u]
              have hf0 : f_em 0 = gibbsMean (J_box β') g_rem_minus
                  (fun ξ => edgeSpin (z, 0) (extend Λ_box ξ)) := by
                dsimp [f_em]; congr 1; funext u; ring
              rw [hf1, hf0, sub_zero, mul_one] at hm
              exact hm
            rw [hnear_eq, Finset.sum_singleton]
            dsimp [Δ_rem, Δ_pm, E_plus, E_minus]
            have h1 := (abs_le.mp hmvt_ep).1
            have h2 := (abs_le.mp hmvt_em).2
            have habs_sum : |a_plus| + |a_minus| ≤ 2 * lam_i m₁ := by linarith only [hap_abs, ham_abs]
            have hCd_nn : 0 ≤ C_cov * √A * d := by positivity
            linarith only [h1, h2, mul_le_mul_of_nonneg_right habs_sum hCd_nn]
          · -- `nearIsl p = ∅`: `Δ_rem = Δ_pm`!
            have hemp : nearIsl p = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnear_ne
            have hVL_eq : V_L_rem = islandWeight K₀ r L := by
              funext x; dsimp [V_L_rem]; simp [hemp]
            have hVL'_eq : V_L'_rem = islandWeight K₀ r L' := by
              funext x; dsimp [V_L'_rem]; simp [hemp]
            have hgp_eq : g_rem_plus = g_ab β' lam lam' := by
              funext u; dsimp [g_rem_plus, g_ab]; rw [hVL_eq, hVL'_eq]
            have hgm_eq : g_rem_minus = g_ab β' (-lam) lam' := by
              funext u; dsimp [g_rem_minus, g_ab]; rw [hVL_eq, hVL'_eq]; ring
            have hΔ_eq : Δ_rem = Δ_pm := by
              funext F; dsimp [Δ_rem, Δ_pm, E_plus, E_minus]; rw [hgp_eq, hgm_eq]
            rw [hΔ_eq, hemp, Finset.sum_empty]
            simp
        -- 3. Bound `Δ_rem (U₁ ⊗ U₂)` via `tiltedTwoGhostGraph` + `prop_A_9_order_join` Part (2)!
        let g_field (u : Λ_box) : ℝ :=
          boundaryField β' Λ_box (fun _ => 1) u.1 + lam' * V_L'_rem u.1
        let s_field (u : Λ_box) : ℝ := lam * V_L_rem u.1
        have hg_nn : ∀ u : Λ_box, 0 ≤ g_field u := fun u => by
          dsimp [g_field, V_L'_rem]; unfold boundaryField
          refine add_nonneg (mul_nonneg hβ'_nn (Finset.sum_nonneg fun _ _ => zero_le_one)) ?_
          refine mul_nonneg hlam'_pos.le ?_
          split_ifs
          · exact le_rfl
          · exact hprop_L'.2.2.2.2.2.2.1 u.1
        have hs_nn : ∀ u : Λ_box, 0 ≤ s_field u := fun u => by
          dsimp [s_field, V_L_rem]
          refine mul_nonneg hlam_pos.le ?_
          split_ifs
          · exact le_rfl
          · exact hprop_L.2.2.2.2.2.2.1 u.1
        let F_2g := tiltedTwoGhostGraph β' hβ'_nn Λ_box g_field s_field hg_nn hs_nn
        obtain ⟨hp0_2g, hp1_2g, hcond_2g, hhom_2g⟩ :=
          tiltedTwoGhostGraph_properties β' hβ'_nn Λ_box g_field s_field hg_nn hs_nn
        let ι_2 : Site → Option (Option (Option Λ_box)) :=
          fun x => if hx : x ∈ Λ_box then some (some (some ⟨x, hx⟩)) else none
        have hr_c0join : (r : ℝ) ≤ c₀_join * (firstExcessScale β' δ : ℝ) := by
          have h1 : c₀ * K_N ≤ c₀_join := by
            have := hc₀_le.trans ((min_le_right _ _).trans (min_le_left _ _))
            exact (le_div_iff₀ (lt_of_lt_of_le zero_lt_one hKN1)).mp this
          exact hr_cKN.trans (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _))
        have hH_join_le : H₀_join ≤ H :=
          hH₀_join_le.trans hH_ge
        have hϱ_eq : H ^ (-(1 / 200 : ℝ)) = ϱ := by dsimp [ϱ]; congr 1; ring
        let R_100 : ℕ := ⌊100 * (H ^ (-(1 / 200 : ℝ))) * (r : ℝ)⌋₊
        have h3w_le_R100 : 3 * w_cell ≤ R_100 := by
          dsimp [R_100]; rw [hϱ_eq]
          refine Nat.le_floor ?_
          push_cast
          calc 3 * (w_cell : ℝ) ≤ 3 * (ϱ * (r : ℝ)) :=
                mul_le_mul_of_nonneg_left hw_cell_ub (by norm_num)
            _ ≤ 100 * ϱ * (r : ℝ) := by linarith only [mul_pos hϱ_pos hr_pos]
        -- For every `z ∈ cellSet p`, `prop_A_9_order_join` Part (2) holds at `(z, z + e_0)`:
        have hjoin_at_z : ∀ z ∈ cellSet M_half w_cell p,
            (∑ x ∈ S₁, ∑ y ∈ S₂, U₁ x * U₂ y *
              Δ_rem (fun ξ => spin (extend Λ_box ξ x) * spin (extend Λ_box ξ y))) ≤
            C_join * (A / d) * Δ_rem (fun ξ => edgeSpin (z, 0) (extend Λ_box ξ)) +
              H ^ (-(6 * P + 21)) * A := by
          intro z hz
          let z' : Site := z + Pi.single 0 1
          have hadj_zz' : Adjacent z z' := by
            unfold Adjacent
            rw [Finset.sum_eq_single 0
              (fun j _ hj => by simp [z', hj])
              (fun h0 => absurd (Finset.mem_univ _) h0)]
            simp [z']
          have hz_d := (hcell_basic p).2.2 z hz
          have hKr_Rbig : closedCube z (K₀ * r) ⊆ cube R_big := fun x hx =>
            hcell_in_Rbig p x ((supDist_triangle x z _).trans
              (by have hx_d := (mem_closedCube_iff_supDist z x (K₀ * r)).mp hx; nlinarith only [hx_d, hz_d, hw_le_r2, hK₀, hr1]))
          have hKr_Λ : closedCube z (K₀ * r) ⊆ Λ_box := hKr_Rbig.trans hR_big_Λ
          have hz_Λ : z ∈ Λ_box :=
            hKr_Λ ((mem_closedCube_iff_supDist z z (K₀ * r)).mpr (by simp [supDist, supNorm]))
          have hz'_Λ : z' ∈ Λ_box :=
            hKr_Λ ((mem_closedCube_iff_supDist z z' (K₀ * r)).mpr (by
              have h1 : supDist z' z ≤ 1 := by
                unfold supDist supNorm
                refine Finset.sup_le fun d _ => ?_; fin_cases d <;> simp [z']
              nlinarith only [h1, hK₀, hr1]))
          have hHom_z : IsHomogeneousInCube F_2g ι_2 β' z (K₀ * r) := by
            refine hhom_2g (by nlinarith only [hK₀, hr1]) hKr_Λ fun u hu_lt => ?_
            have hbf0 : boundaryField β' Λ_box (fun _ => 1) u.1 = 0 := by
              unfold boundaryField
              have hu_mem : u.1 ∈ closedCube z (supDist u.1 z) :=
                (mem_closedCube_iff_supDist z u.1 _).mpr le_rfl
              have hnb : neighbours u.1 ⊆ Λ_box :=
                (closedCube_neighbours_subset z (supDist u.1 z) hu_mem).trans
                  ((AppA1Local261GProof.closedCube_mono z
                    (Nat.succ_le_of_lt hu_lt)).trans hKr_Λ)
              rw [Finset.sdiff_eq_empty_iff_subset.mpr hnb, Finset.sum_empty, mul_zero]
            obtain ⟨hVLr0, hVL'r0⟩ : V_L_rem u.1 = 0 ∧ V_L'_rem u.1 = 0 := by
              dsimp [V_L_rem, V_L'_rem]
              split_ifs with hex
              · exact ⟨rfl, rfl⟩
              have hout : u.1 ∉ islandSites K₀ r L' := by
                intro hu_in
                obtain ⟨m₂, hm₂, hu_m₂⟩ := Finset.mem_biUnion.mp hu_in
                have hd_um₂ : supDist u.1 (islandCenter K₀ r m₂) ≤ r :=
                  (mem_closedCube_iff_supDist (islandCenter K₀ r m₂) u.1 r).mp hu_m₂
                have hzu := (supDist_symm z u.1).trans_le hu_lt.le
                have hcz := (supDist_symm (cellCorner M_half w_cell p) z).trans_le hz_d
                have hzm := (supDist_triangle z u.1 (islandCenter K₀ r m₂)).trans
                  (Nat.add_le_add hzu hd_um₂)
                have hdist : supDist (cellCorner M_half w_cell p) (islandCenter K₀ r m₂) ≤
                    4 * K₀ * r := by
                  refine (supDist_triangle (cellCorner M_half w_cell p) z
                    (islandCenter K₀ r m₂)).trans ((Nat.add_le_add hcz hzm).trans ?_)
                  have hrK : r ≤ K₀ * r :=
                    Nat.le_mul_of_pos_left r (Nat.lt_of_lt_of_le (by decide) hK₀)
                  rw [Nat.mul_assoc 4]
                  linarith only [hw_le_r2, hrK, hr1]
                exact hex ⟨m₂, Finset.mem_filter.mpr ⟨hm₂, hdist⟩, hu_m₂⟩
              have hsub : islandSites K₀ r L ⊆ islandSites K₀ r L' :=
                Finset.biUnion_subset_biUnion_of_subset_left (islandCube K₀ r) hgrid_L_sub_L'
              exact ⟨hprop_L.2.2.2.2.2.2.2.1 u.1 (fun hu => hout (hsub hu)),
                hprop_L'.2.2.2.2.2.2.2.1 u.1 hout⟩
            exact ⟨by dsimp [g_field]; rw [hbf0, hVL'r0, mul_zero, add_zero],
              by dsimp [s_field]; rw [hVLr0, mul_zero]⟩
          have hS₁_R100 : S₁ ⊆ closedCube z R_100 := fun x hx =>
            (mem_closedCube_iff_supDist z x R_100).mpr
              ((supDist_triangle x (cellCorner M_half w_cell p) z).trans
                (by
                  have hxd := (mem_closedCube_iff_supDist _ x (2 * w_cell)).mp (hS₁_sub hx)
                  rw [supDist_symm (cellCorner M_half w_cell p) z]
                  omega))
          have hS₂_R100 : S₂ ⊆ closedCube z R_100 := fun y hy =>
            (mem_closedCube_iff_supDist z y R_100).mpr
              ((supDist_triangle y (cellCorner M_half w_cell p) z).trans
                (by
                  have hyd := (mem_closedCube_iff_supDist _ y (2 * w_cell)).mp (hS₂_sub hy)
                  rw [supDist_symm (cellCorner M_half w_cell p) z]
                  omega))
          let η_pair (x y : Site) : ℝ := U₁ x * U₂ y
          have hη_supp : ∀ x y, η_pair x y ≠ 0 → x ∈ closedCube z R_100 ∧ y ∈ closedCube z R_100 := by
            intro x y hne
            refine ⟨hS₁_R100 ?_, hS₂_R100 ?_⟩
            · by_contra hx; exact hne (by dsimp [η_pair]; rw [hU₁_supp x hx, zero_mul])
            · by_contra hy; exact hne (by dsimp [η_pair]; rw [hU₂_supp y hy, mul_zero])
          have hsum_y_U₂ : ∑ y ∈ closedCube z R_100, U₂ y = 1 :=
            (Finset.sum_subset hS₂_R100 fun y _ hy => hU₂_supp y hy).symm.trans hU₂_sum
          have hsum_x_U₁ : ∑ x ∈ closedCube z R_100, U₁ x = 1 :=
            (Finset.sum_subset hS₁_R100 fun x _ hx => hU₁_supp x hx).symm.trans hU₁_sum
          have hη_sum : ∑ x ∈ closedCube z R_100, ∑ y ∈ closedCube z R_100, η_pair x y = 1 := by
            dsimp [η_pair]
            simp_rw [← Finset.mul_sum, hsum_y_U₂, mul_one]
            exact hsum_x_U₁
          have hjoin_part2 := (hjoin_β' F_2g ι_2 z z'
            (some (some ⟨z, hz_Λ⟩)) (some (some ⟨z', hz'_Λ⟩)) r H
            hH_join_le hHC5_β hr_c0join hadj_zz' hHom_z
            (by dsimp [ι_2]; simp [hz_Λ]) (by dsimp [ι_2]; simp [hz'_Λ])
            η_pair (fun x y => mul_nonneg (hU₁_nn x) (hU₂_nn y)) hη_supp hη_sum
            (fun x _ => by
              dsimp [η_pair]; rw [← Finset.mul_sum, hsum_y_U₂, mul_one, hϱ_eq]
              by_cases hxS₁ : x ∈ S₁
              · exact hU₁_dens x hxS₁
              · rw [hU₁_supp x hxS₁]; positivity)
            (fun y _ => by
              dsimp [η_pair]; rw [← Finset.sum_mul, hsum_x_U₁, one_mul, hϱ_eq]
              by_cases hyS₂ : y ∈ S₂
              · exact hU₂_dens y hyS₂
              · rw [hU₂_supp y hyS₂]; positivity)).2
            none (some none)
            (fun x _ => by
              dsimp [ι_2]; split_ifs <;> simp)
            hp0_2g hp1_2g
          -- Identify `Δ_{F_2g} X_η` and `Δ_{F_2g} (σ_{vz} σ_{vz'})` via `hcond_2g`:
          have hgp_2g : (fun u : Λ_box => g_field u + s_field u) = g_rem_plus :=
            funext fun u => by dsimp [g_field, s_field, g_rem_plus]; ring
          have hgm_2g : (fun u : Λ_box => g_field u - s_field u) = g_rem_minus :=
            funext fun u => by dsimp [g_field, s_field, g_rem_minus]; ring
          let Φ_X (ξ : Λ_box → Bool) : ℝ :=
            ∑ x ∈ S₁, ∑ y ∈ S₂, U₁ x * U₂ y *
              (spin (extend Λ_box ξ x) * spin (extend Λ_box ξ y))
          have hΦ_X_even : ∀ ξ : Λ_box → Bool, Φ_X (fun u => !ξ u) = Φ_X ξ := by
            intro ξ; dsimp [Φ_X]
            refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
            have hxΛ := hR_big_Λ (hS₁_Rbig hx)
            have hyΛ := hR_big_Λ (hS₂_Rbig hy)
            simp [extend, hxΛ, hyΛ, spin_not]
          have hX_2g_eq :
              (fun σ : Option (Option Λ_box) → Bool =>
                ∑ x ∈ closedCube z R_100, ∑ y ∈ closedCube z R_100,
                  η_pair x y *
                    match ι_2 x, ι_2 y with
                    | some vx, some vy => spin (σ vx) * spin (σ vy)
                    | _, _ => 0) =
              fun σ => Φ_X (fun u => σ (some (some u))) := by
            funext σ; dsimp [Φ_X, η_pair]
            have hinner : ∀ x,
                (∑ y ∈ closedCube z R_100, U₁ x * U₂ y *
                  match ι_2 x, ι_2 y with
                  | some vx, some vy => spin (σ vx) * spin (σ vy)
                  | _, _ => 0) =
                (∑ y ∈ S₂, U₁ x * U₂ y *
                  match ι_2 x, ι_2 y with
                  | some vx, some vy => spin (σ vx) * spin (σ vy)
                  | _, _ => 0) :=
              fun x => (Finset.sum_subset hS₂_R100 fun y _ hy => by
                rw [hU₂_supp y hy, mul_zero, zero_mul]).symm
            simp_rw [hinner]
            rw [← Finset.sum_subset hS₁_R100 fun x _ hx =>
              Finset.sum_eq_zero fun y _ => by rw [hU₁_supp x hx, zero_mul, zero_mul]]
            refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
            have hxΛ := hR_big_Λ (hS₁_Rbig hx)
            have hyΛ := hR_big_Λ (hS₂_Rbig hy)
            dsimp [ι_2]; simp [hxΛ, hyΛ, extend]
          obtain ⟨hcX_t, hcX_f⟩ := hcond_2g Φ_X hΦ_X_even
          let Φ_e (ξ : Λ_box → Bool) : ℝ := edgeSpin (z, 0) (extend Λ_box ξ)
          have hΦ_e_even : ∀ ξ : Λ_box → Bool, Φ_e (fun u => !ξ u) = Φ_e ξ := by
            intro ξ; dsimp [Φ_e]; unfold edgeSpin
            change spin (extend Λ_box (fun u => !ξ u) z) * spin (extend Λ_box (fun u => !ξ u) z') =
              spin (extend Λ_box ξ z) * spin (extend Λ_box ξ z')
            simp [extend, hz_Λ, hz'_Λ, spin_not]
          obtain ⟨hce_t, hce_f⟩ := hcond_2g Φ_e hΦ_e_even
          have he_2g_eq :
              (fun σ : Option (Option Λ_box) → Bool =>
                spin (σ (some (some ⟨z, hz_Λ⟩))) * spin (σ (some (some ⟨z', hz'_Λ⟩)))) =
              fun σ => Φ_e (fun u => σ (some (some u))) := by
            funext σ; dsimp [Φ_e]; unfold edgeSpin
            change _ = spin (extend Λ_box (fun u => σ (some (some u))) z) *
              spin (extend Λ_box (fun u => σ (some (some u))) z')
            simp [extend, hz_Λ, hz'_Λ]
          dsimp only at hjoin_part2
          rw [hgp_2g] at hcX_t hce_t
          rw [hgm_2g] at hcX_f hce_f
          let Δ₂ (f : (Option (Option Λ_box) → Bool) → ℝ) : ℝ :=
            F_2g.condMeanSign none (some none) true f -
              F_2g.condMeanSign none (some none) false f
          have hX₂ := (congrArg Δ₂ hX_2g_eq).trans
            (congrArg₂ (fun a b : ℝ => a - b) hcX_t hcX_f)
          have he₂ := (congrArg Δ₂ he_2g_eq).trans
            (congrArg₂ (fun a b : ℝ => a - b) hce_t hce_f)
          have hΦ_X_Δ :
              gibbsMean (J_box β') g_rem_plus Φ_X - gibbsMean (J_box β') g_rem_minus Φ_X =
              ∑ x ∈ S₁, ∑ y ∈ S₂, U₁ x * U₂ y *
                Δ_rem (fun ξ => spin (extend Λ_box ξ x) * spin (extend Λ_box ξ y)) := by
            dsimp [Φ_X, Δ_rem]
            rw [gibbsMean_sum (J_box β') g_rem_plus S₁,
              gibbsMean_sum (J_box β') g_rem_minus S₁, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [gibbsMean_sum (J_box β') g_rem_plus S₂,
              gibbsMean_sum (J_box β') g_rem_minus S₂, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [gibbsMean_const_mul, gibbsMean_const_mul, ← mul_sub]
          refine (hΦ_X_Δ.symm.trans hX₂.symm).trans_le ?_
          refine LE.le.trans_eq ?_ (congrArg (fun v : ℝ =>
            C_join * (A / d) * v + H ^ (-(6 * P + 21)) * A) he₂)
          refine Eq.trans_le ?_ hjoin_part2
          refine congrArg Δ₂ ?_
          funext σ
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          refine congrArg (fun b : ℝ => η_pair x y * b) ?_
          cases hx : ι_2 x <;> cases hy : ι_2 y <;> rfl
        -- 4. Average `hjoin_at_z` over `z ∈ cellSet M_half w_cell p` and combine with `hrem_diff`:
        have hcard_p_pos : (0 : ℝ) < ((cellSet M_half w_cell p).card : ℝ) := by
          rw [(hcell_basic p).1]; positivity
        have hcard_p_lb : (1 / 8 : ℝ) * (ϱ * (r : ℝ)) ^ 3 ≤ ((cellSet M_half w_cell p).card : ℝ) := by
          rw [(hcell_basic p).1, Nat.cast_pow]
          calc (1 / 8 : ℝ) * (ϱ * (r : ℝ)) ^ 3
              = ((1 / 2 : ℝ) * (ϱ * (r : ℝ))) ^ 3 := by ring
            _ ≤ (w_cell : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hw_cell_lb 3
        have havg_rem :
            (∑ x ∈ S₁, ∑ y ∈ S₂, U₁ x * U₂ y *
              Δ_rem (fun ξ => spin (extend Λ_box ξ x) * spin (extend Λ_box ξ y))) ≤
            (8 * C_join * A / ((ϱ * (r : ℝ)) ^ 3 * d)) *
              (∑ z ∈ cellSet M_half w_cell p, Δ_pm (fun ξ => edgeSpin (z, 0) (extend Λ_box ξ))) +
            8 * C_join * C_cov * ϱ ^ (-(3 : ℝ)) * (∑ m_i ∈ nearIsl p, lam_i m_i) * √A * A +
            H ^ (-(6 * P + 20)) * A := by
          have hsum_z := Finset.sum_le_sum hjoin_at_z
          rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
            Finset.sum_const, nsmul_eq_mul] at hsum_z
          have hdiv_z := (le_div_iff₀' hcard_p_pos).mpr hsum_z
          rw [add_div, mul_div_cancel_left₀ _ hcard_p_pos.ne'] at hdiv_z
          have hstep_e :
              ∑ z ∈ cellSet M_half w_cell p, Δ_rem (fun ξ => edgeSpin (z, 0) (extend Λ_box ξ)) ≤
              (∑ z ∈ cellSet M_half w_cell p, Δ_pm (fun ξ => edgeSpin (z, 0) (extend Λ_box ξ))) +
              ((cellSet M_half w_cell p).card : ℝ) *
                (2 * C_cov * (∑ m_i ∈ nearIsl p, lam_i m_i) * √A * d) := by
            calc ∑ z ∈ cellSet M_half w_cell p, Δ_rem (fun ξ => edgeSpin (z, 0) (extend Λ_box ξ))
                ≤ ∑ z ∈ cellSet M_half w_cell p,
                    (Δ_pm (fun ξ => edgeSpin (z, 0) (extend Λ_box ξ)) +
                      2 * C_cov * (∑ m_i ∈ nearIsl p, lam_i m_i) * √A * d) :=
                  Finset.sum_le_sum hrem_diff.2
              _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          have hinv_card : ((cellSet M_half w_cell p).card : ℝ)⁻¹ ≤
              8 / (ϱ * (r : ℝ)) ^ 3 := by
            have h1 := inv_anti₀ (by positivity) hcard_p_lb
            refine h1.trans_eq ?_
            rw [one_div_mul_eq_div, inv_div]
          have hsum_epm_nn : 0 ≤ ∑ z ∈ cellSet M_half w_cell p,
              Δ_pm (fun ξ => edgeSpin (z, 0) (extend Λ_box ξ)) :=
            Finset.sum_nonneg fun z hz => hΔ_edge_nn p z hz
          have h1_part :
              (C_join * (A / d) *
                ∑ z ∈ cellSet M_half w_cell p, Δ_rem (fun ξ => edgeSpin (z, 0) (extend Λ_box ξ))) /
                ((cellSet M_half w_cell p).card : ℝ) ≤
              (8 * C_join * A / ((ϱ * (r : ℝ)) ^ 3 * d)) *
                (∑ z ∈ cellSet M_half w_cell p, Δ_pm (fun ξ => edgeSpin (z, 0) (extend Λ_box ξ))) +
              8 * C_join * C_cov * ϱ ^ (-(3 : ℝ)) * (∑ m_i ∈ nearIsl p, lam_i m_i) * √A * A := by
            calc (C_join * (A / d) *
                  ∑ z ∈ cellSet M_half w_cell p, Δ_rem (fun ξ => edgeSpin (z, 0) (extend Λ_box ξ))) /
                  ((cellSet M_half w_cell p).card : ℝ)
                ≤ (C_join * (A / d) *
                    ((∑ z ∈ cellSet M_half w_cell p, Δ_pm (fun ξ => edgeSpin (z, 0) (extend Λ_box ξ))) +
                     ((cellSet M_half w_cell p).card : ℝ) *
                      (2 * C_cov * (∑ m_i ∈ nearIsl p, lam_i m_i) * √A * d))) /
                    ((cellSet M_half w_cell p).card : ℝ) :=
                  div_le_div_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hstep_e (by positivity)) hcard_p_pos.le
              _ = C_join * (A / d) * ((cellSet M_half w_cell p).card : ℝ)⁻¹ *
                    (∑ z ∈ cellSet M_half w_cell p, Δ_pm (fun ξ => edgeSpin (z, 0) (extend Λ_box ξ))) +
                  2 * C_join * C_cov * (∑ m_i ∈ nearIsl p, lam_i m_i) * √A * A := by
                  have hscale (n s u : ℝ) (hn : n ≠ 0) :
                      C_join * (A / d) * (s + n * (2 * C_cov * u * √A * d)) / n =
                      C_join * (A / d) * n⁻¹ * s + 2 * C_join * C_cov * u * √A * A := by
                    rw [mul_add, add_div, mul_left_comm _ n, mul_div_cancel_left₀ _ hn,
                      mul_assoc C_join (A / d) (2 * C_cov * u * √A * d),
                      mul_comm (2 * C_cov * u * √A) d, ← mul_assoc (A / d) d,
                      div_mul_cancel₀ _ hd_pos.ne']
                    ring
                  exact hscale _ _ _ hcard_p_pos.ne'
              _ ≤ (8 * C_join * A / ((ϱ * (r : ℝ)) ^ 3 * d)) *
                    (∑ z ∈ cellSet M_half w_cell p, Δ_pm (fun ξ => edgeSpin (z, 0) (extend Λ_box ξ))) +
                  8 * C_join * C_cov * ϱ ^ (-(3 : ℝ)) * (∑ m_i ∈ nearIsl p, lam_i m_i) * √A * A := by
                  refine add_le_add ?_ ?_
                  · refine mul_le_mul_of_nonneg_right ?_ hsum_epm_nn
                    calc C_join * (A / d) * ((cellSet M_half w_cell p).card : ℝ)⁻¹
                        ≤ C_join * (A / d) * (8 / (ϱ * (r : ℝ)) ^ 3) :=
                          mul_le_mul_of_nonneg_left hinv_card (by positivity)
                      _ = 8 * C_join * A / ((ϱ * (r : ℝ)) ^ 3 * d) := by
                        rw [mul_div_assoc' C_join A d, div_mul_div_comm, mul_comm d,
                          mul_comm (C_join * A) 8, ← mul_assoc]
                  · have hϱ_inv3_ge1 : (1 : ℝ) ≤ ϱ ^ (-(3 : ℝ)) := by
                      rw [Real.rpow_neg hϱ_pos.le, Real.rpow_ofNat, one_le_inv₀ (pow_pos hϱ_pos 3)]
                      exact pow_le_one₀ hϱ_pos.le (by linarith only [h3ϱ_small])
                    have hlam_sum_nn : 0 ≤ ∑ m_i ∈ nearIsl p, lam_i m_i :=
                      Finset.sum_nonneg fun m_i _ => hlam_i_nn m_i
                    have h1 : 2 * C_join * C_cov ≤ 8 * C_join * C_cov * ϱ ^ (-(3 : ℝ)) :=
                      (mul_le_mul_of_nonneg_right
                        (mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 8) hC_join.le)
                        (zero_le_one.trans hC_cov)).trans
                          (le_mul_of_one_le_right (by positivity) hϱ_inv3_ge1)
                    exact mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_right
                        (mul_le_mul_of_nonneg_right h1 hlam_sum_nn)
                        (Real.sqrt_nonneg A)) hA_pos.le
          have hH_pow_le : H ^ (-(6 * P + 21)) ≤ H ^ (-(6 * P + 20)) :=
            Real.rpow_le_rpow_of_exponent_le hH_ge1 (by linarith only)
          exact hdiv_z.trans
            (add_le_add h1_part (mul_le_mul_of_nonneg_right hH_pow_le hA_pos.le))
        have hC₁_ge : 8 * C_join ≤ C₁_surf := by dsimp [C₁_surf]; linarith only [zero_le_one.trans hC_cov]
        have hsum_epm_nn : 0 ≤ ∑ z ∈ cellSet M_half w_cell p,
            Δ_pm (fun ξ => edgeSpin (z, 0) (extend Λ_box ξ)) :=
          Finset.sum_nonneg fun z hz => hΔ_edge_nn p z hz
        have hcoef_le :
            (8 * C_join * A / ((ϱ * (r : ℝ)) ^ 3 * d)) *
              (∑ z ∈ cellSet M_half w_cell p, Δ_pm (fun ξ => edgeSpin (z, 0) (extend Λ_box ξ))) ≤
            (C₁_surf * A / ((ϱ * (r : ℝ)) ^ 3 * d)) *
              (∑ z ∈ cellSet M_half w_cell p, Δ_pm (fun ξ => edgeSpin (z, 0) (extend Λ_box ξ))) :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC₁_ge hA_pos.le)
              (by positivity))
            hsum_epm_nn
        have hpack (a b t u v w k x : ℝ) :
            a * t * u * v * w + (x + b * t * u * v * w + k * w) =
              x + ((a + b) * t * u * v + k) * w := by ring
        refine (hlp_ext.trans (sub_le_iff_le_add.mp hrem_diff.1)).trans ?_
        refine (add_le_add le_rfl havg_rem).trans ?_
        refine (add_le_add le_rfl
          (add_le_add (add_le_add hcoef_le le_rfl) le_rfl)).trans_eq ?_
        exact hpack _ _ _ _ _ _ _ _
      -- Steps 4 & 5: apply `prop_A_12_cells_and_surface`!
      have hsub_M_cube : cube ⌊L' * (r : ℝ)⌋₊ ⊆ cube ((M_half - 1) * w_cell) := by
        refine hcube_mono ?_
        have hreal : (⌊L' * (r : ℝ)⌋₊ : ℝ) ≤ (((M_half - 1) * w_cell : ℕ) : ℝ) := by
          have hfl : (⌊L' * (r : ℝ)⌋₊ : ℝ) ≤ L' * (r : ℝ) :=
            Nat.floor_le (by dsimp [L']; positivity)
          have hceil : L' * (r : ℝ) / (w_cell : ℝ) ≤ (⌈L' * (r : ℝ) / (w_cell : ℝ)⌉₊ : ℝ) :=
            Nat.le_ceil _
          have hw : (0 : ℝ) < (w_cell : ℝ) := Nat.cast_pos.mpr hw_cell_ge1
          have hm := (div_le_iff₀ hw).mp hceil
          have hsub1 : M_half - 1 = ⌈L' * (r : ℝ) / (w_cell : ℝ)⌉₊ + 1 := by dsimp [M_half]
          rw [hsub1, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
          exact hfl.trans (hm.trans
            (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hw.le))
        exact Nat.cast_le.mp hreal
      have hsurf_lb := prop_A_12_cells_and_surface hK₀ hr1 hM_half_ge1 hw_cell_ge1 hw_le_r2
        hL_40K hLL' hϱ_pos h3ϱ_small hw_cell_lb hw_cell_ub hmβ'_pos hsub_M_cube
        ρ_site q_cell hq_nn hdens_L_sites hdens_L'_sites
        (fun p E_sub hE_sub hE_card => by
          have hEp_ne : E_sub.Nonempty := Finset.card_pos.mp (by
            have : (0 : ℝ) < (E_sub.card : ℝ) := lt_of_lt_of_le (by positivity) hE_card
            exact_mod_cast this)
          have hp_sub : cellSet M_half w_cell p ⊆ closedCube (cellCorner M_half w_cell p) (2 * w_cell) :=
            fun x hx => (mem_closedCube_iff_supDist _ x (2 * w_cell)).mpr
              (((hcell_basic p).2.2 x hx).trans (by omega))
          have hw3_lb : (1 / 8 : ℝ) * (ϱ * (r : ℝ)) ^ 3 ≤ (w_cell : ℝ) ^ 3 := by
            calc (1 / 8 : ℝ) * (ϱ * (r : ℝ)) ^ 3 = ((1 / 2 : ℝ) * (ϱ * (r : ℝ))) ^ 3 := by ring
              _ ≤ (w_cell : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hw_cell_lb 3
          exact hloc_pair p E_sub (cellSet M_half w_cell p)
            (uniformWeight E_sub) (uniformWeight (cellSet M_half w_cell p))
            (hE_sub.trans hp_sub) hp_sub
            (fun x => by unfold uniformWeight; split_ifs <;> positivity)
            (fun x hx => by unfold uniformWeight; simp [hx])
            (by
              unfold uniformWeight
              rw [Finset.sum_congr rfl fun x hx => if_pos hx, Finset.sum_const, nsmul_eq_mul]
              exact mul_inv_cancel₀ (Nat.cast_pos.mpr (Finset.card_pos.mpr hEp_ne)).ne')
            (fun x hx => by
              unfold uniformWeight; simp only [hx, ↓reduceIte]
              have hE_real : (1 / 3200 : ℝ) * (w_cell : ℝ) ^ 3 ≤ (E_sub.card : ℝ) := by
                simpa only [Nat.cast_pow] using hE_card
              have hcard_lb : (1 / 25600 : ℝ) * (ϱ * (r : ℝ)) ^ 3 ≤ (E_sub.card : ℝ) :=
                (by linarith only [hw3_lb] : (1 / 25600 : ℝ) * (ϱ * (r : ℝ)) ^ 3 ≤
                  (1 / 3200 : ℝ) * (w_cell : ℝ) ^ 3).trans hE_real
              refine (inv_anti₀ (by positivity) hcard_lb).trans_eq ?_
              rw [one_div_mul_eq_div, inv_div])
            (fun y => by unfold uniformWeight; split_ifs <;> positivity)
            (fun y hy => by unfold uniformWeight; simp [hy])
            (by
              unfold uniformWeight
              rw [Finset.sum_congr rfl fun y hy => if_pos hy, Finset.sum_const, nsmul_eq_mul,
                (hcell_basic p).1]
              exact mul_inv_cancel₀ (by positivity))
            (fun y hy => by
              unfold uniformWeight; simp only [hy, ↓reduceIte, (hcell_basic p).1, Nat.cast_pow]
              refine (inv_anti₀ (by positivity) hw3_lb).trans ?_
              have : ((1 / 8 : ℝ) * (ϱ * (r : ℝ)) ^ 3)⁻¹ = 8 / (ϱ * (r : ℝ)) ^ 3 := by
                rw [one_div_mul_eq_div, inv_div]
              rw [this]
              exact div_le_div_of_nonneg_right (by norm_num) (by positivity)))
        (fun p₁ p₂ hadj => by
          have hp₁_sub : cellSet M_half w_cell p₁ ⊆ closedCube (cellCorner M_half w_cell p₁) (2 * w_cell) :=
            fun x hx => (mem_closedCube_iff_supDist _ x (2 * w_cell)).mpr
              (((hcell_basic p₁).2.2 x hx).trans (by omega))
          have hp₂_sub : cellSet M_half w_cell p₂ ⊆ closedCube (cellCorner M_half w_cell p₁) (2 * w_cell) :=
            fun y hy => (mem_closedCube_iff_supDist _ y (2 * w_cell)).mpr
              (hcell_adj_dist p₁ p₂ hadj (cellCorner M_half w_cell p₁) (hcell_basic p₁).2.1 y hy)
          have hw3_lb : (1 / 8 : ℝ) * (ϱ * (r : ℝ)) ^ 3 ≤ (w_cell : ℝ) ^ 3 := by
            calc (1 / 8 : ℝ) * (ϱ * (r : ℝ)) ^ 3 = ((1 / 2 : ℝ) * (ϱ * (r : ℝ))) ^ 3 := by ring
              _ ≤ (w_cell : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hw_cell_lb 3
          exact hloc_pair p₁ (cellSet M_half w_cell p₁) (cellSet M_half w_cell p₂)
            (uniformWeight (cellSet M_half w_cell p₁)) (uniformWeight (cellSet M_half w_cell p₂))
            hp₁_sub hp₂_sub
            (fun x => by unfold uniformWeight; split_ifs <;> positivity)
            (fun x hx => by unfold uniformWeight; simp [hx])
            (by
              unfold uniformWeight
              rw [Finset.sum_congr rfl fun x hx => if_pos hx, Finset.sum_const, nsmul_eq_mul,
                (hcell_basic p₁).1]
              exact mul_inv_cancel₀ (by positivity))
            (fun x hx => by
              unfold uniformWeight; simp only [hx, ↓reduceIte, (hcell_basic p₁).1, Nat.cast_pow]
              refine (inv_anti₀ (by positivity) hw3_lb).trans ?_
              have : ((1 / 8 : ℝ) * (ϱ * (r : ℝ)) ^ 3)⁻¹ = 8 / (ϱ * (r : ℝ)) ^ 3 := by
                rw [one_div_mul_eq_div, inv_div]
              rw [this]
              exact div_le_div_of_nonneg_right (by norm_num) (by positivity))
            (fun y => by unfold uniformWeight; split_ifs <;> positivity)
            (fun y hy => by unfold uniformWeight; simp [hy])
            (by
              unfold uniformWeight
              rw [Finset.sum_congr rfl fun y hy => if_pos hy, Finset.sum_const, nsmul_eq_mul,
                (hcell_basic p₂).1]
              exact mul_inv_cancel₀ (by positivity))
            (fun y hy => by
              unfold uniformWeight; simp only [hy, ↓reduceIte, (hcell_basic p₂).1, Nat.cast_pow]
              refine (inv_anti₀ (by positivity) hw3_lb).trans ?_
              have : ((1 / 8 : ℝ) * (ϱ * (r : ℝ)) ^ 3)⁻¹ = 8 / (ϱ * (r : ℝ)) ^ 3 := by
                rw [one_div_mul_eq_div, inv_div]
              rw [this]
              exact div_le_div_of_nonneg_right (by norm_num) (by positivity)))
      -- Relate `∑ p, ∑ z ∈ cellSet p, Δ_pm (edgeSpin (z, 0))` to `D'(β')`:
      have hsum_bonds_le_D' :
          (∑ p : Fin 3 → Fin (2 * M_half),
            ∑ z ∈ cellSet M_half w_cell p, Δ_pm (fun ξ => edgeSpin (z, 0) (extend Λ_box ξ))) ≤
          gibbsMean (J_box β') (g_ab β' lam lam') E_energy -
          gibbsMean (J_box β') (g_ab β' (-lam) lam') E_energy := by
        let B_cells := (Finset.univ : Finset (Fin 3 → Fin (2 * M_half))).biUnion (cellSet M_half w_cell)
        have hbi_eq :
            (∑ p : Fin 3 → Fin (2 * M_half),
              ∑ z ∈ cellSet M_half w_cell p, Δ_pm (fun ξ => edgeSpin (z, 0) (extend Λ_box ξ))) =
            ∑ z ∈ B_cells, Δ_pm (fun ξ => edgeSpin (z, 0) (extend Λ_box ξ)) :=
          (Finset.sum_biUnion
            (s := (Finset.univ : Finset (Fin 3 → Fin (2 * M_half))))
            (t := cellSet M_half w_cell)
            (f := fun z => Δ_pm (fun ξ => edgeSpin (z, 0) (extend Λ_box ξ)))
            (fun p₁ _ p₂ _ hne => hcell_disj p₁ p₂ hne)).symm
        rw [hbi_eq]
        have hz_in_Λ : ∀ z ∈ B_cells, z ∈ Λ_box ∧ z + Pi.single 0 1 ∈ Λ_box := by
          intro z hz
          obtain ⟨p, _, hzp⟩ := Finset.mem_biUnion.mp hz
          have hzd := (hcell_basic p).2.2 z hzp
          have hzR : z ∈ cube R_big := hcell_in_Rbig p z (by nlinarith only [hzd, hw_le_r2, hK₀, hr1])
          have hz1R : z + Pi.single 0 1 ∈ cube R_big := hcell_in_Rbig p _ (by
            have h1 : supDist (z + Pi.single 0 1) z ≤ 1 := by
              unfold supDist supNorm; refine Finset.sup_le fun d _ => ?_; fin_cases d <;> simp
            exact (supDist_triangle _ z _).trans (by nlinarith only [h1, hzd, hw_le_r2, hK₀, hr1]))
          exact ⟨hR_big_Λ hzR, hR_big_Λ hz1R⟩
        let fwdPair (z : Site) : Site × Site := (z, z + Pi.single 0 1)
        let revPair (z : Site) : Site × Site := (z + Pi.single 0 1, z)
        have hfwd_inj : Set.InjOn fwdPair (B_cells : Set Site) := fun _ _ _ _ h => congrArg Prod.fst h
        have hrev_inj : Set.InjOn revPair (B_cells : Set Site) := fun _ _ _ _ h => congrArg Prod.snd h
        let S_fwd := B_cells.image fwdPair
        let S_rev := B_cells.image revPair
        have hdisj_fr : Disjoint S_fwd S_rev := by
          refine Finset.disjoint_left.mpr fun pr h1 h2 => ?_
          obtain ⟨z₁, _, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨z₂, _, heq⟩ := Finset.mem_image.mp h2
          have hd := congrArg (fun q : Site × Site => q.1 0 - q.2 0) heq
          simp only [revPair, fwdPair, Pi.add_apply, Pi.single_eq_same] at hd
          omega
        have hexp_E : ∀ g_f : Λ_box → ℝ,
            gibbsMean (J_box β') g_f E_energy =
            (1 / 2 : ℝ) * (∑ pr ∈ (Λ_box ×ˢ Λ_box),
              if Adjacent pr.1 pr.2 then
                gibbsMean (J_box β') g_f (fun ξ => spin (extend Λ_box ξ pr.1) * spin (extend Λ_box ξ pr.2))
              else 0) +
            ∑ u : Λ_box, (∑ _y ∈ neighbours u.1 \ Λ_box, (1 : ℝ)) *
              spinMean (J_box β') g_f u := by
          intro g_f; dsimp [E_energy]
          have hadd_m : ∀ A_f B_f : (Λ_box → Bool) → ℝ,
              gibbsMean (J_box β') g_f (fun ξ => A_f ξ + B_f ξ) =
              gibbsMean (J_box β') g_f A_f + gibbsMean (J_box β') g_f B_f := fun A_f B_f => by
            unfold gibbsMean; simp_rw [mul_add]; rw [Finset.sum_add_distrib, add_div]
          rw [hadd_m]
          refine congrArg₂ (fun a b : ℝ => a + b) ?_ ?_
          · rw [gibbsMean_const_mul]
            refine congrArg (fun a : ℝ => (1 / 2 : ℝ) * a) ?_
            rw [gibbsMean_sum, Finset.sum_product, ← Finset.sum_coe_sort (s := Λ_box)]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [gibbsMean_sum, ← Finset.sum_coe_sort (s := Λ_box)]
            refine Finset.sum_congr rfl fun w _ => ?_
            by_cases hadj : Adjacent u.1 w.1
            · simp only [if_pos hadj, extend, dif_pos u.2, dif_pos w.2]
            · simp only [if_neg hadj, gibbsMean_const]
          · rw [gibbsMean_sum]
            refine Finset.sum_congr rfl fun u _ => ?_
            exact gibbsMean_const_mul (J_box β') g_f _ (fun ξ => spin (ξ u))
        rw [hexp_E, hexp_E]
        have hbdry_nn : 0 ≤
            (∑ u : Λ_box, (∑ _y ∈ neighbours u.1 \ Λ_box, (1 : ℝ)) *
              spinMean (J_box β') (g_ab β' lam lam') u) -
            (∑ u : Λ_box, (∑ _y ∈ neighbours u.1 \ Λ_box, (1 : ℝ)) *
              spinMean (J_box β') (g_ab β' (-lam) lam') u) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_nonneg fun u _ => ?_
          rw [← mul_sub]
          exact mul_nonneg (Finset.sum_nonneg fun _ _ => zero_le_one)
            (sub_nonneg.mpr (spinMean_mono (J_box β') hJ'_nn
              (fun v => (le_abs_self _).trans (hfield_abs v)) u))
        let termPair (pr : Site × Site) : ℝ :=
          (if Adjacent pr.1 pr.2 then
            gibbsMean (J_box β') (g_ab β' lam lam')
              (fun ξ => spin (extend Λ_box ξ pr.1) * spin (extend Λ_box ξ pr.2)) else 0) -
          (if Adjacent pr.1 pr.2 then
            gibbsMean (J_box β') (g_ab β' (-lam) lam')
              (fun ξ => spin (extend Λ_box ξ pr.1) * spin (extend Λ_box ξ pr.2)) else 0)
        have hterm_nn : ∀ pr ∈ Λ_box ×ˢ Λ_box, 0 ≤ termPair pr := by
          intro pr hpr
          obtain ⟨h1, h2⟩ := Finset.mem_product.mp hpr
          by_cases hadj : Adjacent pr.1 pr.2
          · simp only [termPair, if_pos hadj, extend, dif_pos h1, dif_pos h2]
            exact (abs_nonneg _).trans
              (lebowitz_pfister_proof (J_box β') hJ'_nn _ _ hfield_abs ⟨pr.1, h1⟩ ⟨pr.2, h2⟩)
          · simp only [termPair, if_neg hadj, sub_self, le_refl]
        have hsub_prod : S_fwd ∪ S_rev ⊆ Λ_box ×ˢ Λ_box := by
          intro pr hpr
          rcases Finset.mem_union.mp hpr with hf | hr_m
          · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hf
            exact Finset.mem_product.mpr (hz_in_Λ z hz)
          · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hr_m
            exact Finset.mem_product.mpr (hz_in_Λ z hz).symm
        have hfwd_sum : ∑ pr ∈ S_fwd, termPair pr =
            ∑ z ∈ B_cells, Δ_pm (fun ξ => edgeSpin (z, 0) (extend Λ_box ξ)) := by
          dsimp [S_fwd]
          rw [Finset.sum_image hfwd_inj]
          refine Finset.sum_congr rfl fun z _ => ?_
          have hadj : Adjacent z (z + Pi.single 0 1) := by
            unfold Adjacent
            rw [Finset.sum_eq_single 0 (fun j _ hj => by simp [hj])
              (fun h0 => absurd (Finset.mem_univ _) h0)]
            simp
          simp only [termPair, fwdPair, if_pos hadj, Δ_pm, E_plus, E_minus, edgeSpin]
        have hrev_sum : ∑ pr ∈ S_rev, termPair pr =
            ∑ z ∈ B_cells, Δ_pm (fun ξ => edgeSpin (z, 0) (extend Λ_box ξ)) := by
          dsimp [S_rev]
          rw [Finset.sum_image hrev_inj]
          refine Finset.sum_congr rfl fun z _ => ?_
          have hadj : Adjacent (z + Pi.single 0 1) z := by
            unfold Adjacent
            rw [Finset.sum_eq_single 0 (fun j _ hj => by simp [hj])
              (fun h0 => absurd (Finset.mem_univ _) h0)]
            simp
          have hflip :
              (fun ξ : Λ_box → Bool =>
                spin (extend Λ_box ξ (z + Pi.single 0 1)) * spin (extend Λ_box ξ z)) =
              (fun ξ => edgeSpin (z, 0) (extend Λ_box ξ)) :=
            funext fun ξ => mul_comm _ _
          simp only [termPair, revPair, if_pos hadj]
          exact congrArg Δ_pm hflip
        have hprod_ge :
            2 * (∑ z ∈ B_cells, Δ_pm (fun ξ => edgeSpin (z, 0) (extend Λ_box ξ))) ≤
            ∑ pr ∈ Λ_box ×ˢ Λ_box, termPair pr := by
          calc 2 * (∑ z ∈ B_cells, Δ_pm (fun ξ => edgeSpin (z, 0) (extend Λ_box ξ)))
              = (∑ pr ∈ S_fwd, termPair pr) + (∑ pr ∈ S_rev, termPair pr) := by
                rw [hfwd_sum, hrev_sum, two_mul]
            _ = ∑ pr ∈ S_fwd ∪ S_rev, termPair pr := (Finset.sum_union hdisj_fr).symm
            _ ≤ ∑ pr ∈ Λ_box ×ˢ Λ_box, termPair pr :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_prod fun pr hpr _ => hterm_nn pr hpr
        rw [add_sub_add_comm, ← mul_sub,
          ← Finset.sum_sub_distrib (s := Λ_box ×ˢ Λ_box)]
        have hhalf := mul_le_mul_of_nonneg_left hprod_ge
          (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rw [← mul_assoc, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0),
          one_mul] at hhalf
        exact le_add_of_le_of_nonneg hhalf hbdry_nn
      -- Combine `hsurf_lb`, `hsum_ε_le_H`, `hsum_bonds_le_D'`, and `(1 / 2) * m(β)^2 ≤ m'^2`:
      have hm'_sq_lb : (1 / 2 : ℝ) * spontMag β ^ 2 ≤ m' ^ 2 := by
        have hlb := (hm_cmp_J' β' hβ').2.2
        have hη_sm : (4 / 5 : ℝ) ≤ 1 - η :=
          (show (4 / 5 : ℝ) ≤ 1 - θ' / 16 by norm_num [θ']).trans
            (sub_le_sub_left hη_le_θ'16 1)
        have h1 : (4 / 5 : ℝ) * spontMag β ≤ m' :=
          (mul_le_mul_of_nonneg_right hη_sm hmβ_pos.le).trans hlb
        calc (1 / 2 : ℝ) * spontMag β ^ 2
            ≤ ((4 / 5 : ℝ) * spontMag β) ^ 2 := by
              rw [mul_pow]
              exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
          _ ≤ m' ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      have hq_sum_ub :
          ∑ p : Fin 3 → Fin (2 * M_half), q_cell p ≤
          (C₁_surf * A / ((ϱ * (r : ℝ)) ^ 3 * d)) *
            (gibbsMean (J_box β') (g_ab β' lam lam') E_energy -
             gibbsMean (J_box β') (g_ab β' (-lam) lam') E_energy) + H * A := by
        dsimp [q_cell]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
        exact add_le_add
          (mul_le_mul_of_nonneg_left hsum_bonds_le_D' (by positivity))
          (mul_le_mul_of_nonneg_right hsum_ε_le_H hA_pos.le)
      have hsurf_for_gain :
          (c₂_surf / 2) * spontMag β ^ 2 * ϱ ^ (-(2 : ℝ)) * L ^ 2 - H * A ≤
          (C₁_surf * A / ((ϱ * (r : ℝ)) ^ 3 * d)) *
            (gibbsMean (J_box β') (g_ab β' lam lam') E_energy -
             gibbsMean (J_box β') (g_ab β' (-lam) lam') E_energy) := by
        have h1 : (c₂_surf / 2) * spontMag β ^ 2 * ϱ ^ (-(2 : ℝ)) * L ^ 2 ≤
            c₂_surf * m' ^ 2 * ϱ ^ (-(2 : ℝ)) * L ^ 2 := by
          calc (c₂_surf / 2) * spontMag β ^ 2 * ϱ ^ (-(2 : ℝ)) * L ^ 2
              = c₂_surf * ((1 / 2 : ℝ) * spontMag β ^ 2) * (ϱ ^ (-(2 : ℝ)) * L ^ 2) := by ring
            _ ≤ c₂_surf * m' ^ 2 * (ϱ ^ (-(2 : ℝ)) * L ^ 2) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hm'_sq_lb hc₂_surf_pos.le) (by positivity)
            _ = _ := by ring
        exact sub_le_iff_le_add.mpr ((h1.trans hsurf_lb).trans hq_sum_ub)
      exact hsurf_gain H A (spontMag β) (r : ℝ) d t
        (gibbsMean (J_box β') (g_ab β' lam lam') E_energy -
         gibbsMean (J_box β') (g_ab β' (-lam) lam') E_energy)
        (hH₀_surf_le.trans hH_ge)
        hA_pos hmβ_pos hr_pos hd_pos ht0
        (by
          change spontMag β ^ 2 = A / (A / spontMag β ^ 2)
          rw [div_div_cancel₀ hA_pos.ne'])
        ((div_le_iff₀' ht0).mpr hc_W_le)
        hsurf_for_gain
    -- Integrate `hgain_J'` over `[β_lo, β]` (`β - β_lo = H ^ (-2) * t`) to get `H ^ (1 / 2) ≤ D_fn β`:
    have hmvt_D := mvt_le_sub hβ_lo_le (fun s _ => hD_deriv s) hgain_J'
    have hD_lo_nn : 0 ≤ D_fn β_lo := (hφ_bounds_A20 β_lo ⟨le_rfl, hβ_lo_le⟩).2.2.2
    have hlen_J' : (H ^ ((5 : ℝ) / 2) / t) * (β - β_lo) = H ^ ((1 : ℝ) / 2) := by
      have hdiff : β - β_lo = H ^ (-(2 : ℝ)) * t := sub_sub_cancel β _
      rw [hdiff]
      calc (H ^ ((5 : ℝ) / 2) / t) * (H ^ (-(2 : ℝ)) * t)
          = H ^ ((5 : ℝ) / 2) * H ^ (-(2 : ℝ)) := by
            rw [mul_comm (H ^ (-(2 : ℝ))) t, ← mul_assoc, div_mul_cancel₀ _ ht0.ne']
        _ = H ^ ((5 : ℝ) / 2 + -(2 : ℝ)) := (Real.rpow_add hH_pos _ _).symm
        _ = H ^ ((1 : ℝ) / 2) := by norm_num
    have hD_β_ge : H ^ ((1 : ℝ) / 2) ≤ D_fn β :=
      hlen_J'.symm.trans_le (hmvt_D.trans (sub_le_self _ hD_lo_nn))
    have hφ_plus_β := (hφ_bounds_A20 β ⟨hβ_lo_le, le_rfl⟩).2.1
    have hphi_fin := hgain_phi H (φ β lam lam') (D_fn β)
      (hH₀_phi_le.trans hH_ge)
      hφ_plus_β hD_β_ge
    exact (sub_sub_cancel (φ β lam lam') (φ β (-lam) lam')).symm.trans_le hphi_fin

end AppA2OrderPropA14

end IsingOrderedGap









