-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Earlier material and modification notices are listed in NOTICE.
module

public import IsingOrderedGap.Proofs.AppB_TiltWeights

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped BigOperators ENNReal

namespace IsingOrderedGap.AppBTiltFinish

open IsingOrderedGap.AppBTiltPropB7

section LemmaB12Main

/-- Helper: telescoping bound for a sequence `f : ℕ → ℝ`:
`1 - f 0 ≤ (∑ k ∈ range m, |f k - f (k + 1)|) + |1 - f m|`. -/
theorem one_sub_le_telescope (f : ℕ → ℝ) (m : ℕ) :
    1 - f 0 ≤ (∑ k ∈ Finset.range m, |f k - f (k + 1)|) + |1 - f m| := by
  have htel : f m - f 0 = ∑ k ∈ Finset.range m, (f (k + 1) - f k) := by
    induction m with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ← ih]; ring
  have h1 : 1 - f 0 = (∑ k ∈ Finset.range m, (f (k + 1) - f k)) + (1 - f m) := by linarith
  have h2 : ∑ k ∈ Finset.range m, (f (k + 1) - f k) ≤ ∑ k ∈ Finset.range m, |f k - f (k + 1)| :=
    Finset.sum_le_sum fun k _ => by rw [abs_sub_comm]; exact le_abs_self _
  linarith [le_abs_self (1 - f m)]

/-- Helper: `stepSchedule` eventually reaches any target `T_tgt` whenever `stepB ≥ 1` while below `T_tgt`,
yielding the first index `k_star` with `T_tgt ≤ stepSchedule k_star` and `stepSchedule k < T_tgt` for `k < k_star`. -/
theorem exists_first_stepSchedule_ge {H₀ ε : ℝ} {r_sub D_0 T_tgt : ℕ}
    (hstep_pos : ∀ k : ℕ, stepSchedule H₀ ε r_sub D_0 k < T_tgt →
      1 ≤ stepB H₀ ε r_sub D_0 k) :
    ∃ k_star : ℕ,
      T_tgt ≤ stepSchedule H₀ ε r_sub D_0 k_star ∧
      ∀ k < k_star, stepSchedule H₀ ε r_sub D_0 k < T_tgt := by
  have hex : ∃ k : ℕ, T_tgt ≤ stepSchedule H₀ ε r_sub D_0 k := by
    by_contra hall
    push_neg at hall
    have hge_id : ∀ k : ℕ, k ≤ stepSchedule H₀ ε r_sub D_0 k := by
      intro k; induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        rw [stepSchedule_succ]
        have := hstep_pos k (hall k)
        omega
    exact absurd (hge_id T_tgt) (not_le.mpr (hall T_tgt))
  classical
  refine ⟨Nat.find hex, Nat.find_spec hex, fun k hk => ?_⟩
  exact not_le.mp (Nat.find_min hex hk)

/-- Helper: bounding a finite sum of `tiltEdgeDelta (w, d)` by `∑' e, tiltEdgeDelta e`. -/
theorem sum_edgeDelta_site_le_tsum {β' u : ℝ} {r n : ℕ} {z : Fin n → Site} {π : Fin n → Site → ℝ}
    (hsum : Summable (tiltEdgeDelta β' u r z π))
    (hnn : ∀ e : Site × Fin 3, 0 ≤ tiltEdgeDelta β' u r z π e)
    (E : Finset Site) (d : Fin 3) :
    (∑ w ∈ E, tiltEdgeDelta β' u r z π (w, d)) ≤ ∑' e : Site × Fin 3, tiltEdgeDelta β' u r z π e := by
  have hinj : Function.Injective (fun w : Site => (w, d)) := fun _ _ h => (Prod.mk.inj h).1
  calc (∑ w ∈ E, tiltEdgeDelta β' u r z π (w, d))
      = ∑ e ∈ E.image (fun w => (w, d)), tiltEdgeDelta β' u r z π e :=
        (Finset.sum_image fun a _ b _ h => hinj h).symm
    _ ≤ ∑' e : Site × Fin 3, tiltEdgeDelta β' u r z π e :=
        hsum.sum_le_tsum _ fun e _ => hnn e

theorem sum_edgeDelta_site_allDir_le_tsum {β' u : ℝ} {r n : ℕ} {z : Fin n → Site} {π : Fin n → Site → ℝ}
    (hsum : Summable (tiltEdgeDelta β' u r z π))
    (hnn : ∀ e : Site × Fin 3, 0 ≤ tiltEdgeDelta β' u r z π e)
    (E : Finset Site) :
    (∑ w ∈ E, ∑ d : Fin 3, tiltEdgeDelta β' u r z π (w, d)) ≤
      ∑' e : Site × Fin 3, tiltEdgeDelta β' u r z π e := by
  calc (∑ w ∈ E, ∑ d : Fin 3, tiltEdgeDelta β' u r z π (w, d))
      = ∑ e ∈ E ×ˢ (Finset.univ : Finset (Fin 3)), tiltEdgeDelta β' u r z π e :=
        (Finset.sum_product' E Finset.univ (fun w d => tiltEdgeDelta β' u r z π (w, d))).symm
    _ ≤ ∑' e : Site × Fin 3, tiltEdgeDelta β' u r z π e :=
        hsum.sum_le_tsum _ fun e _ => hnn e

set_option maxHeartbeats 4500000 in
/-- **Lemma B.12 (`tilt:rays`, version 3, complete fixed-`β` shell-average bound):**
combines Steps 1–4 (`good_cone_card_ge_half`, `step2_single_jump_bound` + `step2_total_weight_le`
+ `step2_error_sum_le`, `tilt_far_ray_inf` + `step3_total_weight_le` + `lem_B_12_step3_exponent_bound`,
`tiltExpect_spin_sub_spontMag_abs_le`, and `lem_B_12_final_combine`). -/
theorem lem_B_12_tilt_rays
    {β β' u₀ a C₃ C₄ H H₀ δ δ' E c₀ ε ε₁ γ_r η₀ C_A2 C₅ H₀_A2 C_35
      C_mag_r C_inv K_A C_crit C_A c_U C_W_rsub C_d_rsub C_resp : ℝ}
    {C₂_A2 K_sh r r_sub r' s' n : ℕ}
    {z : Fin n → Site} {π : Fin n → Site → ℝ}
    -- Basic coupling / parameter positivity:
    (hβ' : 0 ≤ β') (hβ'_le : β' ≤ β)
    (hβ'_mid : criticalCoupling + (β - criticalCoupling) / 2 ≤ β')
    (ht_pos : 0 < β - criticalCoupling)
    (hu₀0 : 0 < u₀) (hu₀1 : u₀ ≤ 1) (hC₃ : 1 ≤ C₃) (hC₄ : 1 ≤ C₄)
    (ha1 : 1 ≤ a) (ha2 : a < 2) (hδ' : 0 < δ')
    (hC₂ : 2 ≤ C₂_A2) (hK_sh : 1 ≤ K_sh) (hE_gt : 1 < E)
    (hc_U : 0 < c_U) (hC_A2 : 0 < C_A2) (hC_35 : 0 < C_35)
    (hC₅ : 1 ≤ C₅) (hH₀_A2 : 2 ≤ H₀_A2)
    (hC_mag_r : 0 ≤ C_mag_r) (hC_inv : 0 < C_inv) (hK_A : 1 ≤ K_A)
    (hC_crit : 1 ≤ C_crit) (hC_A : 0 < C_A)
    (hC_W_rsub : 0 < C_W_rsub) (hC_d_rsub : 0 < C_d_rsub) (hC_resp : 0 < C_resp)
    -- Exponents matching `lem_B_12_step3_exponent_bound`:
    (hε₁_pos : 0 < ε₁) (hε₁_C₅ : ε₁ * C₅ ≤ 1 / 2)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 100) (hε_a : ε ≤ (2 - a) / 8)
    (hγr_pos : 0 < γ_r) (hγr_le : γ_r ≤ 1 / 4)
    (hη₀_pos : 0 < η₀) (hη₀_le : η₀ ≤ γ_r / 20)
    (hγ_bound : γ_r + 3 * η₀ ≤ (2 - a) * ε₁ / 4)
    (hε₂_bound : (3 / 2 : ℝ) * γ_r + 2 * η₀ ≤ (2 - a) * ε₁ / 4)
    -- `H₀` lower bounds (depending ONLY on constants, independent of `β, n, z, π, u₀, H`!):
    (hH₀_100 : 100 ≤ H₀)
    (hH₀_A2_le : H₀_A2 ≤ H₀)
    (hH₀_cone : (2 * (15984 * C₄ * (2 : ℝ) ^ a * (1 - (2 : ℝ) ^ (a - 2))⁻¹)) ^ ((2 - a)⁻¹) ≤ H₀)
    (hH₀_en : (C_A / criticalA 1 + 80 * C_crit * C_A) * (40 : ℝ) ^ (3 / 2 : ℝ) ≤ H₀ ^ (1 - 2 * ε))
    (hH_ge : H₀ ≤ H)
    -- Scale inequalities for `r, r_sub, r', s'` (all holding eventually as `r_sub → ∞`!):
    (hr_sub1 : 1 ≤ r_sub)
    (hr_sub_C₂ : (C₂_A2 + 20) * r_sub ≤ r) (hr_le_K : r ≤ K_sh * r_sub)
    (hr_sub_R₀_base : (2 : ℝ) ^ (1 / ε₁) ≤ (r_sub : ℝ))
    (hR₀_large : max (2 * H₀) (max (20 * (K_sh : ℝ) + 44) (20 * (C₂_A2 : ℝ) + 40)) ≤
      (1 / 2 : ℝ) * (r_sub : ℝ) ^ ε₁)
    (hR₀_C₅ : ((r_sub : ℝ) ^ ε₁) ^ C₅ ≤ (r_sub : ℝ))
    (hH₀_C₅ : H₀ ^ C₅ ≤ (r_sub : ℝ))
    (hr_sub_b : 20 ≤ (r_sub : ℝ) * ((r_sub : ℝ) ^ ε₁) ^ (-ε))
    (hr_sub_N' : (r_sub : ℝ) ≤ c₀ * (firstExcessScale β' δ : ℝ))
    (hr'1 : 1 ≤ r') (hr'_le : r' ≤ r_sub)
    (hr'_lo : (1 / 2 : ℝ) * (r_sub : ℝ) ^ (1 - γ_r) ≤ (r' : ℝ))
    (hseg : 200 * s' ≤ r')
    (hs'1 : 1 ≤ s') (hs'_le : (s' : ℝ) ≤ (r' : ℝ) ^ (1 - 3 * η₀))
    (hs'_lo : (1 / 2 : ℝ) * (r' : ℝ) ^ (1 - 3 * η₀) ≤ (s' : ℝ))
    (hr'_K20 : (r_sub : ℝ) ^ (6 : ℝ) ≤ (r' : ℝ) ^ (20 : ℝ))
    -- Critical & ordered scale bounds at `β, β'`:
    (hA_pos : ∀ s : ℕ, 0 < criticalA s)
    (hA_rsub_le : criticalA r_sub ≤ K_A * criticalA r)
    (hA_r_lb : (K_A * C_A * (r_sub : ℝ) ^ (3 / 2 : ℝ))⁻¹ * criticalA 1 ≤ criticalA r)
    (hA_pow : ∀ s : ℕ, 1 ≤ s → s ≤ r_sub →
      criticalA s / criticalA r_sub ≤ C_A * ((r_sub : ℝ) / (s : ℝ)) ^ (3 / 2 : ℝ))
    (hcrit_pair : ∀ x y : Site, x ≠ y → criticalPair x y ≤ C_crit * criticalA (supDist x y))
    (hW_t_rsub : (β - criticalCoupling)⁻¹ ≤ C_W_rsub * ((r_sub : ℝ) ^ 3 * bondNorm (r_sub : ℝ)))
    (hbond_pos : 0 < bondNorm (r_sub : ℝ))
    (hbond_ub : bondNorm (r_sub : ℝ) ≤ C_d_rsub * (r_sub : ℝ) ^ (-E + η₀))
    (hmag_ub : spontMag β ≤ C_mag_r * √(criticalA r))
    -- Infinite-volume state & response bounds:
    (hplus' : Tendsto (fun M : ℕ => plusBoxLaw β' (cube M) 0) atTop (𝓝 (plusState β')))
    (hplus : Tendsto (fun M : ℕ => plusBoxLaw β (cube M) 0) atTop (𝓝 (plusState β)))
    (htrans' : ∀ z₀ : Site,
      (plusState β' : Measure (Site → Bool)).map (fun σ y => σ (y + z₀)) =
        (plusState β' : Measure (Site → Bool)))
    (htrans : ∀ z₀ : Site,
      (plusState β : Measure (Site → Bool)).map (fun σ y => σ (y + z₀)) =
        (plusState β : Measure (Site → Bool)))
    (htrans_pair' : ∀ u_s v_s z₀ : Site, truncPair β' (u_s + z₀) (v_s + z₀) = truncPair β' u_s v_s)
    (htrunc_nn : ∀ x y : Site, 0 ≤ truncPair β x y)
    (htrunc_rsub : ∀ x y : Site, r_sub ≤ supDist x y → truncPair β x y ≤ C_inv * K_A * criticalA r)
    (hinv1' : ∀ y : Site, 1 ≤ supNorm y →
      truncPair β' 0 y ≤ C_inv * (1 : ℝ) * criticalA 1 / (supNorm y : ℝ))
    (hadm : TiltGapAssembly.IsAdmissiblePatchFamily β r a C₃ C₄ H z π)
    (hU_lb : ∀ x : Site, c_U * √(criticalA r) ≤ tiltU β' (u₀ * (criticalA r) ^ (-(1 / 2 : ℝ))) r z π x)
    (hsum_edge : Summable (tiltEdgeDelta β' (u₀ * (criticalA r) ^ (-(1 / 2 : ℝ))) r z π))
    (htsum_edge : ∑' e : Site × Fin 3, tiltEdgeDelta β' (u₀ * (criticalA r) ^ (-(1 / 2 : ℝ))) r z π e ≤
      C_resp * (u₀ / δ') * (n : ℝ) / (β - criticalCoupling))
    -- External theorem instances at `β', β`:
    (hA2_at_β' :
      let N := firstExcessScale β' δ
      ∀ {V : Type} [Fintype V] [DecidableEq V] (F : FiniteGraph V) (ι : Site → Option V)
        (z₀ z₀' : Site) (vz vz' : V) (r_in : ℕ) (H_in : ℝ),
        H₀_A2 ≤ H_in → H_in ^ C₅ ≤ (r_in : ℝ) → (r_in : ℝ) ≤ c₀ * (N : ℝ) →
        Adjacent z₀ z₀' →
        IsHomogeneousInCube F ι β' z₀ (C₂_A2 * r_in) →
        ι z₀ = some vz → ι z₀' = some vz' →
        let ϱ : ℕ := ⌊(r_in : ℝ) * H_in ^ (-ε)⌋₊
        ∀ (η : Site → Site → ℝ),
          (∀ x y, 0 ≤ η x y) →
          (∀ x y, η x y ≠ 0 → x ∈ closedCube z₀ ϱ ∧ y ∈ closedCube z₀ ϱ) →
          (∑ x ∈ closedCube z₀ ϱ, ∑ y ∈ closedCube z₀ ϱ, η x y = 1) →
          let η₁ : Site → ℝ := fun x => ∑ y ∈ closedCube z₀ ϱ, η x y
          let η₂ : Site → ℝ := fun y => ∑ x ∈ closedCube z₀ ϱ, η x y
          (∑ x ∈ closedCube z₀ ϱ, ∑ y ∈ closedCube z₀ ϱ, η₁ x * η₁ y * criticalPair x y) ≤
            H_in ^ (1 : ℝ) * criticalA r_in →
          (∑ x ∈ closedCube z₀ ϱ, ∑ y ∈ closedCube z₀ ϱ, η₂ x * η₂ y * criticalPair x y) ≤
            H_in ^ (1 : ℝ) * criticalA r_in →
          ∀ (s g : V),
            (∀ x ∈ closedCube z₀ (2 * r_in), ι x ≠ some s ∧ ι x ≠ some g) →
            0 < signMatchProb F s g → signMatchProb F s g < 1 →
            let Δ_F (f : (V → Bool) → ℝ) : ℝ :=
              F.condMeanSign s g true f - F.condMeanSign s g false f
            let X_η : (V → Bool) → ℝ := fun σ =>
              ∑ x ∈ closedCube z₀ ϱ, ∑ y ∈ closedCube z₀ ϱ,
                η x y *
                  match ι x, ι y with
                  | some vx, some vy => spin (σ vx) * spin (σ vy)
                  | _, _ => 0
            Δ_F X_η ≤
              C_A2 * (criticalA r_in / bondNorm (r_in : ℝ)) *
                Δ_F (fun σ => spin (σ vz) * spin (σ vz')) +
              H_in ^ (-(5 : ℝ)) * criticalA r_in)
    (h35_at_β :
      ∀ {V : Type} [Fintype V] [DecidableEq V] (F : FiniteGraph V) (ι : Site → Option V)
        (β'_in : ℝ) (x y : Site) (s g : V) (vx vy : V) (dir : Fin 3),
        criticalCoupling + (β - criticalCoupling) / 2 ≤ β'_in → β'_in ≤ β →
        supDist x y ≤ 200 * s' →
        IsHomogeneousInCube F ι β'_in x (2 * r') →
        ι x = some vx → ι y = some vy →
        s ≠ g →
        (∀ w ∈ closedCube x (2 * r'), ι w ≠ some s ∧ ι w ≠ some g) →
        let U (v : V) : ℝ := F.condMeanSign s g true (fun σ => spin (σ v) * spin (σ g))
        let Vm (v : V) : ℝ := F.condMeanSign s g false (fun σ => spin (σ v) * spin (σ g))
        let Δ (f : (V → Bool) → ℝ) : ℝ :=
          F.condMeanSign s g true f - F.condMeanSign s g false f
        (∀ w ∈ closedCube x r', ∀ vw : V, ι w = some vw → (r' : ℝ) ^ (-(2 : ℝ)) ≤ U vw) →
        ∀ (vx' : V), ι (x + Pi.single dir 1) = some vx' →
          |U vx * Vm vy - U vy * Vm vx| ≤
            C_35 * criticalA r' * (r' : ℝ) ^ (E + η₀) *
              Δ (fun σ => spin (σ vx) * spin (σ vx')) +
            (r' : ℝ) ^ (-(20 : ℝ)) *
              ∑ w ∈ closedCube x r', ∑ d : Fin 3,
                if w + Pi.single d 1 ∈ closedCube x r' then
                  match ι w, ι (w + Pi.single d 1) with
                  | some u₁, some u₂ => Δ (fun σ => spin (σ u₁) * spin (σ u₂))
                  | _, _ => 0
                else 0)
    (hU_far_lb : 2 * (r' : ℝ) ^ (-(2 : ℝ)) ≤ c_U * √(criticalA r)) :
    let u := u₀ * (criticalA r) ^ (-(1 / 2 : ℝ))
    let C₀_B12 : ℝ := C_mag_r + C_inv * K_A + 1
    let C₁_B12 : ℝ := (10 * (K_sh : ℝ) + 23) ^ 3 * (672 * K_A / c_U ^ 2)
    let C₂_B12 : ℝ :=
      (C_A2 * K_A / c_U ^ 2) *
        (10 ^ 13 * ((K_sh : ℝ) + 1) ^ 6 * (1 + C₄ * (2 : ℝ) ^ a * (1 - (2 : ℝ) ^ (a + ε - 2))⁻¹)) *
        C_W_rsub * C_resp
    let C₃_B12 : ℝ :=
      (C_35 * K_A / c_U ^ 2) * (10 ^ 5 * (10 * (K_sh : ℝ) + 23) ^ 3 * (2 * (K_sh : ℝ)) ^ (2 - a) *
        (C₄ * (2 : ℝ) ^ a * (1 - (2 : ℝ) ^ (a - 2))⁻¹)) *
        (4 * C_A * C_d_rsub * C_W_rsub * C_resp * 40 * (2 : ℝ) ^ (3 - a)) +
      (K_A * C_A / (c_U ^ 2 * criticalA 1)) * (10 ^ 6 * (10 * (K_sh : ℝ) + 23) ^ 3 *
        (C₄ * (2 : ℝ) ^ a * (1 - (2 : ℝ) ^ (a - 2))⁻¹)) * C_W_rsub * C_d_rsub * C_resp
    (∑ i : Fin n,
      ((shellSet r r_sub (z i)).card : ℝ)⁻¹ *
        ∑ w ∈ shellSet r r_sub (z i), tiltW β' u r z π w) ≤
      √(criticalA r) * (n : ℝ) *
        ((C₀_B12 * C₁_B12) / H₀ + (C₀_B12 * (C₂_B12 * H₀ ^ (3 * ε) + C₃_B12)) * (u₀ / δ')) := by
  classical
  intro u C₀_B12 C₁_B12 C₂_B12 C₃_B12
  have hAr_pos : 0 < criticalA r := hA_pos r
  have hArs_pos : 0 < criticalA r_sub := hA_pos r_sub
  have hA1_pos : 0 < criticalA 1 := hA_pos 1
  have hAr'_pos : 0 < criticalA r' := hA_pos r'
  have hr_sub_pos : (0 : ℝ) < (r_sub : ℝ) := Nat.cast_pos.mpr hr_sub1
  have h20r_sub : 20 * r_sub ≤ r := by nlinarith
  have hr1 : 1 ≤ r := by omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  have hH₀1 : 1 ≤ H₀ := by linarith only [hH₀_100]
  have hH₀2 : 2 ≤ H₀ := by linarith only [hH₀_100]
  have hH₀_pos : 0 < H₀ := by linarith only [hH₀_100]
  have hu_nn : 0 ≤ u := mul_nonneg hu₀0.le (Real.rpow_nonneg hAr_pos.le _)
  have hπ0 : ∀ i x, 0 ≤ π i x := fun i => (hadm.1 i).1
  have hπ1 : ∀ i, ∑ x ∈ closedCube (z i) (4 * r), π i x = 1 := fun i => (hadm.1 i).2.2.1
  have hbas := tilt_basic_and_lp_bounds hβ' hu_nn hplus' htrans' hπ0 hπ1
  have hU_pos : ∀ x : Site, 0 < tiltU β' u r z π x := fun x =>
    lt_of_lt_of_le (mul_pos hc_U (Real.sqrt_pos.mpr hAr_pos)) (hU_lb x)
  have h1_sub_rho_nn : ∀ x : Site, 0 ≤ 1 - tiltRho β' u r z π x := fun x => by
    unfold tiltRho
    rw [sub_nonneg, div_le_one (hU_pos x)]
    have hwnn := (hbas.1 x).2.1; unfold tiltW at hwnn; linarith only [hwnn]
  have hedge_nn : ∀ e : Site × Fin 3, 0 ≤ tiltEdgeDelta β' u r z π e := fun e =>
    (hbas.2.1 e.1 (e.1 + Pi.single e.2 1)).2
  -- Parameters `D_0`, `R₀`, `T_tgt`, `k_star`, `T_start`, `b_0`, `b_star`:
  let D_0 : ℕ := 5 * r + 11 * r_sub
  let R₀ : ℝ := (1 / 2 : ℝ) * (r_sub : ℝ) ^ ε₁
  have hR₀_ge_2H₀ : 2 * H₀ ≤ R₀ := (le_max_left _ _).trans hR₀_large
  have hR₀_ge_K : 20 * (K_sh : ℝ) + 44 ≤ R₀ := (le_max_left _ _).trans ((le_max_right _ _).trans hR₀_large)
  have hR₀_ge_C₂ : 20 * (C₂_A2 : ℝ) + 40 ≤ R₀ := (le_max_right _ _).trans ((le_max_right _ _).trans hR₀_large)
  have hR₀_pos : 0 < R₀ := by linarith only [hR₀_ge_2H₀, hH₀_pos]
  have hR₀_ge1 : 1 ≤ R₀ := by linarith only [hR₀_ge_2H₀, hH₀1]
  have h2R₀_eq : 2 * R₀ = (r_sub : ℝ) ^ ε₁ := by dsimp [R₀]; ring
  let T_tgt : ℕ := ⌈R₀ * (r_sub : ℝ)⌉₊
  have hT_tgt_ge : R₀ * (r_sub : ℝ) ≤ (T_tgt : ℝ) := Nat.le_ceil _
  have hstep_H_ub : ∀ k : ℕ, stepSchedule H₀ ε r_sub D_0 k < T_tgt →
      stepH H₀ ε r_sub D_0 k ≤ (r_sub : ℝ) ^ ε₁ := by
    intro k hk_lt
    unfold stepH
    refine max_le (by linarith only [hR₀_ge_2H₀, h2R₀_eq, hH₀_pos]) ?_
    rw [div_le_iff₀ hr_sub_pos]
    have hD0_le : (D_0 : ℝ) ≤ (5 * (K_sh : ℝ) + 11) * (r_sub : ℝ) := by
      have : D_0 ≤ (5 * K_sh + 11) * r_sub := by
        have h5 : 5 * r ≤ 5 * K_sh * r_sub := by nlinarith only [hr_le_K]
        rw [Nat.add_mul]; dsimp [D_0]; omega
      have hcast : (D_0 : ℝ) ≤ (((5 * K_sh + 11) * r_sub : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at hcast; exact hcast
    have htk_le : (stepSchedule H₀ ε r_sub D_0 k : ℝ) ≤ R₀ * (r_sub : ℝ) + 1 := by
      have h1 : (stepSchedule H₀ ε r_sub D_0 k : ℝ) < (T_tgt : ℝ) := by exact_mod_cast hk_lt
      have h2 : (T_tgt : ℝ) < R₀ * (r_sub : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
      linarith only [h1, h2]
    have h1_le_rsub : (1 : ℝ) ≤ (r_sub : ℝ) := by exact_mod_cast hr_sub1
    have hK_nn : (0 : ℝ) ≤ (K_sh : ℝ) := Nat.cast_nonneg _
    rw [Nat.cast_add]
    nlinarith only [hD0_le, htk_le, h1_le_rsub, hR₀_ge_K, h2R₀_eq, hr_sub_pos, hK_nn]
  have hstep_b_ge2_of_lt : ∀ k : ℕ, stepSchedule H₀ ε r_sub D_0 k < T_tgt →
      2 ≤ (1 / 10 : ℝ) * (r_sub : ℝ) * (stepH H₀ ε r_sub D_0 k) ^ (-ε) := by
    intro k hk_lt
    have hH_le := hstep_H_ub k hk_lt
    have hpow : ((r_sub : ℝ) ^ ε₁) ^ (-ε) ≤ (stepH H₀ ε r_sub D_0 k) ^ (-ε) :=
      Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hH₀_pos (stepH_ge_H₀ _ _ _ _ _)) hH_le (by linarith only [hε0])
    have hmul := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ (1 / 10 : ℝ) * (r_sub : ℝ))
    linarith only [hmul, hr_sub_b]
  obtain ⟨k_star, hT_start_ge, hk_lt_tgt⟩ :=
    exists_first_stepSchedule_ge (H₀ := H₀) (ε := ε) (r_sub := r_sub) (D_0 := D_0) (T_tgt := T_tgt)
      fun k hk => Nat.le_floor (by have h := hstep_b_ge2_of_lt k hk; linarith only [h])
  let T_start : ℕ := stepSchedule H₀ ε r_sub D_0 k_star
  let b₀ : ℕ := stepB H₀ ε r_sub D_0 0
  let b_star : ℕ := stepB H₀ ε r_sub D_0 k_star
  have hb₀_le_rsub : b₀ ≤ r_sub := stepB_le_rsub hH₀1 hε0.le r_sub D_0 0
  have hb_star_le_rsub : b_star ≤ r_sub := stepB_le_rsub hH₀1 hε0.le r_sub D_0 k_star
  have hT_start_le : (T_start : ℝ) ≤ R₀ * (r_sub : ℝ) + (r_sub : ℝ) + 1 := by
    cases k_star with
    | zero =>
      dsimp [T_start, stepSchedule]; rw [Nat.cast_zero]; positivity
    | succ k' =>
      have hlt := hk_lt_tgt k' (Nat.lt_succ_self k')
      have hlt_R : (stepSchedule H₀ ε r_sub D_0 k' : ℝ) < R₀ * (r_sub : ℝ) + 1 :=
        (by exact_mod_cast hlt : (stepSchedule H₀ ε r_sub D_0 k' : ℝ) < (T_tgt : ℝ)).trans
          (Nat.ceil_lt_add_one (by positivity))
      have hb_le : (stepB H₀ ε r_sub D_0 k' : ℝ) ≤ (r_sub : ℝ) :=
        by exact_mod_cast stepB_le_rsub hH₀1 hε0.le r_sub D_0 k'
      have hsucc : (T_start : ℝ) = (stepSchedule H₀ ε r_sub D_0 k' : ℝ) + (stepB H₀ ε r_sub D_0 k' : ℝ) := by
        dsimp [T_start]; rw [stepSchedule_succ]; push_cast; rfl
      linarith only [hlt_R, hb_le, hsucc]
  have hH_star_ub : stepH H₀ ε r_sub D_0 k_star ≤ 2 * R₀ := by
    unfold stepH
    refine max_le (by linarith only [hR₀_ge_2H₀, hH₀_pos]) ?_
    rw [div_le_iff₀ hr_sub_pos]
    have hD0_le : (D_0 : ℝ) ≤ (5 * (K_sh : ℝ) + 11) * (r_sub : ℝ) := by
      have : D_0 ≤ (5 * K_sh + 11) * r_sub := by
        have h5 : 5 * r ≤ 5 * K_sh * r_sub := by nlinarith only [hr_le_K]
        rw [Nat.add_mul]; dsimp [D_0]; omega
      have hcast : (D_0 : ℝ) ≤ (((5 * K_sh + 11) * r_sub : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at hcast; exact hcast
    have h1_le_rsub : (1 : ℝ) ≤ (r_sub : ℝ) := by exact_mod_cast hr_sub1
    have hK_nn : (0 : ℝ) ≤ (K_sh : ℝ) := Nat.cast_nonneg _
    rw [Nat.cast_add]
    nlinarith only [hD0_le, hT_start_le, h1_le_rsub, hR₀_ge_K, hr_sub_pos, hK_nn]
  have hb_star_ge2 : 2 ≤ (1 / 10 : ℝ) * (r_sub : ℝ) * (stepH H₀ ε r_sub D_0 k_star) ^ (-ε) := by
    have hpow : ((r_sub : ℝ) ^ ε₁) ^ (-ε) ≤ (stepH H₀ ε r_sub D_0 k_star) ^ (-ε) :=
      Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hH₀_pos (stepH_ge_H₀ _ _ _ _ _))
        (by linarith only [hH_star_ub, h2R₀_eq]) (by linarith only [hε0])
    have hmul := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ (1 / 10 : ℝ) * (r_sub : ℝ))
    linarith only [hmul, hr_sub_b]
  have hb_star1 : 1 ≤ b_star := Nat.le_floor (by linarith only [hb_star_ge2])
  have hb_k_ge2 : ∀ k ≤ k_star,
      2 ≤ (1 / 10 : ℝ) * (r_sub : ℝ) * (stepH H₀ ε r_sub D_0 k) ^ (-ε) := by
    intro k hk
    rcases eq_or_lt_of_le hk with rfl | hlt
    · exact hb_star_ge2
    · exact hstep_b_ge2_of_lt k (hk_lt_tgt k hlt)
  -- Step 0: Reduce `∑_i avg_{shellSet} tiltW` to `C₀_B12 * √(criticalA r) * S_rho`:
  set S_rho : ℝ := ∑ i : Fin n,
    ((shellSet r r_sub (z i)).card : ℝ)⁻¹ *
      ∑ y₀ ∈ shellSetPlus r r_sub (z i),
        ((closedCube y₀ b₀).card : ℝ)⁻¹ *
          ∑ w ∈ closedCube y₀ b₀, (1 - tiltRho β' u r z π w)
  have hS_w_le :
      (∑ i : Fin n,
        ((shellSet r r_sub (z i)).card : ℝ)⁻¹ *
          ∑ w ∈ shellSet r r_sub (z i), tiltW β' u r z π w) ≤
      C₀_B12 * √(criticalA r) * S_rho := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hpt_w : ∀ w ∈ shellSet r r_sub (z i),
        tiltW β' u r z π w ≤ C₀_B12 * √(criticalA r) * (1 - tiltRho β' u r z π w) :=
      fun w hw => tiltW_shell_le_one_sub_rho hβ' hβ'_le hu₀0.le hu₀1 (by linarith) hr_sub1 h20r_sub
        hAr_pos hC_inv.le (by linarith only [hK_A]) hmag_ub hplus' hplus htrans' htrans htrunc_nn htrunc_rsub
        hadm i hw (hU_pos w)
    calc ((shellSet r r_sub (z i)).card : ℝ)⁻¹ * ∑ w ∈ shellSet r r_sub (z i), tiltW β' u r z π w
        ≤ ((shellSet r r_sub (z i)).card : ℝ)⁻¹ *
            ∑ w ∈ shellSet r r_sub (z i), C₀_B12 * √(criticalA r) * (1 - tiltRho β' u r z π w) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt_w) (by positivity)
      _ = C₀_B12 * √(criticalA r) *
            (((shellSet r r_sub (z i)).card : ℝ)⁻¹ *
              ∑ w ∈ shellSet r r_sub (z i), (1 - tiltRho β' u r z π w)) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ C₀_B12 * √(criticalA r) *
            (((shellSet r r_sub (z i)).card : ℝ)⁻¹ *
              ∑ y₀ ∈ shellSetPlus r r_sub (z i),
                ((closedCube y₀ b₀).card : ℝ)⁻¹ *
                  ∑ w ∈ closedCube y₀ b₀, (1 - tiltRho β' u r z π w)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
          exact sum_shell_le_sum_shellSetPlus_avg hb₀_le_rsub (z i) h1_sub_rho_nn
  -- Main claim on `S_rho`: prove `S_rho ≤ C₁_B12 * H₀^(-3) * n + (C₂_B12 * H₀^(3 ε) + C₃_B12) * (u₀ / δ') * n`
  -- by proving `S_rho ≤ RHS + ζ` for every `ζ > 0` (choosing `L_ray` and `M_g` depending on `ζ`)!
  have hS_rho_le : S_rho ≤
      C₁_B12 * H₀ ^ (-(3 : ℝ)) * (n : ℝ) +
      (C₂_B12 * H₀ ^ (3 * ε) + C₃_B12) * (u₀ / δ') * (n : ℝ) := by
    refine le_of_forall_pos_le_add fun ζ hζ => ?_
    -- Choose `D_ζ` and `L_ray` so Step-4 tail is `≤ ζ`:
    let C_mix : ℝ := Real.exp (2 * |u| * (n : ℝ)) * |u| * (n : ℝ) * (C_inv * criticalA 1)
    have hCmix_nn : 0 ≤ C_mix := by dsimp [C_mix]; positivity
    let coeff_tail : ℝ := (10 * (K_sh : ℝ) + 23) ^ 3 * (n : ℝ) * (2 * C_mix / (c_U * √(criticalA r)))
    let D_ζ : ℕ := max 1 (⌈coeff_tail / ζ⌉₊ + 1)
    have hDζ1 : 1 ≤ D_ζ := le_max_left _ _
    let L_ray : ℕ := 2 * patchSupportRadius r z + 6 * r + r_sub + D_ζ + 1
    let R_big : ℕ := patchSupportRadius r z + D_0 + T_start + s' * L_ray + 6 * r + 4 * r_sub + 10
    let M_g : ℕ := 2 * R_big + 1
    have hMg1 : 1 ≤ M_g := by dsimp [M_g]; omega
    have hMg_grid_pos : (0 : ℝ) < ((coneGrid M_g).card : ℝ) := by rw [card_coneGrid]; positivity
    have hgood_half : ∀ (i : Fin n) (y₀ : Site), y₀ ∈ shellSetPlus r r_sub (z i) →
        ((coneGrid M_g).card : ℝ) / 2 ≤ ((goodCone r r_sub C₂_A2 M_g z i y₀).card : ℝ) := by
      intro i y₀ hy₀
      refine good_cone_card_ge_half hr1 ha1 ha2 (by linarith only [hC₄]) (max_le hH₀_100 hH₀_cone) hH_ge
        hr_sub_C₂ i (fun j => ?_) hadm.2.1 hadm.2.2.1 hy₀
      have hzi_le : supNorm (z i) ≤ patchSupportRadius r z := by
        unfold patchSupportRadius
        have hz := Finset.le_sup (f := fun k : Fin n => supNorm (z k)) (Finset.mem_univ i)
        omega
      have hzj_le : supNorm (z j) ≤ patchSupportRadius r z := by
        unfold patchSupportRadius
        have hz := Finset.le_sup (f := fun k : Fin n => supNorm (z k)) (Finset.mem_univ j)
        omega
      have htri := supDist_triangle (z j) 0 (z i)
      have hd1 : supDist (z j) 0 = supNorm (z j) := by unfold supDist; simp
      have hd2 : supDist 0 (z i) = supNorm (z i) := by rw [supDist_symm]; unfold supDist; simp
      dsimp [M_g, R_big]; omega
    -- Rewrite `S_rho` as an average over `p ∈ goodCone`, then telescope Step 2 + Step 3 + Step 4:
    let Step2Term (i : Fin n) (y₀ : Site) (p : ℤ × ℤ) : ℝ :=
      ∑ k ∈ Finset.range k_star,
        (c_U ^ 2 * criticalA r)⁻¹ *
          (C_A2 * (criticalA r_sub / bondNorm (r_sub : ℝ)) *
            (((closedCube (rayPt (z i) y₀ M_g p (stepSchedule H₀ ε r_sub D_0 k))
                (stepB H₀ ε r_sub D_0 k)).card : ℝ)⁻¹ *
              ∑ z₀ ∈ closedCube (rayPt (z i) y₀ M_g p (stepSchedule H₀ ε r_sub D_0 k))
                (stepB H₀ ε r_sub D_0 k), tiltEdgeDelta β' u r z π (z₀, 0)) +
           (stepH H₀ ε r_sub D_0 k) ^ (-(5 : ℝ)) * criticalA r_sub)
    let Step3Term (i : Fin n) (y₀ : Site) (p : ℤ × ℤ) : ℝ :=
      ((closedCube (rayPt (z i) y₀ M_g p T_start) b_star).card : ℝ)⁻¹ *
        ∑ v ∈ closedCube (rayPt (z i) y₀ M_g p T_start) b_star,
          ∑ l ∈ Finset.range L_ray,
            (c_U ^ 2 * criticalA r)⁻¹ *
              (C_35 * criticalA r' * (r' : ℝ) ^ (E + η₀) *
                tiltEdgeDelta β' u r z π (shiftedRayPt (z i) y₀ M_g T_start s' p v l, 0) +
               (r' : ℝ) ^ (-(20 : ℝ)) *
                ∑ w ∈ closedCube (shiftedRayPt (z i) y₀ M_g T_start s' p v l) r',
                  ∑ d : Fin 3, tiltEdgeDelta β' u r z π (w, d))
    let Step4Term (i : Fin n) (y₀ : Site) (p : ℤ × ℤ) : ℝ :=
      ((closedCube (rayPt (z i) y₀ M_g p T_start) b_star).card : ℝ)⁻¹ *
        ∑ v ∈ closedCube (rayPt (z i) y₀ M_g p T_start) b_star,
          |1 - tiltRho β' u r z π (shiftedRayPt (z i) y₀ M_g T_start s' p v L_ray)|
    -- Per-(i, y₀, p) telescope inequality:
    have hper_ray : ∀ (i : Fin n) (y₀ : Site), y₀ ∈ shellSetPlus r r_sub (z i) →
        ∀ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀,
          (((closedCube y₀ b₀).card : ℝ)⁻¹ * ∑ w ∈ closedCube y₀ b₀, (1 - tiltRho β' u r z π w)) ≤
            Step2Term i y₀ p + Step3Term i y₀ p + Step4Term i y₀ p := by
      intro i y₀ hy₀ p hp
      have hp_g : p ∈ coneGrid M_g := (Finset.mem_filter.mp hp).1
      have hp_far_other : ∀ j : Fin n, j ≠ i → ∀ t : ℕ,
          rayPt (z i) y₀ M_g p t ∉ closedCube (z j) (4 * r + (C₂_A2 + 4) * r_sub) :=
        (Finset.mem_filter.mp hp).2
      have hray_far : ∀ (t : ℕ) (j : Fin n),
          4 * r + (C₂_A2 + 4) * r_sub < supDist (rayPt (z i) y₀ M_g p t) (z j) := by
        intro t j
        by_cases hji : j = i
        · subst hji
          have hd := supDist_rayPt_center (z j) y₀ hMg1 hp_g t
          have hy₀_lo : ¬ supDist y₀ (z j) ≤ 5 * r + 4 * r_sub := fun hle =>
            (Finset.mem_sdiff.mp hy₀).2 ((mem_closedCube_iff_supDist (z j) y₀ _).mpr hle)
          have hC2r : (C₂_A2 + 4) * r_sub ≤ r := by nlinarith only [hr_sub_C₂]
          omega
        · have hnot := hp_far_other j hji t
          rw [mem_closedCube_iff_supDist] at hnot; omega
      let avgS2 (k : ℕ) : ℝ :=
        ((closedCube (rayPt (z i) y₀ M_g p (stepSchedule H₀ ε r_sub D_0 k))
          (stepB H₀ ε r_sub D_0 k)).card : ℝ)⁻¹ *
        ∑ x ∈ closedCube (rayPt (z i) y₀ M_g p (stepSchedule H₀ ε r_sub D_0 k))
          (stepB H₀ ε r_sub D_0 k), tiltRho β' u r z π x
      have h0_eq : (((closedCube y₀ b₀).card : ℝ)⁻¹ * ∑ w ∈ closedCube y₀ b₀, (1 - tiltRho β' u r z π w)) =
          1 - avgS2 0 := by
        have hQ0_pos : (0 : ℝ) < ((closedCube y₀ b₀).card : ℝ) := by rw [card_closedCube]; positivity
        dsimp [avgS2, stepSchedule]; rw [rayPt_zero, Finset.sum_sub_distrib, Finset.sum_const,
          nsmul_eq_mul, mul_one, mul_sub, inv_mul_cancel₀ hQ0_pos.ne']
      rw [h0_eq]
      -- Step 2 telescoping: `1 - avgS2 0 ≤ (∑ k < k_star, |avgS2 k - avgS2 (k + 1)|) + (1 - avgS2 k_star)`:
      have htel_s2 : 1 - avgS2 0 ≤
          (∑ k ∈ Finset.range k_star, |avgS2 k - avgS2 (k + 1)|) + (1 - avgS2 k_star) := by
        have h1 := one_sub_le_telescope avgS2 k_star
        have hstar_nn : 0 ≤ 1 - avgS2 k_star := by
          have hQs_pos : (0 : ℝ) < ((closedCube (rayPt (z i) y₀ M_g p T_start) b_star).card : ℝ) := by
            rw [card_closedCube]; positivity
          have hrew : 1 - avgS2 k_star =
              ((closedCube (rayPt (z i) y₀ M_g p T_start) b_star).card : ℝ)⁻¹ *
                ∑ v ∈ closedCube (rayPt (z i) y₀ M_g p T_start) b_star, (1 - tiltRho β' u r z π v) := by
            dsimp [avgS2, T_start, b_star]
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, mul_sub,
              inv_mul_cancel₀ hQs_pos.ne']
          rw [hrew]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun v _ => h1_sub_rho_nn v)
        rw [abs_of_nonneg hstar_nn] at h1; exact h1
      -- Bound each Step-2 jump `k < k_star` via `step2_single_jump_bound`:
      have hs2_le : (∑ k ∈ Finset.range k_star, |avgS2 k - avgS2 (k + 1)|) ≤ Step2Term i y₀ p := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk_lt : k < k_star := Finset.mem_range.mp hk
        have hHk_ge : H₀ ≤ stepH H₀ ε r_sub D_0 k := stepH_ge_H₀ _ _ _ _ _
        have hHk_ub : stepH H₀ ε r_sub D_0 k ≤ (r_sub : ℝ) ^ ε₁ := hstep_H_ub k (hk_lt_tgt k hk_lt)
        have hHk_pos : 0 < stepH H₀ ε r_sub D_0 k := lt_of_lt_of_le hH₀_pos hHk_ge
        have hHk_C₅ : (stepH H₀ ε r_sub D_0 k) ^ C₅ ≤ (r_sub : ℝ) :=
          (Real.rpow_le_rpow hHk_pos.le hHk_ub (by linarith)).trans hR₀_C₅
        have hbk_ge2 := hb_k_ge2 k hk_lt.le
        have hbk1_ge2 := hb_k_ge2 (k + 1) hk_lt
        have hbk1 : 1 ≤ stepB H₀ ε r_sub D_0 k := Nat.le_floor (by linarith)
        have hbn1 : 1 ≤ stepB H₀ ε r_sub D_0 (k + 1) := Nat.le_floor (by linarith)
        have hbn_le : stepB H₀ ε r_sub D_0 (k + 1) ≤ stepB H₀ ε r_sub D_0 k :=
          stepB_anti hH₀1 hε0.le r_sub D_0 (Nat.le_succ k)
        have h2bk_le : 2 * stepB H₀ ε r_sub D_0 k ≤ r_sub := by
          have h1 : (stepB H₀ ε r_sub D_0 k : ℝ) ≤ (1 / 10 : ℝ) * (r_sub : ℝ) * (stepH H₀ ε r_sub D_0 k) ^ (-ε) :=
            Nat.floor_le (by positivity)
          have h2 : (stepH H₀ ε r_sub D_0 k) ^ (-ε) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (hH₀1.trans hHk_ge) (by linarith)
          have h3 : (stepB H₀ ε r_sub D_0 k : ℝ) ≤ (1 / 10 : ℝ) * (r_sub : ℝ) := by
            have hm := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (1 / 10 : ℝ) * (r_sub : ℝ))
            linarith only [h1, hm]
          have h4 : ((2 * stepB H₀ ε r_sub D_0 k : ℕ) : ℝ) ≤ (r_sub : ℝ) := by
            push_cast; linarith only [h3, hr_sub_pos]
          exact_mod_cast h4
        have h3bk_le_ϱ : 3 * stepB H₀ ε r_sub D_0 k ≤ ⌊(r_sub : ℝ) * (stepH H₀ ε r_sub D_0 k) ^ (-ε)⌋₊ := by
          refine Nat.le_floor ?_
          have h1 : (stepB H₀ ε r_sub D_0 k : ℝ) ≤ (1 / 10 : ℝ) * (r_sub : ℝ) * (stepH H₀ ε r_sub D_0 k) ^ (-ε) :=
            Nat.floor_le (by positivity)
          push_cast; linarith
        have hHk_next_le : stepH H₀ ε r_sub D_0 (k + 1) ≤ 2 * stepH H₀ ε r_sub D_0 k := by
          conv_lhs => unfold stepH
          refine max_le (by linarith only [hHk_ge, hH₀_pos]) ?_
          rw [stepSchedule_succ]
          have hbk_r : stepB H₀ ε r_sub D_0 k ≤ r_sub := stepB_le_rsub hH₀1 hε0.le r_sub D_0 k
          have hdiv : ((D_0 + (stepSchedule H₀ ε r_sub D_0 k + stepB H₀ ε r_sub D_0 k) : ℕ) : ℝ) / (r_sub : ℝ) ≤
              ((D_0 + stepSchedule H₀ ε r_sub D_0 k : ℕ) : ℝ) / (r_sub : ℝ) + 1 := by
            rw [div_le_iff₀ hr_sub_pos, add_mul, div_mul_cancel₀ _ hr_sub_pos.ne', one_mul]
            have hnat : D_0 + (stepSchedule H₀ ε r_sub D_0 k + stepB H₀ ε r_sub D_0 k) ≤
                D_0 + stepSchedule H₀ ε r_sub D_0 k + r_sub := by omega
            have hcast : ((D_0 + (stepSchedule H₀ ε r_sub D_0 k + stepB H₀ ε r_sub D_0 k) : ℕ) : ℝ) ≤
                ((D_0 + stepSchedule H₀ ε r_sub D_0 k : ℕ) : ℝ) + (r_sub : ℝ) := by exact_mod_cast hnat
            exact hcast
          have h1 : 1 ≤ stepH H₀ ε r_sub D_0 k := hH₀1.trans hHk_ge
          have h2 : ((D_0 + stepSchedule H₀ ε r_sub D_0 k : ℕ) : ℝ) / (r_sub : ℝ) ≤
              stepH H₀ ε r_sub D_0 k := le_max_right _ _
          linarith only [hdiv, h1, h2]
        have hbn_lb : (1 / 40 : ℝ) * (r_sub : ℝ) * (stepH H₀ ε r_sub D_0 k) ^ (-ε) ≤
            (stepB H₀ ε r_sub D_0 (k + 1) : ℝ) := by
          have hfl := (Nat.lt_floor_add_one
            ((1 / 10 : ℝ) * (r_sub : ℝ) * (stepH H₀ ε r_sub D_0 (k + 1)) ^ (-ε))).le
          have hhalf : (1 / 20 : ℝ) * (r_sub : ℝ) * (stepH H₀ ε r_sub D_0 (k + 1)) ^ (-ε) ≤
              (stepB H₀ ε r_sub D_0 (k + 1) : ℝ) := by unfold stepB; linarith only [hfl, hbk1_ge2]
          have h2p : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-ε) := by
            rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num]
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hε1])
          have hpow : (1 / 2 : ℝ) * (stepH H₀ ε r_sub D_0 k) ^ (-ε) ≤
              (stepH H₀ ε r_sub D_0 (k + 1)) ^ (-ε) :=
            (mul_le_mul_of_nonneg_right h2p (Real.rpow_nonneg hHk_pos.le _)).trans
              ((Real.mul_rpow (by norm_num) hHk_pos.le).symm.trans_le
                (Real.rpow_le_rpow_of_nonpos
                  (lt_of_lt_of_le hH₀_pos (stepH_ge_H₀ _ _ _ _ _)) hHk_next_le (by linarith only [hε0])))
          have hm := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ (1 / 20 : ℝ) * (r_sub : ℝ))
          linarith only [hhalf, hm]
        have hC1_next : (C_A / criticalA 1 + 80 * C_crit * C_A) *
            ((r_sub : ℝ) / (stepB H₀ ε r_sub D_0 (k + 1) : ℝ)) ^ (3 / 2 : ℝ) ≤
            (stepH H₀ ε r_sub D_0 k) ^ (1 : ℝ) := by
          have hbn_pos : (0 : ℝ) < (stepB H₀ ε r_sub D_0 (k + 1) : ℝ) := Nat.cast_pos.mpr hbn1
          have hdiv_le : (r_sub : ℝ) / (stepB H₀ ε r_sub D_0 (k + 1) : ℝ) ≤
              40 * (stepH H₀ ε r_sub D_0 k) ^ ε := by
            rw [div_le_iff₀ hbn_pos]
            have hmul := mul_le_mul_of_nonneg_right hbn_lb (Real.rpow_pos_of_pos hHk_pos ε).le
            have hc : (stepH H₀ ε r_sub D_0 k) ^ (-ε) * (stepH H₀ ε r_sub D_0 k) ^ ε = 1 := by
              rw [← Real.rpow_add hHk_pos, neg_add_cancel, Real.rpow_zero]
            have : (1 / 40 : ℝ) * (r_sub : ℝ) ≤ (stepB H₀ ε r_sub D_0 (k + 1) : ℝ) * (stepH H₀ ε r_sub D_0 k) ^ ε := by
              calc (1 / 40 : ℝ) * (r_sub : ℝ)
                  = (1 / 40 : ℝ) * (r_sub : ℝ) * ((stepH H₀ ε r_sub D_0 k) ^ (-ε) * (stepH H₀ ε r_sub D_0 k) ^ ε) := by
                    rw [hc, mul_one]
                _ = (1 / 40 : ℝ) * (r_sub : ℝ) * (stepH H₀ ε r_sub D_0 k) ^ (-ε) * (stepH H₀ ε r_sub D_0 k) ^ ε := by ring
                _ ≤ _ := hmul
            linarith
          have hpow1 : ((r_sub : ℝ) / (stepB H₀ ε r_sub D_0 (k + 1) : ℝ)) ^ (3 / 2 : ℝ) ≤
              (40 : ℝ) ^ (3 / 2 : ℝ) * (stepH H₀ ε r_sub D_0 k) ^ (2 * ε) := by
            calc _ ≤ (40 * (stepH H₀ ε r_sub D_0 k) ^ ε) ^ (3 / 2 : ℝ) :=
                  Real.rpow_le_rpow (by positivity) hdiv_le (by norm_num)
              _ = (40 : ℝ) ^ (3 / 2 : ℝ) * ((stepH H₀ ε r_sub D_0 k) ^ ε) ^ (3 / 2 : ℝ) :=
                  Real.mul_rpow (by norm_num) (Real.rpow_nonneg hHk_pos.le _)
              _ = (40 : ℝ) ^ (3 / 2 : ℝ) * (stepH H₀ ε r_sub D_0 k) ^ (ε * (3 / 2 : ℝ)) := by
                  rw [← Real.rpow_mul hHk_pos.le]
              _ ≤ (40 : ℝ) ^ (3 / 2 : ℝ) * (stepH H₀ ε r_sub D_0 k) ^ (2 * ε) :=
                  mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow_of_exponent_le (hH₀1.trans hHk_ge) (by linarith)) (by positivity)
          have hHk_en : (C_A / criticalA 1 + 80 * C_crit * C_A) * (40 : ℝ) ^ (3 / 2 : ℝ) ≤
              (stepH H₀ ε r_sub D_0 k) ^ (1 - 2 * ε) :=
            hH₀_en.trans (Real.rpow_le_rpow hH₀_pos.le hHk_ge (by linarith))
          calc (C_A / criticalA 1 + 80 * C_crit * C_A) *
                ((r_sub : ℝ) / (stepB H₀ ε r_sub D_0 (k + 1) : ℝ)) ^ (3 / 2 : ℝ)
              ≤ (C_A / criticalA 1 + 80 * C_crit * C_A) *
                  ((40 : ℝ) ^ (3 / 2 : ℝ) * (stepH H₀ ε r_sub D_0 k) ^ (2 * ε)) :=
                mul_le_mul_of_nonneg_left hpow1 (by positivity)
            _ = ((C_A / criticalA 1 + 80 * C_crit * C_A) * (40 : ℝ) ^ (3 / 2 : ℝ)) *
                  (stepH H₀ ε r_sub D_0 k) ^ (2 * ε) := by ring
            _ ≤ (stepH H₀ ε r_sub D_0 k) ^ (1 - 2 * ε) * (stepH H₀ ε r_sub D_0 k) ^ (2 * ε) :=
                mul_le_mul_of_nonneg_right hHk_en (Real.rpow_nonneg hHk_pos.le _)
            _ = (stepH H₀ ε r_sub D_0 k) ^ (1 : ℝ) := by
                rw [← Real.rpow_add hHk_pos]; congr 1; ring
        have hC1_k : (C_A / criticalA 1 + 80 * C_crit * C_A) *
            ((r_sub : ℝ) / (stepB H₀ ε r_sub D_0 k : ℝ)) ^ (3 / 2 : ℝ) ≤
            (stepH H₀ ε r_sub D_0 k) ^ (1 : ℝ) := by
          refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hC1_next
          exact Real.rpow_le_rpow (by positivity)
            (div_le_div_of_nonneg_left hr_sub_pos.le (Nat.cast_pos.mpr hbn1) (Nat.cast_le.mpr hbn_le))
            (by norm_num)
        have hdist_k : supDist (rayPt (z i) y₀ M_g p (stepSchedule H₀ ε r_sub D_0 k))
            (rayPt (z i) y₀ M_g p (stepSchedule H₀ ε r_sub D_0 (k + 1))) = stepB H₀ ε r_sub D_0 k := by
          rw [stepSchedule_succ, supDist_rayPt_sub (z i) y₀ hMg1 hp_g (Nat.le_add_right _ _)]
          omega
        have hfar_xk : ∀ j : Fin n,
            4 * r + C₂_A2 * r_sub + stepB H₀ ε r_sub D_0 k <
              supDist (rayPt (z i) y₀ M_g p (stepSchedule H₀ ε r_sub D_0 k)) (z j) := fun j => by
          have h1 := hray_far (stepSchedule H₀ ε r_sub D_0 k) j
          have h2 := stepB_le_rsub hH₀1 hε0.le r_sub D_0 k
          have hmul : C₂_A2 * r_sub + 4 * r_sub = (C₂_A2 + 4) * r_sub := by ring
          omega
        exact step2_single_jump_bound hβ' hu_nn hC₂ hc_U hAr_pos hC_crit hC_A hε0.le
          (hH₀1.trans hHk_ge) (hH₀_A2_le.trans hHk_ge) hHk_C₅ hr_sub_N' hbk1 hbn1 hbn_le
          h2bk_le h3bk_le_ϱ hC1_k hC1_next hA_pos hcrit_pair hA_pow hplus' htrans' hπ0 hπ1
          hU_lb hA2_at_β' hdist_k hfar_xk
      -- Bound `1 - avgS2 k_star ≤ Step3Term + Step4Term` via `tilt_far_ray_inf`:
      have hs34_le : 1 - avgS2 k_star ≤ Step3Term i y₀ p + Step4Term i y₀ p := by
        have hQs_pos : (0 : ℝ) < ((closedCube (rayPt (z i) y₀ M_g p T_start) b_star).card : ℝ) := by
          rw [card_closedCube]; positivity
        have hrew : 1 - avgS2 k_star =
            ((closedCube (rayPt (z i) y₀ M_g p T_start) b_star).card : ℝ)⁻¹ *
              ∑ v ∈ closedCube (rayPt (z i) y₀ M_g p T_start) b_star, (1 - tiltRho β' u r z π v) := by
          dsimp [avgS2, T_start, b_star]
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, mul_sub,
            inv_mul_cancel₀ hQs_pos.ne']
        rw [hrew]
        dsimp only [Step3Term, Step4Term]
        rw [← mul_add, ← Finset.sum_add_distrib]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v hv => ?_) (by positivity)
        have htel_v := one_sub_le_telescope (fun l => tiltRho β' u r z π (shiftedRayPt (z i) y₀ M_g T_start s' p v l)) L_ray
        rw [shiftedRayPt_zero] at htel_v
        refine htel_v.trans (add_le_add (Finset.sum_le_sum fun l _ => ?_) le_rfl)
        set x_l := shiftedRayPt (z i) y₀ M_g T_start s' p v l
        set x_next := shiftedRayPt (z i) y₀ M_g T_start s' p v (l + 1)
        have hdist_l : supDist x_l x_next ≤ 200 * s' := by
          rw [supDist_shiftedRayPt_succ (z i) y₀ hMg1 T_start s' hp_g v l]; omega
        have hfar_xl : ∀ j : Fin n, 4 * r + 2 * r' < supDist x_l (z j) := by
          intro j
          have hv_d := (mem_closedCube_iff_supDist _ v b_star).mp hv
          have hsh_d : supDist x_l (rayPt (z i) y₀ M_g p (T_start + s' * l)) ≤ b_star := by
            have hsub : x_l - rayPt (z i) y₀ M_g p (T_start + s' * l) = v - rayPt (z i) y₀ M_g p T_start := by
              dsimp [x_l, shiftedRayPt]; abel
            change supNorm (x_l - rayPt (z i) y₀ M_g p (T_start + s' * l)) ≤ b_star
            rw [hsub]; exact hv_d
          have h1 := hray_far (T_start + s' * l) j
          have htri := supDist_triangle (rayPt (z i) y₀ M_g p (T_start + s' * l)) x_l (z j)
          rw [supDist_symm (rayPt (z i) y₀ M_g p (T_start + s' * l)) x_l] at htri
          have hmul : 4 * r_sub ≤ (C₂_A2 + 4) * r_sub := Nat.mul_le_mul_right r_sub (by omega)
          omega
        have h35 := tilt_far_ray_inf hβ' hu_nn hr'1 hplus' hπ0 hπ1 h35_at_β hβ'_mid hβ'_le
          hdist_l hfar_xl
          (fun w _ => hU_far_lb.trans (hU_lb w)) (hU_far_lb.trans (hU_lb x_next)) (0 : Fin 3)
        have hden_pos : 0 < c_U ^ 2 * criticalA r := by positivity
        have hprod_ge : c_U ^ 2 * criticalA r ≤ tiltU β' u r z π x_l * tiltU β' u r z π x_next := by
          calc c_U ^ 2 * criticalA r
              = (c_U * √(criticalA r)) * (c_U * √(criticalA r)) := by
                rw [mul_mul_mul_comm, Real.mul_self_sqrt hAr_pos.le]; ring
            _ ≤ tiltU β' u r z π x_l * tiltU β' u r z π x_next :=
                mul_le_mul (hU_lb x_l) (hU_lb x_next) (by positivity) (hU_pos x_l).le
        rw [inv_mul_eq_div, le_div_iff₀ hden_pos, mul_comm]
        exact (mul_le_mul_of_nonneg_right hprod_ge (abs_nonneg _)).trans h35
      linarith
    -- Average `hper_ray` over `p ∈ goodCone`, sum over `y₀ ∈ shellSetPlus`, `i : Fin n`:
    let Tot2 : ℝ := ∑ i : Fin n, ((shellSet r r_sub (z i)).card : ℝ)⁻¹ *
      ∑ y₀ ∈ shellSetPlus r r_sub (z i), ((goodCone r r_sub C₂_A2 M_g z i y₀).card : ℝ)⁻¹ *
        ∑ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀, Step2Term i y₀ p
    let Tot3 : ℝ := ∑ i : Fin n, ((shellSet r r_sub (z i)).card : ℝ)⁻¹ *
      ∑ y₀ ∈ shellSetPlus r r_sub (z i), ((goodCone r r_sub C₂_A2 M_g z i y₀).card : ℝ)⁻¹ *
        ∑ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀, Step3Term i y₀ p
    let Tot4 : ℝ := ∑ i : Fin n, ((shellSet r r_sub (z i)).card : ℝ)⁻¹ *
      ∑ y₀ ∈ shellSetPlus r r_sub (z i), ((goodCone r r_sub C₂_A2 M_g z i y₀).card : ℝ)⁻¹ *
        ∑ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀, Step4Term i y₀ p
    have hS_rho_split : S_rho ≤ Tot2 + Tot3 + Tot4 := by
      have havg_y : ∀ (i : Fin n) (y₀ : Site), y₀ ∈ shellSetPlus r r_sub (z i) →
          (((closedCube y₀ b₀).card : ℝ)⁻¹ * ∑ w ∈ closedCube y₀ b₀, (1 - tiltRho β' u r z π w)) ≤
          ((goodCone r r_sub C₂_A2 M_g z i y₀).card : ℝ)⁻¹ *
            ∑ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀, (Step2Term i y₀ p + Step3Term i y₀ p + Step4Term i y₀ p) := by
        intro i y₀ hy₀
        have hG_pos : (0 : ℝ) < ((goodCone r r_sub C₂_A2 M_g z i y₀).card : ℝ) := by
          linarith [hgood_half i y₀ hy₀]
        calc _ = ((goodCone r r_sub C₂_A2 M_g z i y₀).card : ℝ)⁻¹ *
              ∑ _p ∈ goodCone r r_sub C₂_A2 M_g z i y₀,
                (((closedCube y₀ b₀).card : ℝ)⁻¹ * ∑ w ∈ closedCube y₀ b₀, (1 - tiltRho β' u r z π w)) := by
              rw [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hG_pos.ne']
          _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp => hper_ray i y₀ hy₀ p hp) (by positivity)
      have hsum_add : ∀ (i : Fin n),
          ((shellSet r r_sub (z i)).card : ℝ)⁻¹ *
            ∑ y₀ ∈ shellSetPlus r r_sub (z i), ((goodCone r r_sub C₂_A2 M_g z i y₀).card : ℝ)⁻¹ *
              ∑ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀, (Step2Term i y₀ p + Step3Term i y₀ p + Step4Term i y₀ p) =
          (((shellSet r r_sub (z i)).card : ℝ)⁻¹ *
            ∑ y₀ ∈ shellSetPlus r r_sub (z i), ((goodCone r r_sub C₂_A2 M_g z i y₀).card : ℝ)⁻¹ *
              ∑ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀, Step2Term i y₀ p) +
          (((shellSet r r_sub (z i)).card : ℝ)⁻¹ *
            ∑ y₀ ∈ shellSetPlus r r_sub (z i), ((goodCone r r_sub C₂_A2 M_g z i y₀).card : ℝ)⁻¹ *
              ∑ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀, Step3Term i y₀ p) +
          (((shellSet r r_sub (z i)).card : ℝ)⁻¹ *
            ∑ y₀ ∈ shellSetPlus r r_sub (z i), ((goodCone r r_sub C₂_A2 M_g z i y₀).card : ℝ)⁻¹ *
              ∑ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀, Step4Term i y₀ p) := by
        intro i
        simp_rw [Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib, mul_add]
      calc S_rho
          ≤ ∑ i : Fin n, ((shellSet r r_sub (z i)).card : ℝ)⁻¹ *
              ∑ y₀ ∈ shellSetPlus r r_sub (z i), ((goodCone r r_sub C₂_A2 M_g z i y₀).card : ℝ)⁻¹ *
                ∑ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀,
                  (Step2Term i y₀ p + Step3Term i y₀ p + Step4Term i y₀ p) :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun y₀ hy₀ => havg_y i y₀ hy₀) (by positivity)
        _ = Tot2 + Tot3 + Tot4 := by
            simp_rw [hsum_add, Finset.sum_add_distrib]
            rfl
    -- Finite bounding cube `E_fin := closedCube 0 R_big` containing all Step-2 and Step-3 sites:
    let E_fin : Finset Site := closedCube 0 R_big
    have hE_Mg : ∀ w_e ∈ E_fin, ∀ (i : Fin n) (y₀ : Site), y₀ ∈ shellSetPlus r r_sub (z i) →
        supDist w_e y₀ ≤ M_g := by
      intro w_e hw_e i y₀ hy₀
      have hw_d : supNorm w_e ≤ R_big := by
        have := (mem_closedCube_iff_supDist 0 w_e R_big).mp hw_e
        unfold supDist at this; simpa using this
      have hzi_le : supNorm (z i) ≤ patchSupportRadius r z := by
        unfold patchSupportRadius
        have hz := Finset.le_sup (f := fun k : Fin n => supNorm (z k)) (Finset.mem_univ i)
        omega
      have hy₀_d := (mem_closedCube_iff_supDist (z i) y₀ _).mp (Finset.mem_sdiff.mp hy₀).1
      have ht1 := supDist_triangle w_e 0 y₀
      have ht2 := supDist_triangle 0 (z i) y₀
      have hd1 : supDist w_e 0 = supNorm w_e := by unfold supDist; simp
      have hd2 : supDist 0 (z i) = supNorm (z i) := by rw [supDist_symm]; unfold supDist; simp
      rw [supDist_symm (z i) y₀] at ht2
      dsimp [M_g, R_big] at hw_d ⊢; omega
    -- BOUND `Tot2 ≤ C₁_B12 * H₀^(-3) * n + C₂_B12 * H₀^(3 ε) * (u₀ / δ') * n`:
    have hTot2_le : Tot2 ≤ C₁_B12 * H₀ ^ (-(3 : ℝ)) * (n : ℝ) +
        C₂_B12 * H₀ ^ (3 * ε) * (u₀ / δ') * (n : ℝ) := by
      -- Split `Tot2 = Tot2_edge + Tot2_err`:
      let Tot2_edge : ℝ :=
        (C_A2 * criticalA r_sub / (c_U ^ 2 * criticalA r * bondNorm (r_sub : ℝ))) *
          ∑ i : Fin n, ((shellSet r r_sub (z i)).card : ℝ)⁻¹ *
            ∑ y₀ ∈ shellSetPlus r r_sub (z i), ((goodCone r r_sub C₂_A2 M_g z i y₀).card : ℝ)⁻¹ *
              ∑ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀,
                ∑ k ∈ Finset.range k_star,
                  ((closedCube (rayPt (z i) y₀ M_g p (stepSchedule H₀ ε r_sub D_0 k))
                    (stepB H₀ ε r_sub D_0 k)).card : ℝ)⁻¹ *
                    ∑ z₀ ∈ closedCube (rayPt (z i) y₀ M_g p (stepSchedule H₀ ε r_sub D_0 k))
                      (stepB H₀ ε r_sub D_0 k), tiltEdgeDelta β' u r z π (z₀, 0)
      let Tot2_err : ℝ :=
        (criticalA r_sub / (c_U ^ 2 * criticalA r)) *
          ∑ i : Fin n, ((shellSet r r_sub (z i)).card : ℝ)⁻¹ *
            ∑ y₀ ∈ shellSetPlus r r_sub (z i), ((goodCone r r_sub C₂_A2 M_g z i y₀).card : ℝ)⁻¹ *
              ∑ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀,
                ∑ k ∈ Finset.range k_star, (stepH H₀ ε r_sub D_0 k) ^ (-(5 : ℝ))
      have hTot2_eq : Tot2 = Tot2_edge + Tot2_err := by
        dsimp only [Tot2, Tot2_edge, Tot2_err, Step2Term]
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y₀ _ =>
          Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun k _ => by simp only [← Finset.mul_sum]; ring
      rw [hTot2_eq]
      -- Bound `Tot2_err ≤ C₁_B12 * H₀^(-3) * n`:
      have hTot2_err_le : Tot2_err ≤ C₁_B12 * H₀ ^ (-(3 : ℝ)) * (n : ℝ) := by
        have herr_k : (∑ k ∈ Finset.range k_star, (stepH H₀ ε r_sub D_0 k) ^ (-(5 : ℝ))) ≤
            672 * H₀ ^ (-(3 : ℝ)) :=
          step2_error_sum_le hH₀2 hε0 hε1 hr_sub1 (by dsimp [D_0]; omega) fun k hk => hb_k_ge2 k hk.le
        have hper_i : ∀ i : Fin n,
            ((shellSet r r_sub (z i)).card : ℝ)⁻¹ *
              ∑ y₀ ∈ shellSetPlus r r_sub (z i), ((goodCone r r_sub C₂_A2 M_g z i y₀).card : ℝ)⁻¹ *
                ∑ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀,
                  ∑ k ∈ Finset.range k_star, (stepH H₀ ε r_sub D_0 k) ^ (-(5 : ℝ)) ≤
            (10 * (K_sh : ℝ) + 23) ^ 3 * (672 * H₀ ^ (-(3 : ℝ))) := by
          intro i
          have hsh_rat := (shellSetPlus_div_shellSet_le hr_sub1 hr_le_K (z i)).2
          have hper_y : ∀ y₀ ∈ shellSetPlus r r_sub (z i),
              ((goodCone r r_sub C₂_A2 M_g z i y₀).card : ℝ)⁻¹ *
                ∑ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀,
                  ∑ k ∈ Finset.range k_star, (stepH H₀ ε r_sub D_0 k) ^ (-(5 : ℝ)) ≤
              672 * H₀ ^ (-(3 : ℝ)) := by
            intro y₀ hy₀
            have hG_pos : (0 : ℝ) < ((goodCone r r_sub C₂_A2 M_g z i y₀).card : ℝ) := by
              linarith [hgood_half i y₀ hy₀]
            rw [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hG_pos.ne']
            exact herr_k
          calc _ ≤ ((shellSet r r_sub (z i)).card : ℝ)⁻¹ *
                ∑ _y₀ ∈ shellSetPlus r r_sub (z i), (672 * H₀ ^ (-(3 : ℝ))) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper_y) (by positivity)
            _ = (((shellSetPlus r r_sub (z i)).card : ℝ) / ((shellSet r r_sub (z i)).card : ℝ)) *
                  (672 * H₀ ^ (-(3 : ℝ))) := by
                rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_eq_div]
            _ ≤ (10 * (K_sh : ℝ) + 23) ^ 3 * (672 * H₀ ^ (-(3 : ℝ))) :=
                mul_le_mul_of_nonneg_right hsh_rat (by positivity)
        have hAr_rat : criticalA r_sub / (c_U ^ 2 * criticalA r) ≤ K_A / c_U ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          calc criticalA r_sub * c_U ^ 2 ≤ (K_A * criticalA r) * c_U ^ 2 :=
                mul_le_mul_of_nonneg_right hA_rsub_le (by positivity)
            _ = K_A * (c_U ^ 2 * criticalA r) := by ring
        calc Tot2_err
            ≤ (K_A / c_U ^ 2) * ∑ _i : Fin n, ((10 * (K_sh : ℝ) + 23) ^ 3 * (672 * H₀ ^ (-(3 : ℝ)))) :=
              mul_le_mul hAr_rat (Finset.sum_le_sum fun i _ => hper_i i)
                (Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity)
                  (Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity)
                    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
                      Real.rpow_nonneg (lt_of_lt_of_le hH₀_pos (stepH_ge_H₀ _ _ _ _ _)).le _)))
                (by positivity)
          _ = C₁_B12 * H₀ ^ (-(3 : ℝ)) * (n : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              dsimp [C₁_B12]; ring
      -- Bound `Tot2_edge ≤ C₂_B12 * H₀^(3 ε) * (u₀ / δ') * n` via `step2_total_weight_le`:
      have hTot2_edge_le : Tot2_edge ≤ C₂_B12 * H₀ ^ (3 * ε) * (u₀ / δ') * (n : ℝ) := by
        -- Swap inner sum over `z₀ ∈ closedCube x_k b_k` to `w_e ∈ E_fin`:
        have hsub_E : ∀ (i : Fin n) (y₀ : Site), y₀ ∈ shellSetPlus r r_sub (z i) →
            ∀ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀, ∀ k < k_star,
            closedCube (rayPt (z i) y₀ M_g p (stepSchedule H₀ ε r_sub D_0 k))
              (stepB H₀ ε r_sub D_0 k) ⊆ E_fin := by
          intro i y₀ hy₀ p hp k hk z₀ hz₀
          have hp_g := (Finset.mem_filter.mp hp).1
          have hz₀_d := (mem_closedCube_iff_supDist _ z₀ _).mp hz₀
          have hbk_le := stepB_le_rsub hH₀1 hε0.le r_sub D_0 k
          have htk_le : stepSchedule H₀ ε r_sub D_0 k ≤ T_start :=
            stepSchedule_mono H₀ ε r_sub D_0 hk.le
          have hx_d := supDist_rayPt_center (z i) y₀ hMg1 hp_g (stepSchedule H₀ ε r_sub D_0 k)
          have hy₀_d := (mem_closedCube_iff_supDist (z i) y₀ _).mp (Finset.mem_sdiff.mp hy₀).1
          have hzi_le : supNorm (z i) ≤ patchSupportRadius r z := by
            unfold patchSupportRadius
            have hz := Finset.le_sup (f := fun k : Fin n => supNorm (z k)) (Finset.mem_univ i)
            omega
          have ht1 := supDist_triangle z₀ (rayPt (z i) y₀ M_g p (stepSchedule H₀ ε r_sub D_0 k)) (z i)
          have ht2 := supDist_triangle z₀ (z i) 0
          have hd0 : supDist (z i) 0 = supNorm (z i) := by unfold supDist; simp
          rw [mem_closedCube_iff_supDist]; dsimp [R_big, D_0]; omega
        have hswap :
            (∑ i : Fin n, ((shellSet r r_sub (z i)).card : ℝ)⁻¹ *
              ∑ y₀ ∈ shellSetPlus r r_sub (z i), ((goodCone r r_sub C₂_A2 M_g z i y₀).card : ℝ)⁻¹ *
                ∑ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀,
                  ∑ k ∈ Finset.range k_star,
                    ((closedCube (rayPt (z i) y₀ M_g p (stepSchedule H₀ ε r_sub D_0 k))
                      (stepB H₀ ε r_sub D_0 k)).card : ℝ)⁻¹ *
                      ∑ z₀ ∈ closedCube (rayPt (z i) y₀ M_g p (stepSchedule H₀ ε r_sub D_0 k))
                        (stepB H₀ ε r_sub D_0 k), tiltEdgeDelta β' u r z π (z₀, 0)) =
            ∑ w_e ∈ E_fin,
              (∑ i : Fin n, ((shellSet r r_sub (z i)).card : ℝ)⁻¹ *
                ∑ y₀ ∈ shellSetPlus r r_sub (z i), ((goodCone r r_sub C₂_A2 M_g z i y₀).card : ℝ)⁻¹ *
                  ∑ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀,
                    ∑ k ∈ Finset.range k_star,
                      if w_e ∈ closedCube (rayPt (z i) y₀ M_g p (stepSchedule H₀ ε r_sub D_0 k))
                          (stepB H₀ ε r_sub D_0 k)
                      then ((closedCube (rayPt (z i) y₀ M_g p (stepSchedule H₀ ε r_sub D_0 k))
                          (stepB H₀ ε r_sub D_0 k)).card : ℝ)⁻¹
                      else 0) * tiltEdgeDelta β' u r z π (w_e, 0) := by
          have hinner_eq : ∀ (i : Fin n) (y₀ : Site), y₀ ∈ shellSetPlus r r_sub (z i) →
              ∀ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀, ∀ k ∈ Finset.range k_star,
              (((closedCube (rayPt (z i) y₀ M_g p (stepSchedule H₀ ε r_sub D_0 k))
                  (stepB H₀ ε r_sub D_0 k)).card : ℝ)⁻¹ *
                ∑ z₀ ∈ closedCube (rayPt (z i) y₀ M_g p (stepSchedule H₀ ε r_sub D_0 k))
                  (stepB H₀ ε r_sub D_0 k), tiltEdgeDelta β' u r z π (z₀, 0)) =
              ∑ w_e ∈ E_fin,
                (if w_e ∈ closedCube (rayPt (z i) y₀ M_g p (stepSchedule H₀ ε r_sub D_0 k))
                    (stepB H₀ ε r_sub D_0 k)
                 then ((closedCube (rayPt (z i) y₀ M_g p (stepSchedule H₀ ε r_sub D_0 k))
                    (stepB H₀ ε r_sub D_0 k)).card : ℝ)⁻¹
                 else 0) * tiltEdgeDelta β' u r z π (w_e, 0) := by
            intro i y₀ hy₀ p hp k hk
            rw [Finset.mul_sum, ← Finset.sum_subset (hsub_E i y₀ hy₀ p hp k (Finset.mem_range.mp hk))]
            · exact Finset.sum_congr rfl fun w_e hw_e => by simp [hw_e]
            · intro w_e _ hw_e; simp [hw_e]
          calc _ = ∑ i : Fin n, ((shellSet r r_sub (z i)).card : ℝ)⁻¹ *
                ∑ y₀ ∈ shellSetPlus r r_sub (z i), ((goodCone r r_sub C₂_A2 M_g z i y₀).card : ℝ)⁻¹ *
                  ∑ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀,
                    ∑ k ∈ Finset.range k_star, ∑ w_e ∈ E_fin,
                      (if w_e ∈ closedCube (rayPt (z i) y₀ M_g p (stepSchedule H₀ ε r_sub D_0 k))
                          (stepB H₀ ε r_sub D_0 k)
                       then ((closedCube (rayPt (z i) y₀ M_g p (stepSchedule H₀ ε r_sub D_0 k))
                          (stepB H₀ ε r_sub D_0 k)).card : ℝ)⁻¹
                       else 0) * tiltEdgeDelta β' u r z π (w_e, 0) := by
                refine Finset.sum_congr rfl fun i _ => congrArg _ (Finset.sum_congr rfl fun y₀ hy₀ =>
                  congrArg _ (Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun k hk =>
                    hinner_eq i y₀ hy₀ p hp k hk))
            _ = _ := by
                simp_rw [Finset.mul_sum, Finset.sum_mul]
                have hpull4 : ∀ (i : Fin n) (y₀ : Site) (p : ℤ × ℤ),
                    (∑ k ∈ Finset.range k_star, ∑ w_e ∈ E_fin,
                      (((shellSet r r_sub (z i)).card : ℝ)⁻¹ *
                        (((goodCone r r_sub C₂_A2 M_g z i y₀).card : ℝ)⁻¹ *
                          ((if w_e ∈ closedCube (rayPt (z i) y₀ M_g p (stepSchedule H₀ ε r_sub D_0 k))
                              (stepB H₀ ε r_sub D_0 k)
                            then ((closedCube (rayPt (z i) y₀ M_g p (stepSchedule H₀ ε r_sub D_0 k))
                              (stepB H₀ ε r_sub D_0 k)).card : ℝ)⁻¹
                            else 0) * tiltEdgeDelta β' u r z π (w_e, 0))))) =
                    ∑ w_e ∈ E_fin, ∑ k ∈ Finset.range k_star,
                      (((shellSet r r_sub (z i)).card : ℝ)⁻¹ *
                        (((goodCone r r_sub C₂_A2 M_g z i y₀).card : ℝ)⁻¹ *
                          ((if w_e ∈ closedCube (rayPt (z i) y₀ M_g p (stepSchedule H₀ ε r_sub D_0 k))
                              (stepB H₀ ε r_sub D_0 k)
                            then ((closedCube (rayPt (z i) y₀ M_g p (stepSchedule H₀ ε r_sub D_0 k))
                              (stepB H₀ ε r_sub D_0 k)).card : ℝ)⁻¹
                            else 0) * tiltEdgeDelta β' u r z π (w_e, 0)))) :=
                  fun _ _ _ => Finset.sum_comm
                simp_rw [hpull4]
                have hpull3 : ∀ (i : Fin n) (y₀ : Site),
                    (∑ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀, ∑ w_e ∈ E_fin,
                      ∑ k ∈ Finset.range k_star,
                        (((shellSet r r_sub (z i)).card : ℝ)⁻¹ *
                          (((goodCone r r_sub C₂_A2 M_g z i y₀).card : ℝ)⁻¹ *
                            ((if w_e ∈ closedCube (rayPt (z i) y₀ M_g p (stepSchedule H₀ ε r_sub D_0 k))
                                (stepB H₀ ε r_sub D_0 k)
                              then ((closedCube (rayPt (z i) y₀ M_g p (stepSchedule H₀ ε r_sub D_0 k))
                                (stepB H₀ ε r_sub D_0 k)).card : ℝ)⁻¹
                              else 0) * tiltEdgeDelta β' u r z π (w_e, 0))))) =
                    ∑ w_e ∈ E_fin, ∑ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀, ∑ k ∈ Finset.range k_star,
                      (((shellSet r r_sub (z i)).card : ℝ)⁻¹ *
                        (((goodCone r r_sub C₂_A2 M_g z i y₀).card : ℝ)⁻¹ *
                          ((if w_e ∈ closedCube (rayPt (z i) y₀ M_g p (stepSchedule H₀ ε r_sub D_0 k))
                              (stepB H₀ ε r_sub D_0 k)
                            then ((closedCube (rayPt (z i) y₀ M_g p (stepSchedule H₀ ε r_sub D_0 k))
                              (stepB H₀ ε r_sub D_0 k)).card : ℝ)⁻¹
                            else 0) * tiltEdgeDelta β' u r z π (w_e, 0)))) :=
                  fun _ _ => Finset.sum_comm
                simp_rw [hpull3]
                have hpull2 : ∀ (i : Fin n),
                    (∑ y₀ ∈ shellSetPlus r r_sub (z i), ∑ w_e ∈ E_fin,
                      ∑ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀, ∑ k ∈ Finset.range k_star,
                        (((shellSet r r_sub (z i)).card : ℝ)⁻¹ *
                          (((goodCone r r_sub C₂_A2 M_g z i y₀).card : ℝ)⁻¹ *
                            ((if w_e ∈ closedCube (rayPt (z i) y₀ M_g p (stepSchedule H₀ ε r_sub D_0 k))
                                (stepB H₀ ε r_sub D_0 k)
                              then ((closedCube (rayPt (z i) y₀ M_g p (stepSchedule H₀ ε r_sub D_0 k))
                                (stepB H₀ ε r_sub D_0 k)).card : ℝ)⁻¹
                              else 0) * tiltEdgeDelta β' u r z π (w_e, 0))))) =
                    ∑ w_e ∈ E_fin, ∑ y₀ ∈ shellSetPlus r r_sub (z i),
                      ∑ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀, ∑ k ∈ Finset.range k_star,
                        (((shellSet r r_sub (z i)).card : ℝ)⁻¹ *
                          (((goodCone r r_sub C₂_A2 M_g z i y₀).card : ℝ)⁻¹ *
                            ((if w_e ∈ closedCube (rayPt (z i) y₀ M_g p (stepSchedule H₀ ε r_sub D_0 k))
                                (stepB H₀ ε r_sub D_0 k)
                              then ((closedCube (rayPt (z i) y₀ M_g p (stepSchedule H₀ ε r_sub D_0 k))
                                (stepB H₀ ε r_sub D_0 k)).card : ℝ)⁻¹
                              else 0) * tiltEdgeDelta β' u r z π (w_e, 0)))) :=
                  fun _ => Finset.sum_comm
                simp_rw [hpull2]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun w_e _ => Finset.sum_congr rfl fun i _ =>
                  Finset.sum_congr rfl fun y₀ _ => Finset.sum_congr rfl fun p _ =>
                    Finset.sum_congr rfl fun k _ => by ring
        have hB_ge_far : ∀ w_e ∈ E_fin, ∀ (i : Fin n) (y₀ : Site), y₀ ∈ shellSetPlus r r_sub (z i) →
            ∀ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀, ∀ k < k_star,
            w_e ∈ closedCube (rayPt (z i) y₀ M_g p (stepSchedule H₀ ε r_sub D_0 k))
              (stepB H₀ ε r_sub D_0 k) →
            2 ≤ (1 / 10 : ℝ) * (r_sub : ℝ) *
              (max H₀ ((supDist w_e (z i) : ℝ) / (r_sub : ℝ))) ^ (-ε) := by
          intro w_e _ i y₀ hy₀ p hp k hk hmem
          have hp_g := (Finset.mem_filter.mp hp).1
          have hx_d := supDist_rayPt_center (z i) y₀ hMg1 hp_g (stepSchedule H₀ ε r_sub D_0 k)
          have hwx := (mem_closedCube_iff_supDist _ w_e _).mp hmem
          have hy₀_d := (mem_closedCube_iff_supDist (z i) y₀ _).mp (Finset.mem_sdiff.mp hy₀).1
          have hbk_le := stepB_le_rsub hH₀1 hε0.le r_sub D_0 k
          have htk_lt := hk_lt_tgt k hk
          have htri := supDist_triangle w_e (rayPt (z i) y₀ M_g p (stepSchedule H₀ ε r_sub D_0 k)) (z i)
          have hDi_le : (supDist w_e (z i) : ℝ) ≤ (r_sub : ℝ) ^ ε₁ * (r_sub : ℝ) := by
            have hD0_le : (D_0 : ℝ) ≤ (5 * (K_sh : ℝ) + 11) * (r_sub : ℝ) := by
              have : D_0 ≤ (5 * K_sh + 11) * r_sub := by
                have h5 : 5 * r ≤ 5 * K_sh * r_sub := by nlinarith only [hr_le_K]
                dsimp [D_0]; rw [Nat.add_mul]; omega
              have hcast : (D_0 : ℝ) ≤ (((5 * K_sh + 11) * r_sub : ℕ) : ℝ) := by exact_mod_cast this
              push_cast at hcast; exact hcast
            have htk_R : (stepSchedule H₀ ε r_sub D_0 k : ℝ) < R₀ * (r_sub : ℝ) + 1 :=
              (by exact_mod_cast htk_lt : (stepSchedule H₀ ε r_sub D_0 k : ℝ) < (T_tgt : ℝ)).trans
                (Nat.ceil_lt_add_one (by positivity))
            have hnat : supDist w_e (z i) ≤ D_0 + stepSchedule H₀ ε r_sub D_0 k + r_sub := by
              have hyD : supDist y₀ (z i) ≤ D_0 := hy₀_d
              omega
            have hc : (supDist w_e (z i) : ℝ) ≤ (D_0 : ℝ) + (stepSchedule H₀ ε r_sub D_0 k : ℝ) + (r_sub : ℝ) := by
              exact_mod_cast hnat
            have h1_le_rsub : (1 : ℝ) ≤ (r_sub : ℝ) := by exact_mod_cast hr_sub1
            have hK_nn : (0 : ℝ) ≤ (K_sh : ℝ) := Nat.cast_nonneg _
            nlinarith only [hc, hD0_le, htk_R, h1_le_rsub, h2R₀_eq, hR₀_ge_K, hr_sub_pos, hK_nn]
          have hmax_le : max H₀ ((supDist w_e (z i) : ℝ) / (r_sub : ℝ)) ≤ (r_sub : ℝ) ^ ε₁ :=
            max_le (by linarith only [hR₀_ge_2H₀, h2R₀_eq, hH₀_pos]) ((div_le_iff₀ hr_sub_pos).mpr hDi_le)
          have hpow : ((r_sub : ℝ) ^ ε₁) ^ (-ε) ≤ (max H₀ ((supDist w_e (z i) : ℝ) / (r_sub : ℝ))) ^ (-ε) :=
            Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hH₀_pos (le_max_left _ _)) hmax_le (by linarith only [hε0])
          have hmul := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ (1 / 10 : ℝ) * (r_sub : ℝ))
          linarith only [hmul, hr_sub_b]
        set W_s2_const : ℝ :=
          10 ^ 13 * ((K_sh : ℝ) + 1) ^ 6 * (1 + C₄ * (2 : ℝ) ^ a * (1 - (2 : ℝ) ^ (a + ε - 2))⁻¹)
        have h1m_ae_pos : 0 < 1 - (2 : ℝ) ^ (a + ε - 2) := by
          have h1 : (2 : ℝ) ^ (a + ε - 2) < (2 : ℝ) ^ (0 : ℝ) :=
            Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith only [ha2, hε_a])
          rw [Real.rpow_zero] at h1; linarith only [h1]
        have hWs2_nn : 0 ≤ W_s2_const := by
          dsimp [W_s2_const]
          exact mul_nonneg (mul_nonneg (by positivity) (by positivity))
            (add_nonneg zero_le_one (mul_nonneg (mul_nonneg (by linarith only [hC₄]) (by positivity))
              (inv_nonneg.mpr h1m_ae_pos.le)))
        have hsum_s2 :
            (∑ i : Fin n, ((shellSet r r_sub (z i)).card : ℝ)⁻¹ *
              ∑ y₀ ∈ shellSetPlus r r_sub (z i), ((goodCone r r_sub C₂_A2 M_g z i y₀).card : ℝ)⁻¹ *
                ∑ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀,
                  ∑ k ∈ Finset.range k_star,
                    ((closedCube (rayPt (z i) y₀ M_g p (stepSchedule H₀ ε r_sub D_0 k))
                      (stepB H₀ ε r_sub D_0 k)).card : ℝ)⁻¹ *
                      ∑ z₀ ∈ closedCube (rayPt (z i) y₀ M_g p (stepSchedule H₀ ε r_sub D_0 k))
                        (stepB H₀ ε r_sub D_0 k), tiltEdgeDelta β' u r z π (z₀, 0)) ≤
            W_s2_const * H₀ ^ ε * (r_sub : ℝ) ^ (-(3 : ℝ)) *
              (C_resp * (u₀ / δ') * (n : ℝ) / (β - criticalCoupling)) := by
          rw [hswap]
          calc _ ≤ ∑ w_e ∈ E_fin,
                (W_s2_const * H₀ ^ ε * (r_sub : ℝ) ^ (-(3 : ℝ))) * tiltEdgeDelta β' u r z π (w_e, 0) :=
                Finset.sum_le_sum fun w_e hw_e => mul_le_mul_of_nonneg_right
                  (step2_total_weight_le hr1 hr_sub1 hK_sh hMg1 ha1 hε0 hε1 (by linarith only [ha2, hε_a])
                    (by linarith only [hC₄]) hH₀_100 hH_ge h20r_sub hr_le_K rfl w_e (hE_Mg w_e hw_e)
                    hadm.2.1 hadm.2.2.1 hgood_half (fun k hk => hb_k_ge2 k hk.le) (hB_ge_far w_e hw_e))
                  (hedge_nn (w_e, 0))
            _ = (W_s2_const * H₀ ^ ε * (r_sub : ℝ) ^ (-(3 : ℝ))) *
                  ∑ w_e ∈ E_fin, tiltEdgeDelta β' u r z π (w_e, 0) := (Finset.mul_sum _ _ _).symm
            _ ≤ (W_s2_const * H₀ ^ ε * (r_sub : ℝ) ^ (-(3 : ℝ))) *
                  ∑' e : Site × Fin 3, tiltEdgeDelta β' u r z π e :=
                mul_le_mul_of_nonneg_left (sum_edgeDelta_site_le_tsum hsum_edge hedge_nn E_fin 0)
                  (mul_nonneg (mul_nonneg hWs2_nn (Real.rpow_nonneg hH₀_pos.le _)) (Real.rpow_nonneg hr_sub_pos.le _))
            _ ≤ _ := mul_le_mul_of_nonneg_left htsum_edge
                  (mul_nonneg (mul_nonneg hWs2_nn (Real.rpow_nonneg hH₀_pos.le _)) (Real.rpow_nonneg hr_sub_pos.le _))
        have hHε_le : H₀ ^ ε ≤ H₀ ^ (3 * ε) :=
          Real.rpow_le_rpow_of_exponent_le hH₀1 (by linarith only [hε0])
        have hrsub_cancel : (r_sub : ℝ) ^ (-(3 : ℝ)) * (r_sub : ℝ) ^ 3 = 1 := by
          rw [← Real.rpow_natCast (r_sub : ℝ) 3, ← Real.rpow_add hr_sub_pos]; norm_num
        have hAr_rat : criticalA r_sub / criticalA r ≤ K_A := (div_le_iff₀ hAr_pos).mpr hA_rsub_le
        dsimp only [Tot2_edge]
        calc (C_A2 * criticalA r_sub / (c_U ^ 2 * criticalA r * bondNorm (r_sub : ℝ))) * _
            ≤ (C_A2 * criticalA r_sub / (c_U ^ 2 * criticalA r * bondNorm (r_sub : ℝ))) *
                (W_s2_const * H₀ ^ ε * (r_sub : ℝ) ^ (-(3 : ℝ)) *
                  (C_resp * (u₀ / δ') * (n : ℝ) * (β - criticalCoupling)⁻¹)) := by
              rw [← div_eq_mul_inv]
              exact mul_le_mul_of_nonneg_left hsum_s2 (by positivity)
          _ ≤ (C_A2 * criticalA r_sub / (c_U ^ 2 * criticalA r * bondNorm (r_sub : ℝ))) *
                (W_s2_const * H₀ ^ (3 * ε) * (r_sub : ℝ) ^ (-(3 : ℝ)) *
                  (C_resp * (u₀ / δ') * (n : ℝ) * (C_W_rsub * ((r_sub : ℝ) ^ 3 * bondNorm (r_sub : ℝ))))) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact mul_le_mul
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hHε_le hWs2_nn) (by positivity))
                (mul_le_mul_of_nonneg_left hW_t_rsub (by positivity))
                (by positivity)
                (mul_nonneg (mul_nonneg hWs2_nn (Real.rpow_nonneg hH₀_pos.le _)) (by positivity))
          _ = (C_A2 * (criticalA r_sub / criticalA r) / c_U ^ 2) * W_s2_const * C_W_rsub * C_resp *
                ((r_sub : ℝ) ^ (-(3 : ℝ)) * (r_sub : ℝ) ^ 3) * (bondNorm (r_sub : ℝ) / bondNorm (r_sub : ℝ)) *
                H₀ ^ (3 * ε) * (u₀ / δ') * (n : ℝ) := by
              field_simp [hc_U.ne', hAr_pos.ne', hbond_pos.ne']
          _ = (C_A2 * (criticalA r_sub / criticalA r) / c_U ^ 2) * W_s2_const * C_W_rsub * C_resp *
                H₀ ^ (3 * ε) * (u₀ / δ') * (n : ℝ) := by
              rw [hrsub_cancel, div_self hbond_pos.ne', mul_one, mul_one]
          _ ≤ C₂_B12 * H₀ ^ (3 * ε) * (u₀ / δ') * (n : ℝ) := by
              have hdiv_le : C_A2 * (criticalA r_sub / criticalA r) / c_U ^ 2 ≤ C_A2 * K_A / c_U ^ 2 :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hAr_rat hC_A2.le) (by positivity)
              dsimp only [C₂_B12]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                    hdiv_le hWs2_nn) hC_W_rsub.le) hC_resp.le) (by positivity)) (by positivity)) (Nat.cast_nonneg _)
      linarith only [hTot2_err_le, hTot2_edge_le]
    -- BOUND `Tot3 ≤ C₃_B12 * (u₀ / δ') * n` via `step3_total_weight_le` + `lem_B_12_step3_exponent_bound`:
    have hTot3_le : Tot3 ≤ C₃_B12 * (u₀ / δ') * (n : ℝ) := by
      -- Split `Tot3 = Tot3_main + Tot3_err`:
      let Tot3_main : ℝ :=
        (C_35 * criticalA r' * (r' : ℝ) ^ (E + η₀) / (c_U ^ 2 * criticalA r)) *
          ∑ i : Fin n, ((shellSet r r_sub (z i)).card : ℝ)⁻¹ *
            ∑ y₀ ∈ shellSetPlus r r_sub (z i), ((goodCone r r_sub C₂_A2 M_g z i y₀).card : ℝ)⁻¹ *
              ∑ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀,
                ((closedCube (rayPt (z i) y₀ M_g p T_start) b_star).card : ℝ)⁻¹ *
                ∑ v ∈ closedCube (rayPt (z i) y₀ M_g p T_start) b_star,
                  ∑ l ∈ Finset.range L_ray,
                    tiltEdgeDelta β' u r z π (shiftedRayPt (z i) y₀ M_g T_start s' p v l, 0)
      let Tot3_err : ℝ :=
        ((r' : ℝ) ^ (-(20 : ℝ)) / (c_U ^ 2 * criticalA r)) *
          ∑ i : Fin n, ((shellSet r r_sub (z i)).card : ℝ)⁻¹ *
            ∑ y₀ ∈ shellSetPlus r r_sub (z i), ((goodCone r r_sub C₂_A2 M_g z i y₀).card : ℝ)⁻¹ *
              ∑ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀,
                ((closedCube (rayPt (z i) y₀ M_g p T_start) b_star).card : ℝ)⁻¹ *
                ∑ v ∈ closedCube (rayPt (z i) y₀ M_g p T_start) b_star,
                  ∑ l ∈ Finset.range L_ray,
                    ∑ w ∈ closedCube (shiftedRayPt (z i) y₀ M_g T_start s' p v l) r',
                      ∑ d : Fin 3, tiltEdgeDelta β' u r z π (w, d)
      have hTot3_eq : Tot3 = Tot3_main + Tot3_err := by
        dsimp only [Tot3, Tot3_main, Tot3_err, Step3Term]
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y₀ _ =>
          Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun v _ =>
            Finset.sum_congr rfl fun l _ => by simp only [← Finset.mul_sum]; ring
      rw [hTot3_eq]
      have hsh_in_E : ∀ (i : Fin n) (y₀ : Site), y₀ ∈ shellSetPlus r r_sub (z i) →
          ∀ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀,
          ∀ v ∈ closedCube (rayPt (z i) y₀ M_g p T_start) b_star,
          ∀ l < L_ray,
          closedCube (shiftedRayPt (z i) y₀ M_g T_start s' p v l) r' ⊆ E_fin := by
        intro i y₀ hy₀ p hp v hv l hl w hw
        have hp_g := (Finset.mem_filter.mp hp).1
        have hw_d := (mem_closedCube_iff_supDist _ w r').mp hw
        have hv_d := (mem_closedCube_iff_supDist _ v b_star).mp hv
        have hsh_d : supDist (shiftedRayPt (z i) y₀ M_g T_start s' p v l)
            (rayPt (z i) y₀ M_g p (T_start + s' * l)) ≤ b_star := by
          have hsub : shiftedRayPt (z i) y₀ M_g T_start s' p v l -
              rayPt (z i) y₀ M_g p (T_start + s' * l) = v - rayPt (z i) y₀ M_g p T_start := by
            unfold shiftedRayPt; abel
          change supNorm (shiftedRayPt (z i) y₀ M_g T_start s' p v l -
              rayPt (z i) y₀ M_g p (T_start + s' * l)) ≤ b_star
          rw [hsub]; exact hv_d
        have hx_d := supDist_rayPt_center (z i) y₀ hMg1 hp_g (T_start + s' * l)
        have hy₀_d := (mem_closedCube_iff_supDist (z i) y₀ _).mp (Finset.mem_sdiff.mp hy₀).1
        have hzi_le : supNorm (z i) ≤ patchSupportRadius r z := by
          unfold patchSupportRadius
          have hz := Finset.le_sup (f := fun k : Fin n => supNorm (z k)) (Finset.mem_univ i)
          omega
        have hsl : s' * l ≤ s' * L_ray := Nat.mul_le_mul_left s' hl.le
        have ht1 := supDist_triangle w (shiftedRayPt (z i) y₀ M_g T_start s' p v l)
          (rayPt (z i) y₀ M_g p (T_start + s' * l))
        have ht2 := supDist_triangle w (rayPt (z i) y₀ M_g p (T_start + s' * l)) (z i)
        have ht3 := supDist_triangle w (z i) 0
        have hd0 : supDist (z i) 0 = supNorm (z i) := by unfold supDist; simp
        rw [mem_closedCube_iff_supDist]; dsimp [R_big, D_0]; omega
      have hT_ge_R₀ : R₀ * (r_sub : ℝ) ≤ (T_start : ℝ) := hT_tgt_ge.trans (by exact_mod_cast hT_start_ge)
      have hT_ge_D : 4 * (5 * r + 11 * r_sub) ≤ T_start := by
        have h1 : ((4 * (5 * r + 11 * r_sub) : ℕ) : ℝ) ≤ R₀ * (r_sub : ℝ) := by
          have hr_K : (r : ℝ) ≤ (K_sh : ℝ) * (r_sub : ℝ) := by exact_mod_cast hr_le_K
          push_cast; nlinarith only [hr_K, hR₀_ge_K, hr_sub_pos]
        exact_mod_cast (h1.trans hT_ge_R₀)
      -- Swap and bound `Tot3_main` using `(step3_total_weight_le ...).1` + `lem_B_12_step3_exponent_bound`:
      have hTot3_main_le : Tot3_main ≤
          (C_35 * K_A / c_U ^ 2) * (10 ^ 5 * (10 * (K_sh : ℝ) + 23) ^ 3 * (2 * (K_sh : ℝ)) ^ (2 - a) *
            (C₄ * (2 : ℝ) ^ a * (1 - (2 : ℝ) ^ (a - 2))⁻¹)) *
            (4 * C_A * C_d_rsub * C_W_rsub * C_resp * 40 * (2 : ℝ) ^ (3 - a)) * (u₀ / δ') * (n : ℝ) := by
        -- Rewrite each `tiltEdgeDelta (x, 0)` as `∑ w_e ∈ E_fin, (if x = w_e then 1 else 0) * tiltEdgeDelta (w_e, 0)`:
        have hswap3m :
            (∑ i : Fin n, ((shellSet r r_sub (z i)).card : ℝ)⁻¹ *
              ∑ y₀ ∈ shellSetPlus r r_sub (z i), ((goodCone r r_sub C₂_A2 M_g z i y₀).card : ℝ)⁻¹ *
                ∑ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀,
                  ((closedCube (rayPt (z i) y₀ M_g p T_start) b_star).card : ℝ)⁻¹ *
                  ∑ v ∈ closedCube (rayPt (z i) y₀ M_g p T_start) b_star,
                    ∑ l ∈ Finset.range L_ray,
                      tiltEdgeDelta β' u r z π (shiftedRayPt (z i) y₀ M_g T_start s' p v l, 0)) =
            ∑ w_e ∈ E_fin,
              (∑ i : Fin n, ((shellSet r r_sub (z i)).card : ℝ)⁻¹ *
                ∑ y₀ ∈ shellSetPlus r r_sub (z i), ((goodCone r r_sub C₂_A2 M_g z i y₀).card : ℝ)⁻¹ *
                  ∑ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀,
                    ((closedCube (rayPt (z i) y₀ M_g p T_start) b_star).card : ℝ)⁻¹ *
                    ∑ v ∈ closedCube (rayPt (z i) y₀ M_g p T_start) b_star,
                      ∑ l ∈ Finset.range L_ray,
                        if shiftedRayPt (z i) y₀ M_g T_start s' p v l = w_e then (1 : ℝ) else 0) *
                tiltEdgeDelta β' u r z π (w_e, 0) := by
          have hpt : ∀ (i : Fin n) (y₀ : Site), y₀ ∈ shellSetPlus r r_sub (z i) →
              ∀ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀,
              ∀ v ∈ closedCube (rayPt (z i) y₀ M_g p T_start) b_star,
              ∀ l ∈ Finset.range L_ray,
              tiltEdgeDelta β' u r z π (shiftedRayPt (z i) y₀ M_g T_start s' p v l, 0) =
              ∑ w_e ∈ E_fin,
                (if shiftedRayPt (z i) y₀ M_g T_start s' p v l = w_e then (1 : ℝ) else 0) *
                  tiltEdgeDelta β' u r z π (w_e, 0) := by
            intro i y₀ hy₀ p hp v hv l hl
            have hmem : shiftedRayPt (z i) y₀ M_g T_start s' p v l ∈ E_fin :=
              hsh_in_E i y₀ hy₀ p hp v hv l (Finset.mem_range.mp hl) (mem_closedCube_self _ _)
            rw [Finset.sum_eq_single (shiftedRayPt (z i) y₀ M_g T_start s' p v l)]
            · simp
            · intro w_e _ hne; simp [Ne.symm hne]
            · intro hnot; exact absurd hmem hnot
          calc _ = ∑ i : Fin n, ((shellSet r r_sub (z i)).card : ℝ)⁻¹ *
                ∑ y₀ ∈ shellSetPlus r r_sub (z i), ((goodCone r r_sub C₂_A2 M_g z i y₀).card : ℝ)⁻¹ *
                  ∑ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀,
                    ((closedCube (rayPt (z i) y₀ M_g p T_start) b_star).card : ℝ)⁻¹ *
                    ∑ v ∈ closedCube (rayPt (z i) y₀ M_g p T_start) b_star,
                      ∑ l ∈ Finset.range L_ray, ∑ w_e ∈ E_fin,
                        (if shiftedRayPt (z i) y₀ M_g T_start s' p v l = w_e then (1 : ℝ) else 0) *
                          tiltEdgeDelta β' u r z π (w_e, 0) := by
                refine Finset.sum_congr rfl fun i _ => congrArg _ (Finset.sum_congr rfl fun y₀ hy₀ =>
                  congrArg _ (Finset.sum_congr rfl fun p hp => congrArg _ (Finset.sum_congr rfl fun v hv =>
                    Finset.sum_congr rfl fun l hl => hpt i y₀ hy₀ p hp v hv l hl)))
            _ = _ := by
                simp_rw [Finset.mul_sum, Finset.sum_mul]
                have move_site {α : Type} (S : Finset α) (f : α → Site → ℝ) :
                    (∑ a ∈ S, ∑ w ∈ E_fin, f a w) = ∑ w ∈ E_fin, ∑ a ∈ S, f a w :=
                  Finset.sum_comm
                simp only [move_site, mul_assoc]
        set W_s3m : ℝ := 10 ^ 5 * (10 * (K_sh : ℝ) + 23) ^ 3 * (2 * (K_sh : ℝ)) ^ (2 - a) *
          (C₄ * (2 : ℝ) ^ a * (1 - (2 : ℝ) ^ (a - 2))⁻¹)
        have h1m_a_pos : 0 < 1 - (2 : ℝ) ^ (a - 2) := by
          have h1 : (2 : ℝ) ^ (a - 2) < (2 : ℝ) ^ (0 : ℝ) :=
            Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith only [ha2])
          rw [Real.rpow_zero] at h1; linarith only [h1]
        have hWs3m_nn : 0 ≤ W_s3m := by
          dsimp [W_s3m]
          exact mul_nonneg (mul_nonneg (by positivity) (by positivity))
            (mul_nonneg (mul_nonneg (by linarith only [hC₄]) (by positivity)) (inv_nonneg.mpr h1m_a_pos.le))
        have hsum3m :
            (∑ i : Fin n, ((shellSet r r_sub (z i)).card : ℝ)⁻¹ *
              ∑ y₀ ∈ shellSetPlus r r_sub (z i), ((goodCone r r_sub C₂_A2 M_g z i y₀).card : ℝ)⁻¹ *
                ∑ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀,
                  ((closedCube (rayPt (z i) y₀ M_g p T_start) b_star).card : ℝ)⁻¹ *
                  ∑ v ∈ closedCube (rayPt (z i) y₀ M_g p T_start) b_star,
                    ∑ l ∈ Finset.range L_ray,
                      tiltEdgeDelta β' u r z π (shiftedRayPt (z i) y₀ M_g T_start s' p v l, 0)) ≤
            W_s3m * (r_sub : ℝ) ^ (-(2 : ℝ)) * R₀ ^ (a - 2) * ((s' : ℝ)⁻¹ + (b_star : ℝ)⁻¹) *
              (C_resp * (u₀ / δ') * (n : ℝ) / (β - criticalCoupling)) := by
          rw [hswap3m]
          have hcoef_nn : 0 ≤ W_s3m * (r_sub : ℝ) ^ (-(2 : ℝ)) * R₀ ^ (a - 2) * ((s' : ℝ)⁻¹ + (b_star : ℝ)⁻¹) :=
            mul_nonneg (mul_nonneg (mul_nonneg hWs3m_nn (Real.rpow_nonneg hr_sub_pos.le _))
              (Real.rpow_nonneg hR₀_pos.le _)) (add_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (inv_nonneg.mpr (Nat.cast_nonneg _)))
          calc _ ≤ ∑ w_e ∈ E_fin,
                (W_s3m * (r_sub : ℝ) ^ (-(2 : ℝ)) * R₀ ^ (a - 2) * ((s' : ℝ)⁻¹ + (b_star : ℝ)⁻¹)) *
                  tiltEdgeDelta β' u r z π (w_e, 0) :=
                Finset.sum_le_sum fun w_e hw_e => mul_le_mul_of_nonneg_right
                  (step3_total_weight_le hr1 hr_sub1 hK_sh hMg1 hs'1 hb_star1 hb_star_le_rsub hr'_le
                    ha1 ha2 (by linarith only [hC₄]) h20r_sub hr_le_K (by linarith only [hR₀_ge_K]) hT_ge_R₀ hT_ge_D
                    w_e (hE_Mg w_e hw_e) hadm.2.1 hgood_half).1
                  (hedge_nn (w_e, 0))
            _ = (W_s3m * (r_sub : ℝ) ^ (-(2 : ℝ)) * R₀ ^ (a - 2) * ((s' : ℝ)⁻¹ + (b_star : ℝ)⁻¹)) *
                  ∑ w_e ∈ E_fin, tiltEdgeDelta β' u r z π (w_e, 0) := (Finset.mul_sum _ _ _).symm
            _ ≤ (W_s3m * (r_sub : ℝ) ^ (-(2 : ℝ)) * R₀ ^ (a - 2) * ((s' : ℝ)⁻¹ + (b_star : ℝ)⁻¹)) *
                  ∑' e : Site × Fin 3, tiltEdgeDelta β' u r z π e :=
                mul_le_mul_of_nonneg_left (sum_edgeDelta_site_le_tsum hsum_edge hedge_nn E_fin 0) hcoef_nn
            _ ≤ _ := mul_le_mul_of_nonneg_left htsum_edge hcoef_nn
        -- Exponent combination via `lem_B_12_step3_exponent_bound`:
        have hr_sub_ge1 : (1 : ℝ) ≤ (r_sub : ℝ) := by exact_mod_cast hr_sub1
        have hr'_pos : (0 : ℝ) < (r' : ℝ) := Nat.cast_pos.mpr hr'1
        have hs'_pos : (0 : ℝ) < (s' : ℝ) := Nat.cast_pos.mpr hs'1
        have hb_star_pos : (0 : ℝ) < (b_star : ℝ) := Nat.cast_pos.mpr hb_star1
        have hAr'_rat : criticalA r' / criticalA r ≤ 4 * C_A * K_A * (r_sub : ℝ) ^ ((3 / 2 : ℝ) * γ_r) := by
          have h1 : criticalA r' / criticalA r_sub ≤ C_A * ((r_sub : ℝ) / (r' : ℝ)) ^ (3 / 2 : ℝ) :=
            hA_pow r' hr'1 hr'_le
          have hdiv : (r_sub : ℝ) / (r' : ℝ) ≤ 2 * (r_sub : ℝ) ^ γ_r := by
            rw [div_le_iff₀ hr'_pos]
            have hmul := mul_le_mul_of_nonneg_right hr'_lo (Real.rpow_pos_of_pos hr_sub_pos γ_r).le
            have hadd : (r_sub : ℝ) ^ (1 - γ_r) * (r_sub : ℝ) ^ γ_r = (r_sub : ℝ) := by
              rw [← Real.rpow_add hr_sub_pos]; norm_num
            have hle : (1 / 2 : ℝ) * (r_sub : ℝ) ≤ (r' : ℝ) * (r_sub : ℝ) ^ γ_r := by
              calc (1 / 2 : ℝ) * (r_sub : ℝ)
                  = (1 / 2 : ℝ) * ((r_sub : ℝ) ^ (1 - γ_r) * (r_sub : ℝ) ^ γ_r) := by rw [hadd]
                _ = (1 / 2 : ℝ) * (r_sub : ℝ) ^ (1 - γ_r) * (r_sub : ℝ) ^ γ_r := by ring
                _ ≤ (r' : ℝ) * (r_sub : ℝ) ^ γ_r := hmul
            linarith only [hle]
          have h2_32 : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 4 := by
            have hsq : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = 8 := by
              rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]; norm_num
            have hnn := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (3 / 2 : ℝ)
            nlinarith only [hsq, hnn]
          have hpow : ((r_sub : ℝ) / (r' : ℝ)) ^ (3 / 2 : ℝ) ≤ 4 * (r_sub : ℝ) ^ ((3 / 2 : ℝ) * γ_r) := by
            calc _ ≤ (2 * (r_sub : ℝ) ^ γ_r) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hdiv (by norm_num)
              _ = (2 : ℝ) ^ (3 / 2 : ℝ) * ((r_sub : ℝ) ^ γ_r) ^ (3 / 2 : ℝ) :=
                  Real.mul_rpow (by norm_num) (Real.rpow_nonneg hr_sub_pos.le _)
              _ = (2 : ℝ) ^ (3 / 2 : ℝ) * (r_sub : ℝ) ^ ((3 / 2 : ℝ) * γ_r) := by
                  rw [← Real.rpow_mul hr_sub_pos.le]; ring_nf
              _ ≤ 4 * (r_sub : ℝ) ^ ((3 / 2 : ℝ) * γ_r) :=
                  mul_le_mul_of_nonneg_right h2_32 (Real.rpow_nonneg hr_sub_pos.le _)
          have h2 : criticalA r' ≤ (4 * C_A * (r_sub : ℝ) ^ ((3 / 2 : ℝ) * γ_r)) * criticalA r_sub := by
            have h2a := (div_le_iff₀ hArs_pos).mp (h1.trans (mul_le_mul_of_nonneg_left hpow hC_A.le))
            linarith only [h2a]
          rw [div_le_iff₀ hAr_pos]
          calc criticalA r' ≤ (4 * C_A * (r_sub : ℝ) ^ ((3 / 2 : ℝ) * γ_r)) * criticalA r_sub := h2
            _ ≤ (4 * C_A * (r_sub : ℝ) ^ ((3 / 2 : ℝ) * γ_r)) * (K_A * criticalA r) :=
                mul_le_mul_of_nonneg_left hA_rsub_le (by positivity)
            _ = 4 * C_A * K_A * (r_sub : ℝ) ^ ((3 / 2 : ℝ) * γ_r) * criticalA r := by ring
        have hr'_E : (r' : ℝ) ^ (E + η₀) * bondNorm (r_sub : ℝ) ≤ C_d_rsub * (r_sub : ℝ) ^ (2 * η₀) := by
          have hr'_le_rsub : (r' : ℝ) ≤ (r_sub : ℝ) := by exact_mod_cast hr'_le
          have h1 : (r' : ℝ) ^ (E + η₀) ≤ (r_sub : ℝ) ^ (E + η₀) :=
            Real.rpow_le_rpow hr'_pos.le hr'_le_rsub (by linarith only [hE_gt, hη₀_pos])
          calc (r' : ℝ) ^ (E + η₀) * bondNorm (r_sub : ℝ)
              ≤ (r_sub : ℝ) ^ (E + η₀) * (C_d_rsub * (r_sub : ℝ) ^ (-E + η₀)) :=
                mul_le_mul h1 hbond_ub hbond_pos.le (Real.rpow_nonneg hr_sub_pos.le _)
            _ = C_d_rsub * ((r_sub : ℝ) ^ (E + η₀) * (r_sub : ℝ) ^ (-E + η₀)) := by ring
            _ = C_d_rsub * (r_sub : ℝ) ^ (2 * η₀) := by
                rw [← Real.rpow_add hr_sub_pos]; congr 2; ring
        have hinv_s'_b : (s' : ℝ)⁻¹ + (b_star : ℝ)⁻¹ ≤
            40 * (r_sub : ℝ) ^ (-(1 : ℝ)) * (R₀ ^ ε + (r_sub : ℝ) ^ (γ_r + 3 * η₀)) := by
          have hs'_inv : (s' : ℝ)⁻¹ ≤ 4 * (r_sub : ℝ) ^ (-(1 : ℝ)) * (r_sub : ℝ) ^ (γ_r + 3 * η₀) := by
            have h1 : (1 / 4 : ℝ) * (r_sub : ℝ) ^ (1 - γ_r - 3 * η₀) ≤ (s' : ℝ) := by
              have hhalf : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 - 3 * η₀) := by
                calc (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
                  _ ≤ (1 / 2 : ℝ) ^ (1 - 3 * η₀) :=
                      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith only [hη₀_pos])
              have hr'_pow : (1 / 2 : ℝ) * (r_sub : ℝ) ^ ((1 - γ_r) * (1 - 3 * η₀)) ≤
                  (r' : ℝ) ^ (1 - 3 * η₀) := by
                calc (1 / 2 : ℝ) * (r_sub : ℝ) ^ ((1 - γ_r) * (1 - 3 * η₀))
                    ≤ (1 / 2 : ℝ) ^ (1 - 3 * η₀) * ((r_sub : ℝ) ^ (1 - γ_r)) ^ (1 - 3 * η₀) := by
                      rw [← Real.rpow_mul hr_sub_pos.le]
                      exact mul_le_mul_of_nonneg_right hhalf (Real.rpow_nonneg hr_sub_pos.le _)
                  _ = ((1 / 2 : ℝ) * (r_sub : ℝ) ^ (1 - γ_r)) ^ (1 - 3 * η₀) :=
                      (Real.mul_rpow (by norm_num) (Real.rpow_nonneg hr_sub_pos.le _)).symm
                  _ ≤ (r' : ℝ) ^ (1 - 3 * η₀) :=
                      Real.rpow_le_rpow (by positivity) hr'_lo (by linarith only [hη₀_le, hγr_le])
              have hexp_ge : 1 - γ_r - 3 * η₀ ≤ (1 - γ_r) * (1 - 3 * η₀) := by
                have h3nn : 0 ≤ 3 * γ_r * η₀ := by positivity
                linarith only [h3nn]
              have hpow_mono : (r_sub : ℝ) ^ (1 - γ_r - 3 * η₀) ≤
                  (r_sub : ℝ) ^ ((1 - γ_r) * (1 - 3 * η₀)) :=
                Real.rpow_le_rpow_of_exponent_le hr_sub_ge1 hexp_ge
              have hmul_4 := mul_le_mul_of_nonneg_left
                (hpow_mono.trans (by linarith only [hr'_pow] : _ ≤ 2 * (r' : ℝ) ^ (1 - 3 * η₀)))
                (by norm_num : (0 : ℝ) ≤ 1 / 4)
              linarith only [hmul_4, hs'_lo]
            rw [inv_eq_one_div, div_le_iff₀ hs'_pos]
            have hadd : (r_sub : ℝ) ^ (-(1 : ℝ)) * (r_sub : ℝ) ^ (γ_r + 3 * η₀) *
                (r_sub : ℝ) ^ (1 - γ_r - 3 * η₀) = 1 := by
              rw [← Real.rpow_add hr_sub_pos, ← Real.rpow_add hr_sub_pos]
              have : -(1 : ℝ) + (γ_r + 3 * η₀) + (1 - γ_r - 3 * η₀) = 0 := by ring
              rw [this, Real.rpow_zero]
            calc (1 : ℝ) = 4 * (r_sub : ℝ) ^ (-(1 : ℝ)) * (r_sub : ℝ) ^ (γ_r + 3 * η₀) *
                  ((1 / 4 : ℝ) * (r_sub : ℝ) ^ (1 - γ_r - 3 * η₀)) := by
                  calc (1 : ℝ) = (r_sub : ℝ) ^ (-(1 : ℝ)) * (r_sub : ℝ) ^ (γ_r + 3 * η₀) *
                        (r_sub : ℝ) ^ (1 - γ_r - 3 * η₀) := hadd.symm
                    _ = _ := by ring
              _ ≤ 4 * (r_sub : ℝ) ^ (-(1 : ℝ)) * (r_sub : ℝ) ^ (γ_r + 3 * η₀) * (s' : ℝ) :=
                  mul_le_mul_of_nonneg_left h1 (by positivity)
          have hb_inv : (b_star : ℝ)⁻¹ ≤ 40 * (r_sub : ℝ) ^ (-(1 : ℝ)) * R₀ ^ ε := by
            have hfl := (Nat.lt_floor_add_one
              ((1 / 10 : ℝ) * (r_sub : ℝ) * (stepH H₀ ε r_sub D_0 k_star) ^ (-ε))).le
            have hhalf : (1 / 20 : ℝ) * (r_sub : ℝ) * (stepH H₀ ε r_sub D_0 k_star) ^ (-ε) ≤ (b_star : ℝ) := by
              dsimp only [b_star, stepB]; linarith only [hfl, hb_star_ge2]
            have hpow_le : (2 * R₀) ^ (-ε) ≤ (stepH H₀ ε r_sub D_0 k_star) ^ (-ε) :=
              Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hH₀_pos (stepH_ge_H₀ _ _ _ _ _))
                hH_star_ub (by linarith only [hε0])
            have h2p : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-ε) := by
              rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num]
              exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hε1])
            have hlb : (1 / 40 : ℝ) * (r_sub : ℝ) * R₀ ^ (-ε) ≤ (b_star : ℝ) := by
              have h1 : (1 / 2 : ℝ) * R₀ ^ (-ε) ≤ (2 * R₀) ^ (-ε) := by
                rw [Real.mul_rpow (by norm_num) hR₀_pos.le]
                exact mul_le_mul_of_nonneg_right h2p (Real.rpow_nonneg hR₀_pos.le _)
              have h2 := h1.trans hpow_le
              have hm := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (1 / 20 : ℝ) * (r_sub : ℝ))
              linarith only [hhalf, hm]
            rw [inv_eq_one_div, div_le_iff₀ hb_star_pos]
            have hc1 : (r_sub : ℝ) ^ (-(1 : ℝ)) * (r_sub : ℝ) = 1 := by
              rw [Real.rpow_neg_one, inv_mul_cancel₀ hr_sub_pos.ne']
            have hc2 : R₀ ^ ε * R₀ ^ (-ε) = 1 := by
              rw [← Real.rpow_add hR₀_pos, add_neg_cancel, Real.rpow_zero]
            calc (1 : ℝ) = 40 * (r_sub : ℝ) ^ (-(1 : ℝ)) * R₀ ^ ε * ((1 / 40 : ℝ) * (r_sub : ℝ) * R₀ ^ (-ε)) := by
                  calc (1 : ℝ) = ((r_sub : ℝ) ^ (-(1 : ℝ)) * (r_sub : ℝ)) * (R₀ ^ ε * R₀ ^ (-ε)) := by
                        rw [hc1, hc2, mul_one]
                    _ = _ := by ring
              _ ≤ 40 * (r_sub : ℝ) ^ (-(1 : ℝ)) * R₀ ^ ε * (b_star : ℝ) :=
                  mul_le_mul_of_nonneg_left hlb (by positivity)
          have hs'_le40 : 4 * (r_sub : ℝ) ^ (-(1 : ℝ)) * (r_sub : ℝ) ^ (γ_r + 3 * η₀) ≤
              40 * (r_sub : ℝ) ^ (-(1 : ℝ)) * (r_sub : ℝ) ^ (γ_r + 3 * η₀) := by
            have hnn : 0 ≤ (r_sub : ℝ) ^ (-(1 : ℝ)) * (r_sub : ℝ) ^ (γ_r + 3 * η₀) := by positivity
            linarith only [hnn]
          linarith only [hs'_inv, hb_inv, hs'_le40]
        have hexp_s3 := AppBTiltShellAndRays.lem_B_12_step3_exponent_bound ha1 ha2 hε₁_pos
          hε0 (by linarith only [ha2, hε_a]) (by positivity : 0 ≤ γ_r + 3 * η₀) hγ_bound
          (by positivity : 0 ≤ (3 / 2 : ℝ) * γ_r + 2 * η₀) hε₂_bound hr_sub_R₀_base
        have hrsub_pow_cancel : (r_sub : ℝ) ^ (-(2 : ℝ)) * (r_sub : ℝ) ^ (-(1 : ℝ)) * (r_sub : ℝ) ^ 3 = 1 := by
          rw [← Real.rpow_natCast (r_sub : ℝ) 3, ← Real.rpow_add hr_sub_pos, ← Real.rpow_add hr_sub_pos]
          norm_num
        dsimp only [Tot3_main]
        calc (C_35 * criticalA r' * (r' : ℝ) ^ (E + η₀) / (c_U ^ 2 * criticalA r)) * _
            ≤ (C_35 * criticalA r' * (r' : ℝ) ^ (E + η₀) / (c_U ^ 2 * criticalA r)) *
                (W_s3m * (r_sub : ℝ) ^ (-(2 : ℝ)) * R₀ ^ (a - 2) * ((s' : ℝ)⁻¹ + (b_star : ℝ)⁻¹) *
                  (C_resp * (u₀ / δ') * (n : ℝ) * (β - criticalCoupling)⁻¹)) := by
              rw [← div_eq_mul_inv]
              exact mul_le_mul_of_nonneg_left hsum3m (by positivity)
          _ ≤ (C_35 * criticalA r' * (r' : ℝ) ^ (E + η₀) / (c_U ^ 2 * criticalA r)) *
                (W_s3m * (r_sub : ℝ) ^ (-(2 : ℝ)) * R₀ ^ (a - 2) *
                  (40 * (r_sub : ℝ) ^ (-(1 : ℝ)) * (R₀ ^ ε + (r_sub : ℝ) ^ (γ_r + 3 * η₀))) *
                  (C_resp * (u₀ / δ') * (n : ℝ) * (C_W_rsub * ((r_sub : ℝ) ^ 3 * bondNorm (r_sub : ℝ))))) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact mul_le_mul
                (mul_le_mul_of_nonneg_left hinv_s'_b (by positivity))
                (mul_le_mul_of_nonneg_left hW_t_rsub (by positivity))
                (by positivity) (by positivity)
          _ = (C_35 / c_U ^ 2) * W_s3m * C_W_rsub * C_resp * 40 *
                (criticalA r' / criticalA r) * ((r' : ℝ) ^ (E + η₀) * bondNorm (r_sub : ℝ)) *
                ((r_sub : ℝ) ^ (-(2 : ℝ)) * (r_sub : ℝ) ^ (-(1 : ℝ)) * (r_sub : ℝ) ^ 3) *
                ((R₀ ^ ε + (r_sub : ℝ) ^ (γ_r + 3 * η₀)) * R₀ ^ (a - 2)) * (u₀ / δ') * (n : ℝ) := by
              field_simp [hc_U.ne', hAr_pos.ne']
          _ ≤ (C_35 / c_U ^ 2) * W_s3m * C_W_rsub * C_resp * 40 *
                (4 * C_A * K_A * (r_sub : ℝ) ^ ((3 / 2 : ℝ) * γ_r)) *
                (C_d_rsub * (r_sub : ℝ) ^ (2 * η₀)) * 1 *
                ((R₀ ^ ε + (r_sub : ℝ) ^ (γ_r + 3 * η₀)) * R₀ ^ (a - 2)) * (u₀ / δ') * (n : ℝ) := by
              rw [hrsub_pow_cancel]
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                  (mul_le_mul (mul_le_mul_of_nonneg_left hAr'_rat (by positivity))
                    hr'_E (by positivity) (by positivity))
                  zero_le_one) (by positivity)) (by positivity)) (Nat.cast_nonneg _)
          _ = (C_35 * K_A / c_U ^ 2) * W_s3m * (4 * C_A * C_d_rsub * C_W_rsub * C_resp * 40) *
                ((r_sub : ℝ) ^ ((3 / 2 : ℝ) * γ_r + 2 * η₀) *
                  (R₀ ^ ε + (r_sub : ℝ) ^ (γ_r + 3 * η₀)) * R₀ ^ (a - 2)) * (u₀ / δ') * (n : ℝ) := by
              rw [Real.rpow_add hr_sub_pos ((3 / 2 : ℝ) * γ_r) (2 * η₀)]; ring
          _ ≤ (C_35 * K_A / c_U ^ 2) * W_s3m * (4 * C_A * C_d_rsub * C_W_rsub * C_resp * 40) *
                (2 : ℝ) ^ (3 - a) * (u₀ / δ') * (n : ℝ) := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hexp_s3 (by positivity)) (by positivity)) (Nat.cast_nonneg _)
          _ = _ := by dsimp [W_s3m]; ring
      -- Bound `Tot3_err` via `(step3_total_weight_le ...).2` + `hr'_K20`:
      have hTot3_err_le : Tot3_err ≤
          (K_A * C_A / (c_U ^ 2 * criticalA 1)) * (10 ^ 6 * (10 * (K_sh : ℝ) + 23) ^ 3 *
            (C₄ * (2 : ℝ) ^ a * (1 - (2 : ℝ) ^ (a - 2))⁻¹)) * C_W_rsub * C_d_rsub * C_resp *
            (u₀ / δ') * (n : ℝ) := by
        have hswap3e :
            (∑ i : Fin n, ((shellSet r r_sub (z i)).card : ℝ)⁻¹ *
              ∑ y₀ ∈ shellSetPlus r r_sub (z i), ((goodCone r r_sub C₂_A2 M_g z i y₀).card : ℝ)⁻¹ *
                ∑ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀,
                  ((closedCube (rayPt (z i) y₀ M_g p T_start) b_star).card : ℝ)⁻¹ *
                  ∑ v ∈ closedCube (rayPt (z i) y₀ M_g p T_start) b_star,
                    ∑ l ∈ Finset.range L_ray,
                      ∑ w ∈ closedCube (shiftedRayPt (z i) y₀ M_g T_start s' p v l) r',
                        ∑ d : Fin 3, tiltEdgeDelta β' u r z π (w, d)) =
            ∑ w_e ∈ E_fin,
              (∑ i : Fin n, ((shellSet r r_sub (z i)).card : ℝ)⁻¹ *
                ∑ y₀ ∈ shellSetPlus r r_sub (z i), ((goodCone r r_sub C₂_A2 M_g z i y₀).card : ℝ)⁻¹ *
                  ∑ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀,
                    ((closedCube (rayPt (z i) y₀ M_g p T_start) b_star).card : ℝ)⁻¹ *
                    ∑ v ∈ closedCube (rayPt (z i) y₀ M_g p T_start) b_star,
                      ∑ l ∈ Finset.range L_ray,
                        if w_e ∈ closedCube (shiftedRayPt (z i) y₀ M_g T_start s' p v l) r'
                        then (1 : ℝ) else 0) *
                (∑ d : Fin 3, tiltEdgeDelta β' u r z π (w_e, d)) := by
          have hpt : ∀ (i : Fin n) (y₀ : Site), y₀ ∈ shellSetPlus r r_sub (z i) →
              ∀ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀,
              ∀ v ∈ closedCube (rayPt (z i) y₀ M_g p T_start) b_star,
              ∀ l ∈ Finset.range L_ray,
              (∑ w ∈ closedCube (shiftedRayPt (z i) y₀ M_g T_start s' p v l) r',
                ∑ d : Fin 3, tiltEdgeDelta β' u r z π (w, d)) =
              ∑ w_e ∈ E_fin,
                (if w_e ∈ closedCube (shiftedRayPt (z i) y₀ M_g T_start s' p v l) r'
                 then (1 : ℝ) else 0) * (∑ d : Fin 3, tiltEdgeDelta β' u r z π (w_e, d)) := by
            intro i y₀ hy₀ p hp v hv l hl
            rw [← Finset.sum_subset (hsh_in_E i y₀ hy₀ p hp v hv l (Finset.mem_range.mp hl))]
            · exact Finset.sum_congr rfl fun w hw => by simp [hw]
            · intro w _ hw; simp [hw]
          calc _ = ∑ i : Fin n, ((shellSet r r_sub (z i)).card : ℝ)⁻¹ *
                ∑ y₀ ∈ shellSetPlus r r_sub (z i), ((goodCone r r_sub C₂_A2 M_g z i y₀).card : ℝ)⁻¹ *
                  ∑ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀,
                    ((closedCube (rayPt (z i) y₀ M_g p T_start) b_star).card : ℝ)⁻¹ *
                    ∑ v ∈ closedCube (rayPt (z i) y₀ M_g p T_start) b_star,
                      ∑ l ∈ Finset.range L_ray, ∑ w_e ∈ E_fin,
                        (if w_e ∈ closedCube (shiftedRayPt (z i) y₀ M_g T_start s' p v l) r'
                         then (1 : ℝ) else 0) * (∑ d : Fin 3, tiltEdgeDelta β' u r z π (w_e, d)) := by
                refine Finset.sum_congr rfl fun i _ => congrArg _ (Finset.sum_congr rfl fun y₀ hy₀ =>
                  congrArg _ (Finset.sum_congr rfl fun p hp => congrArg _ (Finset.sum_congr rfl fun v hv =>
                    Finset.sum_congr rfl fun l hl => hpt i y₀ hy₀ p hp v hv l hl)))
            _ = _ := by
                simp_rw [Finset.sum_mul]
                simp_rw [Finset.mul_sum]
                have move_site {α : Type} (S : Finset α) (f : α → Site → ℝ) :
                    (∑ a ∈ S, ∑ w ∈ E_fin, f a w) = ∑ w ∈ E_fin, ∑ a ∈ S, f a w :=
                  Finset.sum_comm
                simp only [move_site, mul_assoc]
                all_goals
                  have move_dir {α : Type} (S : Finset α) (f : α → Fin 3 → ℝ) :
                      (∑ a ∈ S, ∑ d : Fin 3, f a d) = ∑ d : Fin 3, ∑ a ∈ S, f a d :=
                    Finset.sum_comm
                  simp only [move_dir, Finset.sum_mul, mul_assoc]
        set W_s3e : ℝ := 10 ^ 6 * (10 * (K_sh : ℝ) + 23) ^ 3 *
          (C₄ * (2 : ℝ) ^ a * (1 - (2 : ℝ) ^ (a - 2))⁻¹)
        have hWs3e_nn : 0 ≤ W_s3e := by
          have h1m_a_pos : 0 < 1 - (2 : ℝ) ^ (a - 2) := by
            have h1 : (2 : ℝ) ^ (a - 2) < (2 : ℝ) ^ (0 : ℝ) :=
              Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith only [ha2])
            rw [Real.rpow_zero] at h1; linarith only [h1]
          dsimp [W_s3e]
          exact mul_nonneg (by positivity)
            (mul_nonneg (mul_nonneg (by linarith only [hC₄]) (by positivity)) (inv_nonneg.mpr h1m_a_pos.le))
        have hsum3e :
            (∑ i : Fin n, ((shellSet r r_sub (z i)).card : ℝ)⁻¹ *
              ∑ y₀ ∈ shellSetPlus r r_sub (z i), ((goodCone r r_sub C₂_A2 M_g z i y₀).card : ℝ)⁻¹ *
                ∑ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀,
                  ((closedCube (rayPt (z i) y₀ M_g p T_start) b_star).card : ℝ)⁻¹ *
                  ∑ v ∈ closedCube (rayPt (z i) y₀ M_g p T_start) b_star,
                    ∑ l ∈ Finset.range L_ray,
                      ∑ w ∈ closedCube (shiftedRayPt (z i) y₀ M_g T_start s' p v l) r',
                        ∑ d : Fin 3, tiltEdgeDelta β' u r z π (w, d)) ≤
            W_s3e * (r_sub : ℝ) * (C_resp * (u₀ / δ') * (n : ℝ) / (β - criticalCoupling)) := by
          rw [hswap3e]
          calc _ ≤ ∑ w_e ∈ E_fin,
                (W_s3e * (r_sub : ℝ)) * (∑ d : Fin 3, tiltEdgeDelta β' u r z π (w_e, d)) :=
                Finset.sum_le_sum fun w_e hw_e => mul_le_mul_of_nonneg_right
                  (step3_total_weight_le hr1 hr_sub1 hK_sh hMg1 hs'1 hb_star1 hb_star_le_rsub hr'_le
                    ha1 ha2 (by linarith only [hC₄]) h20r_sub hr_le_K (by linarith only [hR₀_ge_K]) hT_ge_R₀ hT_ge_D
                    w_e (hE_Mg w_e hw_e) hadm.2.1 hgood_half).2
                  (Finset.sum_nonneg fun d _ => hedge_nn (w_e, d))
            _ = (W_s3e * (r_sub : ℝ)) * ∑ w_e ∈ E_fin, ∑ d : Fin 3, tiltEdgeDelta β' u r z π (w_e, d) :=
                (Finset.mul_sum _ _ _).symm
            _ ≤ (W_s3e * (r_sub : ℝ)) * ∑' e : Site × Fin 3, tiltEdgeDelta β' u r z π e :=
                mul_le_mul_of_nonneg_left (sum_edgeDelta_site_allDir_le_tsum hsum_edge hedge_nn E_fin)
                  (mul_nonneg hWs3e_nn hr_sub_pos.le)
            _ ≤ _ := mul_le_mul_of_nonneg_left htsum_edge (mul_nonneg hWs3e_nn hr_sub_pos.le)
        have hAr_inv : (criticalA r)⁻¹ ≤ (K_A * C_A / criticalA 1) * (r_sub : ℝ) ^ (3 / 2 : ℝ) := by
          have h1 := inv_anti₀ (by positivity) hA_r_lb
          rw [mul_inv, inv_inv] at h1
          calc (criticalA r)⁻¹ ≤ K_A * C_A * (r_sub : ℝ) ^ (3 / 2 : ℝ) * (criticalA 1)⁻¹ := h1
            _ = (K_A * C_A / criticalA 1) * (r_sub : ℝ) ^ (3 / 2 : ℝ) := by rw [div_eq_mul_inv]; ring
        have hbond_le1 : bondNorm (r_sub : ℝ) ≤ C_d_rsub := by
          have hpow1 : (r_sub : ℝ) ^ (-E + η₀) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hr_sub1) (by linarith only [hE_gt, hη₀_le, hγr_le])
          exact hbond_ub.trans (mul_le_of_le_one_right hC_d_rsub.le hpow1)
        have hsmall_pow : (r' : ℝ) ^ (-(20 : ℝ)) * (r_sub : ℝ) ^ (3 / 2 : ℝ) * (r_sub : ℝ) * (r_sub : ℝ) ^ 3 ≤ 1 := by
          have hr'_pos : (0 : ℝ) < (r' : ℝ) := Nat.cast_pos.mpr hr'1
          have hr_ge1 : (1 : ℝ) ≤ (r_sub : ℝ) := by exact_mod_cast hr_sub1
          have hcomb : (r_sub : ℝ) ^ (3 / 2 : ℝ) * (r_sub : ℝ) * (r_sub : ℝ) ^ 3 ≤ (r_sub : ℝ) ^ (6 : ℝ) := by
            have h1 : (r_sub : ℝ) ^ (3 / 2 : ℝ) * (r_sub : ℝ) * (r_sub : ℝ) ^ 3 =
                (r_sub : ℝ) ^ (11 / 2 : ℝ) := by
              rw [show (11 / 2 : ℝ) = 3 / 2 + 1 + (3 : ℕ) by norm_num,
                Real.rpow_add hr_sub_pos, Real.rpow_add hr_sub_pos, Real.rpow_one,
                Real.rpow_natCast]
            rw [h1]; exact Real.rpow_le_rpow_of_exponent_le hr_ge1 (by norm_num)
          rw [Real.rpow_neg hr'_pos.le]
          calc ((r' : ℝ) ^ (20 : ℝ))⁻¹ * (r_sub : ℝ) ^ (3 / 2 : ℝ) * (r_sub : ℝ) * (r_sub : ℝ) ^ 3
              = ((r' : ℝ) ^ (20 : ℝ))⁻¹ * ((r_sub : ℝ) ^ (3 / 2 : ℝ) * (r_sub : ℝ) * (r_sub : ℝ) ^ 3) := by ring
            _ ≤ ((r' : ℝ) ^ (20 : ℝ))⁻¹ * (r' : ℝ) ^ (20 : ℝ) :=
                mul_le_mul_of_nonneg_left (hcomb.trans hr'_K20) (by positivity)
            _ = 1 := inv_mul_cancel₀ (Real.rpow_pos_of_pos hr'_pos _).ne'
        dsimp only [Tot3_err]
        calc ((r' : ℝ) ^ (-(20 : ℝ)) / (c_U ^ 2 * criticalA r)) * _
            ≤ ((r' : ℝ) ^ (-(20 : ℝ)) / (c_U ^ 2 * criticalA r)) *
                (W_s3e * (r_sub : ℝ) * (C_resp * (u₀ / δ') * (n : ℝ) * (β - criticalCoupling)⁻¹)) := by
              rw [← div_eq_mul_inv]
              exact mul_le_mul_of_nonneg_left hsum3e (by positivity)
          _ ≤ ((r' : ℝ) ^ (-(20 : ℝ)) / c_U ^ 2 * ((K_A * C_A / criticalA 1) * (r_sub : ℝ) ^ (3 / 2 : ℝ))) *
                (W_s3e * (r_sub : ℝ) * (C_resp * (u₀ / δ') * (n : ℝ) *
                  (C_W_rsub * ((r_sub : ℝ) ^ 3 * C_d_rsub)))) := by
              refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
              · rw [div_mul_eq_div_div, div_eq_mul_inv ((r' : ℝ) ^ (-(20 : ℝ)) / c_U ^ 2)]
                exact mul_le_mul_of_nonneg_left hAr_inv (by positivity)
              · refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
                exact hW_t_rsub.trans (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hbond_le1 (by positivity)) hC_W_rsub.le)
          _ = ((K_A * C_A / (c_U ^ 2 * criticalA 1)) * W_s3e * C_W_rsub * C_d_rsub * C_resp *
                (u₀ / δ') * (n : ℝ)) *
                ((r' : ℝ) ^ (-(20 : ℝ)) * (r_sub : ℝ) ^ (3 / 2 : ℝ) * (r_sub : ℝ) * (r_sub : ℝ) ^ 3) := by ring
          _ ≤ ((K_A * C_A / (c_U ^ 2 * criticalA 1)) * W_s3e * C_W_rsub * C_d_rsub * C_resp *
                (u₀ / δ') * (n : ℝ)) * 1 :=
              mul_le_mul_of_nonneg_left hsmall_pow (by positivity)
          _ = _ := by rw [mul_one]
      have hTot3_add :
          (C_35 * K_A / c_U ^ 2) * (10 ^ 5 * (10 * (K_sh : ℝ) + 23) ^ 3 * (2 * (K_sh : ℝ)) ^ (2 - a) *
            (C₄ * (2 : ℝ) ^ a * (1 - (2 : ℝ) ^ (a - 2))⁻¹)) *
            (4 * C_A * C_d_rsub * C_W_rsub * C_resp * 40 * (2 : ℝ) ^ (3 - a)) * (u₀ / δ') * (n : ℝ) +
          (K_A * C_A / (c_U ^ 2 * criticalA 1)) * (10 ^ 6 * (10 * (K_sh : ℝ) + 23) ^ 3 *
            (C₄ * (2 : ℝ) ^ a * (1 - (2 : ℝ) ^ (a - 2))⁻¹)) * C_W_rsub * C_d_rsub * C_resp *
            (u₀ / δ') * (n : ℝ) = C₃_B12 * (u₀ / δ') * (n : ℝ) := by
        dsimp only [C₃_B12]; ring
      linarith only [hTot3_main_le, hTot3_err_le, hTot3_add]
    -- BOUND `Tot4 ≤ ζ` via `tiltExpect_spin_sub_spontMag_abs_le`:
    have hTot4_le : Tot4 ≤ ζ := by
      have hpt4 : ∀ (i : Fin n) (y₀ : Site), y₀ ∈ shellSetPlus r r_sub (z i) →
          ∀ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀,
          ∀ v ∈ closedCube (rayPt (z i) y₀ M_g p T_start) b_star,
          |1 - tiltRho β' u r z π (shiftedRayPt (z i) y₀ M_g T_start s' p v L_ray)| ≤
            (2 * C_mix / (c_U * √(criticalA r))) / (D_ζ : ℝ) := by
        intro i y₀ hy₀ p hp v hv
        have hp_g := (Finset.mem_filter.mp hp).1
        set w_end := shiftedRayPt (z i) y₀ M_g T_start s' p v L_ray
        have hwend_norm : patchSupportRadius r z + D_ζ ≤ supNorm w_end := by
          have hv_d := (mem_closedCube_iff_supDist _ v b_star).mp hv
          have hsh_d : supDist w_end (rayPt (z i) y₀ M_g p (T_start + s' * L_ray)) ≤ b_star := by
            have hsub : w_end - rayPt (z i) y₀ M_g p (T_start + s' * L_ray) =
                v - rayPt (z i) y₀ M_g p T_start := by dsimp [w_end, shiftedRayPt]; abel
            change supNorm (w_end - rayPt (z i) y₀ M_g p (T_start + s' * L_ray)) ≤ b_star
            rw [hsub]; exact hv_d
          have hx_d := supDist_rayPt_center (z i) y₀ hMg1 hp_g (T_start + s' * L_ray)
          have hzi_le : supNorm (z i) ≤ patchSupportRadius r z := by
            unfold patchSupportRadius
            have hz := Finset.le_sup (f := fun k : Fin n => supNorm (z k)) (Finset.mem_univ i)
            omega
          have ht1 := supDist_triangle (rayPt (z i) y₀ M_g p (T_start + s' * L_ray)) w_end (z i)
          have ht2 := supDist_triangle w_end 0 (z i)
          rw [supDist_symm (rayPt (z i) y₀ M_g p (T_start + s' * L_ray)) w_end] at ht1
          have hd1 : supDist w_end 0 = supNorm w_end := by unfold supDist; simp
          have hd2 : supDist 0 (z i) = supNorm (z i) := by rw [supDist_symm]; unfold supDist; simp
          have hL_le : L_ray ≤ s' * L_ray := Nat.le_mul_of_pos_left L_ray hs'1
          have hlen : 2 * patchSupportRadius r z + 6 * r + r_sub + D_ζ + 1 ≤ s' * L_ray := hL_le
          omega
        have hU_mix := tiltExpect_spin_sub_spontMag_abs_le (b := u) hβ' hC_inv hA1_pos
          hplus' htrans' htrans_pair' hinv1' hπ0 hπ1 hDζ1 hwend_norm
        have hV_mix := tiltExpect_spin_sub_spontMag_abs_le (b := -u) hβ' hC_inv hA1_pos
          hplus' htrans' htrans_pair' hinv1' hπ0 hπ1 hDζ1 hwend_norm
        rw [abs_neg] at hV_mix
        have hUV_diff : |tiltU β' u r z π w_end - tiltV β' u r z π w_end| ≤ 2 * C_mix / (D_ζ : ℝ) := by
          have htri := abs_sub_le (tiltU β' u r z π w_end) (spontMag β') (tiltV β' u r z π w_end)
          rw [abs_sub_comm (spontMag β')] at htri
          refine htri.trans ((add_le_add hU_mix hV_mix).trans_eq ?_)
          dsimp only [C_mix]
          ring
        have h1rho : |1 - tiltRho β' u r z π w_end| =
            |tiltU β' u r z π w_end - tiltV β' u r z π w_end| / tiltU β' u r z π w_end := by
          unfold tiltRho
          have hUp := hU_pos w_end
          rw [show 1 - tiltV β' u r z π w_end / tiltU β' u r z π w_end =
            (tiltU β' u r z π w_end - tiltV β' u r z π w_end) / tiltU β' u r z π w_end by
            field_simp [hUp.ne']]
          rw [abs_div, abs_of_pos hUp]
        rw [h1rho]
        calc |tiltU β' u r z π w_end - tiltV β' u r z π w_end| / tiltU β' u r z π w_end
            ≤ (2 * C_mix / (D_ζ : ℝ)) / (c_U * √(criticalA r)) :=
              div_le_div₀ (by positivity) hUV_diff (mul_pos hc_U (Real.sqrt_pos.mpr hAr_pos)) (hU_lb w_end)
          _ = (2 * C_mix / (c_U * √(criticalA r))) / (D_ζ : ℝ) := by ring
      have hTot4_ub : Tot4 ≤ coeff_tail / (D_ζ : ℝ) := by
        have hper_i : ∀ i : Fin n,
            ((shellSet r r_sub (z i)).card : ℝ)⁻¹ *
              ∑ y₀ ∈ shellSetPlus r r_sub (z i), ((goodCone r r_sub C₂_A2 M_g z i y₀).card : ℝ)⁻¹ *
                ∑ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀, Step4Term i y₀ p ≤
            (10 * (K_sh : ℝ) + 23) ^ 3 * ((2 * C_mix / (c_U * √(criticalA r))) / (D_ζ : ℝ)) := by
          intro i
          have hsh_rat := (shellSetPlus_div_shellSet_le hr_sub1 hr_le_K (z i)).2
          have hper_y : ∀ y₀ ∈ shellSetPlus r r_sub (z i),
              ((goodCone r r_sub C₂_A2 M_g z i y₀).card : ℝ)⁻¹ *
                ∑ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀, Step4Term i y₀ p ≤
              (2 * C_mix / (c_U * √(criticalA r))) / (D_ζ : ℝ) := by
            intro y₀ hy₀
            have hG_pos : (0 : ℝ) < ((goodCone r r_sub C₂_A2 M_g z i y₀).card : ℝ) := by
              linarith [hgood_half i y₀ hy₀]
            have hper_p : ∀ p ∈ goodCone r r_sub C₂_A2 M_g z i y₀,
                Step4Term i y₀ p ≤ (2 * C_mix / (c_U * √(criticalA r))) / (D_ζ : ℝ) := by
              intro p hp
              have hQ_pos : (0 : ℝ) < ((closedCube (rayPt (z i) y₀ M_g p T_start) b_star).card : ℝ) := by
                rw [card_closedCube]; positivity
              calc Step4Term i y₀ p
                  ≤ ((closedCube (rayPt (z i) y₀ M_g p T_start) b_star).card : ℝ)⁻¹ *
                      ∑ _v ∈ closedCube (rayPt (z i) y₀ M_g p T_start) b_star,
                        ((2 * C_mix / (c_U * √(criticalA r))) / (D_ζ : ℝ)) :=
                    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v hv => hpt4 i y₀ hy₀ p hp v hv) (by positivity)
                _ = (2 * C_mix / (c_U * √(criticalA r))) / (D_ζ : ℝ) := by
                    rw [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hQ_pos.ne']
            calc _ ≤ ((goodCone r r_sub C₂_A2 M_g z i y₀).card : ℝ)⁻¹ *
                  ∑ _p ∈ goodCone r r_sub C₂_A2 M_g z i y₀, ((2 * C_mix / (c_U * √(criticalA r))) / (D_ζ : ℝ)) :=
                  mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper_p) (by positivity)
              _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hG_pos.ne']
          calc _ ≤ ((shellSet r r_sub (z i)).card : ℝ)⁻¹ *
                ∑ _y₀ ∈ shellSetPlus r r_sub (z i), ((2 * C_mix / (c_U * √(criticalA r))) / (D_ζ : ℝ)) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper_y) (by positivity)
            _ = (((shellSetPlus r r_sub (z i)).card : ℝ) / ((shellSet r r_sub (z i)).card : ℝ)) *
                  ((2 * C_mix / (c_U * √(criticalA r))) / (D_ζ : ℝ)) := by
                rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_eq_div]
            _ ≤ _ := mul_le_mul_of_nonneg_right hsh_rat (by positivity)
        calc Tot4
            ≤ ∑ _i : Fin n, (10 * (K_sh : ℝ) + 23) ^ 3 * ((2 * C_mix / (c_U * √(criticalA r))) / (D_ζ : ℝ)) :=
              Finset.sum_le_sum fun i _ => hper_i i
          _ = coeff_tail / (D_ζ : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              dsimp [coeff_tail]; ring
      have hDζ_pos : (0 : ℝ) < (D_ζ : ℝ) := Nat.cast_pos.mpr hDζ1
      have hDζ_ge : coeff_tail / ζ ≤ (D_ζ : ℝ) := by
        have h1 : (⌈coeff_tail / ζ⌉₊ : ℝ) ≤ (D_ζ : ℝ) := by
          have : ⌈coeff_tail / ζ⌉₊ ≤ D_ζ := le_trans (Nat.le_succ _) (le_max_right _ _)
          exact_mod_cast this
        exact (Nat.le_ceil _).trans h1
      refine hTot4_ub.trans ?_
      rw [div_le_iff₀ hDζ_pos]
      have hge := (div_le_iff₀ hζ).mp hDζ_ge
      linarith only [hge]
    have hadd_eq : C₁_B12 * H₀ ^ (-(3 : ℝ)) * (n : ℝ) +
        C₂_B12 * H₀ ^ (3 * ε) * (u₀ / δ') * (n : ℝ) + C₃_B12 * (u₀ / δ') * (n : ℝ) + ζ =
        C₁_B12 * H₀ ^ (-(3 : ℝ)) * (n : ℝ) +
        (C₂_B12 * H₀ ^ (3 * ε) + C₃_B12) * (u₀ / δ') * (n : ℝ) + ζ := by ring
    linarith only [hS_rho_split, hTot2_le, hTot3_le, hTot4_le, hadd_eq]
  have hC₀_nn : 0 ≤ C₀_B12 := by dsimp [C₀_B12]; linarith only [hC_mag_r, mul_nonneg hC_inv.le (by linarith only [hK_A] : 0 ≤ K_A)]
  have hC₁_nn : 0 ≤ C₁_B12 := by dsimp [C₁_B12]; exact mul_nonneg (by positivity) (div_nonneg (mul_nonneg (by norm_num) (by linarith only [hK_A])) (by positivity))
  have h1m_ae_pos' : 0 < 1 - (2 : ℝ) ^ (a + ε - 2) := by
    have h1 : (2 : ℝ) ^ (a + ε - 2) < (2 : ℝ) ^ (0 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith only [ha2, hε_a])
    rw [Real.rpow_zero] at h1; linarith only [h1]
  have h1m_a_pos' : 0 < 1 - (2 : ℝ) ^ (a - 2) := by
    have h1 : (2 : ℝ) ^ (a - 2) < (2 : ℝ) ^ (0 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith only [ha2])
    rw [Real.rpow_zero] at h1; linarith only [h1]
  have hC₂_nn : 0 ≤ C₂_B12 := by
    dsimp [C₂_B12]
    exact mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg hC_A2.le (by linarith only [hK_A])) (by positivity))
      (mul_nonneg (by positivity) (add_nonneg zero_le_one (mul_nonneg (mul_nonneg (by linarith only [hC₄]) (by positivity)) (inv_nonneg.mpr h1m_ae_pos'.le)))))
      hC_W_rsub.le) hC_resp.le
  have hC₃_nn : 0 ≤ C₃_B12 := by
    dsimp [C₃_B12]
    refine add_nonneg ?_ ?_
    · exact mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg hC_35.le (by linarith only [hK_A])) (by positivity))
        (mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (by linarith only [hC₄]) (by positivity)) (inv_nonneg.mpr h1m_a_pos'.le))))
        (by positivity)
    · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (by linarith only [hK_A]) hC_A.le) (by positivity))
        (mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (by linarith only [hC₄]) (by positivity)) (inv_nonneg.mpr h1m_a_pos'.le))))
        hC_W_rsub.le) hC_d_rsub.le) hC_resp.le
  exact AppBTiltShellAndRays.lem_B_12_final_combine hAr_pos.le (Nat.cast_nonneg n) hH₀1 hε0.le
    hu₀0.le hδ' hC₀_nn hC₁_nn hC₂_nn hC₃_nn hS_w_le hS_rho_le

end LemmaB12Main

end IsingOrderedGap.AppBTiltFinish
