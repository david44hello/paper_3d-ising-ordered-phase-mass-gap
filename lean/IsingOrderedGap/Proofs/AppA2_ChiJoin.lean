-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Earlier material and modification notices are listed in NOTICE.
module

public import IsingOrderedGap.Proofs.AppA2_ChiTools

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators ENNReal

namespace IsingOrderedGap

namespace AppA2OrderPropA14


set_option maxHeartbeats 1800000 in
/-- **Shared Infinite-Volume Unit-Cube Joining Step (used in both Prop A.13 and Prop A.14):**
Passes `prop_A_9_order_join` Part (1) (`q = 40`, `C₀_dens = 64`, `z = 0`, `z' = Pi.single 0 1`,
counting measure `α` on `B = closedCube c_B r` disjoint from `closedCube 0 (10 * r)`, and unit mass
`α'` at the ghost vertex `none`) from `plusBoxGhostGraph β hβ (cube M_box)` to `plusState β` as `M_box → ∞`. -/
lemma prop_A_9_unitCube_plusState
    {β C_join C_D_1 C_tp : ℝ} {K₀ r : ℕ}
    (hβ : 0 ≤ β) (hr1 : 1 ≤ r) (hK₀ : 1000 ≤ K₀)
    (hC_join : 0 < C_join) (hCD1 : 0 < C_D_1) (hC_tp : 1 ≤ C_tp)
    (hplus : Tendsto (fun n : ℕ => plusBoxLaw β (cube n) 0) atTop (𝓝 (plusState β)))
    (htrans : ∀ z : Site,
      (plusState β : Measure (Site → Bool)).map (fun σ y => σ (y + z)) =
        (plusState β : Measure (Site → Bool)))
    (hT_nn : ∀ x y : Site, 0 ≤ truncPair β x y)
    (hm_pos : 0 < spontMag β)
    (hA_pos : 0 < criticalA r) (hd_pos : 0 < bondNorm (r : ℝ))
    (hfactc_B : ∀ (S : Finset Site) (V_w : Site → ℝ),
      (∀ y, 0 ≤ V_w y) → (∑ y ∈ S, V_w y = 1) →
      (∀ y ∈ S, V_w y ≤ 1 / (r : ℝ) ^ 3) →
      ∑ x ∈ S, ∑ y ∈ S, V_w x * V_w y * truncPair β x y ≤ C_D_1 * criticalA r)
    (htp_B : ∀ (S : Finset Site) (w : Site → ℝ),
      (∀ y, 0 ≤ w y) → (∑ y ∈ S, w y = 1) →
      (∀ y ∈ S, w y ≤ 1 / (r : ℝ) ^ 3) →
      ∀ x : Site, ∑ y ∈ S, w y * truncPair β x y ≤ C_tp * 2 * criticalA r)
    (H : ℝ) (hH_def : H = criticalA r / spontMag β ^ 2)
    (hH_ge2 : 2 ≤ H) (hH_fl : 27 * √(2 * (1 + C_D_1)) ≤ H)
    (hjoin_β : ∀ {V : Type} [Fintype V] [DecidableEq V] (F : FiniteGraph V)
      (ι : Site → Option V) (vz vz' : V),
      IsHomogeneousInCube F ι β 0 (K₀ * r) →
      ι 0 = some vz → ι (Pi.single 0 1) = some vz' →
      let ϱ_rel : ℝ := H ^ (-(1 / 200 : ℝ))
      let R_100 : ℕ := ⌊100 * ϱ_rel * (r : ℝ)⌋₊
      ∀ (η : Site → Site → ℝ),
        (∀ x y, 0 ≤ η x y) →
        (∀ x y, η x y ≠ 0 → x ∈ closedCube 0 R_100 ∧ y ∈ closedCube 0 R_100) →
        (∑ x ∈ closedCube 0 R_100, ∑ y ∈ closedCube 0 R_100, η x y = 1) →
        (∀ x ∈ closedCube 0 R_100, (∑ y ∈ closedCube 0 R_100, η x y) ≤ 64 / (ϱ_rel * (r : ℝ)) ^ 3) →
        (∀ y ∈ closedCube 0 R_100, (∑ x ∈ closedCube 0 R_100, η x y) ≤ 64 / (ϱ_rel * (r : ℝ)) ^ 3) →
        let X_η : (V → Bool) → ℝ := fun σ =>
          ∑ x ∈ closedCube 0 R_100, ∑ y ∈ closedCube 0 R_100,
            η x y *
              match ι x, ι y with
              | some vx, some vy => spin (σ vx) * spin (σ vy)
              | _, _ => 0
        ∀ (α α' : V → ℝ),
          (∀ a, 0 ≤ α a) → (∀ a, 0 ≤ α' a) →
          (∀ x ∈ closedCube 0 (10 * r), ∀ a, ι x = some a → α a = 0 ∧ α' a = 0) →
          let V_z : V → ℝ := embeddedUniform ι (closedCube 0 r)
          let n_α : ℝ := F.pairMeasure V_z α
          let n_α' : ℝ := F.pairMeasure V_z α'
          H ^ (-(2 : ℝ)) * √(criticalA r) * √(F.expect (fun σ => linearSpin α σ ^ 2)) ≤ n_α →
          H ^ (-(2 : ℝ)) * √(criticalA r) * √(F.expect (fun σ => linearSpin α' σ ^ 2)) ≤ n_α' →
          F.cov (fun σ => linearSpin α σ * linearSpin α' σ) X_η ≤
            C_join * (criticalA r / bondNorm (r : ℝ)) *
              F.cov (fun σ => linearSpin α σ * linearSpin α' σ)
                (fun σ => spin (σ vz) * spin (σ vz')) +
            H ^ (-(40 : ℝ)) * n_α * n_α')
    (η : Site → Site → ℝ)
    (hη_nn : ∀ x y, 0 ≤ η x y)
    (hη_supp : ∀ x y, η x y ≠ 0 →
      x ∈ closedCube 0 ⌊100 * H ^ (-(1 / 200 : ℝ)) * (r : ℝ)⌋₊ ∧
      y ∈ closedCube 0 ⌊100 * H ^ (-(1 / 200 : ℝ)) * (r : ℝ)⌋₊)
    (hη_sum : ∑ x ∈ closedCube 0 ⌊100 * H ^ (-(1 / 200 : ℝ)) * (r : ℝ)⌋₊,
      ∑ y ∈ closedCube 0 ⌊100 * H ^ (-(1 / 200 : ℝ)) * (r : ℝ)⌋₊, η x y = 1)
    (hη₁_dens : ∀ x ∈ closedCube 0 ⌊100 * H ^ (-(1 / 200 : ℝ)) * (r : ℝ)⌋₊,
      (∑ y ∈ closedCube 0 ⌊100 * H ^ (-(1 / 200 : ℝ)) * (r : ℝ)⌋₊, η x y) ≤
        64 / (H ^ (-(1 / 200 : ℝ)) * (r : ℝ)) ^ 3)
    (hη₂_dens : ∀ y ∈ closedCube 0 ⌊100 * H ^ (-(1 / 200 : ℝ)) * (r : ℝ)⌋₊,
      (∑ x ∈ closedCube 0 ⌊100 * H ^ (-(1 / 200 : ℝ)) * (r : ℝ)⌋₊, η x y) ≤
        64 / (H ^ (-(1 / 200 : ℝ)) * (r : ℝ)) ^ 3)
    (c_B : Site) (hdisj : Disjoint (closedCube c_B r) (closedCube 0 (10 * r))) :
    let R_100 : ℕ := ⌊100 * H ^ (-(1 / 200 : ℝ)) * (r : ℝ)⌋₊
    let B := closedCube c_B r
    (∑ a ∈ B, ∑ x₁ ∈ closedCube 0 R_100, ∑ x₂ ∈ closedCube 0 R_100,
      η x₁ x₂ * H_cov β a x₁ x₂) ≤
    C_join * (criticalA r / bondNorm (r : ℝ)) *
      (∑ a ∈ B, ProbabilityTheory.covariance (fun σ : Site → Bool => spin (σ a))
        (edgeSpin (0, 0)) (plusState β : Measure (Site → Bool))) +
    H ^ (-(40 : ℝ)) * (27 * (1 + 2 * C_tp) * (r : ℝ) ^ 3 * criticalA r * spontMag β) := by
  intro R_100 B
  have hcube_eq : ∀ m : ℕ, cube m = closedCube 0 m := fun m => by unfold cube closedCube; simp
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hH_pos : 0 < H := lt_of_lt_of_le zero_lt_two hH_ge2
  have hH_ge1 : 1 ≤ H := by linarith
  have hm_sq : spontMag β ^ 2 = criticalA r / H := by
    rw [hH_def, div_div_cancel₀ hA_pos.ne']
  obtain ⟨_, ht_cov3, _, _⟩ := H_cov_properties hβ hplus htrans
  have hB_card : B.card = (2 * r + 1) ^ 3 := card_closedCube_eq c_B r
  have hB_ne : B.Nonempty := Finset.card_pos.mp (by rw [hB_card]; positivity)
  have hB_card_lb : 8 * (r : ℝ) ^ 3 ≤ (B.card : ℝ) := by
    rw [hB_card]; push_cast
    exact (by ring : 8 * (r : ℝ) ^ 3 = (2 * (r : ℝ)) ^ 3).trans_le
      (pow_le_pow_left₀ (by positivity) (by linarith) 3)
  have hB_card_ub : (B.card : ℝ) ≤ 27 * (r : ℝ) ^ 3 := by
    rw [hB_card]; push_cast
    have hr1_r : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
    exact (pow_le_pow_left₀ (by positivity) (by linarith : 2 * (r : ℝ) + 1 ≤ 3 * (r : ℝ)) 3).trans_eq
      (by ring)
  have hwB_nn : ∀ y, 0 ≤ uniformWeight B y := fun y => by
    unfold uniformWeight
    split
    · exact inv_nonneg.mpr (Nat.cast_nonneg _)
    · exact le_rfl
  have hwB_sum : ∑ y ∈ B, uniformWeight B y = 1 := by
    unfold uniformWeight
    rw [Finset.sum_congr rfl fun y hy => if_pos hy, Finset.sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_pos.mpr (Finset.card_pos.mpr hB_ne)).ne'
  have hwB_dens : ∀ y ∈ B, uniformWeight B y ≤ 1 / (r : ℝ) ^ 3 := by
    intro y hy
    unfold uniformWeight; rw [if_pos hy, one_div]
    exact inv_anti₀ (pow_pos hr_pos 3) (by linarith [hB_card_lb, pow_pos hr_pos 3])
  have hw0_ne : (closedCube 0 r).Nonempty :=
    Finset.card_pos.mp (by rw [card_closedCube_eq]; positivity)
  have hw0_sum : ∑ x ∈ closedCube 0 r, uniformWeight (closedCube 0 r) x = 1 := by
    unfold uniformWeight
    rw [Finset.sum_congr rfl fun x hx => if_pos hx, Finset.sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_pos.mpr (Finset.card_pos.mpr hw0_ne)).ne'
  have hw0_nn : ∀ x, 0 ≤ uniformWeight (closedCube 0 r) x := fun x => by
    unfold uniformWeight
    split
    · exact inv_nonneg.mpr (Nat.cast_nonneg _)
    · exact le_rfl
  -- Infinite-volume limits of `n_α(n)`, `n_α'(n)`, and `E_n[(∑_{b ∈ B} σ_b)^2]`:
  let nα_box (n : ℕ) : ℝ :=
    ∑ x ∈ closedCube 0 r, ∑ b ∈ B,
      uniformWeight (closedCube 0 r) x *
        plusBoxExpect β (cube n) (fun τ => spin (τ x) * spin (τ b))
  let nα'_box (n : ℕ) : ℝ :=
    ∑ x ∈ closedCube 0 r, uniformWeight (closedCube 0 r) x *
      plusBoxExpect β (cube n) (fun τ => spin (τ x))
  let E2_box (n : ℕ) : ℝ :=
    plusBoxExpect β (cube n) (fun τ => (∑ b ∈ B, (1 : ℝ) * spin (τ b)) ^ 2)
  have ht_nα : Tendsto nα_box atTop
      (𝓝 (∑ x ∈ closedCube 0 r, ∑ b ∈ B, uniformWeight (closedCube 0 r) x * plusPair β x b)) := by
    refine tendsto_finset_sum _ fun x _ => tendsto_finset_sum _ fun b _ => ?_
    have ht := tendsto_integral_of_bounded (F := fun τ => spin (τ x) * spin (τ b)) hplus
      ((continuous_spin_at x).mul (continuous_spin_at b))
      (fun τ => by rw [abs_mul, abs_spin_eq_one, abs_spin_eq_one, mul_one])
    simp_rw [integral_plusBoxLaw_eq] at ht
    exact ht.const_mul _
  have ht_nα' : Tendsto nα'_box atTop (𝓝 (spontMag β)) := by
    have ht : Tendsto nα'_box atTop
        (𝓝 (∑ x ∈ closedCube 0 r, uniformWeight (closedCube 0 r) x * spontMag β)) := by
      refine tendsto_finset_sum _ fun x _ => ?_
      have h1 := tendsto_integral_of_bounded (F := fun τ => spin (τ x)) hplus
        (continuous_spin_at x) (fun τ => by rw [abs_spin_eq_one])
      simp_rw [integral_plusBoxLaw_eq] at h1
      rw [← plusExpect_spin_eq_spontMag htrans x]
      exact h1.const_mul _
    rwa [← Finset.sum_mul, hw0_sum, one_mul] at ht
  have ht_E2 : Tendsto E2_box atTop
      (𝓝 (plusExpect β (fun τ => (∑ b ∈ B, (1 : ℝ) * spin (τ b)) ^ 2))) := by
    have hcont : Continuous (fun τ : Site → Bool => ∑ b ∈ B, (1 : ℝ) * spin (τ b)) :=
      continuous_finset_sum B fun b _ => continuous_const.mul (continuous_spin_at b)
    have ht := tendsto_integral_of_bounded (M := (B.card : ℝ) ^ 2)
      (F := fun τ : Site → Bool => (∑ b ∈ B, (1 : ℝ) * spin (τ b)) ^ 2) hplus (hcont.pow 2)
      (fun τ => by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have h1 : ∑ b ∈ B, |(1 : ℝ) * spin (τ b)| = (B.card : ℝ) := by
          simp [abs_spin_eq_one]
        rw [h1])
    simp_rw [integral_plusBoxLaw_eq] at ht
    exact ht
  -- Bound the infinite-volume limits of `n_α` and `E2`:
  have hlim_nα_lb :
      8 * (r : ℝ) ^ 3 * (criticalA r / H) ≤
      ∑ x ∈ closedCube 0 r, ∑ b ∈ B, uniformWeight (closedCube 0 r) x * plusPair β x b := by
    have hpt : ∀ x b : Site, spontMag β ^ 2 ≤ plusPair β x b := fun x b => by
      have h := hT_nn x b; unfold truncPair at h; linarith
    calc 8 * (r : ℝ) ^ 3 * (criticalA r / H)
        ≤ (B.card : ℝ) * spontMag β ^ 2 := by
          rw [hm_sq]; exact mul_le_mul_of_nonneg_right hB_card_lb (by positivity)
      _ = (∑ x ∈ closedCube 0 r, uniformWeight (closedCube 0 r) x) *
            (∑ _b ∈ B, spontMag β ^ 2) := by
          rw [hw0_sum, one_mul, Finset.sum_const, nsmul_eq_mul]
      _ = ∑ x ∈ closedCube 0 r, ∑ _b ∈ B, uniformWeight (closedCube 0 r) x * spontMag β ^ 2 := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _
      _ ≤ ∑ x ∈ closedCube 0 r, ∑ b ∈ B, uniformWeight (closedCube 0 r) x * plusPair β x b :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun b _ =>
            mul_le_mul_of_nonneg_left (hpt x b) (hw0_nn x)
  have hlim_nα_ub :
      (∑ x ∈ closedCube 0 r, ∑ b ∈ B, uniformWeight (closedCube 0 r) x * plusPair β x b) ≤
      27 * (1 + 2 * C_tp) * (r : ℝ) ^ 3 * criticalA r := by
    have hinner : ∀ x : Site, ∑ b ∈ B, plusPair β x b ≤ 27 * (1 + 2 * C_tp) * (r : ℝ) ^ 3 * criticalA r := by
      intro x
      have h1 : ∑ b ∈ B, plusPair β x b =
          (B.card : ℝ) * (spontMag β ^ 2 + ∑ b ∈ B, uniformWeight B b * truncPair β x b) := by
        have htp_sum : (B.card : ℝ) * (∑ b ∈ B, uniformWeight B b * truncPair β x b) =
            ∑ b ∈ B, truncPair β x b := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b hb => ?_
          unfold uniformWeight; rw [if_pos hb]
          rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_pos.mpr (Finset.card_pos.mpr hB_ne)).ne', one_mul]
        rw [mul_add, htp_sum]
        have hm_sum : (B.card : ℝ) * spontMag β ^ 2 = ∑ _b ∈ B, spontMag β ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
        rw [hm_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun b _ => by unfold truncPair; ring
      rw [h1]
      have hm_le_A : spontMag β ^ 2 ≤ criticalA r := by
        rw [hm_sq]; exact div_le_self hA_pos.le hH_ge1
      have htp_le := htp_B B (uniformWeight B) hwB_nn hwB_sum hwB_dens x
      calc (B.card : ℝ) * (spontMag β ^ 2 + ∑ b ∈ B, uniformWeight B b * truncPair β x b)
          ≤ (27 * (r : ℝ) ^ 3) * (criticalA r + C_tp * 2 * criticalA r) :=
            mul_le_mul hB_card_ub (add_le_add hm_le_A htp_le)
              (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun b _ => mul_nonneg (hwB_nn b) (hT_nn x b)))
              (by positivity)
        _ = 27 * (1 + 2 * C_tp) * (r : ℝ) ^ 3 * criticalA r := by ring
    calc ∑ x ∈ closedCube 0 r, ∑ b ∈ B, uniformWeight (closedCube 0 r) x * plusPair β x b
        = ∑ x ∈ closedCube 0 r, uniformWeight (closedCube 0 r) x * (∑ b ∈ B, plusPair β x b) :=
          Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ x ∈ closedCube 0 r, uniformWeight (closedCube 0 r) x *
            (27 * (1 + 2 * C_tp) * (r : ℝ) ^ 3 * criticalA r) :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hinner x) (hw0_nn x)
      _ = 27 * (1 + 2 * C_tp) * (r : ℝ) ^ 3 * criticalA r := by
          rw [← Finset.sum_mul, hw0_sum, one_mul]
  have hlim_E2_ub :
      plusExpect β (fun τ => (∑ b ∈ B, (1 : ℝ) * spin (τ b)) ^ 2) ≤
      729 * (1 + C_D_1) * (r : ℝ) ^ 6 * criticalA r := by
    have hmom := (plusState_fourth_moment_le_sq_second hβ hplus htrans B (fun _ => 1)
      (fun _ _ => zero_le_one)).1
    dsimp only at hmom
    rw [hmom]
    have hsum1 : ∑ _b ∈ B, (1 : ℝ) = (B.card : ℝ) := by simp
    rw [hsum1]
    have htp_B2 : (∑ x ∈ B, ∑ y ∈ B, (1 : ℝ) * (1 : ℝ) * truncPair β x y) =
        (B.card : ℝ) ^ 2 * (∑ x ∈ B, ∑ y ∈ B, uniformWeight B x * uniformWeight B y * truncPair β x y) := by
      have hcard_ne : (B.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Finset.card_pos.mpr hB_ne)).ne'
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y hy => ?_
      unfold uniformWeight
      rw [if_pos hx, if_pos hy, sq]
      field_simp [hcard_ne]
    rw [htp_B2]
    have hm_le_A : spontMag β ^ 2 ≤ criticalA r := by
      rw [hm_sq]; exact div_le_self hA_pos.le hH_ge1
    have hvar_B := hfactc_B B (uniformWeight B) hwB_nn hwB_sum hwB_dens
    have hB2_ub : (B.card : ℝ) ^ 2 ≤ 729 * (r : ℝ) ^ 6 := by
      calc (B.card : ℝ) ^ 2 ≤ (27 * (r : ℝ) ^ 3) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hB_card_ub 2
        _ = 729 * (r : ℝ) ^ 6 := by ring
    calc (B.card : ℝ) ^ 2 * spontMag β ^ 2 +
          (B.card : ℝ) ^ 2 * (∑ x ∈ B, ∑ y ∈ B, uniformWeight B x * uniformWeight B y * truncPair β x y)
        = (B.card : ℝ) ^ 2 * (spontMag β ^ 2 +
            ∑ x ∈ B, ∑ y ∈ B, uniformWeight B x * uniformWeight B y * truncPair β x y) := by ring
      _ ≤ (729 * (r : ℝ) ^ 6) * (criticalA r + C_D_1 * criticalA r) :=
          mul_le_mul hB2_ub (add_le_add hm_le_A hvar_B)
            (add_nonneg (sq_nonneg _)
              (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
                mul_nonneg (mul_nonneg (hwB_nn x) (hwB_nn y)) (hT_nn x y)))
            (by positivity)
      _ = 729 * (1 + C_D_1) * (r : ℝ) ^ 6 * criticalA r := by ring
  -- Finite-box sequences converging to the LHS and RHS of the unit-cube inequality:
  let lhs_box (n : ℕ) : ℝ :=
    ∑ a ∈ B, ∑ x₁ ∈ closedCube 0 R_100, ∑ x₂ ∈ closedCube 0 R_100,
      η x₁ x₂ *
        (plusBoxExpect β (cube n) (fun τ => spin (τ a) * (spin (τ x₁) * spin (τ x₂))) -
          plusBoxExpect β (cube n) (fun τ => spin (τ a)) *
            plusBoxExpect β (cube n) (fun τ => spin (τ x₁) * spin (τ x₂)))
  let rhs_box (n : ℕ) : ℝ :=
    C_join * (criticalA r / bondNorm (r : ℝ)) *
      (∑ a ∈ B,
        (plusBoxExpect β (cube n) (fun τ => spin (τ a) * (spin (τ 0) * spin (τ (Pi.single 0 1)))) -
          plusBoxExpect β (cube n) (fun τ => spin (τ a)) *
            plusBoxExpect β (cube n) (fun τ => spin (τ 0) * spin (τ (Pi.single 0 1))))) +
    H ^ (-(40 : ℝ)) * nα_box n * nα'_box n
  have ht_lhs : Tendsto lhs_box atTop
      (𝓝 (∑ a ∈ B, ∑ x₁ ∈ closedCube 0 R_100, ∑ x₂ ∈ closedCube 0 R_100,
        η x₁ x₂ * H_cov β a x₁ x₂)) :=
    tendsto_finset_sum B fun a _ =>
      tendsto_finset_sum _ fun x₁ _ =>
        tendsto_finset_sum _ fun x₂ _ => (ht_cov3 a x₁ x₂).const_mul _
  have hedge_eq : edgeSpin (0, 0) = (fun σ : Site → Bool => spin (σ 0) * spin (σ (Pi.single 0 1))) := by
    funext σ; unfold edgeSpin; simp
  have ht_rhs_lim : Tendsto rhs_box atTop
      (𝓝 (C_join * (criticalA r / bondNorm (r : ℝ)) *
        (∑ a ∈ B, ProbabilityTheory.covariance (fun σ : Site → Bool => spin (σ a))
          (edgeSpin (0, 0)) (plusState β : Measure (Site → Bool))) +
        H ^ (-(40 : ℝ)) *
          (∑ x ∈ closedCube 0 r, ∑ b ∈ B, uniformWeight (closedCube 0 r) x * plusPair β x b) *
          spontMag β)) := by
    have ht_b : Tendsto
        (fun n : ℕ => ∑ a ∈ B,
          (plusBoxExpect β (cube n) (fun τ => spin (τ a) * (spin (τ 0) * spin (τ (Pi.single 0 1)))) -
            plusBoxExpect β (cube n) (fun τ => spin (τ a)) *
              plusBoxExpect β (cube n) (fun τ => spin (τ 0) * spin (τ (Pi.single 0 1)))))
        atTop
        (𝓝 (∑ a ∈ B, ProbabilityTheory.covariance (fun σ : Site → Bool => spin (σ a))
          (edgeSpin (0, 0)) (plusState β : Measure (Site → Bool)))) := by
      rw [hedge_eq]
      exact tendsto_finset_sum B fun a _ => ht_cov3 a 0 (Pi.single 0 1)
    exact (ht_b.const_mul _).add ((ht_nα.const_mul _).mul ht_nα')
  have hmain_lim :
      (∑ a ∈ B, ∑ x₁ ∈ closedCube 0 R_100, ∑ x₂ ∈ closedCube 0 R_100,
        η x₁ x₂ * H_cov β a x₁ x₂) ≤
      C_join * (criticalA r / bondNorm (r : ℝ)) *
        (∑ a ∈ B, ProbabilityTheory.covariance (fun σ : Site → Bool => spin (σ a))
          (edgeSpin (0, 0)) (plusState β : Measure (Site → Bool))) +
      H ^ (-(40 : ℝ)) *
        (∑ x ∈ closedCube 0 r, ∑ b ∈ B, uniformWeight (closedCube 0 r) x * plusPair β x b) *
        spontMag β := by
    refine le_of_tendsto_of_tendsto ht_lhs ht_rhs_lim ?_
    let N_box : ℕ := max (B.sup supNorm + r + 5) (K₀ * r + R_100 + 20 * r + 10)
    have hev_nα : ∀ᶠ n : ℕ in atTop, 4 * (r : ℝ) ^ 3 * (criticalA r / H) ≤ nα_box n :=
      ht_nα.eventually (le_mem_nhds (by
        have : 0 < (r : ℝ) ^ 3 * (criticalA r / H) := by positivity
        linarith [hlim_nα_lb]))
    have hev_nα' : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) * spontMag β ≤ nα'_box n :=
      ht_nα'.eventually (le_mem_nhds (by linarith [hm_pos]))
    have hev_E2 : ∀ᶠ n : ℕ in atTop, E2_box n ≤ 2 * 729 * (1 + C_D_1) * (r : ℝ) ^ 6 * criticalA r :=
      ht_E2.eventually (ge_mem_nhds (by
        have : 0 < 729 * (1 + C_D_1) * (r : ℝ) ^ 6 * criticalA r := by positivity
        linarith [hlim_E2_ub]))
    filter_upwards [Filter.eventually_ge_atTop N_box, hev_nα, hev_nα', hev_E2] with
      n hn_big hnα_lb hnα'_lb hE2_ub
    set Λ := cube n with hΛ
    have hsub_Λ : ∀ R' : ℕ, R' ≤ n → closedCube 0 R' ⊆ Λ := fun R' hR' => by
      rw [hΛ, hcube_eq]
      exact AppA1Local261GProof.closedCube_mono 0 hR'
    have hB_sub_Λ : B ⊆ Λ := by
      rw [hΛ, hcube_eq]
      intro b hb
      refine (mem_closedCube_iff_supDist 0 b n).mpr ?_
      have h1 : supNorm b ≤ B.sup supNorm := Finset.le_sup hb
      have hd : supDist b 0 = supNorm b := by simp [supDist]
      dsimp [N_box] at hn_big; omega
    have hKr_sub : closedCube 0 (K₀ * r) ⊆ Λ := hsub_Λ _ (by dsimp [N_box] at hn_big; omega)
    have hR100_sub : closedCube 0 R_100 ⊆ Λ := hsub_Λ _ (by dsimp [N_box] at hn_big; omega)
    have h0r_sub : closedCube 0 r ⊆ Λ := hsub_Λ _ (by dsimp [N_box] at hn_big; omega)
    have h0_Λ : (0 : Site) ∈ Λ := h0r_sub (by simp [closedCube])
    have he1_Λ : (Pi.single 0 1 : Site) ∈ Λ := h0r_sub (by
      simp only [closedCube, Fintype.mem_piFinset, Finset.mem_Icc]
      intro d; by_cases hd : d = 0 <;> simp [hd] <;> omega)
    let F := plusBoxGhostGraph β hβ Λ
    obtain ⟨hF_exp, hF_p1, hF_p2, hF_hom⟩ := plusBoxGhostGraph_properties β hβ Λ
    rw [show plusBoxGhostGraph β hβ Λ = F from rfl] at hF_exp hF_p1 hF_p2
    let ι_Λ : Site → Option (Option Λ) :=
      fun x => if hx : x ∈ Λ then some (some ⟨x, hx⟩) else none
    have hHom_F : IsHomogeneousInCube F ι_Λ β 0 (K₀ * r) :=
      hF_hom (by nlinarith) hKr_sub fun x hx => by
        rw [hΛ, hcube_eq]
        exact (closedCube_neighbours_subset 0 (K₀ * r - 1) hx).trans
          (AppA1Local261GProof.closedCube_mono 0 (by dsimp [N_box] at hn_big; omega))
    let α : Option Λ → ℝ := fun o =>
      match o with
      | none => 0
      | some u => if u.1 ∈ B then 1 else 0
    let α' : Option Λ → ℝ := fun o =>
      match o with
      | none => 1
      | some _ => 0
    have hα_nn : ∀ o, 0 ≤ α o := by
      intro o
      cases o with
      | none => exact le_rfl
      | some u => by_cases hu : u.1 ∈ B <;> simp [α, hu]
    have hα'_nn : ∀ o, 0 ≤ α' o := fun o => by cases o <;> dsimp [α'] <;> positivity
    have hα_out : ∀ x ∈ closedCube 0 (10 * r), ∀ a, ι_Λ x = some a → α a = 0 ∧ α' a = 0 := by
      intro x hx10 a hι
      dsimp [ι_Λ] at hι
      split_ifs at hι with hxΛ
      · cases hι
        have hx_notB : x ∉ B := Finset.disjoint_right.mp hdisj hx10
        simp [α, α', hx_notB]
    -- Match `F.pairMeasure (embeddedUniform ι_Λ (closedCube 0 r)) α` with `nα_box n`
    -- and `F.pairMeasure ... α'` with `nα'_box n`:
    have hnα_eq : F.pairMeasure (embeddedUniform ι_Λ (closedCube 0 r)) α = nα_box n := by
      unfold FiniteGraph.pairMeasure
      rw [Fintype.sum_option]
      have hnone0 : embeddedUniform ι_Λ (closedCube 0 r) none = 0 := by
        unfold embeddedUniform embeddedWeight
        refine Finset.sum_eq_zero fun x hx => ?_
        have hxΛ : x ∈ Λ := h0r_sub hx
        simp [ι_Λ, hxΛ]
      rw [hnone0]
      simp only [zero_mul, Finset.sum_const_zero, zero_add]
      have hVz_some : ∀ u : Λ,
          embeddedUniform ι_Λ (closedCube 0 r) (some u) =
            if u.1 ∈ closedCube 0 r then uniformWeight (closedCube 0 r) u.1 else 0 := by
        intro u
        unfold embeddedUniform embeddedWeight
        by_cases hu : u.1 ∈ closedCube 0 r
        · rw [if_pos hu, Finset.sum_eq_single u.1
            (fun y hy hne => if_neg (by simp [ι_Λ, h0r_sub hy, Subtype.ext_iff, hne]))
            (fun hnot => absurd hu hnot)]
          simp [ι_Λ, u.2]
        · rw [if_neg hu]
          refine Finset.sum_eq_zero fun y hy => if_neg ?_
          have hne : y ≠ u.1 := fun h => hu (h ▸ hy)
          simp [ι_Λ, h0r_sub hy, Subtype.ext_iff, hne]
      simp_rw [hVz_some]
      have hinner : ∀ u : Λ,
          (∑ w : Option Λ,
            (if u.1 ∈ closedCube 0 r then uniformWeight (closedCube 0 r) u.1 else 0) * α w *
              F.pair (some u) w) =
          if u.1 ∈ closedCube 0 r then
            ∑ b ∈ B, uniformWeight (closedCube 0 r) u.1 *
              plusBoxExpect β Λ (fun τ => spin (τ u.1) * spin (τ b))
          else 0 := by
        intro u
        by_cases hu : u.1 ∈ closedCube 0 r
        · simp only [hu, ↓reduceIte]
          rw [Fintype.sum_option]
          simp only [α, mul_zero, zero_mul, zero_add, mul_ite_zero, mul_one, ite_zero_mul,
            hF_p2]
          rw [← Finset.sum_filter]
          exact Finset.sum_bij (fun (w : Λ) _ => w.1)
            (fun w hw => (Finset.mem_filter.mp hw).2)
            (fun w₁ _ w₂ _ h => Subtype.ext h)
            (fun b hb => ⟨⟨b, hB_sub_Λ hb⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, rfl⟩)
            (fun _ _ => rfl)
        · simp [hu]
      simp_rw [hinner]
      rw [← Finset.sum_filter]
      exact Finset.sum_bij (fun (u : Λ) _ => u.1)
        (fun u hu => (Finset.mem_filter.mp hu).2)
        (fun u₁ _ u₂ _ h => Subtype.ext h)
        (fun x hx => ⟨⟨x, h0r_sub hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩)
        (fun _ _ => rfl)
    have hnα'_eq : F.pairMeasure (embeddedUniform ι_Λ (closedCube 0 r)) α' = nα'_box n := by
      unfold FiniteGraph.pairMeasure
      rw [Fintype.sum_option]
      have hnone0 : embeddedUniform ι_Λ (closedCube 0 r) none = 0 := by
        unfold embeddedUniform embeddedWeight
        exact Finset.sum_eq_zero fun x hx => by simp [ι_Λ, h0r_sub hx]
      rw [hnone0]
      simp only [zero_mul, Finset.sum_const_zero, zero_add]
      have hVz_some : ∀ u : Λ,
          embeddedUniform ι_Λ (closedCube 0 r) (some u) =
            if u.1 ∈ closedCube 0 r then uniformWeight (closedCube 0 r) u.1 else 0 := by
        intro u; unfold embeddedUniform embeddedWeight
        by_cases hu : u.1 ∈ closedCube 0 r
        · rw [if_pos hu, Finset.sum_eq_single u.1
            (fun y hy hne => if_neg (by simp [ι_Λ, h0r_sub hy, Subtype.ext_iff, hne]))
            (fun hnot => absurd hu hnot)]
          simp [ι_Λ, u.2]
        · rw [if_neg hu]
          exact Finset.sum_eq_zero fun y hy => if_neg (by
            have hne : y ≠ u.1 := fun h => hu (h ▸ hy)
            simp [ι_Λ, h0r_sub hy, Subtype.ext_iff, hne])
      simp_rw [hVz_some]
      have hinner : ∀ u : Λ,
          (∑ w : Option Λ,
            (if u.1 ∈ closedCube 0 r then uniformWeight (closedCube 0 r) u.1 else 0) * α' w *
              F.pair (some u) w) =
          if u.1 ∈ closedCube 0 r then
            uniformWeight (closedCube 0 r) u.1 * plusBoxExpect β Λ (fun τ => spin (τ u.1))
          else 0 := by
        intro u
        rw [Fintype.sum_option]
        dsimp [α']
        simp only [mul_one, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, hF_p1]
        rw [ite_zero_mul]
      simp_rw [hinner, ← Finset.sum_filter]
      exact Finset.sum_bij (fun (u : Λ) _ => u.1)
        (fun u hu => (Finset.mem_filter.mp hu).2)
        (fun u₁ _ u₂ _ h => Subtype.ext h)
        (fun x hx => ⟨⟨x, h0r_sub hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩)
        (fun _ _ => rfl)
    -- Second-moment identities for `α` and `α'`:
    have hspin_beq : ∀ b₁ b₂ : Bool, spin (b₁ == b₂) = spin b₁ * spin b₂ := by
      intro b₁ b₂; cases b₁ <;> cases b₂ <;> norm_num [spin]
    have hprod_αα' : ∀ σ : Option Λ → Bool,
        linearSpin α σ * linearSpin α' σ =
          ∑ a ∈ B, spin (extend Λ (fun u => σ (some u) == σ none) a) := by
      intro σ
      have hα'1 : linearSpin α' σ = spin (σ none) := by
        unfold linearSpin; rw [Fintype.sum_option]; dsimp [α']; simp
      rw [hα'1]
      unfold linearSpin; rw [Fintype.sum_option]; dsimp [α]
      rw [zero_mul, zero_add, Finset.sum_mul]
      have h1 : (∑ u : Λ, (if u.1 ∈ B then (1 : ℝ) else 0) * spin (σ (some u)) * spin (σ none)) =
          ∑ u ∈ Finset.univ.filter (fun u : Λ => u.1 ∈ B), spin (σ (some u) == σ none) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun u _ => ?_
        split_ifs
        · rw [one_mul, ← hspin_beq]
        · simp
      refine h1.trans ?_
      exact Finset.sum_bij (fun (u : Λ) _ => u.1)
        (fun u hu => (Finset.mem_filter.mp hu).2)
        (fun u₁ _ u₂ _ h => Subtype.ext h)
        (fun a ha => ⟨⟨a, hB_sub_Λ ha⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩)
        (fun u _ => by simp [extend, u.2])
    have hexp_α2 : F.expect (fun σ => linearSpin α σ ^ 2) = E2_box n := by
      dsimp [E2_box]; unfold plusBoxExpect boxExpect
      rw [← hF_exp (fun ξ => (∑ b ∈ B, (1 : ℝ) * spin (extend Λ ξ b)) ^ 2)]
      congr 1; funext σ
      have h1 := hprod_αα' σ
      have hα'1 : linearSpin α' σ = spin (σ none) := by
        unfold linearSpin; rw [Fintype.sum_option]; dsimp [α']; simp
      rw [hα'1] at h1
      have hmul : (linearSpin α σ * spin (σ none)) ^ 2 = linearSpin α σ ^ 2 := by
        rw [mul_pow]; have : spin (σ none) ^ 2 = 1 := by cases σ none <;> norm_num [spin]
        rw [this, mul_one]
      rw [← hmul, h1]
      congr 1; exact Finset.sum_congr rfl fun _ _ => (one_mul _).symm
    have hexp_α'2 : F.expect (fun σ => linearSpin α' σ ^ 2) = 1 := by
      have hpt : (fun σ : Option Λ → Bool => linearSpin α' σ ^ 2) = (fun _ => (1 : ℝ)) := by
        funext σ
        have hα'1 : linearSpin α' σ = spin (σ none) := by
          unfold linearSpin; rw [Fintype.sum_option]; dsimp [α']; simp
        rw [hα'1]; cases σ none <;> norm_num [spin]
      unfold FiniteGraph.expect
      rw [hpt, gibbsMean_const]
    -- Verify floor conditions `(A.9)` on `F`:
    have hfl_α :
        H ^ (-(2 : ℝ)) * √(criticalA r) * √(F.expect (fun σ => linearSpin α σ ^ 2)) ≤
        F.pairMeasure (embeddedUniform ι_Λ (closedCube 0 r)) α := by
      rw [hexp_α2, hnα_eq]
      refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hE2_ub) (by positivity)).trans ?_
      have hsqrt_eq : √(2 * 729 * (1 + C_D_1) * (r : ℝ) ^ 6 * criticalA r) =
          27 * √(2 * (1 + C_D_1)) * (r : ℝ) ^ 3 * √(criticalA r) := by
        have hrew : 2 * 729 * (1 + C_D_1) * (r : ℝ) ^ 6 * criticalA r =
            (27 * (r : ℝ) ^ 3) ^ 2 * ((2 * (1 + C_D_1)) * criticalA r) := by ring
        rw [hrew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
          Real.sqrt_mul (by positivity)]
        ring
      rw [hsqrt_eq]
      have hprod_A :
          H ^ (-(2 : ℝ)) * √(criticalA r) * (27 * √(2 * (1 + C_D_1)) * (r : ℝ) ^ 3 * √(criticalA r)) =
          (27 * √(2 * (1 + C_D_1)) / H) * ((r : ℝ) ^ 3 * (criticalA r / H)) := by
        rw [Real.rpow_neg hH_pos.le, Real.rpow_two]
        have hAsq : √(criticalA r) * √(criticalA r) = criticalA r := Real.mul_self_sqrt hA_pos.le
        calc (H ^ 2)⁻¹ * √(criticalA r) * (27 * √(2 * (1 + C_D_1)) * (r : ℝ) ^ 3 * √(criticalA r))
            = (27 * √(2 * (1 + C_D_1)) * (r : ℝ) ^ 3 * (√(criticalA r) * √(criticalA r))) * (H ^ 2)⁻¹ := by ring
          _ = (27 * √(2 * (1 + C_D_1)) / H) * ((r : ℝ) ^ 3 * (criticalA r / H)) := by
              rw [hAsq, sq]; field_simp [hH_pos.ne']
      rw [hprod_A]
      have hrat_le4 : 27 * √(2 * (1 + C_D_1)) / H ≤ 4 := by
        rw [div_le_iff₀ hH_pos]; linarith
      exact (mul_le_mul_of_nonneg_right hrat_le4 (by positivity)).trans (by linarith [hnα_lb])
    have hfl_α' :
        H ^ (-(2 : ℝ)) * √(criticalA r) * √(F.expect (fun σ => linearSpin α' σ ^ 2)) ≤
        F.pairMeasure (embeddedUniform ι_Λ (closedCube 0 r)) α' := by
      rw [hexp_α'2, Real.sqrt_one, mul_one, hnα'_eq]
      have hm_eq : spontMag β = H ^ (-(1 / 2 : ℝ)) * √(criticalA r) := by
        have h1 : spontMag β = √(criticalA r / H) := by
          rw [← hm_sq, Real.sqrt_sq hm_pos.le]
        rw [h1, Real.sqrt_div hA_pos.le, div_eq_inv_mul, Real.rpow_neg hH_pos.le,
          ← Real.sqrt_eq_rpow]
      have hpow_le : H ^ (-(2 : ℝ)) ≤ (1 / 2 : ℝ) * H ^ (-(1 / 2 : ℝ)) := by
        have h1 : H ^ (-(2 : ℝ)) = H ^ (-(3 / 2 : ℝ)) * H ^ (-(1 / 2 : ℝ)) := by
          rw [← Real.rpow_add hH_pos]; norm_num
        have h2 : H ^ (-(3 / 2 : ℝ)) ≤ (1 / 2 : ℝ) := by
          have hle1 : H ^ (-(3 / 2 : ℝ)) ≤ H ^ (-(1 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hH_ge1 (by norm_num)
          rw [Real.rpow_neg_one] at hle1
          exact hle1.trans ((inv_anti₀ zero_lt_two hH_ge2).trans_eq (by norm_num))
        rw [h1]
        exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hH_pos.le _)
      calc H ^ (-(2 : ℝ)) * √(criticalA r)
          ≤ ((1 / 2 : ℝ) * H ^ (-(1 / 2 : ℝ))) * √(criticalA r) :=
            mul_le_mul_of_nonneg_right hpow_le (Real.sqrt_nonneg _)
        _ = (1 / 2 : ℝ) * spontMag β := by rw [hm_eq]; ring
        _ ≤ nα'_box n := hnα'_lb
    -- Apply `hjoin_β` on `F`:
    have hjoin_res := hjoin_β F ι_Λ (some ⟨0, h0_Λ⟩) (some ⟨Pi.single 0 1, he1_Λ⟩)
      hHom_F (by simp [ι_Λ, h0_Λ]) (by simp [ι_Λ, he1_Λ])
      η hη_nn hη_supp hη_sum hη₁_dens hη₂_dens
      α α' hα_nn hα'_nn hα_out hfl_α hfl_α'
    -- Identify `F.cov ... X_η` with `lhs_box n` and `RHS` with `rhs_box n`:
    have hlhs_eq :
        F.cov (fun σ => linearSpin α σ * linearSpin α' σ)
          (fun σ => ∑ x ∈ closedCube 0 R_100, ∑ y ∈ closedCube 0 R_100,
            η x y * match ι_Λ x, ι_Λ y with
              | some vx, some vy => spin (σ vx) * spin (σ vy)
              | _, _ => 0) = lhs_box n := by
      have hXη_ghost : ∀ σ : Option Λ → Bool,
          (∑ x ∈ closedCube 0 R_100, ∑ y ∈ closedCube 0 R_100,
            η x y * match ι_Λ x, ι_Λ y with
              | some vx, some vy => spin (σ vx) * spin (σ vy)
              | _, _ => 0) =
          ∑ x ∈ closedCube 0 R_100, ∑ y ∈ closedCube 0 R_100,
            η x y * (spin (extend Λ (fun u => σ (some u) == σ none) x) *
              spin (extend Λ (fun u => σ (some u) == σ none) y)) := by
        intro σ
        refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
        have hxΛ := hR100_sub hx
        have hyΛ := hR100_sub hy
        simp only [ι_Λ, hxΛ, hyΛ, ↓reduceDIte, extend, hspin_beq]
        have hsq : spin (σ none) * spin (σ none) = 1 := spin_mul_self (σ none)
        calc η x y * (spin (σ (some ⟨x, hxΛ⟩)) * spin (σ (some ⟨y, hyΛ⟩)))
            = η x y * (spin (σ (some ⟨x, hxΛ⟩)) * spin (σ (some ⟨y, hyΛ⟩)) *
                (spin (σ none) * spin (σ none))) := by rw [hsq, mul_one]
          _ = _ := by ring
      simp only [FiniteGraph.cov, gibbsCov]
      have hm1 : gibbsMean F.J (fun _ => 0)
          (fun σ => (linearSpin α σ * linearSpin α' σ) *
            ∑ x ∈ closedCube 0 R_100, ∑ y ∈ closedCube 0 R_100,
              η x y * match ι_Λ x, ι_Λ y with
                | some vx, some vy => spin (σ vx) * spin (σ vy) | _, _ => 0) =
          ∑ a ∈ B, ∑ x ∈ closedCube 0 R_100, ∑ y ∈ closedCube 0 R_100,
            η x y * plusBoxExpect β Λ (fun τ => spin (τ a) * (spin (τ x) * spin (τ y))) := by
        have hrew := hF_exp (fun ξ =>
          (∑ a ∈ B, spin (extend Λ ξ a)) *
          (∑ x ∈ closedCube 0 R_100, ∑ y ∈ closedCube 0 R_100,
            η x y * (spin (extend Λ ξ x) * spin (extend Λ ξ y))))
        simp only [FiniteGraph.expect] at hrew
        have hcongr : (fun σ : Option Λ → Bool =>
            (∑ a ∈ B, spin (extend Λ (fun u => σ (some u) == σ none) a)) *
            (∑ x ∈ closedCube 0 R_100, ∑ y ∈ closedCube 0 R_100,
              η x y * (spin (extend Λ (fun u => σ (some u) == σ none) x) *
                spin (extend Λ (fun u => σ (some u) == σ none) y)))) =
            (fun σ => (linearSpin α σ * linearSpin α' σ) *
              ∑ x ∈ closedCube 0 R_100, ∑ y ∈ closedCube 0 R_100,
                η x y * match ι_Λ x, ι_Λ y with
                  | some vx, some vy => spin (σ vx) * spin (σ vy) | _, _ => 0) := by
          funext σ; rw [hprod_αα' σ, hXη_ghost σ]
        rw [hcongr] at hrew
        rw [hrew]
        unfold plusBoxExpect boxExpect
        have hlin : (fun ξ : Λ → Bool =>
            (∑ a ∈ B, spin (extend Λ ξ a)) *
            (∑ x ∈ closedCube 0 R_100, ∑ y ∈ closedCube 0 R_100,
              η x y * (spin (extend Λ ξ x) * spin (extend Λ ξ y)))) =
            (fun ξ => ∑ a ∈ B, ∑ x ∈ closedCube 0 R_100, ∑ y ∈ closedCube 0 R_100,
              η x y * (spin (extend Λ ξ a) * (spin (extend Λ ξ x) * spin (extend Λ ξ y)))) := by
          funext ξ; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ => by ring
        rw [hlin, gibbsMean_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [gibbsMean_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [gibbsMean_sum]
        exact Finset.sum_congr rfl fun y _ => gibbsMean_const_mul _ _ _ _
      have hm2 : gibbsMean F.J (fun _ => 0) (fun σ => linearSpin α σ * linearSpin α' σ) =
          ∑ a ∈ B, plusBoxExpect β Λ (fun τ => spin (τ a)) := by
        have hrew := hF_exp (fun ξ => ∑ a ∈ B, spin (extend Λ ξ a))
        simp only [FiniteGraph.expect] at hrew
        have hcongr : (fun σ : Option Λ → Bool =>
            ∑ a ∈ B, spin (extend Λ (fun u => σ (some u) == σ none) a)) =
            (fun σ => linearSpin α σ * linearSpin α' σ) := by
          funext σ; exact (hprod_αα' σ).symm
        rw [hcongr] at hrew; rw [hrew]
        unfold plusBoxExpect boxExpect
        exact gibbsMean_sum _ _ B _
      have hm3 : gibbsMean F.J (fun _ => 0)
          (fun σ => ∑ x ∈ closedCube 0 R_100, ∑ y ∈ closedCube 0 R_100,
            η x y * match ι_Λ x, ι_Λ y with
              | some vx, some vy => spin (σ vx) * spin (σ vy) | _, _ => 0) =
          ∑ x ∈ closedCube 0 R_100, ∑ y ∈ closedCube 0 R_100,
            η x y * plusBoxExpect β Λ (fun τ => spin (τ x) * spin (τ y)) := by
        have hrew := hF_exp (fun ξ =>
          ∑ x ∈ closedCube 0 R_100, ∑ y ∈ closedCube 0 R_100,
            η x y * (spin (extend Λ ξ x) * spin (extend Λ ξ y)))
        simp only [FiniteGraph.expect] at hrew
        have hcongr : (fun σ : Option Λ → Bool =>
            ∑ x ∈ closedCube 0 R_100, ∑ y ∈ closedCube 0 R_100,
              η x y * (spin (extend Λ (fun u => σ (some u) == σ none) x) *
                spin (extend Λ (fun u => σ (some u) == σ none) y))) =
            (fun σ => ∑ x ∈ closedCube 0 R_100, ∑ y ∈ closedCube 0 R_100,
              η x y * match ι_Λ x, ι_Λ y with
                | some vx, some vy => spin (σ vx) * spin (σ vy) | _, _ => 0) := by
          funext σ; exact (hXη_ghost σ).symm
        rw [hcongr] at hrew; rw [hrew]
        unfold plusBoxExpect boxExpect
        rw [gibbsMean_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [gibbsMean_sum]
        exact Finset.sum_congr rfl fun y _ => gibbsMean_const_mul _ _ _ _
      rw [hm1, hm2, hm3]
      simp only [lhs_box, Λ]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ =>
        Finset.sum_congr rfl fun y _ => by ring
    have hrhs_bond_eq :
        F.cov (fun σ => linearSpin α σ * linearSpin α' σ)
          (fun σ => spin (σ (some ⟨0, h0_Λ⟩)) * spin (σ (some ⟨Pi.single 0 1, he1_Λ⟩))) =
        ∑ a ∈ B,
          (plusBoxExpect β Λ (fun τ => spin (τ a) * (spin (τ 0) * spin (τ (Pi.single 0 1)))) -
            plusBoxExpect β Λ (fun τ => spin (τ a)) *
              plusBoxExpect β Λ (fun τ => spin (τ 0) * spin (τ (Pi.single 0 1)))) := by
      simp only [FiniteGraph.cov, gibbsCov]
      have hbond_ghost : ∀ σ : Option Λ → Bool,
          spin (σ (some ⟨0, h0_Λ⟩)) * spin (σ (some ⟨Pi.single 0 1, he1_Λ⟩)) =
          spin (extend Λ (fun u => σ (some u) == σ none) 0) *
            spin (extend Λ (fun u => σ (some u) == σ none) (Pi.single 0 1)) := by
        intro σ
        simp only [extend, h0_Λ, he1_Λ, ↓reduceDIte, hspin_beq]
        have hsq : spin (σ none) * spin (σ none) = 1 := spin_mul_self (σ none)
        calc spin (σ (some ⟨0, h0_Λ⟩)) * spin (σ (some ⟨Pi.single 0 1, he1_Λ⟩))
            = spin (σ (some ⟨0, h0_Λ⟩)) * spin (σ (some ⟨Pi.single 0 1, he1_Λ⟩)) *
                (spin (σ none) * spin (σ none)) := by rw [hsq, mul_one]
          _ = _ := by ring
      have hm1 : gibbsMean F.J (fun _ => 0)
          (fun σ => (linearSpin α σ * linearSpin α' σ) *
            (spin (σ (some ⟨0, h0_Λ⟩)) * spin (σ (some ⟨Pi.single 0 1, he1_Λ⟩)))) =
          ∑ a ∈ B, plusBoxExpect β Λ (fun τ => spin (τ a) * (spin (τ 0) * spin (τ (Pi.single 0 1)))) := by
        have hrew := hF_exp (fun ξ =>
          (∑ a ∈ B, spin (extend Λ ξ a)) *
            (spin (extend Λ ξ 0) * spin (extend Λ ξ (Pi.single 0 1))))
        simp only [FiniteGraph.expect] at hrew
        have hcongr : (fun σ : Option Λ → Bool =>
            (∑ a ∈ B, spin (extend Λ (fun u => σ (some u) == σ none) a)) *
              (spin (extend Λ (fun u => σ (some u) == σ none) 0) *
                spin (extend Λ (fun u => σ (some u) == σ none) (Pi.single 0 1)))) =
            (fun σ => (linearSpin α σ * linearSpin α' σ) *
              (spin (σ (some ⟨0, h0_Λ⟩)) * spin (σ (some ⟨Pi.single 0 1, he1_Λ⟩)))) := by
          funext σ; rw [hprod_αα' σ, hbond_ghost σ]
        rw [hcongr] at hrew; rw [hrew]
        unfold plusBoxExpect boxExpect
        simp_rw [Finset.sum_mul]
        exact gibbsMean_sum _ _ B _
      have hm2 : gibbsMean F.J (fun _ => 0) (fun σ => linearSpin α σ * linearSpin α' σ) =
          ∑ a ∈ B, plusBoxExpect β Λ (fun τ => spin (τ a)) := by
        have hrew := hF_exp (fun ξ => ∑ a ∈ B, spin (extend Λ ξ a))
        simp only [FiniteGraph.expect] at hrew
        have hcongr : (fun σ : Option Λ → Bool =>
            ∑ a ∈ B, spin (extend Λ (fun u => σ (some u) == σ none) a)) =
            (fun σ => linearSpin α σ * linearSpin α' σ) := by
          funext σ; exact (hprod_αα' σ).symm
        rw [hcongr] at hrew; rw [hrew]
        unfold plusBoxExpect boxExpect
        exact gibbsMean_sum _ _ B _
      have hm3 : gibbsMean F.J (fun _ => 0)
          (fun σ => spin (σ (some ⟨0, h0_Λ⟩)) * spin (σ (some ⟨Pi.single 0 1, he1_Λ⟩))) =
          plusBoxExpect β Λ (fun τ => spin (τ 0) * spin (τ (Pi.single 0 1))) :=
        hF_p2 ⟨0, h0_Λ⟩ ⟨Pi.single 0 1, he1_Λ⟩
      rw [hm1, hm2, hm3, Finset.sum_mul, ← Finset.sum_sub_distrib]
    rw [hrhs_bond_eq, hnα_eq, hnα'_eq] at hjoin_res
    refine le_trans ?_ hjoin_res
    refine le_of_eq (hlhs_eq.symm.trans ?_)
    refine congrArg (F.cov (fun σ => linearSpin α σ * linearSpin α' σ)) ?_
    funext σ
    refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
    have hxΛ := hR100_sub hx
    have hyΛ := hR100_sub hy
    simp only [ι_Λ, hxΛ, hyΛ, ↓reduceDIte]
  refine hmain_lim.trans (add_le_add le_rfl ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlim_nα_ub hm_pos.le)
    (Real.rpow_nonneg hH_pos.le _)

end AppA2OrderPropA14
end IsingOrderedGap
