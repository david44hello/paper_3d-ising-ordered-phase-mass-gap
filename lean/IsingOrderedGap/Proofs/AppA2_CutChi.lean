-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Earlier material and modification notices are listed in NOTICE.
module

public import IsingOrderedGap.Proofs.AppA2_ChiJoin

@[expose] public section

set_option autoImplicit false

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators ENNReal

namespace IsingOrderedGap.AppA2OrderPropA14


private lemma cutY_uniform_nn (B : Finset Site) (x : Site) :
    0 ≤ uniformWeight B x := by
  unfold uniformWeight
  split
  · exact inv_nonneg.mpr (Nat.cast_nonneg _)
  · exact le_rfl

private lemma cutY_uniform_sum (B : Finset Site) (hB : 0 < (B.card : ℝ)) :
    ∑ x ∈ B, uniformWeight B x = 1 := by
  unfold uniformWeight
  rw [Finset.sum_congr rfl fun x hx => if_pos hx, Finset.sum_const,
    nsmul_eq_mul]
  exact mul_inv_cancel₀ hB.ne'

set_option maxHeartbeats 600000 in
/-- Every cell meeting `Q_{10r}` lies in `Q_{12r}`. The remaining
cells are disjoint and their combined `H^(-40)` factor is at most one. -/
private lemma cutY_cover {r L : ℕ} {H : ℝ}
    (hH : 2 ≤ H) (hL : L = ⌊H ^ (8 : ℝ) * (r : ℝ)⌋₊) :
    ∃ I : Finset Site,
      (∀ k ∈ I, Disjoint (unitCubeCell r k) (closedCube 0 (10 * r))) ∧
      Set.PairwiseDisjoint (↑I) (unitCubeCell r) ∧
      closedCube 0 (4 * L) ⊆
        closedCube 0 (12 * r) ∪ I.biUnion (unitCubeCell r) ∧
      (I.card : ℝ) * H ^ (-(40 : ℝ)) ≤ 1 := by
  classical
  let j : ℕ := 4 * L / (2 * r + 1)
  let I : Finset Site := (cube (j + 1)).filter fun k =>
    Disjoint (unitCubeCell r k) (closedCube 0 (10 * r))
  have hpw : Set.PairwiseDisjoint (↑I) (unitCubeCell r) :=
    fun k _ l _ hkl => (unitCubeCell_partition r (4 * L)).2.1 k l hkl
  refine ⟨I, fun k hk => (Finset.mem_filter.mp hk).2, hpw, ?_, ?_⟩
  · intro a ha
    have ha' : a ∈ (cube (j + 1)).biUnion (unitCubeCell r) :=
      (unitCubeCell_partition r (4 * L)).2.2 ha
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
      exact (mem_closedCube_iff_supDist 0 a (12 * r)).mpr
        ((supDist_triangle a b 0).trans (by omega))
  · have hHpos : 0 < H := lt_of_lt_of_le zero_lt_two hH
    have hH1 : 1 ≤ H := by linarith only [hH]
    have h8 : (1 : ℝ) ≤ H ^ 8 := one_le_pow₀ hH1
    have hL' : (L : ℝ) ≤ H ^ 8 * (r : ℝ) := by
      rw [hL, Real.rpow_ofNat H 8]
      exact Nat.floor_le (by positivity)
    have hj : j * (2 * r + 1) ≤ 4 * L := Nat.div_mul_le_self _ _
    have hj' : (j : ℝ) * (2 * (r : ℝ) + 1) ≤ 4 * (L : ℝ) := by
      exact_mod_cast hj
    have hj_le : (j : ℝ) ≤ 2 * H ^ 8 := by
      apply le_of_mul_le_mul_right _ (show 0 < 2 * (r : ℝ) + 1 by positivity)
      linarith only [hj', hL', h8]
    have hsub : I ⊆ cube (j + 1) := Finset.filter_subset _ _
    have hcard : (I.card : ℝ) ≤ ((cube (j + 1)).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub)
    have hcube : cube (j + 1) = closedCube 0 (j + 1) := by
      unfold cube closedCube
      simp
    rw [Real.rpow_neg hHpos.le, Real.rpow_ofNat H 40,
      mul_inv_le_iff₀ (pow_pos hHpos 40), one_mul]
    refine hcard.trans ?_
    rw [hcube, card_closedCube_eq]
    push_cast
    calc
      (2 * ((j : ℝ) + 1) + 1) ^ 3 ≤ (7 * H ^ 8) ^ 3 :=
        pow_le_pow_left₀ (by positivity) (by linarith only [hj_le, h8]) 3
      _ = (7 : ℝ) ^ 3 * H ^ 24 := by ring
      _ ≤ H ^ 16 * H ^ 24 :=
        mul_le_mul_of_nonneg_right
          ((show (7 : ℝ) ^ 3 ≤ 2 ^ 16 by norm_num).trans
            (pow_le_pow_left₀ (by norm_num) hH 16)) (by positivity)
      _ = H ^ 40 := by ring

set_option maxHeartbeats 600000 in
/-- The near contribution is bounded uniformly in the two endpoints. -/
private lemma cutY_near {β C_tp : ℝ} {r : ℕ}
    (hr1 : 1 ≤ r) (hC_tp : 1 ≤ C_tp)
    (hm_pos : 0 < spontMag β) (hA_pos : 0 < criticalA r)
    (hm2A : spontMag β ^ 2 ≤ criticalA r)
    (htp_B : ∀ (S : Finset Site) (w : Site → ℝ),
      (∀ y, 0 ≤ w y) → (∑ y ∈ S, w y = 1) →
      (∀ y ∈ S, w y ≤ 1 / (r : ℝ) ^ 3) →
      ∀ x : Site, ∑ y ∈ S, w y * truncPair β x y ≤ C_tp * 2 * criticalA r)
    (hH_pair : ∀ a x y : Site,
      H_cov β a x y ≤ (plusPair β a x + plusPair β a y) * spontMag β)
    (x y : Site) :
    ∑ a ∈ closedCube 0 (12 * r), H_cov β a x y ≤
      2 * 25 ^ 3 * (1 + 2 * C_tp) * (r : ℝ) ^ 3 * criticalA r * spontMag β := by
  let B := closedCube 0 (12 * r)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hCtp_pos : 0 < C_tp := lt_of_lt_of_le zero_lt_one hC_tp
  have hBcard : (r : ℝ) ^ 3 ≤ (B.card : ℝ) ∧
      (B.card : ℝ) ≤ (25 * (r : ℝ)) ^ 3 := by
    dsimp only [B]
    rw [card_closedCube_eq]
    push_cast
    have hr' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
    exact ⟨pow_le_pow_left₀ hr_pos.le (by linarith only [hr']) 3,
      pow_le_pow_left₀ (by positivity) (by linarith only [hr']) 3⟩
  have hBpos : 0 < (B.card : ℝ) :=
    lt_of_lt_of_le (pow_pos hr_pos 3) hBcard.1
  have hBdens : ∀ a ∈ B, uniformWeight B a ≤ 1 / (r : ℝ) ^ 3 := by
    intro a ha
    unfold uniformWeight
    rw [if_pos ha, one_div]
    exact inv_anti₀ (pow_pos hr_pos 3) hBcard.1
  have hpair (u : Site) :
      ∑ a ∈ B, plusPair β a u ≤
        25 ^ 3 * (1 + 2 * C_tp) * (r : ℝ) ^ 3 * criticalA r := by
    have htp := htp_B B (uniformWeight B) (cutY_uniform_nn B)
      (cutY_uniform_sum B hBpos) hBdens u
    have heq : (∑ a ∈ B, plusPair β a u) =
        (B.card : ℝ) *
          (spontMag β ^ 2 + ∑ a ∈ B, uniformWeight B a * truncPair β u a) := by
      have hconst : (B.card : ℝ) * spontMag β ^ 2 =
          ∑ _a ∈ B, spontMag β ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
      rw [mul_add, hconst, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a ha => ?_
      have hcomm : plusPair β a u = plusPair β u a := by
        unfold plusPair
        exact congrArg (plusExpect β) (funext fun σ => mul_comm _ _)
      unfold uniformWeight
      rw [if_pos ha, ← mul_assoc, mul_inv_cancel₀ hBpos.ne', one_mul, hcomm]
      unfold truncPair
      ring
    rw [heq]
    calc
      _ ≤ (B.card : ℝ) * (criticalA r + C_tp * 2 * criticalA r) :=
        mul_le_mul_of_nonneg_left (add_le_add hm2A htp) hBpos.le
      _ ≤ (25 * (r : ℝ)) ^ 3 * (criticalA r + C_tp * 2 * criticalA r) :=
        mul_le_mul_of_nonneg_right hBcard.2 (by positivity)
      _ = _ := by ring
  calc
    _ ≤ ∑ a ∈ B, (plusPair β a x + plusPair β a y) * spontMag β :=
      Finset.sum_le_sum fun a _ => hH_pair a x y
    _ ≤ _ := by
      rw [← Finset.sum_mul, Finset.sum_add_distrib]
      refine (mul_le_mul_of_nonneg_right
        (add_le_add (hpair x) (hpair y)) hm_pos.le).trans_eq ?_
      ring

set_option maxHeartbeats 1800000 in
/-- Proposition A.14, Step 4. Apply the unit-cube join directly to the
product of the two uniform laws on `Q_{30s}`. Summing the bond terms
over the disjoint far cells requires only one derivative estimate.

The explicit constant is `C_Y = (2 * 25^3 + 27) * (1 + 2 * C_tp)`.
The scale hypotheses imply `1 ≤ r`. No additional upper bound on `4 * L`
or on `deriv spontMag β` is needed. -/
theorem prop_A_14_Y_le
    {β C_join C_D_1 C_tp : ℝ} {K₀ r s L : ℕ}
    (hβ : 0 ≤ β) (hK₀ : 1000 ≤ K₀)
    (hC_join : 0 < C_join) (hCD1 : 0 < C_D_1) (hC_tp : 1 ≤ C_tp)
    (hplus : Tendsto (fun n : ℕ => plusBoxLaw β (cube n) 0)
      atTop (𝓝 (plusState β)))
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
        (∀ x ∈ closedCube 0 R_100, (∑ y ∈ closedCube 0 R_100, η x y) ≤
          64 / (ϱ_rel * (r : ℝ)) ^ 3) →
        (∀ y ∈ closedCube 0 R_100, (∑ x ∈ closedCube 0 R_100, η x y) ≤
          64 / (ϱ_rel * (r : ℝ)) ^ 3) →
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
    (hs : s = ⌊H ^ (-(1 : ℝ) / 200) * (r : ℝ)⌋₊)
    (hL : L = ⌊H ^ (8 : ℝ) * (r : ℝ)⌋₊)
    (hϱr_ge2 : 2 ≤ H ^ (-(1 : ℝ) / 200) * (r : ℝ))
    (h100ϱ_le1 : 100 * H ^ (-(1 : ℝ) / 200) ≤ 1)
    (hH_pair : ∀ a x y : Site,
      H_cov β a x y ≤ (plusPair β a x + plusPair β a y) * spontMag β)
    (hH_nn : ∀ a x y : Site, 0 ≤ H_cov β a x y)
    (hbond : ∀ S : Finset Site,
      (∑ a ∈ S, ProbabilityTheory.covariance (fun σ : Site → Bool => spin (σ a))
        (edgeSpin (0, 0)) (plusState β : Measure (Site → Bool))) ≤
          deriv spontMag β) :
    (∑ a ∈ closedCube 0 (4 * L),
      ∑ x ∈ closedCube 0 (30 * s), ∑ y ∈ closedCube 0 (30 * s),
        uniformWeight (closedCube 0 (30 * s)) x *
          uniformWeight (closedCube 0 (30 * s)) y * H_cov β a x y) ≤
      (2 * (25 : ℝ) ^ 3 + 27) * (1 + 2 * C_tp) *
        (r : ℝ) ^ 3 * criticalA r * spontMag β +
      C_join * (criticalA r / bondNorm (r : ℝ)) * deriv spontMag β := by
  classical
  rw [neg_div] at hs hϱr_ge2 h100ϱ_le1
  let ϱ : ℝ := H ^ (-(1 / 200 : ℝ))
  change s = ⌊ϱ * (r : ℝ)⌋₊ at hs
  change 2 ≤ ϱ * (r : ℝ) at hϱr_ge2
  change 100 * ϱ ≤ 1 at h100ϱ_le1
  have hϱr_pos : 0 < ϱ * (r : ℝ) := lt_of_lt_of_le zero_lt_two hϱr_ge2
  have hr1 : 1 ≤ r := by
    have hsmall : ϱ ≤ 1 := by linarith only [h100ϱ_le1]
    have hr' : (1 : ℝ) ≤ (r : ℝ) :=
      ((show (1 : ℝ) ≤ 2 by norm_num).trans hϱr_ge2).trans
        (mul_le_of_le_one_left (Nat.cast_nonneg _) hsmall)
    exact_mod_cast hr'
  have hm2A : spontMag β ^ 2 ≤ criticalA r := by
    calc
      _ = criticalA r / H := by rw [hH_def, div_div_cancel₀ hA_pos.ne']
      _ ≤ criticalA r := div_le_self hA_pos.le (by linarith only [hH_ge2])

  -- Extend both uniform laws by zero from Q_{30s} to the join cube.
  let B := closedCube 0 (30 * s)
  let R_100 : ℕ := ⌊100 * ϱ * (r : ℝ)⌋₊
  let Q := closedCube 0 R_100
  have hs_ub : (s : ℝ) ≤ ϱ * (r : ℝ) := by
    rw [hs]
    exact Nat.floor_le hϱr_pos.le
  have hs_lb : ϱ * (r : ℝ) < (s : ℝ) + 1 := by
    rw [hs]
    exact Nat.lt_floor_add_one _
  have h30s : 30 * s ≤ R_100 := by
    refine Nat.le_floor ?_
    push_cast
    linarith only [hs_ub, hϱr_pos]
  have hBQ : B ⊆ Q := AppA1Local261GProof.closedCube_mono 0 h30s
  have hBcard : (ϱ * (r : ℝ)) ^ 3 ≤ (B.card : ℝ) := by
    dsimp only [B]
    rw [card_closedCube_eq]
    push_cast
    exact pow_le_pow_left₀ hϱr_pos.le
      (by linarith only [hs_lb, hϱr_ge2]) 3
  have hBpos : 0 < (B.card : ℝ) :=
    lt_of_lt_of_le (pow_pos hϱr_pos 3) hBcard
  have hdens (x : Site) :
      uniformWeight B x ≤ 64 / (ϱ * (r : ℝ)) ^ 3 := by
    unfold uniformWeight
    split
    · rw [← one_div]
      exact (one_div_le_one_div_of_le (pow_pos hϱr_pos 3) hBcard).trans
        (div_le_div_of_nonneg_right (by norm_num) (pow_pos hϱr_pos 3).le)
    · exact div_nonneg (by norm_num) (pow_pos hϱr_pos 3).le
  have hw_sum : ∑ x ∈ Q, uniformWeight B x = 1 := by
    exact (Finset.sum_subset (f := uniformWeight B) hBQ
      (fun x _ hx => by simp [uniformWeight, hx])).symm.trans
        (cutY_uniform_sum B hBpos)

  let η (x y : Site) : ℝ := uniformWeight B x * uniformWeight B y
  have hη_nn (x y : Site) : 0 ≤ η x y :=
    mul_nonneg (cutY_uniform_nn B x) (cutY_uniform_nn B y)
  have hη_supp (x y : Site) (hne : η x y ≠ 0) : x ∈ Q ∧ y ∈ Q := by
    refine ⟨hBQ ?_, hBQ ?_⟩
    · by_contra hx
      exact hne (by simp [η, uniformWeight, hx])
    · by_contra hy
      exact hne (by simp [η, uniformWeight, hy])
  have hrow (x : Site) : (∑ y ∈ Q, η x y) = uniformWeight B x := by
    dsimp only [η]
    rw [← Finset.mul_sum, hw_sum, mul_one]
  have hcol (y : Site) : (∑ x ∈ Q, η x y) = uniformWeight B y := by
    dsimp only [η]
    rw [← Finset.sum_mul, hw_sum, one_mul]
  have hη_sum : ∑ x ∈ Q, ∑ y ∈ Q, η x y = 1 := by
    simp_rw [hrow]
    exact hw_sum
  have hη₁ (x : Site) (_hx : x ∈ Q) :
      (∑ y ∈ Q, η x y) ≤ 64 / (ϱ * (r : ℝ)) ^ 3 :=
    (hrow x).trans_le (hdens x)
  have hη₂ (y : Site) (_hy : y ∈ Q) :
      (∑ x ∈ Q, η x y) ≤ 64 / (ϱ * (r : ℝ)) ^ 3 :=
    (hcol y).trans_le (hdens y)

  let F (a : Site) : ℝ :=
    ∑ x ∈ Q, ∑ y ∈ Q, η x y * H_cov β a x y
  have hF_nn (a : Site) : 0 ≤ F a :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
      mul_nonneg (hη_nn x y) (hH_nn a x y)
  have hext (a : Site) :
      (∑ x ∈ B, ∑ y ∈ B, η x y * H_cov β a x y) = F a := by
    dsimp only [F]
    calc
      _ = ∑ x ∈ B, ∑ y ∈ Q, η x y * H_cov β a x y := by
        refine Finset.sum_congr rfl fun x _ => ?_
        refine Finset.sum_subset hBQ ?_
        intro y _ hy
        simp [η, uniformWeight, hy]
      _ = _ := by
        refine Finset.sum_subset hBQ ?_
        intro x _ hx
        simp [η, uniformWeight, hx]

  -- Average the endpoint-uniform near estimate against η.
  let D : ℝ :=
    2 * 25 ^ 3 * (1 + 2 * C_tp) * (r : ℝ) ^ 3 * criticalA r * spontMag β
  have hnear : ∑ a ∈ closedCube 0 (12 * r), F a ≤ D := by
    calc
      _ = ∑ x ∈ Q, ∑ y ∈ Q, η x y *
            (∑ a ∈ closedCube 0 (12 * r), H_cov β a x y) := by
        simp_rw [Finset.mul_sum]
        exact (Finset.sum_comm_cycle
          (s := Q) (t := Q) (u := closedCube 0 (12 * r))
          (f := fun x y a => η x y * H_cov β a x y)).symm
      _ ≤ ∑ x ∈ Q, ∑ y ∈ Q, η x y * D := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        exact mul_le_mul_of_nonneg_left
          (cutY_near hr1 hC_tp hm_pos hA_pos hm2A htp_B hH_pair x y)
          (hη_nn x y)
      _ = D := by
        simp_rw [← Finset.sum_mul]
        rw [hη_sum, one_mul]

  -- Join each far cell and apply the bond bound to their disjoint union.
  obtain ⟨I, hdisj, hpw, hcover, hcount⟩ := cutY_cover (r := r) hH_ge2 hL
  let S := I.biUnion (unitCubeCell r)
  let edgeCov (a : Site) : ℝ :=
    ProbabilityTheory.covariance (fun σ : Site → Bool => spin (σ a))
      (edgeSpin (0, 0)) (plusState β : Measure (Site → Bool))
  let J : ℝ := C_join * (criticalA r / bondNorm (r : ℝ))
  let E : ℝ :=
    27 * (1 + 2 * C_tp) * (r : ℝ) ^ 3 * criticalA r * spontMag β
  have hJ : 0 ≤ J :=
    mul_nonneg hC_join.le (div_nonneg hA_pos.le hd_pos.le)
  have hE : 0 ≤ E := by
    have hCtp_pos : 0 < C_tp := lt_of_lt_of_le zero_lt_one hC_tp
    dsimp only [E]
    positivity
  have hcell (k : Site) (hk : k ∈ I) :
      (∑ a ∈ unitCubeCell r k, F a) ≤
        J * (∑ a ∈ unitCubeCell r k, edgeCov a) + H ^ (-(40 : ℝ)) * E := by
    exact prop_A_9_unitCube_plusState hβ hr1 hK₀ hC_join hCD1 hC_tp
      hplus htrans hT_nn hm_pos hA_pos hd_pos hfactc_B htp_B
      H hH_def hH_ge2 hH_fl hjoin_β
      η hη_nn hη_supp hη_sum hη₁ hη₂ (unitCubeCenter r k) (hdisj k hk)
  have hbond_S : (∑ a ∈ S, edgeCov a) ≤ deriv spontMag β := hbond S
  have hfar : ∑ a ∈ S, F a ≤ J * deriv spontMag β + E := by
    have hsum := Finset.sum_le_sum hcell
    rw [Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul] at hsum
    calc
      _ ≤ J * (∑ a ∈ S, edgeCov a) +
            (I.card : ℝ) * (H ^ (-(40 : ℝ)) * E) := by
        dsimp only [S]
        rw [Finset.sum_biUnion hpw, Finset.sum_biUnion hpw]
        exact hsum
      _ ≤ J * deriv spontMag β + E := by
        rw [← mul_assoc (I.card : ℝ)]
        exact add_le_add (mul_le_mul_of_nonneg_left hbond_S hJ)
          (mul_le_of_le_one_left hE hcount)

  -- Overlap between the near cube and the far union is harmless.
  calc
    _ = ∑ a ∈ closedCube 0 (4 * L), F a :=
      Finset.sum_congr rfl fun a _ => hext a
    _ ≤ ∑ a ∈ closedCube 0 (12 * r) ∪ S, F a :=
      Finset.sum_le_sum_of_subset_of_nonneg hcover fun a _ _ => hF_nn a
    _ ≤ (∑ a ∈ closedCube 0 (12 * r), F a) + ∑ a ∈ S, F a := by
      rw [← Finset.sum_union_inter]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun a _ => hF_nn a)
    _ ≤ D + (J * deriv spontMag β + E) := add_le_add hnear hfar
    _ = _ := by
      dsimp only [D, J, E]
      ring

end IsingOrderedGap.AppA2OrderPropA14
