-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Earlier material and modification notices are listed in NOTICE.
module

public import IsingOrderedGap.Proofs.AppA2_Chi
public import IsingOrderedGap.Proofs.AppA2_CutFinite
public import IsingOrderedGap.Proofs.AppA2_CutScales
public import IsingOrderedGap.Proofs.AppA2_CutChi
public import IsingOrderedGap.Proofs.AppA2_CutScalar

/-! # The order lower bound from the block estimate in Appendix A.2 -/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped BigOperators

namespace IsingOrderedGap.AppA2OrderPropA14

/-- The conclusion of Proposition A.12. -/
def OrderBlockEstimate (δ : ℝ) : Prop :=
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
                    H ^ (-P)

set_option maxHeartbeats 1200000 in
/-- Proposition A.14, using the susceptibility bound deduced from Proposition A.12. -/
theorem prop_A_14_order_cut_of_block {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ)
    (hA : AppAFull.AppAPriorPaperCitations Δ E δ)
    (hblock : OrderBlockEstimate δ) :
    ∃ c₁ c_cut c₀ H₀_min : ℝ,
      0 < c₁ ∧ 0 < c_cut ∧ 0 < c₀ ∧ 1 ≤ H₀_min ∧
      ∀ᶠ (t : ℝ) in 𝓝[>] (0 : ℝ),
        let r : ℕ := ⌊c₀ * (firstExcessScale (criticalCoupling + 2 * t) δ : ℝ)⌋₊
        1 ≤ r ∧
        (c_cut ≤ t * energyResponse r) ∧
        ∀ᵐ β ∂(volume.restrict (Icc (criticalCoupling + t) (criticalCoupling + 2 * t))),
          let H := criticalA r / spontMag β ^ 2
          OrderMainAssembly.IsRegularOn t c₁ r β → H₀_min ≤ H →
          deriv spontMag β ≤ energyResponse r * spontMag β * H →
          c_cut * energyResponse r * criticalA r * H ^ (-(1 / 4 : ℝ)) ≤
            spontMag β * deriv spontMag β := by
  have hA1 := theorem_A_1_join_one h hA
  have hA2 := theorem_A_2_join_two h hA
  obtain ⟨c₁, cap, hc₁, hcap, _, hchi⟩ := prop_A_13_order_chi h hA1 hA2 hblock
  obtain ⟨cj, K₀, hcj, hK₀, hjoin⟩ := prop_A_9_order_join h hA1 hA2
  obtain ⟨Cj, C₅, Hj, hCj, hC₅, hHj, hj_ev⟩ :=
    hjoin 40 64 (by norm_num) (by norm_num)
  obtain ⟨KN, hKN, hsetting⟩ := order_setting_on_J h
  obtain ⟨C₁, hC₁, hfc_ev⟩ := fact_c_lowtemp_weighted_cov h (D_dens := 1) zero_lt_one
  obtain ⟨Cp, hCp, htp_ev⟩ := weighted_truncPair_le_of_density h
  obtain ⟨CA, hCA, hcmp⟩ := exists_criticalA_le_mul_of_le h
  obtain ⟨cs, Ccl, Ctail, Cd, Cb, K, P, hcs, hcl, ht, hd, hb, hk, hp, hcut_ev⟩ :=
    prop_A_14_after_cut h hA
  let CY : ℝ := (2 * (25 : ℝ) ^ 3 + 27) * (1 + 2 * Cp)
  have hCp0 := zero_lt_one.trans_le hCp
  have hCY : 0 < CY := by dsimp only [CY]; positivity
  obtain ⟨c, Hsc, hc, _, hscalar⟩ := prop_A_14_cut_scalar (zero_lt_one.trans_le hcl)
    (zero_lt_one.trans_le ht) hd (zero_lt_one.trans_le hb) (zero_lt_one.trans_le hk)
    (zero_lt_one.trans_le hp) hCY hCj (zero_lt_one.trans_le hCA)
  have hKNp := zero_lt_one.trans_le hKN
  obtain ⟨c₀, hc₀, hcap', hKN', hcj', hcs'⟩ :
      ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ cap ∧ c₀ ≤ 1 / (2 * KN) ∧
        c₀ * KN ≤ cj ∧ 9600 * (c₀ * KN) ≤ cs := by
    let c₀ := min (min cap (1 / (2 * KN))) (min (cj / KN) ((cs / 9600) / KN))
    have hc₀ : 0 < c₀ := lt_min (lt_min hcap (by positivity))
      (lt_min (by positivity) (by positivity))
    refine ⟨c₀, hc₀, (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _),
      (le_div_iff₀ hKNp).mp ((min_le_right _ _).trans (min_le_left _ _)), ?_⟩
    have h1 : c₀ * KN ≤ cs / 9600 :=
      (le_div_iff₀ hKNp).mp ((min_le_right _ _).trans (min_le_right _ _))
    linarith only [h1]
  obtain ⟨Hχ, _, hχ_ev⟩ := hchi c₀ hc₀ hcap'
  obtain ⟨cw, _, hcw, _, hset_ev⟩ := hsetting c₀ C₅ 10 hc₀ hKN' (by linarith) (by norm_num)
  let Hbase := max 100 ((100 : ℝ) ^ (200 : ℝ))
  let H₀ := max (max Hj Hχ) (max (max CA Hsc) (max Hbase (27 * √(2 * (1 + C₁)))))
  have hH₀ : 2 ≤ H₀ := hHj.trans ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨c₁, min cw c, c₀, H₀, hc₁, lt_min hcw hc, hc₀, one_le_two.trans hH₀, ?_⟩
  have hJ := eventually_Icc_of_nhdsWithin (h.upstream.plus_state_exists.and
    (h.upstream.plus_state_trans_inv.and (h.upstream.truncPair_nonneg.and
      ((H_cov_triangle_eventually h).and (hfc_ev.and (htp_ev.and (hj_ev.and hcut_ev)))))))
  filter_upwards [hχ_ev, hset_ev, hJ, h.upstream.ordered_bondsum_deriv]
    with t hχ hset hJt hbond
  intro r
  obtain ⟨hr10, hcw', _, hJset⟩ := hset
  have hr1 : 1 ≤ r := by omega
  refine ⟨hr1, (min_le_left _ _).trans hcw', ?_⟩
  rw [ae_restrict_iff' measurableSet_Icc] at hbond hχ ⊢
  filter_upwards [hbond, hχ] with β hb' hχ' hβJ
  intro H hreg hH₀H hderiv
  have hH2 := hH₀.trans hH₀H
  have hH1 := one_le_two.trans hH2
  have hH := zero_lt_one.trans_le hH1
  have hbds := hH₀H
  simp only [H₀, max_le_iff] at hbds
  obtain ⟨⟨hHjH, hHχ⟩, ⟨hCAH, hHsc⟩, hbase, hfl⟩ := hbds
  obtain ⟨hβgt, hm, hrKN, hrN, hHC⟩ := hJset β hβJ
  obtain ⟨hplus, htrans, hT, hhil, hfc, htp, hj, hcut⟩ := hJt β hβJ
  have hβ : 0 ≤ β := criticalCoupling_nonneg.trans hβgt.le
  have hr : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
  have hApos := h.critical.criticalA_pos r
  have hdpos := h.critical.bondNorm_pos (r : ℝ) (by exact_mod_cast hr1)
  let s : ℕ := ⌊H ^ (-(1 : ℝ) / 200) * (r : ℝ)⌋₊
  let L : ℕ := ⌊H ^ (8 : ℝ) * (r : ℝ)⌋₊
  have hHr : H ^ (2 : ℝ) ≤ (r : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hH1 hC₅).trans hHC
  obtain ⟨hρ, hρ', hs, hsr, hsL, hRL, hslow, hLlow, hLhi, hlog⟩ :=
    cut_scale_selection hbase hr1 hHr
  have hs' : 1 ≤ s := hs
  have hL' : 100 * s ≤ L := hsL
  have hAs := h.critical.criticalA_pos s
  have hcmp' := hcmp s r hs hsr
  have hmAs : spontMag β ^ 2 ≤ criticalA s := by
    have hmEq : H * spontMag β ^ 2 = criticalA r :=
      div_mul_cancel₀ _ (sq_pos_of_pos hm).ne'
    apply le_of_mul_le_mul_left _ hH
    rw [hmEq]
    exact hcmp'.trans (mul_le_mul_of_nonneg_right hCAH hAs.le)
  have hsize : ((9600 * s : ℕ) : ℝ) ≤ cs * (firstExcessScale β δ : ℝ) := by
    push_cast
    calc
      _ ≤ 9600 * (c₀ * KN * (firstExcessScale β δ : ℝ)) :=
          mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr hsr).trans hrKN) (by norm_num)
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hcs' (Nat.cast_nonneg _)
  have hχβ := hχ' hβJ hreg hHχ hderiv
  have hafter := hcut r s L H hm hmAs hH hlog hs hL' (hsr.trans hrN) hsize hRL hχβ
  have hHnn : ∀ a x y, 0 ≤ H_cov β a x y := fun a x y => (hhil a x y y).1
  have hYnn : 0 ≤ cutCubeSum β s L :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (mul_nonneg (cut_weight_nonneg _ _) (cut_weight_nonneg _ _)) (hHnn _ _ _)
  have hbβ := (hb' hβJ).2 (0, 0)
  have hm' : 0 ≤ deriv spontMag β := by simpa using hbβ ∅
  have hpair := (H_cov_properties hβ hplus htrans).2.2.2 h.appA1.exists_rc_model
  have hY : cutCubeSum β s L ≤ CY * (r : ℝ) ^ 3 * criticalA r * spontMag β +
      Cj * (criticalA r / bondNorm (r : ℝ)) * deriv spontMag β := by
    refine prop_A_14_Y_le hβ hK₀ hCj hC₁ hCp hplus htrans hT hm hApos hdpos
      ?_ ?_ H rfl hH2 hfl ?_ rfl rfl hρ hρ' hpair hHnn hbβ
    · intro S V hV hsum hdens
      simpa only [div_one] using (hfc r 1 S V hr1 hrN le_rfl hV hsum
        (by simpa only [one_mul] using hdens)).2
    · intro S V hV hsum hdens x
      simpa only [one_add_one_eq_two] using htp r S V 1 hr1 hrN zero_le_one hV hsum hdens x
    · intro V _ _ G ι vz vz' hhom hι0 hι1
      have hadj : Adjacent 0 (Pi.single 0 1) := by
        unfold Adjacent
        rw [Finset.sum_eq_single 0 (fun j _ hj' => by simp [hj'])
          (fun h0 => absurd (Finset.mem_univ _) h0)]
        simp
      have hrj := hrKN.trans (mul_le_mul_of_nonneg_right hcj' (Nat.cast_nonneg _))
      exact fun η hn hsupp hsum h₁ h₂ =>
        (hj G ι 0 (Pi.single 0 1) vz vz' r H hHjH hHC hrj hadj hhom hι0 hι1
          η hn hsupp hsum h₁ h₂).1
  have hfin := hscalar H r s L (spontMag β) (deriv spontMag β) (criticalA r)
    (criticalA s) (bondNorm (r : ℝ)) (cutCubeSum β s L)
    hHsc (Nat.cast_pos.mpr hs') (Nat.cast_pos.mpr (by omega)) hr hApos hAs hdpos
    hm hm' hYnn (Nat.cast_le.mpr hsr) hslow hLlow hLhi hcmp' rfl hH2 hlog hafter hY
  unfold energyResponse
  exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (min_le_right cw c) (by positivity)) hApos.le)
    (Real.rpow_nonneg hH.le _)) hfin

theorem theorem_A_8_of_block {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ)
    (hA : AppAFull.AppAPriorPaperCitations Δ E δ)
    (hblock : OrderBlockEstimate δ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᶠ β : ℝ in 𝓝[>] criticalCoupling,
        c * criticalA (firstExcessScale β δ) ≤ spontMag β ^ 2 ∧
        spontMag β ^ 2 ≤ C * criticalA (firstExcessScale β δ) :=
  OrderMainAssembly.order_main_of_prop_A_14 h (prop_A_14_order_cut_of_block h hA hblock)

end IsingOrderedGap.AppA2OrderPropA14
