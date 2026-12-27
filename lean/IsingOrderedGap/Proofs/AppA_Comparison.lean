-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Earlier material and modification notices are listed in NOTICE.
module

public import IsingOrderedGap.Proofs.AppA_LossMatrix
public import IsingOrderedGap.Proofs.AppA_A3BandCut
public import IsingOrderedGap.Proofs.AppA_A4Harnack
public import IsingOrderedGap.Proofs.AppA_A5LossMoment
public import IsingOrderedGap.Proofs.AppA_A6GhostBounds
public import IsingOrderedGap.Proofs.AppA_A7Density
public import IsingOrderedGap.Proofs.AppA_A7Bounds
import all IsingOrderedGap.Proofs.AppA_Identities
import all IsingOrderedGap.Proofs.AppA_LossMatrix

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators ENNReal

namespace IsingOrderedGap.AppAFull

/-! #### 4.4 Comparison inputs `AppAPriorPaperCitations` & Lemmas A.3–A.7 -/

/-- Previously published results used for Appendix A. The two joining
arguments are supplied separately. -/
structure AppAPriorPaperCitations (Δ E δ : ℝ) : Prop where
  /-- LowTemp v4, lines 2008–2037, proves the local folding average for equal
  couplings inside the intact cube. See also Ordered v5, source l. 1014.
  The paper's arbitrary-exterior ordered-phase reflection Harnack inequality (`Therm` Lemma 8.4 /
  Lemmas A.3–A.4, `therm_lem_8_4_harnack`) is discharged locally in `Proofs/AppA_A4Harnack.lean`. -/
  lowtemp_fold_average : HuangFoldAverage
  /-- **`Huang` eq. `(2.8)` (`Therm` two-visit / `LowTemp` eq. `(A.4)`):**
  verbatim generic finite-graph two-visit random-current Cauchy–Schwarz inequality (`HuangTwoVisit`). -/
  huang_eq_2_8_two_visit : HuangTwoVisit
  /-- **`Huang` Theorem 4.6 / eq. `(4.13)` (`LowTemp` eq. `(A.7)`):**
  verbatim generic finite-graph positive-prediction inequality (`HuangPositivePrediction`).
  Combined with `huang_eq_2_4_2_7_visits`, The paper's ordered-phase band-cut and subgraph-pin
  inequalities (`therm_ordered_band_and_pin`, Lemma A.3) are discharged locally in
  `Proofs/AppA_A3Pass.lean`, `Proofs/AppA_A3DSS.lean`, and `Proofs/AppA_A3BandCut.lean`. -/
  huang_thm_4_6_pos_pred : HuangPositivePrediction
  /-- **`Huang` eqs. `(2.4), (2.7)` (`LowTemp` lines 1184–1187):**
  verbatim generic finite-graph one-visit identity and two-visit upper bound (`HuangVisitMoments`). -/
  huang_eq_2_4_2_7_visits : HuangVisitMoments
  /-- **`Ordered` Lemma 5.2(iv) (`v5` Appendix C, adapting `Huang` Lemma 12.1):**
  generic finite-graph two-copy quadratic exponential moment bound (`OrderedExpQuadMoment`).
  The paper's `(J1)` pair upper bound, band-loss trace bound `Tr((B G_F)²) ≤ C |I|`, and
  block Cauchy–Schwarz / Schur operator-norm bound `‖G_F^{1/2} B G_F^{1/2}‖_op ≤ C` are
  discharged locally in `Proofs/AppA_A5LossMoment.lean`; Lemma A.6 ghost bounds are discharged
  locally in `Proofs/AppA_A6GhostBounds.lean`. -/
  ordered_lem_5_2_iv_exp_quad : OrderedExpQuadMoment
  /-- **`Hot` Lemma 3.1(3) lifted to heated couplings by Part Eight v2 Proposition 4.1 steps 1–2:**
  large-scale homogeneous-lattice heated energy OPE (`HotHeatedLatticeOPE`).
  The `Q_{3r}(z)` marginal density `D` is discharged locally in `AppA_A7Density.lean`, the
  `L²(μ)` conditional bond norm `‖u‖₂ ≤ C_u d_r` is discharged locally in `AppA_A7Bounds.lean`
  from `Stage1PublishedInputs` (Part Eight Prop. 4.1(i)–(ii)), and the finite-graph transfer of
  Lemma A.7 is proved locally in `AppA1_Local261GProof.lemma_A_7_join_bond`. -/
  hot_lem_3_1_3_heated_ope : HotHeatedLatticeOPE δ
  /-- **Part Eight v2 Proposition 4.1 steps 1 & 4 (`limit3:heated`):**
  verbatim homogeneous-lattice smooth-ball spin-average covariance lower bound and Wick `L²` bound
  (`PartEightHeatedBondSpinCov`). -/
  part8_prop_4_1_step4_cov : PartEightHeatedBondSpinCov δ

/-- **Lemma A.3 (`join:transfer`, Band Cut & Subgraph Pin Inequality on Arbitrary-Exterior `F`):**
Combines `lem_A_3_join_shift` (`(A.3)`) with `therm_ordered_band_and_pin` to provide the uniform
band-cut inequality `(a)`, subgraph pin inequality `(b)` (`(A.28)`), and shift bound `(A.3)` on any
finite ferromagnetic graph `F` homogeneous in `Q_{C₂ r}(z)` (`60 ≤ C₂`, `(C₂ * r : ℝ) ≤ cstar * N`). -/
theorem lem_A_3_band_cut {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ)
    (hPrior : AppAPriorPaperCitations Δ E δ) :
    let pMinus : ℝ := (1 + 2 * Δ) / 2
    ∃ cstar P' C_band C_shift ν₀ : ℝ,
      0 < cstar ∧ 1 ≤ P' ∧ 1 ≤ C_band ∧ 0 < C_shift ∧ 0 < ν₀ ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        let N := firstExcessScale β δ
        ∀ {V : Type} [Fintype V] [DecidableEq V] (F : FiniteGraph V) (ι : Site → Option V)
          (z : Site) (C₂ r : ℕ),
          60 ≤ C₂ → 1 ≤ r → ((C₂ * r : ℕ) : ℝ) ≤ cstar * (N : ℝ) →
          IsHomogeneousInCube F ι β z (C₂ * r) →
          -- (1) Shift bound eq. `(A.3)` (`join:shift`)
          (∀ (z' y y' : Site) (m u v j : ℕ) (vy vy' : V),
            1 ≤ u → m = 2 ^ j * u → m ≤ 20 * r →
            closedCube z' u ⊆ closedCube z (20 * r) →
            y ∈ closedCube z' u → y' ∈ closedCube z' u →
            supDist y y' ≤ 2 * v →
            ι y = some vy → ι y' = some vy' →
            let B_u := closedCube z' u
            let α_Bu := embeddedUniform ι B_u
            |F.pairMeasure (fun a => if a = vy then 1 else 0) α_Bu -
             F.pairMeasure (fun a => if a = vy' then 1 else 0) α_Bu| ≤
              C_shift * ((v : ℝ) / (u : ℝ) + (2 : ℝ) ^ (-(pMinus * (j : ℝ)))) * criticalA u) ∧
          -- (2) Band cut `(a)` & pin inequality `(b)` for any band `Q_{20 m}(z') ⊆ Q_{C₂ r}(z)`
          (∀ (J : FiniteGraph V) (z' : Site) (m : ℕ),
            J.IsSubgraph F → 1 ≤ m →
            closedCube z' (20 * m) ⊆ closedCube z (C₂ * r) →
            let K := bandLoss F J ι z' m ν₀
            let Vm := embeddedUniform ι (bandSet z' m)
            (∀ (x : Site) (vx j : V), x ∈ closedCube z' m → ι x = some vx →
              (∀ y ∈ closedCube z' (8 * m - 1), ι y ≠ some j) →
              J.pair vx j ≤ C_band * K ^ P' *
                J.pairMeasure (fun v => if v = vx then 1 else 0) Vm *
                J.pairMeasure (fun v => if v = j then 1 else 0) Vm / criticalA m) ∧
            (∀ (P_set : Finset V) (j : V),
              P_set.Nonempty →
              (∀ p ∈ P_set, ∃ x ∈ closedCube z' m, ι x = some p) →
              (∀ y ∈ closedCube z' (8 * m - 1), ι y ≠ some j) →
              J.condMeanOnConst P_set true (fun σ => spin (σ j)) ≤
                C_band * K ^ P' * J.pairMeasure (fun v => if v = j then 1 else 0) Vm /
                  √(criticalA m))) := by
  intro pMinus
  obtain ⟨cstar₁, C_shift, hc₁, hC_sh, hev_sh⟩ := lem_A_3_join_shift h
  obtain ⟨cstar₂, P', C_band, ν₀, hc₂, hP', hC_b, hν₀, hev_bp⟩ :=
    therm_ordered_band_and_pin_of_huang h hPrior.huang_thm_4_6_pos_pred hPrior.huang_eq_2_4_2_7_visits
  refine ⟨min cstar₁ cstar₂, P', C_band, C_shift, ν₀,
    lt_min hc₁ hc₂, hP', hC_b, hC_sh, hν₀, ?_⟩
  filter_upwards [hev_sh, hev_bp] with β hshβ hbpβ
  intro N V _ _ F ι z C₂ r hC₂ hr1 hC2r_N hHom
  have hN1 : ((C₂ * r : ℕ) : ℝ) ≤ cstar₁ * (N : ℝ) :=
    hC2r_N.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg N))
  have hN2 : ((C₂ * r : ℕ) : ℝ) ≤ cstar₂ * (N : ℝ) :=
    hC2r_N.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg N))
  refine ⟨fun z' y y' m u v j vy vy' hu1 hm_eq hm_20r hBu hy hy' hdist hιy hιy' =>
    hshβ F ι z z' y y' C₂ r m u v j vy vy' hC₂ hr1 hN1 hu1 hm_eq hm_20r hHom hBu hy hy' hdist hιy hιy',
    fun J z' m hJF hm1 hsub_20m => ?_⟩
  have hHom_z' : IsHomogeneousInCube F ι β z' (20 * m) :=
    isHomogeneousInCube_mono (by omega : 1 ≤ 20 * m) hsub_20m hHom
  have h20m_le_C2r : 20 * m ≤ C₂ * r := by
    have hcard := Finset.card_le_card hsub_20m
    rw [card_closedCube_eq, card_closedCube_eq] at hcard
    by_contra hgt
    have : (2 * (C₂ * r) + 1) ^ 3 < (2 * (20 * m) + 1) ^ 3 :=
      Nat.pow_lt_pow_left (by omega) (by norm_num)
    omega
  have h20m_N : ((20 * m : ℕ) : ℝ) ≤ cstar₂ * (N : ℝ) :=
    (Nat.cast_le.mpr h20m_le_C2r).trans hN2
  exact hbpβ F J ι z' m hm1 h20m_N hHom_z' hJF

/-- **Lemma A.4 (`join:rows`, Far Marks Harnack & Conditional-Mean Bounds):**
For `r₀ = 20`, `κ = 1 / 20`, and `F` homogeneous in `Q_{C₂ r}(z)` (`60 ≤ C₂`, `20 ≤ r`,
`(C₂ * r : ℝ) ≤ cstar * N`), and every finite measure `α ≥ 0` on vertices of `F` outside
`Q_{2 r}(z)` (`N_α = F.pairMeasure V_{Q_r(z)} α`):
1. `N_α / C_rows ≤ ∑ a, α a * F.pair vx a ∧ ∑ a, α a * F.pair vx a ≤ C_rows * N_α` for all
   `x ∈ Q_r(z)` (`ι x = some vx`),
2. For every spin assignment `η` on `P_κ = ι(Q_{r / 20}(z))`, the conditional mean of
   `S_α = linearSpin α` on `F` given `η` satisfies `|E_F[S_α | η]| ≤ C_rows * N_α / √(criticalA r)`. -/
theorem lem_A_4_two_currents {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ)
    (hPrior : AppAPriorPaperCitations Δ E δ) :
    ∃ cstar C_rows : ℝ, 0 < cstar ∧ 1 ≤ C_rows ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        let N := firstExcessScale β δ
        ∀ {V : Type} [Fintype V] [DecidableEq V] (F : FiniteGraph V) (ι : Site → Option V)
          (z : Site) (C₂ r : ℕ) (α : V → ℝ),
          60 ≤ C₂ → 20 ≤ r → ((C₂ * r : ℕ) : ℝ) ≤ cstar * (N : ℝ) →
          IsHomogeneousInCube F ι β z (C₂ * r) →
          (∀ a, 0 ≤ α a) →
          (∀ x ∈ closedCube z (2 * r), ∀ vx, ι x = some vx → α vx = 0) →
          let V_Qr := embeddedUniform ι (closedCube z r)
          let N_α := F.pairMeasure V_Qr α
          let P_κ : Finset V := embeddedFinset ι (closedCube z (r / 20))
          (∀ (x : Site) (vx : V), x ∈ closedCube z r → ι x = some vx →
            N_α / C_rows ≤ (∑ a : V, α a * F.pair vx a) ∧
            (∑ a : V, α a * F.pair vx a) ≤ C_rows * N_α) ∧
          (∀ η : {v : V // v ∈ P_κ} → Bool,
            |gibbsMean (fun u w : {v : V // v ∉ P_κ} => F.J u.1 w.1)
              (inducedField (fun v => v ∉ P_κ) F.J (fun _ => 0)
                (fun q : {v : V // ¬ (v ∉ P_κ)} => η ⟨q.1, Decidable.of_not_not q.2⟩))
              (fun ξ => ∑ a : {v : V // v ∉ P_κ}, α a.1 * spin (ξ a))| ≤
              C_rows * N_α / √(criticalA r)) := by
  let pMinus : ℝ := (1 + 2 * Δ) / 2
  let pPlus : ℝ := (2 * Δ + 3 / 2) / 2
  have hpM1 : 1 < pMinus := by dsimp [pMinus]; linarith [h.critical.delta_gt]
  have hpM2 : pMinus < 2 * Δ := by dsimp [pMinus]; linarith [h.critical.delta_gt]
  have hpP1 : 2 * Δ < pPlus := by dsimp [pPlus]; linarith [h.critical.delta_lt]
  have hpP2 : pPlus < 3 / 2 := by dsimp [pPlus]; linarith [h.critical.delta_lt]
  obtain ⟨c_A, C_A, hc_A, hC_A, _, hA_ratio⟩ :=
    h.critical.critical_pair_bounds pMinus pPlus hpM1 hpM2 hpP1 hpP2
  obtain ⟨cstar_h, C_harn, hc_h, hC_h, hev_harn⟩ :=
    therm_lem_8_4_harnack_of_huang h hPrior.lowtemp_fold_average hPrior.huang_eq_2_8_two_visit
  obtain ⟨cstar_b, P', C_band, _, ν₀, hc_b, _, hC_b, _, _, hev_band⟩ := lem_A_3_band_cut h hPrior
  let C_rows : ℝ := max (C_harn ^ 2) (C_band * C_harn ^ 2 * √(c_A⁻¹))
  have hC_rows1 : 1 ≤ C_rows :=
    (one_le_pow₀ hC_h).trans (le_max_left _ _)
  refine ⟨min cstar_h cstar_b, C_rows, lt_min hc_h hc_b, hC_rows1, ?_⟩
  filter_upwards [hev_harn, hev_band] with β hharnβ hbandβ
  intro N V _ _ F ι z C₂ r α hC₂ hr20 hC2r_N hHom hα_nn hα_out V_Qr N_α P_κ
  have h60r : 60 * r ≤ C₂ * r := Nat.mul_le_mul_right r hC₂
  have hNh : ((C₂ * r : ℕ) : ℝ) ≤ cstar_h * (N : ℝ) :=
    hC2r_N.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg N))
  have hNb : ((C₂ * r : ℕ) : ℝ) ≤ cstar_b * (N : ℝ) :=
    hC2r_N.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg N))
  -- Step 1: Single-vertex Harnack ratio `F.pair vx a ≤ C_harn ^ 2 * F.pair vy a` across `closedCube z r`
  have hs_pos : 1 ≤ (r + 1) / 2 := by omega
  let s_mid : ℕ := (r + 1) / 2
  have hpair_harn : ∀ (x y : Site) (vx vy a : V),
      x ∈ closedCube z r → y ∈ closedCube z r →
      ι x = some vx → ι y = some vy →
      (∀ q ∈ closedCube z (2 * r), ι q ≠ some a) →
      F.pair vx a ≤ C_harn ^ 2 * F.pair vy a := by
    intro x y vx vy a hx hy hιx hιy ha_out
    have hz_in : z ∈ closedCube z r := by
      simp only [closedCube, Fintype.mem_piFinset, Finset.mem_Icc]
      intro i; omega
    have hz_C2r : z ∈ closedCube z (C₂ * r) :=
      AppA1Local261GProof.closedCube_mono z (by omega) hz_in
    let vz : V := (ι z).get (hHom.emb_some z hz_C2r)
    have hιz : ι z = some vz := (Option.some_get (hHom.emb_some z hz_C2r)).symm
    -- Helper comparing any `w0 ∈ closedCube z r` (`ι w0 = some vw0`) with `z` (`vz`) via midpoint cube
    have hto_z : ∀ (w0 : Site) (vw0 : V), w0 ∈ closedCube z r → ι w0 = some vw0 →
        F.pair vw0 a ≤ C_harn * F.pair vz a ∧ F.pair vz a ≤ C_harn * F.pair vw0 a := by
      intro w0 vw0 hw0 hιw0
      let mw : Site := fun i => z i + (w0 i - z i) / 2
      have hw0_in_mw : w0 ∈ closedCube mw s_mid := by
        simp only [closedCube, Fintype.mem_piFinset, Finset.mem_Icc] at hw0 ⊢
        intro i; have := hw0 i; dsimp [mw, s_mid]; omega
      have hz_in_mw : z ∈ closedCube mw s_mid := by
        simp only [closedCube, Fintype.mem_piFinset, Finset.mem_Icc] at hw0 ⊢
        intro i; have := hw0 i; dsimp [mw, s_mid]; omega
      have hmw_2s_sub_2r : closedCube mw (2 * s_mid) ⊆ closedCube z (2 * r) := by
        intro q hq
        simp only [closedCube, Fintype.mem_piFinset, Finset.mem_Icc] at hw0 hq ⊢
        intro i
        have h1 := hw0 i
        have h2 := hq i
        dsimp [mw, s_mid] at h2
        omega
      have hmw_C2r : closedCube mw (2 * s_mid) ⊆ closedCube z (C₂ * r) :=
        hmw_2s_sub_2r.trans (AppA1Local261GProof.closedCube_mono z (by omega))
      have hHom_mw : IsHomogeneousInCube F ι β mw (2 * s_mid) :=
        isHomogeneousInCube_mono (by dsimp [s_mid]; omega) hmw_C2r hHom
      have h2s_N : ((2 * s_mid : ℕ) : ℝ) ≤ cstar_h * (N : ℝ) :=
        (Nat.cast_le.mpr (by dsimp [s_mid]; omega : 2 * s_mid ≤ C₂ * r)).trans hNh
      have ha_mw : ∀ q ∈ closedCube mw (2 * s_mid), ι q ≠ some a :=
        fun q hq => ha_out q (hmw_2s_sub_2r hq)
      exact ⟨hharnβ F ι mw w0 z s_mid vw0 vz a hs_pos h2s_N hHom_mw hw0_in_mw hz_in_mw hιw0 hιz ha_mw,
        hharnβ F ι mw z w0 s_mid vz vw0 a hs_pos h2s_N hHom_mw hz_in_mw hw0_in_mw hιz hιw0 ha_mw⟩
    have hxz := (hto_z x vx hx hιx).1
    have hzy := (hto_z y vy hy hιy).2
    calc F.pair vx a ≤ C_harn * F.pair vz a := hxz
      _ ≤ C_harn * (C_harn * F.pair vy a) :=
          mul_le_mul_of_nonneg_left hzy (zero_le_one.trans hC_h)
      _ = C_harn ^ 2 * F.pair vy a := by ring
  -- Express `N_α = ∑ y ∈ closedCube z r, uniformWeight (closedCube z r) y * ∑ a, α a * F.pair (vyOf y) a`
  let Q_r := closedCube z r
  have hQr_C2r : Q_r ⊆ closedCube z (C₂ * r) :=
    AppA1Local261GProof.closedCube_mono z (by omega)
  have hz_Qr : z ∈ Q_r := by
    simp only [Q_r, closedCube, Fintype.mem_piFinset, Finset.mem_Icc]
    intro i; omega
  let vz0 : V := (ι z).get (hHom.emb_some z (hQr_C2r hz_Qr))
  let vyOf (y : Site) : V :=
    match ι y with
    | some w => w
    | none => vz0
  have hι_vy : ∀ y ∈ Q_r, ι y = some (vyOf y) := by
    intro y hy
    dsimp [vyOf]
    cases hEq : ι y with
    | none =>
      exfalso
      have hs := hHom.emb_some y (hQr_C2r hy)
      rw [hEq] at hs
      exact Bool.false_ne_true hs
    | some w => rfl
  have hQr_card_pos : (0 : ℝ) < (Q_r.card : ℝ) := by
    rw [card_closedCube_eq]; positivity
  have hUW_Qr_nn : ∀ y : Site, 0 ≤ uniformWeight Q_r y := fun y => by
    unfold uniformWeight
    split_ifs
    · exact inv_nonneg.mpr hQr_card_pos.le
    · exact le_rfl
  have hUW_Qr_sum : ∑ y ∈ Q_r, uniformWeight Q_r y = 1 := by
    have h1 : ∑ y ∈ Q_r, uniformWeight Q_r y = ∑ _y ∈ Q_r, (Q_r.card : ℝ)⁻¹ :=
      Finset.sum_congr rfl fun y hy => by simp only [uniformWeight, hy, ↓reduceIte]
    rw [h1, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hQr_card_pos.ne']
  have hNα_eq : N_α = ∑ y ∈ Q_r, uniformWeight Q_r y * (∑ a : V, α a * F.pair (vyOf y) a) := by
    dsimp [N_α, V_Qr, embeddedUniform, embeddedWeight, FiniteGraph.pairMeasure]
    simp_rw [Finset.sum_mul]
    conv_lhs => arg 2; ext u; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hιy := hι_vy y hy
    rw [Finset.sum_eq_single (vyOf y)
      (fun u _ hu => Finset.sum_eq_zero fun a _ => by
        have hne : ι y ≠ some u := fun hEq => hu (Option.some.inj (hEq.symm.trans hιy))
        simp only [hne, ↓reduceIte, zero_mul])
      (fun h0 => absurd (Finset.mem_univ _) h0)]
    simp only [hιy, ↓reduceIte]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  have hpair_nn : ∀ u w : V, 0 ≤ F.pair u w := fun u w => by
    have hsp : (spinProd (Pi.single u 1 + Pi.single w 1) : (V → Bool) → ℝ) =
        (fun σ => spin (σ u) * spin (σ w)) := by
      funext σ; rw [spinProd_add, spinProd_single, spinProd_single]
    unfold FiniteGraph.pair FiniteGraph.expect
    rw [← hsp]
    exact gibbsMean_spinProd_nonneg F.J F.nonneg (fun _ => 0) (fun _ => le_rfl) _
  have hNα_nn : 0 ≤ N_α := by
    rw [hNα_eq]
    exact Finset.sum_nonneg fun y _ =>
      mul_nonneg (hUW_Qr_nn y) (Finset.sum_nonneg fun a _ => mul_nonneg (hα_nn a) (hpair_nn _ a))
  have hpart1_ch2 : ∀ (x : Site) (vx : V), x ∈ Q_r → ι x = some vx →
      N_α / (C_harn ^ 2) ≤ (∑ a : V, α a * F.pair vx a) ∧
      (∑ a : V, α a * F.pair vx a) ≤ C_harn ^ 2 * N_α := by
    intro x vx hx hιx
    have hle_y : ∀ y ∈ Q_r,
        (∑ a : V, α a * F.pair vx a) ≤ C_harn ^ 2 * (∑ a : V, α a * F.pair (vyOf y) a) ∧
        (∑ a : V, α a * F.pair (vyOf y) a) ≤ C_harn ^ 2 * (∑ a : V, α a * F.pair vx a) := by
      intro y hy
      rw [Finset.mul_sum, Finset.mul_sum]
      constructor
      · refine Finset.sum_le_sum fun a _ => ?_
        by_cases hα0 : α a = 0
        · simp [hα0]
        · have ha_out : ∀ q ∈ closedCube z (2 * r), ι q ≠ some a :=
            fun q hq hιq => hα0 (hα_out q hq a hιq)
          calc α a * F.pair vx a
              ≤ α a * (C_harn ^ 2 * F.pair (vyOf y) a) :=
                mul_le_mul_of_nonneg_left (hpair_harn x y vx (vyOf y) a hx hy hιx (hι_vy y hy) ha_out) (hα_nn a)
            _ = C_harn ^ 2 * (α a * F.pair (vyOf y) a) := by ring
      · refine Finset.sum_le_sum fun a _ => ?_
        by_cases hα0 : α a = 0
        · simp [hα0]
        · have ha_out : ∀ q ∈ closedCube z (2 * r), ι q ≠ some a :=
            fun q hq hιq => hα0 (hα_out q hq a hιq)
          calc α a * F.pair (vyOf y) a
              ≤ α a * (C_harn ^ 2 * F.pair vx a) :=
                mul_le_mul_of_nonneg_left (hpair_harn y x (vyOf y) vx a hy hx (hι_vy y hy) hιx ha_out) (hα_nn a)
            _ = C_harn ^ 2 * (α a * F.pair vx a) := by ring
    have hCh2_pos : 0 < C_harn ^ 2 := pow_pos (lt_of_lt_of_le zero_lt_one hC_h) 2
    constructor
    · rw [div_le_iff₀' hCh2_pos, hNα_eq]
      calc ∑ y ∈ Q_r, uniformWeight Q_r y * (∑ a : V, α a * F.pair (vyOf y) a)
          ≤ ∑ y ∈ Q_r, uniformWeight Q_r y * (C_harn ^ 2 * ∑ a : V, α a * F.pair vx a) :=
            Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (hle_y y hy).2 (hUW_Qr_nn y)
        _ = (∑ y ∈ Q_r, uniformWeight Q_r y) * (C_harn ^ 2 * ∑ a : V, α a * F.pair vx a) :=
            (Finset.sum_mul _ _ _).symm
        _ = C_harn ^ 2 * ∑ a : V, α a * F.pair vx a := by rw [hUW_Qr_sum, one_mul]
    · rw [hNα_eq, Finset.mul_sum]
      calc ∑ a : V, α a * F.pair vx a
          = (∑ y ∈ Q_r, uniformWeight Q_r y) * (∑ a : V, α a * F.pair vx a) := by
            rw [hUW_Qr_sum, one_mul]
        _ = ∑ y ∈ Q_r, uniformWeight Q_r y * (∑ a : V, α a * F.pair vx a) := Finset.sum_mul _ _ _
        _ ≤ ∑ y ∈ Q_r, uniformWeight Q_r y * (C_harn ^ 2 * ∑ a : V, α a * F.pair (vyOf y) a) :=
            Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (hle_y y hy).1 (hUW_Qr_nn y)
        _ = ∑ y ∈ Q_r, C_harn ^ 2 * (uniformWeight Q_r y * ∑ a : V, α a * F.pair (vyOf y) a) :=
            Finset.sum_congr rfl fun _ _ => by ring
  refine ⟨fun x vx hx hιx => ?_, fun η => ?_⟩
  · obtain ⟨hlo, hhi⟩ := hpart1_ch2 x vx hx hιx
    have hCh2_pos : 0 < C_harn ^ 2 := pow_pos (lt_of_lt_of_le zero_lt_one hC_h) 2
    have hle_Cr : C_harn ^ 2 ≤ C_rows := le_max_left _ _
    exact ⟨(div_le_div_of_nonneg_left hNα_nn hCh2_pos hle_Cr).trans hlo,
      hhi.trans (mul_le_mul_of_nonneg_right hle_Cr hNα_nn)⟩
  · -- Step 2: Apply `abs_condMean_le_condMeanOnConst_true` + `lem_A_3_band_cut` pin inequality at `m = r / 10` (`J = F`, `K = 1`)
    have hα_Pκ : ∀ a ∈ P_κ, α a = 0 := by
      intro a ha
      obtain ⟨x, hx_κ, hιx⟩ := (mem_embeddedFinset ι (closedCube z (r / 20)) a).mp ha
      exact hα_out x (AppA1Local261GProof.closedCube_mono z (by omega) hx_κ) a hιx
    have hfk := abs_condMean_le_condMeanOnConst_true F P_κ α hα_nn hα_Pκ η
    refine hfk.trans ?_
    let m : ℕ := r / 10
    have hm1 : 1 ≤ m := by dsimp [m]; omega
    have h20m_sub : closedCube z (20 * m) ⊆ closedCube z (C₂ * r) :=
      AppA1Local261GProof.closedCube_mono z (by dsimp [m]; omega)
    have hJF_refl : F.IsSubgraph F := fun _ _ => le_rfl
    have hpin := (hbandβ F ι z C₂ r hC₂ (by omega) hNb hHom).2 F z m hJF_refl hm1 h20m_sub |>.2
    have hPκ_ne : P_κ.Nonempty := by
      have hz_κ : z ∈ closedCube z (r / 20) := by
        simp only [closedCube, Fintype.mem_piFinset, Finset.mem_Icc]
        intro i; omega
      refine ⟨vz0, (mem_embeddedFinset ι (closedCube z (r / 20)) vz0).mpr ⟨z, hz_κ, ?_⟩⟩
      exact (Option.some_get (hHom.emb_some z (hQr_C2r hz_Qr))).symm
    have hPκ_sub_m : ∀ p ∈ P_κ, ∃ x ∈ closedCube z m, ι x = some p := by
      intro p hp
      obtain ⟨x, hx_κ, hιx⟩ := (mem_embeddedFinset ι (closedCube z (r / 20)) p).mp hp
      exact ⟨x, AppA1Local261GProof.closedCube_mono z (by dsimp [m]; omega) hx_κ, hιx⟩
    have hK1 : bandLoss F F ι z m ν₀ = 1 := by
      unfold bandLoss
      simp [sub_self]
    -- Also `bandSet z m` is nonempty (`z + Pi.single 0 (3 * m) ∈ bandSet z m`) and `⊆ Q_r`
    let Vm := embeddedUniform ι (bandSet z m)
    have hband_sub_Qr : bandSet z m ⊆ Q_r := by
      intro x hx
      exact AppA1Local261GProof.closedCube_mono z (by dsimp [m]; omega : 6 * m ≤ r)
        (Finset.mem_sdiff.mp hx).1
    have hband_ne : (bandSet z m).Nonempty := by
      refine ⟨z + Pi.single 0 ((3 * m : ℕ) : ℤ), Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩
      · simp only [closedCube, Fintype.mem_piFinset, Finset.mem_Icc]
        intro i
        by_cases hi : i = 0
        · subst hi; simp only [Pi.add_apply, Pi.single_eq_same]; omega
        · simp only [Pi.add_apply, Pi.single_eq_of_ne hi, add_zero]; omega
      · simp only [openCube, Fintype.mem_piFinset, Finset.mem_Ioo]
        intro hall
        have h0 := hall 0
        simp only [Pi.add_apply, Pi.single_eq_same] at h0
        omega
    have hVm_sum : ∑ v : V, Vm v = 1 :=
      embeddedUniform_sum_eq_one ι (bandSet z m) hband_ne
        (fun x hx => hHom.emb_some x (hQr_C2r (hband_sub_Qr hx)))
    have hAr_Am : criticalA r ≤ c_A⁻¹ * criticalA m := by
      have hm_le_r : m ≤ r := Nat.div_le_self r 10
      have h1 := (hA_ratio m r hm1 hm_le_r).1
      have hge1 : (1 : ℝ) ≤ (r : ℝ) / (m : ℝ) :=
        (one_le_div (Nat.cast_pos.mpr (by omega))).mpr (Nat.cast_le.mpr hm_le_r)
      have hc_le : c_A ≤ criticalA m / criticalA r :=
        (le_mul_of_one_le_right hc_A.le (Real.one_le_rpow hge1 (by linarith))).trans h1
      have h2 := (le_div_iff₀ (h.critical.criticalA_pos r)).mp hc_le
      have hm' := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hc_A.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hc_A.ne', one_mul] at hm'
    have hsqrt_inv : (√(criticalA m))⁻¹ ≤ √(c_A⁻¹) * (√(criticalA r))⁻¹ := by
      have hAr_pos : 0 < √(criticalA r) := Real.sqrt_pos.mpr (h.critical.criticalA_pos r)
      have hAm_pos : 0 < √(criticalA m) := Real.sqrt_pos.mpr (h.critical.criticalA_pos m)
      have hsq : √(criticalA r) ≤ √(c_A⁻¹) * √(criticalA m) :=
        (Real.sqrt_le_sqrt hAr_Am).trans_eq (Real.sqrt_mul (inv_nonneg.mpr hc_A.le) _)
      calc (√(criticalA m))⁻¹
          = (√(criticalA m))⁻¹ * (√(criticalA r) * (√(criticalA r))⁻¹) := by
            rw [mul_inv_cancel₀ hAr_pos.ne', mul_one]
        _ ≤ (√(criticalA m))⁻¹ * ((√(c_A⁻¹) * √(criticalA m)) * (√(criticalA r))⁻¹) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hsq (inv_nonneg.mpr hAr_pos.le))
              (inv_nonneg.mpr hAm_pos.le)
        _ = √(c_A⁻¹) * (√(criticalA r))⁻¹ * ((√(criticalA m))⁻¹ * √(criticalA m)) := by ring
        _ = √(c_A⁻¹) * (√(criticalA r))⁻¹ := by
            rw [inv_mul_cancel₀ hAm_pos.ne', mul_one]
    -- Sum `α a * F.condMeanOnConst P_κ true (σ_a)` by swapping sums with `Vm` and applying `hpart1_ch2`
    calc ∑ a : V, α a * F.condMeanOnConst P_κ true (fun σ => spin (σ a))
        ≤ ∑ a : V, α a * (C_band * F.pairMeasure (fun v => if v = a then 1 else 0) Vm / √(criticalA m)) := by
          refine Finset.sum_le_sum fun a _ => ?_
          by_cases hα0 : α a = 0
          · simp [hα0]
          · have ha_out8 : ∀ y ∈ closedCube z (8 * m - 1), ι y ≠ some a :=
              fun y hy hιy => hα0 (hα_out y
                (AppA1Local261GProof.closedCube_mono z (by dsimp [m]; omega) hy) a hιy)
            have hp_a := hpin P_κ a hPκ_ne hPκ_sub_m ha_out8
            rw [hK1, Real.one_rpow, mul_one] at hp_a
            exact mul_le_mul_of_nonneg_left hp_a (hα_nn a)
      _ = (C_band * (√(criticalA m))⁻¹) *
            ∑ v : V, Vm v * (∑ a : V, α a * F.pair v a) := by
          simp_rw [div_eq_mul_inv]
          rw [Finset.mul_sum]
          have hlhs_swap :
              (∑ a : V, α a * (C_band * F.pairMeasure (fun v => if v = a then 1 else 0) Vm * (√(criticalA m))⁻¹)) =
              ∑ a : V, ∑ v : V, (C_band * (√(criticalA m))⁻¹) * (Vm v * (α a * F.pair v a)) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            unfold FiniteGraph.pairMeasure
            rw [Finset.sum_eq_single a (fun u _ hu => by simp [hu]) (fun h0 => absurd (Finset.mem_univ _) h0)]
            simp only [↓reduceIte, one_mul]
            rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ => ?_
            have hsymm_pair : F.pair a v = F.pair v a := by
              unfold FiniteGraph.pair FiniteGraph.expect
              congr 1; funext σ; ring
            rw [hsymm_pair]; ring
          rw [hlhs_swap, Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (C_band * (√(criticalA m))⁻¹) *
            ∑ v : V, Vm v * (C_harn ^ 2 * N_α) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ => ?_) (by positivity)
          by_cases hVm0 : Vm v = 0
          · simp [hVm0]
          · -- `Vm v ≠ 0` implies `∃ x ∈ bandSet z m, ι x = some v`, and `x ∈ Q_r`!
            have hex_x : ∃ x ∈ bandSet z m, ι x = some v := by
              by_contra hno
              push Not at hno
              apply hVm0
              dsimp [Vm, embeddedUniform, embeddedWeight]
              exact Finset.sum_eq_zero fun x hx => by simp [hno x hx]
            obtain ⟨x, hx_b, hιx⟩ := hex_x
            exact mul_le_mul_of_nonneg_left (hpart1_ch2 x v (hband_sub_Qr hx_b) hιx).2
              (embeddedUniform_nonneg ι (bandSet z m) v)
      _ = C_band * C_harn ^ 2 * N_α * (√(criticalA m))⁻¹ := by
          rw [← Finset.sum_mul, hVm_sum, one_mul]; ring
      _ ≤ C_band * C_harn ^ 2 * N_α * (√(c_A⁻¹) * (√(criticalA r))⁻¹) :=
          mul_le_mul_of_nonneg_left hsqrt_inv (by positivity)
      _ = (C_band * C_harn ^ 2 * √(c_A⁻¹)) * N_α / √(criticalA r) := by
          rw [div_eq_mul_inv]; ring
      _ ≤ C_rows * N_α / √(criticalA r) := by
          refine div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hNα_nn)
            (Real.sqrt_nonneg _)

/-- **Lemma A.5 (`join:tail`, Exponential Band-Loss Tail Bounds):**
Proved directly from `exp_bandLoss_le_twoCopyMean_deleted`, `LowTemp` eq. `(A.5)`,
`Ordered` Lemma 5.2(iv) second bound, `lem_A_4_two_currents.(2)`,
`twoCopyMean_cs_and_moments` (including `fourth_moment_linearSpin_le_sq_secondMoment`!),
and Markov's inequality with `C_L = 1 + (C_loss + L) / v_loss`:
for `L ≥ 1`, there exist `C_L ≥ 1` and `C_tail > 0` such that for `2^{18}`-separated band radii
`I_bands` in `Q_{r / 20}(z)`:
1. For `π ≥ 0` supported in `Q_{r / 20}(z)` and `α ≥ 0` outside `Q_{2 r}(z)` (`N_α = F.pairMeasure V_{Q_r(z)} α`):
   `W_F(π, α){∑_{m ∈ I_bands} K_m(F - D) > C_L * |I_bands|} ≤ C_tail * exp(-L * |I_bands|) * √(F.pairMeasure π π / criticalA r) * N_α`,
2. For ALL `π ≥ 0` and `ν ≥ 0` on `V` (regardless of location!):
   `W_F(π, ν){∑_{m ∈ I_bands} K_m(F - D) > C_L * |I_bands|} ≤ C_tail * exp(-L * |I_bands|) * √(F.pairMeasure π π * F.pairMeasure ν ν)`. -/
theorem lem_A_5_uniform_in_loss {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ)
    (hPrior : AppAPriorPaperCitations Δ E δ)
    {ν₀ : ℝ} (hν₀ : 0 < ν₀) :
    ∃ cstar C_tail v_loss C_loss : ℝ,
      0 < cstar ∧ 1 ≤ C_tail ∧ 0 < v_loss ∧ 1 ≤ C_loss ∧
        ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
          ∀ L : ℝ, 1 ≤ L →
          let C_L := 1 + (C_loss + L) / v_loss
          let N := firstExcessScale β δ
          ∀ {V : Type} [Fintype V] [DecidableEq V] (F : FiniteGraph V)
            (rc : RandomCurrentModel F) (ι : Site → Option V)
            (z : Site) (C₂ r : ℕ) (I_bands : Finset ℕ),
            60 ≤ C₂ → 20 ≤ r → ((C₂ * r : ℕ) : ℝ) ≤ cstar * (N : ℝ) →
            IsHomogeneousInCube F ι β z (C₂ * r) →
            (∀ m ∈ I_bands, 1 ≤ m ∧ 8 * m ≤ r / 20) →
            (∀ m₁ ∈ I_bands, ∀ m₂ ∈ I_bands, m₁ < m₂ → 2 ^ 18 * m₁ ≤ m₂) →
            let HighLoss (D : Finset V) : Prop :=
              C_L * (I_bands.card : ℝ) < ∑ m ∈ I_bands, bandLoss F (F.deleteVertices D) ι z m ν₀
            (∀ (π α : V → ℝ),
              (∀ v, 0 ≤ π v ∧ 0 ≤ α v) →
              (∀ v, π v ≠ 0 → ∃ x ∈ closedCube z (r / 20), ι x = some v) →
              (∀ x ∈ closedCube z (2 * r), ∀ vx, ι x = some vx → α vx = 0) →
              let N_α := F.pairMeasure (embeddedUniform ι (closedCube z r)) α
              (∑ D : Finset V, if HighLoss D then compWeightMeasure rc π α D else 0) ≤
                C_tail * Real.exp (-(L * (I_bands.card : ℝ))) *
                  √(F.pairMeasure π π / criticalA r) * N_α) ∧
            (∀ (π ν : V → ℝ),
              (∀ v, 0 ≤ π v ∧ 0 ≤ ν v) →
              (∑ D : Finset V, if HighLoss D then compWeightMeasure rc π ν D else 0) ≤
                C_tail * Real.exp (-(L * (I_bands.card : ℝ))) *
                  √(F.pairMeasure π π * F.pairMeasure ν ν)) := by
  obtain ⟨cstar_rows, C_rows, hc_rows, hC_rows, hev_rows⟩ := lem_A_4_two_currents h hPrior
  obtain ⟨cstar_loss, v_loss, C_loss, hc_loss, hv_loss, hC_loss, hev_loss⟩ :=
    a5_two_copy_loss_of_ordered_exp h hPrior.ordered_lem_5_2_iv_exp_quad ν₀ hν₀
  let C_tail : ℝ := max 1 (max (2 * C_rows * √C_loss) (2 * √(48 * Real.exp (1 / 2 : ℝ)) * √C_loss))
  refine ⟨min cstar_rows cstar_loss, C_tail, v_loss, C_loss, lt_min hc_rows hc_loss,
    le_max_left _ _, hv_loss, hC_loss, ?_⟩
  filter_upwards [hev_rows, hev_loss] with β hrowsβ hlossβ
  intro L hL1 C_L
  classical
  intro N V _ _ F rc ι z C₂ r I_bands hC₂ hr20 hC2r_N hHom hI_range hI_sep HighLoss
  have h60r : 60 * r ≤ C₂ * r := Nat.mul_le_mul_right r hC₂
  have hNr : ((C₂ * r : ℕ) : ℝ) ≤ cstar_rows * (N : ℝ) :=
    hC2r_N.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg N))
  have hNl : ((C₂ * r : ℕ) : ℝ) ≤ cstar_loss * (N : ℝ) :=
    hC2r_N.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg N))
  let R_κ : ℕ := r / 20
  have hRκ_1 : 1 ≤ R_κ := by dsimp [R_κ]; omega
  have h20Rκ_sub : closedCube z (20 * R_κ) ⊆ closedCube z (C₂ * r) :=
    AppA1Local261GProof.closedCube_mono z (by dsimp [R_κ]; omega)
  have hHom_κ : IsHomogeneousInCube F ι β z (20 * R_κ) :=
    isHomogeneousInCube_mono (by omega) h20Rκ_sub hHom
  have h20Rκ_N : ((20 * R_κ : ℕ) : ℝ) ≤ cstar_loss * (N : ℝ) :=
    (Nat.cast_le.mpr (by dsimp [R_κ]; omega : 20 * R_κ ≤ C₂ * r)).trans hNl
  have hΦ2_ub := hlossβ F ι z R_κ I_bands hRκ_1 h20Rκ_N hHom_κ hI_range hI_sep
  let B_mat := bandLossMat ι z ν₀ I_bands
  let Φ : (V → ℝ) → ℝ := fun s =>
    Real.exp (v_loss * ∑ u : V, ∑ w : V, B_mat u w * (F.pair u w - 2 * s u * s w))
  have hΦ_nn : ∀ s, 0 ≤ Φ s := fun _ => (Real.exp_pos _).le
  have hΦ_even : ∀ s, Φ (-s) = Φ s := fun s => by
    dsimp [Φ]; congr 2
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => by simp
  obtain ⟨hcs_tc, hmom2_tc, hmom4_tc⟩ := twoCopyMean_cs_and_moments F
  -- Common bilinear exponential-moment inequality from `exp_bandLoss_le_twoCopyMean_deleted` + `component_two_copy`
  have hexp_mom_le : ∀ (μ₁ μ₂ : V → ℝ), (∀ v, 0 ≤ μ₁ v ∧ 0 ≤ μ₂ v) →
      (∑ D : Finset V, compWeightMeasure rc μ₁ μ₂ D *
        Real.exp (v_loss * ∑ m ∈ I_bands, (bandLoss F (F.deleteVertices D) ι z m ν₀ - 1))) ≤
      2 * twoCopyMean F.J (fun _ => 0)
        (fun p => (∑ i : V, μ₁ i * pqQ p.1 p.2 i) * (∑ j : V, μ₂ j * pqQ p.1 p.2 j) * Φ (pqP p.1 p.2)) := by
    intro μ₁ μ₂ hμ
    have hA_pos : ∀ m ∈ I_bands, 0 < criticalA m := fun m _ => h.critical.criticalA_pos m
    have hpt_D : ∀ D : Finset V,
        compWeightMeasure rc μ₁ μ₂ D *
          Real.exp (v_loss * ∑ m ∈ I_bands, (bandLoss F (F.deleteVertices D) ι z m ν₀ - 1)) ≤
        compWeightMeasure rc μ₁ μ₂ D *
          twoCopyMean (F.deleteVertices D).J (fun _ => 0) (fun p => Φ (pqPDeleted D p.1 p.2)) := by
      intro D
      have hcomp_nn : 0 ≤ compWeightMeasure rc μ₁ μ₂ D :=
        Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
          mul_nonneg (mul_nonneg (hμ a).1 (hμ b).2) (rc.compWeight_nonneg a b D)
      exact mul_le_mul_of_nonneg_left
        (exp_bandLoss_le_twoCopyMean_deleted F D ι z ν₀ v_loss I_bands hv_loss.le hA_pos)
        hcomp_nn
    refine (Finset.sum_le_sum fun D _ => hpt_D D).trans_eq ?_
    unfold compWeightMeasure
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
    have hswap1 :
        (∑ a : V, ∑ b : V, ∑ D : Finset V,
          μ₁ a * μ₂ b * rc.compWeight a b D *
            twoCopyMean (F.deleteVertices D).J (fun _ => 0) (fun p => Φ (pqPDeleted D p.1 p.2))) =
        ∑ a : V, ∑ b : V, (μ₁ a * μ₂ b) *
          (2 * twoCopyMean F.J (fun _ => 0)
            (fun p => pqQ p.1 p.2 a * pqQ p.1 p.2 b * Φ (pqP p.1 p.2))) := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      simp_rw [mul_assoc (μ₁ a * μ₂ b), ← Finset.mul_sum, ← component_two_copy F rc a b Φ hΦ_nn hΦ_even]
    rw [hswap1]
    unfold twoCopyMean
    simp_rw [← mul_div_assoc, ← Finset.sum_div]
    congr 1
    rw [Finset.mul_sum]
    trans (∑ a : V, ∑ p : (V → Bool) × (V → Bool), ∑ b : V,
        (μ₁ a * μ₂ b) * (2 * (weight F.J (fun _ => 0) p.1 * weight F.J (fun _ => 0) p.2 *
          (pqQ p.1 p.2 a * pqQ p.1 p.2 b * Φ (pqP p.1 p.2)))))
    · refine Finset.sum_congr rfl fun a _ => ?_
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  -- Markov step helper: on `HighLoss D`, `exp((C_loss + L) * |I|) ≤ exp(v_loss * ∑ (bandLoss - 1))`
  have hmarkov : ∀ (μ₁ μ₂ : V → ℝ), (∀ v, 0 ≤ μ₁ v ∧ 0 ≤ μ₂ v) →
      Real.exp ((C_loss + L) * (I_bands.card : ℝ)) *
        (∑ D : Finset V, if HighLoss D then compWeightMeasure rc μ₁ μ₂ D else 0) ≤
      (∑ D : Finset V, compWeightMeasure rc μ₁ μ₂ D *
        Real.exp (v_loss * ∑ m ∈ I_bands, (bandLoss F (F.deleteVertices D) ι z m ν₀ - 1))) := by
    intro μ₁ μ₂ hμ
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun D _ => ?_
    have hcomp_nn : 0 ≤ compWeightMeasure rc μ₁ μ₂ D :=
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
        mul_nonneg (mul_nonneg (hμ a).1 (hμ b).2) (rc.compWeight_nonneg a b D)
    by_cases hH : HighLoss D
    · simp only [hH, ↓reduceIte]
      have hsum_sub :
          ∑ m ∈ I_bands, (bandLoss F (F.deleteVertices D) ι z m ν₀ - 1) =
          (∑ m ∈ I_bands, bandLoss F (F.deleteVertices D) ι z m ν₀) - (I_bands.card : ℝ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hgt : (C_loss + L) * (I_bands.card : ℝ) ≤
          v_loss * ∑ m ∈ I_bands, (bandLoss F (F.deleteVertices D) ι z m ν₀ - 1) := by
        rw [hsum_sub]
        dsimp [HighLoss, C_L] at hH
        have h1 : ((C_loss + L) / v_loss) * (I_bands.card : ℝ) <
            (∑ m ∈ I_bands, bandLoss F (F.deleteVertices D) ι z m ν₀) - (I_bands.card : ℝ) := by
          linarith
        have hm := mul_le_mul_of_nonneg_left h1.le hv_loss.le
        rwa [← mul_assoc, mul_div_cancel₀ _ hv_loss.ne'] at hm
      calc Real.exp ((C_loss + L) * (I_bands.card : ℝ)) * compWeightMeasure rc μ₁ μ₂ D
          = compWeightMeasure rc μ₁ μ₂ D * Real.exp ((C_loss + L) * (I_bands.card : ℝ)) :=
            mul_comm _ _
        _ ≤ compWeightMeasure rc μ₁ μ₂ D *
              Real.exp (v_loss * ∑ m ∈ I_bands, (bandLoss F (F.deleteVertices D) ι z m ν₀ - 1)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hgt) hcomp_nn
    · simp only [hH, ↓reduceIte, mul_zero]
      exact mul_nonneg hcomp_nn (Real.exp_pos _).le
  have hpm_nn : ∀ μ : V → ℝ, 0 ≤ F.pairMeasure μ μ := fun μ => by
    have h1 := hmom2_tc μ
    have h2 : 0 ≤ twoCopyMean F.J (fun _ => 0) (fun p => (∑ i : V, μ i * pqQ p.1 p.2 i) ^ 2) := by
      unfold twoCopyMean
      exact div_nonneg (Finset.sum_nonneg fun p _ =>
        mul_nonneg (mul_nonneg (weight_pos _ _ p.1).le (weight_pos _ _ p.2).le) (sq_nonneg _))
        (mul_pos (partitionFn_pos _ _) (partitionFn_pos _ _)).le
    linarith
  have hsqrt_exp_le :
      √(C_loss * Real.exp (C_loss * (I_bands.card : ℝ))) /
        Real.exp ((C_loss + L) * (I_bands.card : ℝ)) ≤
      √C_loss * Real.exp (-(L * (I_bands.card : ℝ))) := by
    rw [Real.sqrt_mul (zero_le_one.trans hC_loss)]
    have hexp_le : √(Real.exp (C_loss * (I_bands.card : ℝ))) ≤
        Real.exp (C_loss * (I_bands.card : ℝ)) := by
      have hge1 : 1 ≤ Real.exp (C_loss * (I_bands.card : ℝ)) :=
        Real.one_le_exp (mul_nonneg (zero_le_one.trans hC_loss) (Nat.cast_nonneg _))
      rw [Real.sqrt_le_left (zero_le_one.trans hge1)]
      nlinarith
    calc (√C_loss * √(Real.exp (C_loss * (I_bands.card : ℝ)))) /
          Real.exp ((C_loss + L) * (I_bands.card : ℝ))
        ≤ (√C_loss * Real.exp (C_loss * (I_bands.card : ℝ))) /
            Real.exp ((C_loss + L) * (I_bands.card : ℝ)) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexp_le (Real.sqrt_nonneg _)) (Real.exp_pos _).le
      _ = √C_loss * Real.exp (-(L * (I_bands.card : ℝ))) := by
          rw [mul_div_assoc, ← Real.exp_sub]
          congr 2; ring
  constructor
  · -- Part 1: `π` in `Q_{r / 20}(z)` and `α` outside `Q_{2 r}(z)`
    intro π α hπα hπ_supp hα_out N_α
    -- Note `B_mat u w ≠ 0` implies `u, w ∈ P_κ` (`P_κ = ι(closedCube z (r / 20))`), and `π i ≠ 0` implies `i ∈ P_κ`!
    let P_κ : Finset V := embeddedFinset ι (closedCube z (r / 20))
    have hB_supp : ∀ u w : V, B_mat u w ≠ 0 → u ∈ P_κ ∧ w ∈ P_κ := by
      intro u w hne
      by_contra hnot
      apply hne
      dsimp [B_mat, bandLossMat]
      refine Finset.sum_eq_zero fun m hm => Finset.sum_eq_zero fun j hj => ?_
      have hm_rng := hI_range m hm
      have hj_le : j ≤ Nat.log 2 m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have h2j_le_m : 2 ^ j ≤ m :=
        (Nat.pow_le_pow_right two_pos hj_le).trans (Nat.pow_log_le_self 2 (by omega))
      have hsum0 : (∑ x ∈ bandGridCorners z m (2 ^ j),
          (∑ y ∈ bandCell x (2 ^ j), if ι y = some u then uniformWeight (bandCell x (2 ^ j)) y else 0) *
          (∑ y ∈ bandCell x (2 ^ j), if ι y = some w then uniformWeight (bandCell x (2 ^ j)) y else 0)) = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        have hsub_κ : bandCell x (2 ^ j) ⊆ closedCube z (r / 20) := by
          intro y hy
          have hyB : y ∈ bandSet z m := (Finset.mem_filter.mp hx).2.2 hy
          exact AppA1Local261GProof.closedCube_mono z (by omega : 6 * m ≤ r / 20)
            (Finset.mem_sdiff.mp hyB).1
        by_cases hu : u ∈ P_κ
        · have hw : w ∉ P_κ := fun hw => hnot ⟨hu, hw⟩
          have hw0 : (∑ y ∈ bandCell x (2 ^ j),
              if ι y = some w then uniformWeight (bandCell x (2 ^ j)) y else 0) = 0 :=
            Finset.sum_eq_zero fun y hy => by
              have hne_w : ι y ≠ some w := fun hιw =>
                hw ((mem_embeddedFinset ι (closedCube z (r / 20)) w).mpr ⟨y, hsub_κ hy, hιw⟩)
              simp only [hne_w, ↓reduceIte]
          rw [hw0, mul_zero]
        · have hu0 : (∑ y ∈ bandCell x (2 ^ j),
              if ι y = some u then uniformWeight (bandCell x (2 ^ j)) y else 0) = 0 :=
            Finset.sum_eq_zero fun y hy => by
              have hne_u : ι y ≠ some u := fun hιu =>
                hu ((mem_embeddedFinset ι (closedCube z (r / 20)) u).mpr ⟨y, hsub_κ hy, hιu⟩)
              simp only [hne_u, ↓reduceIte]
          rw [hu0, zero_mul]
      rw [hsum0, mul_zero]
    -- Condition each of the two copies `(p.1, p.2)` on `p_out (v : V) := v ∉ P_κ`!
    obtain ⟨_, hcond_α⟩ :=
      hrowsβ F ι z C₂ r α hC₂ hr20 hNr hHom (fun v => (hπα v).2) hα_out
    have hNα_nn : 0 ≤ N_α :=
      Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun w _ =>
        mul_nonneg (mul_nonneg (embeddedUniform_nonneg _ _ u) (hπα w).2)
          (le_trans (pairDeleted_bounds F ∅ u w).1 (pairDeleted_bounds F ∅ u w).2.1)
    have htc_cond :
        2 * twoCopyMean F.J (fun _ => 0)
          (fun p => (∑ i : V, π i * pqQ p.1 p.2 i) * (∑ j : V, α j * pqQ p.1 p.2 j) * Φ (pqP p.1 p.2)) ≤
        (2 * C_rows * N_α / √(criticalA r)) *
          twoCopyMean F.J (fun _ => 0)
            (fun p => |(∑ i : V, π i * pqQ p.1 p.2 i) * Φ (pqP p.1 p.2)|) := by
      let p_out (v : V) : Prop := v ∉ P_κ
      let join := (Equiv.piEquivPiSubtypeProd p_out (fun _ => Bool)).symm
      have hw_fac : ∀ (ξ : {v : V // p_out v} → Bool) (ζ : {v : V // ¬ p_out v} → Bool),
          weight F.J (fun _ => 0) (join (ξ, ζ)) =
          outerWeight p_out F.J (fun _ => 0) ζ *
            weight (fun u w : {v : V // p_out v} => F.J u.1 w.1)
              (inducedField p_out F.J (fun _ => 0) ζ) ξ := by
        intro ξ ζ
        have hq := quadratic_split p_out F.J F.symm (fun _ => 0) (fun v => spin (join (ξ, ζ) v))
        have hin : ∀ u : {v : V // p_out v}, join (ξ, ζ) u.1 = ξ u := fun u => by
          simp [join, Equiv.piEquivPiSubtypeProd, u.2]
        have hout : ∀ q : {v : V // ¬ p_out v}, join (ξ, ζ) q.1 = ζ q := fun q => by
          simp [join, Equiv.piEquivPiSubtypeProd, q.2]
        simp only [hin, hout] at hq
        rw [weight, interaction, hq, Real.exp_add, mul_comm]
        rfl
      -- Functions depending only on `¬ p_out` (`P_κ`):
      let dπ_in (ζ₁ ζ₂ : {v : V // ¬ p_out v} → Bool) : ℝ :=
        ∑ q : {v : V // ¬ p_out v}, π q.1 * ((spin (ζ₁ q) - spin (ζ₂ q)) / 2)
      let Φ_in (ζ₁ ζ₂ : {v : V // ¬ p_out v} → Bool) : ℝ :=
        Real.exp (v_loss * ∑ q₁ : {v : V // ¬ p_out v}, ∑ q₂ : {v : V // ¬ p_out v},
          B_mat q₁.1 q₂.1 * (F.pair q₁.1 q₂.1 -
            2 * ((spin (ζ₁ q₁) + spin (ζ₂ q₁)) / 2) * ((spin (ζ₁ q₂) + spin (ζ₂ q₂)) / 2)))
      have hdπ_eq : ∀ ξ₁ ξ₂ ζ₁ ζ₂,
          (∑ i : V, π i * pqQ (join (ξ₁, ζ₁)) (join (ξ₂, ζ₂)) i) = dπ_in ζ₁ ζ₂ := by
        intro ξ₁ ξ₂ ζ₁ ζ₂
        rw [← Fintype.sum_subtype_add_sum_subtype p_out
          (fun i => π i * pqQ (join (ξ₁, ζ₁)) (join (ξ₂, ζ₂)) i)]
        have hz0 : (∑ u : {v : V // p_out v},
            π u.1 * pqQ (join (ξ₁, ζ₁)) (join (ξ₂, ζ₂)) u.1) = 0 :=
          Finset.sum_eq_zero fun u _ => by
            have hπ0 : π u.1 = 0 := by
              by_contra hne
              obtain ⟨x, hx, hιx⟩ := hπ_supp u.1 hne
              exact u.2 ((mem_embeddedFinset ι (closedCube z (r / 20)) u.1).mpr ⟨x, hx, hιx⟩)
            rw [hπ0, zero_mul]
        rw [hz0, zero_add]
        dsimp [dπ_in, pqQ]
        refine Finset.sum_congr rfl fun q _ => ?_
        simp [join, Equiv.piEquivPiSubtypeProd, q.2]
      have hΦ_eq : ∀ ξ₁ ξ₂ ζ₁ ζ₂,
          Φ (pqP (join (ξ₁, ζ₁)) (join (ξ₂, ζ₂))) = Φ_in ζ₁ ζ₂ := by
        intro ξ₁ ξ₂ ζ₁ ζ₂
        dsimp [Φ, Φ_in]
        congr 2
        rw [← Fintype.sum_subtype_add_sum_subtype p_out]
        have hu_out0 : (∑ u : {v : V // p_out v}, ∑ w : V,
            B_mat u.1 w * (F.pair u.1 w -
              2 * pqP (join (ξ₁, ζ₁)) (join (ξ₂, ζ₂)) u.1 *
                pqP (join (ξ₁, ζ₁)) (join (ξ₂, ζ₂)) w)) = 0 :=
          Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun w _ => by
            have hB0 : B_mat u.1 w = 0 := by
              by_contra hne; exact u.2 (hB_supp u.1 w hne).1
            rw [hB0, zero_mul]
        rw [hu_out0, zero_add]
        refine Finset.sum_congr rfl fun q₁ _ => ?_
        rw [← Fintype.sum_subtype_add_sum_subtype p_out]
        have hw_out0 : (∑ w : {v : V // p_out v},
            B_mat q₁.1 w.1 * (F.pair q₁.1 w.1 -
              2 * pqP (join (ξ₁, ζ₁)) (join (ξ₂, ζ₂)) q₁.1 *
                pqP (join (ξ₁, ζ₁)) (join (ξ₂, ζ₂)) w.1)) = 0 :=
          Finset.sum_eq_zero fun w _ => by
            have hB0 : B_mat q₁.1 w.1 = 0 := by
              by_contra hne; exact w.2 (hB_supp q₁.1 w.1 hne).2
            rw [hB0, zero_mul]
        rw [hw_out0, zero_add]
        refine Finset.sum_congr rfl fun q₂ _ => ?_
        dsimp [pqP]
        simp [join, Equiv.piEquivPiSubtypeProd, q₁.2, q₂.2]
      have hdα_eq : ∀ ξ₁ ξ₂ ζ₁ ζ₂,
          (∑ j : V, α j * pqQ (join (ξ₁, ζ₁)) (join (ξ₂, ζ₂)) j) =
          (1 / 2 : ℝ) * ((∑ a : {v : V // p_out v}, α a.1 * spin (ξ₁ a)) -
                         (∑ a : {v : V // p_out v}, α a.1 * spin (ξ₂ a))) := by
        intro ξ₁ ξ₂ ζ₁ ζ₂
        rw [← Fintype.sum_subtype_add_sum_subtype p_out]
        have h_in0 : (∑ q : {v : V // ¬ p_out v},
            α q.1 * pqQ (join (ξ₁, ζ₁)) (join (ξ₂, ζ₂)) q.1) = 0 :=
          Finset.sum_eq_zero fun q _ => by
            obtain ⟨x, hx, hιx⟩ :=
              (mem_embeddedFinset ι (closedCube z (r / 20)) q.1).mp (Decidable.of_not_not q.2)
            rw [hα_out x (AppA1Local261GProof.closedCube_mono z (by omega) hx) q.1 hιx, zero_mul]
        rw [h_in0, add_zero, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        dsimp [pqQ]
        have h1 : join (ξ₁, ζ₁) a.1 = ξ₁ a := by
          simp [join, Equiv.piEquivPiSubtypeProd, a.2]
        have h2 : join (ξ₂, ζ₂) a.1 = ξ₂ a := by
          simp [join, Equiv.piEquivPiSubtypeProd, a.2]
        rw [h1, h2]; ring
      have hZ2 := mul_pos (partitionFn_pos F.J (fun _ => 0)) (partitionFn_pos F.J (fun _ => 0))
      unfold twoCopyMean
      rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff_of_pos_right hZ2]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp_rw [← Equiv.sum_comp join, Fintype.sum_prod_type_right]
      conv_lhs => arg 2; arg 2; ext ζ₁; rw [Finset.sum_comm]
      conv_rhs => arg 2; arg 2; ext ζ₁; rw [Finset.sum_comm]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun ζ₁ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun ζ₂ _ => ?_
      simp_rw [hw_fac, hdπ_eq, hΦ_eq, hdα_eq]
      let W₁ (ξ : {v : V // p_out v} → Bool) : ℝ :=
        weight (fun u w : {v : V // p_out v} => F.J u.1 w.1) (inducedField p_out F.J (fun _ => 0) ζ₁) ξ
      let W₂ (ξ : {v : V // p_out v} → Bool) : ℝ :=
        weight (fun u w : {v : V // p_out v} => F.J u.1 w.1) (inducedField p_out F.J (fun _ => 0) ζ₂) ξ
      let S_out (ξ : {v : V // p_out v} → Bool) : ℝ :=
        ∑ a : {v : V // p_out v}, α a.1 * spin (ξ a)
      let Z₁ := partitionFn (fun u w : {v : V // p_out v} => F.J u.1 w.1)
        (inducedField p_out F.J (fun _ => 0) ζ₁)
      let Z₂ := partitionFn (fun u w : {v : V // p_out v} => F.J u.1 w.1)
        (inducedField p_out F.J (fun _ => 0) ζ₂)
      have hZ₁_pos : 0 < Z₁ := partitionFn_pos _ _
      have hZ₂_pos : 0 < Z₂ := partitionFn_pos _ _
      have hc1 : |∑ ξ₁, W₁ ξ₁ * S_out ξ₁| ≤ (C_rows * N_α / √(criticalA r)) * Z₁ := by
        have h := hcond_α (fun p => ζ₁ ⟨p.1, not_not.mpr p.2⟩)
        have hζ_eq : (fun q : {v : V // ¬ (v ∉ P_κ)} =>
            (fun p : {v : V // v ∈ P_κ} => ζ₁ ⟨p.1, not_not.mpr p.2⟩)
              ⟨q.1, Decidable.of_not_not q.2⟩) = ζ₁ := by
          funext q; rfl
        rw [hζ_eq] at h
        unfold gibbsMean at h
        rwa [abs_div, abs_of_pos hZ₁_pos, div_le_iff₀ hZ₁_pos] at h
      have hc2 : |∑ ξ₂, W₂ ξ₂ * S_out ξ₂| ≤ (C_rows * N_α / √(criticalA r)) * Z₂ := by
        have h := hcond_α (fun p => ζ₂ ⟨p.1, not_not.mpr p.2⟩)
        have hζ_eq : (fun q : {v : V // ¬ (v ∉ P_κ)} =>
            (fun p : {v : V // v ∈ P_κ} => ζ₂ ⟨p.1, not_not.mpr p.2⟩)
              ⟨q.1, Decidable.of_not_not q.2⟩) = ζ₂ := by
          funext q; rfl
        rw [hζ_eq] at h
        unfold gibbsMean at h
        rwa [abs_div, abs_of_pos hZ₂_pos, div_le_iff₀ hZ₂_pos] at h
      have hlhs_fac :
          2 * ∑ ξ₁, ∑ ξ₂, (outerWeight p_out F.J (fun _ => 0) ζ₁ * W₁ ξ₁) *
            (outerWeight p_out F.J (fun _ => 0) ζ₂ * W₂ ξ₂) *
            (dπ_in ζ₁ ζ₂ * ((1 / 2 : ℝ) * (S_out ξ₁ - S_out ξ₂)) * Φ_in ζ₁ ζ₂) =
          (outerWeight p_out F.J (fun _ => 0) ζ₁ * outerWeight p_out F.J (fun _ => 0) ζ₂) *
            (dπ_in ζ₁ ζ₂ * Φ_in ζ₁ ζ₂) *
            ((∑ ξ₁, W₁ ξ₁ * S_out ξ₁) * Z₂ - Z₁ * (∑ ξ₂, W₂ ξ₂ * S_out ξ₂)) := by
        dsimp [Z₁, Z₂, partitionFn]
        have hfac : ∀ (A B : ({v : V // p_out v} → Bool) → ℝ),
            ∑ ξ₁, ∑ ξ₂, A ξ₁ * B ξ₂ = (∑ ξ₁, A ξ₁) * (∑ ξ₂, B ξ₂) := fun A B => by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
        have h1 :
            2 * (∑ ξ₁, ∑ ξ₂, (outerWeight p_out F.J (fun _ => 0) ζ₁ * W₁ ξ₁) *
              (outerWeight p_out F.J (fun _ => 0) ζ₂ * W₂ ξ₂) *
              (dπ_in ζ₁ ζ₂ * ((1 / 2 : ℝ) * (S_out ξ₁ - S_out ξ₂)) * Φ_in ζ₁ ζ₂)) =
            (outerWeight p_out F.J (fun _ => 0) ζ₁ * outerWeight p_out F.J (fun _ => 0) ζ₂ *
              (dπ_in ζ₁ ζ₂ * Φ_in ζ₁ ζ₂)) *
              ((∑ ξ₁, ∑ ξ₂, (W₁ ξ₁ * S_out ξ₁) * W₂ ξ₂) -
               (∑ ξ₁, ∑ ξ₂, W₁ ξ₁ * (W₂ ξ₂ * S_out ξ₂))) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ξ₁ _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun ξ₂ _ => by ring
        rw [h1, hfac, hfac]
      have hrhs_fac :
          (2 * C_rows * N_α / √(criticalA r)) *
            ∑ ξ₁, ∑ ξ₂, (outerWeight p_out F.J (fun _ => 0) ζ₁ * W₁ ξ₁) *
              (outerWeight p_out F.J (fun _ => 0) ζ₂ * W₂ ξ₂) *
              |dπ_in ζ₁ ζ₂ * Φ_in ζ₁ ζ₂| =
          (outerWeight p_out F.J (fun _ => 0) ζ₁ * outerWeight p_out F.J (fun _ => 0) ζ₂) *
            |dπ_in ζ₁ ζ₂ * Φ_in ζ₁ ζ₂| *
            ((2 * C_rows * N_α / √(criticalA r)) * (Z₁ * Z₂)) := by
        dsimp [Z₁, Z₂, partitionFn]
        have hfac : ∑ ξ₁, ∑ ξ₂, W₁ ξ₁ * W₂ ξ₂ = (∑ ξ₁, W₁ ξ₁) * (∑ ξ₂, W₂ ξ₂) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
        have h1 :
            (∑ ξ₁, ∑ ξ₂, (outerWeight p_out F.J (fun _ => 0) ζ₁ * W₁ ξ₁) *
              (outerWeight p_out F.J (fun _ => 0) ζ₂ * W₂ ξ₂) *
              |dπ_in ζ₁ ζ₂ * Φ_in ζ₁ ζ₂|) =
            (outerWeight p_out F.J (fun _ => 0) ζ₁ * outerWeight p_out F.J (fun _ => 0) ζ₂ *
              |dπ_in ζ₁ ζ₂ * Φ_in ζ₁ ζ₂|) * (∑ ξ₁, ∑ ξ₂, W₁ ξ₁ * W₂ ξ₂) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ξ₁ _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun ξ₂ _ => by ring
        rw [h1, hfac]; ring
      rw [hlhs_fac, hrhs_fac]
      have hout_nn : 0 ≤ outerWeight p_out F.J (fun _ => 0) ζ₁ *
          outerWeight p_out F.J (fun _ => 0) ζ₂ :=
        mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
      have hdiff_abs :
          |((∑ ξ₁, W₁ ξ₁ * S_out ξ₁) * Z₂ - Z₁ * (∑ ξ₂, W₂ ξ₂ * S_out ξ₂))| ≤
          (2 * C_rows * N_α / √(criticalA r)) * (Z₁ * Z₂) := by
        calc |(∑ ξ₁, W₁ ξ₁ * S_out ξ₁) * Z₂ - Z₁ * (∑ ξ₂, W₂ ξ₂ * S_out ξ₂)|
            ≤ |(∑ ξ₁, W₁ ξ₁ * S_out ξ₁) * Z₂| + |Z₁ * (∑ ξ₂, W₂ ξ₂ * S_out ξ₂)| := abs_sub _ _
          _ = |∑ ξ₁, W₁ ξ₁ * S_out ξ₁| * Z₂ + Z₁ * |∑ ξ₂, W₂ ξ₂ * S_out ξ₂| := by
              rw [abs_mul, abs_of_pos hZ₂_pos, abs_mul, abs_of_pos hZ₁_pos]
          _ ≤ ((C_rows * N_α / √(criticalA r)) * Z₁) * Z₂ +
                Z₁ * ((C_rows * N_α / √(criticalA r)) * Z₂) :=
              add_le_add (mul_le_mul_of_nonneg_right hc1 hZ₂_pos.le)
                (mul_le_mul_of_nonneg_left hc2 hZ₁_pos.le)
          _ = (2 * C_rows * N_α / √(criticalA r)) * (Z₁ * Z₂) := by ring
      calc (outerWeight p_out F.J (fun _ => 0) ζ₁ * outerWeight p_out F.J (fun _ => 0) ζ₂) *
              (dπ_in ζ₁ ζ₂ * Φ_in ζ₁ ζ₂) *
              ((∑ ξ₁, W₁ ξ₁ * S_out ξ₁) * Z₂ - Z₁ * (∑ ξ₂, W₂ ξ₂ * S_out ξ₂))
          ≤ |(outerWeight p_out F.J (fun _ => 0) ζ₁ * outerWeight p_out F.J (fun _ => 0) ζ₂) *
              (dπ_in ζ₁ ζ₂ * Φ_in ζ₁ ζ₂) *
              ((∑ ξ₁, W₁ ξ₁ * S_out ξ₁) * Z₂ - Z₁ * (∑ ξ₂, W₂ ξ₂ * S_out ξ₂))| := le_abs_self _
        _ = (outerWeight p_out F.J (fun _ => 0) ζ₁ * outerWeight p_out F.J (fun _ => 0) ζ₂) *
              |dπ_in ζ₁ ζ₂ * Φ_in ζ₁ ζ₂| *
              |(∑ ξ₁, W₁ ξ₁ * S_out ξ₁) * Z₂ - Z₁ * (∑ ξ₂, W₂ ξ₂ * S_out ξ₂)| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hout_nn]
        _ ≤ (outerWeight p_out F.J (fun _ => 0) ζ₁ * outerWeight p_out F.J (fun _ => 0) ζ₂) *
              |dπ_in ζ₁ ζ₂ * Φ_in ζ₁ ζ₂| *
              ((2 * C_rows * N_α / √(criticalA r)) * (Z₁ * Z₂)) :=
            mul_le_mul_of_nonneg_left hdiff_abs (mul_nonneg hout_nn (abs_nonneg _))
    -- Apply Cauchy–Schwarz `hcs_tc` + `hmom2_tc` + `hΦ2_ub` + `hmarkov`
    have hcs1 := hcs_tc (fun p => ∑ i : V, π i * pqQ p.1 p.2 i) (fun p => Φ (pqP p.1 p.2))
    rw [hmom2_tc π] at hcs1
    have hcs1' : twoCopyMean F.J (fun _ => 0)
        (fun p => |(∑ i : V, π i * pqQ p.1 p.2 i) * Φ (pqP p.1 p.2)|) ≤
        √(F.pairMeasure π π) * √(C_loss * Real.exp (C_loss * (I_bands.card : ℝ))) := by
      refine hcs1.trans (mul_le_mul ?_ (Real.sqrt_le_sqrt hΦ2_ub) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      exact Real.sqrt_le_sqrt (by linarith [hpm_nn π])
    have hcomb1 := (hmarkov π α hπα).trans ((hexp_mom_le π α hπα).trans
      (htc_cond.trans (mul_le_mul_of_nonneg_left hcs1' (by positivity))))
    have hexp_pos : 0 < Real.exp ((C_loss + L) * (I_bands.card : ℝ)) := Real.exp_pos _
    have hdiv1 := (le_div_iff₀' hexp_pos).mpr hcomb1
    refine hdiv1.trans ?_
    have hAr_pos := h.critical.criticalA_pos r
    have hsqrt_div : √(F.pairMeasure π π) / √(criticalA r) = √(F.pairMeasure π π / criticalA r) :=
      (Real.sqrt_div (hpm_nn π) _).symm
    calc ((2 * C_rows * N_α / √(criticalA r)) *
            (√(F.pairMeasure π π) * √(C_loss * Real.exp (C_loss * (I_bands.card : ℝ))))) /
            Real.exp ((C_loss + L) * (I_bands.card : ℝ))
        = (2 * C_rows * (√(F.pairMeasure π π) / √(criticalA r)) * N_α) *
            (√(C_loss * Real.exp (C_loss * (I_bands.card : ℝ))) /
              Real.exp ((C_loss + L) * (I_bands.card : ℝ))) := by ring
      _ ≤ (2 * C_rows * √(F.pairMeasure π π / criticalA r) * N_α) *
            (√C_loss * Real.exp (-(L * (I_bands.card : ℝ)))) := by
          rw [hsqrt_div]
          exact mul_le_mul_of_nonneg_left hsqrt_exp_le (by positivity)
      _ = (2 * C_rows * √C_loss) * Real.exp (-(L * (I_bands.card : ℝ))) *
            √(F.pairMeasure π π / criticalA r) * N_α := by ring
      _ ≤ C_tail * Real.exp (-(L * (I_bands.card : ℝ))) *
            √(F.pairMeasure π π / criticalA r) * N_α := by
          have hle_Ct : 2 * C_rows * √C_loss ≤ C_tail :=
            (le_max_left _ _).trans (le_max_right _ _)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hle_Ct (Real.exp_pos _).le)
              (Real.sqrt_nonneg _))
            hNα_nn
  · -- Part 2: Arbitrary `π ≥ 0`, `ν ≥ 0` anywhere on `V` via Hölder `(4, 4, 2)`
    intro π ν hπν
    have hpt_abs :
        twoCopyMean F.J (fun _ => 0)
          (fun p => (∑ i : V, π i * pqQ p.1 p.2 i) * (∑ j : V, ν j * pqQ p.1 p.2 j) * Φ (pqP p.1 p.2)) ≤
        twoCopyMean F.J (fun _ => 0)
          (fun p => |((∑ i : V, π i * pqQ p.1 p.2 i) * (∑ j : V, ν j * pqQ p.1 p.2 j)) * Φ (pqP p.1 p.2)|) := by
      unfold twoCopyMean
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun p _ => ?_)
        (mul_pos (partitionFn_pos _ _) (partitionFn_pos _ _)).le
      exact mul_le_mul_of_nonneg_left (le_abs_self _)
        (mul_nonneg (weight_pos _ _ p.1).le (weight_pos _ _ p.2).le)
    have hcs_a := hcs_tc
      (fun p => (∑ i : V, π i * pqQ p.1 p.2 i) * (∑ j : V, ν j * pqQ p.1 p.2 j))
      (fun p => Φ (pqP p.1 p.2))
    have hcs_b :
        twoCopyMean F.J (fun _ => 0)
          (fun p => ((∑ i : V, π i * pqQ p.1 p.2 i) * (∑ j : V, ν j * pqQ p.1 p.2 j)) ^ 2) ≤
        (48 * Real.exp (1 / 2 : ℝ)) * (F.pairMeasure π π * F.pairMeasure ν ν) := by
      have h1 := hcs_tc
        (fun p => (∑ i : V, π i * pqQ p.1 p.2 i) ^ 2)
        (fun p => (∑ j : V, ν j * pqQ p.1 p.2 j) ^ 2)
      have hl : twoCopyMean F.J (fun _ => 0)
          (fun p => |((∑ i : V, π i * pqQ p.1 p.2 i) ^ 2) * ((∑ j : V, ν j * pqQ p.1 p.2 j) ^ 2)|) =
          twoCopyMean F.J (fun _ => 0)
            (fun p => ((∑ i : V, π i * pqQ p.1 p.2 i) * (∑ j : V, ν j * pqQ p.1 p.2 j)) ^ 2) := by
        congr 1; funext p
        rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)), mul_pow]
      have hr4 : ∀ μ : V → ℝ, (∀ i, 0 ≤ μ i) →
          √(twoCopyMean F.J (fun _ => 0) (fun p => ((∑ i : V, μ i * pqQ p.1 p.2 i) ^ 2) ^ 2)) ≤
          √(48 * Real.exp (1 / 2 : ℝ)) * F.pairMeasure μ μ := by
        intro μ hμ
        have hpow4 : (fun p : (V → Bool) × (V → Bool) => ((∑ i : V, μ i * pqQ p.1 p.2 i) ^ 2) ^ 2) =
            (fun p => (∑ i : V, μ i * pqQ p.1 p.2 i) ^ 4) := funext fun _ => by ring
        rw [hpow4]
        refine (Real.sqrt_le_sqrt (hmom4_tc μ hμ)).trans_eq ?_
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (hpm_nn μ)]
      rw [hl] at h1
      calc twoCopyMean F.J (fun _ => 0)
            (fun p => ((∑ i : V, π i * pqQ p.1 p.2 i) * (∑ j : V, ν j * pqQ p.1 p.2 j)) ^ 2)
          ≤ (√(48 * Real.exp (1 / 2 : ℝ)) * F.pairMeasure π π) *
              (√(48 * Real.exp (1 / 2 : ℝ)) * F.pairMeasure ν ν) :=
            h1.trans (mul_le_mul (hr4 π fun v => (hπν v).1) (hr4 ν fun v => (hπν v).2)
              (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (hpm_nn π)))
        _ = (√(48 * Real.exp (1 / 2 : ℝ))) ^ 2 * (F.pairMeasure π π * F.pairMeasure ν ν) := by ring
        _ = (48 * Real.exp (1 / 2 : ℝ)) * (F.pairMeasure π π * F.pairMeasure ν ν) := by
            rw [Real.sq_sqrt (by positivity)]
    have hcomb2 := (hmarkov π ν hπν).trans ((hexp_mom_le π ν hπν).trans
      ((mul_le_mul_of_nonneg_left (hpt_abs.trans hcs_a) zero_le_two).trans
        (mul_le_mul_of_nonneg_left
          (mul_le_mul (Real.sqrt_le_sqrt hcs_b) (Real.sqrt_le_sqrt hΦ2_ub)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          zero_le_two)))
    have hexp_pos : 0 < Real.exp ((C_loss + L) * (I_bands.card : ℝ)) := Real.exp_pos _
    have hdiv2 := (le_div_iff₀' hexp_pos).mpr hcomb2
    refine hdiv2.trans ?_
    rw [Real.sqrt_mul (by positivity : 0 ≤ 48 * Real.exp (1 / 2 : ℝ))]
    calc (2 * ((√(48 * Real.exp (1 / 2 : ℝ)) * √(F.pairMeasure π π * F.pairMeasure ν ν)) *
            √(C_loss * Real.exp (C_loss * (I_bands.card : ℝ))))) /
            Real.exp ((C_loss + L) * (I_bands.card : ℝ))
        = (2 * √(48 * Real.exp (1 / 2 : ℝ)) * √(F.pairMeasure π π * F.pairMeasure ν ν)) *
            (√(C_loss * Real.exp (C_loss * (I_bands.card : ℝ))) /
              Real.exp ((C_loss + L) * (I_bands.card : ℝ))) := by ring
      _ ≤ (2 * √(48 * Real.exp (1 / 2 : ℝ)) * √(F.pairMeasure π π * F.pairMeasure ν ν)) *
            (√C_loss * Real.exp (-(L * (I_bands.card : ℝ)))) :=
          mul_le_mul_of_nonneg_left hsqrt_exp_le (by positivity)
      _ = (2 * √(48 * Real.exp (1 / 2 : ℝ)) * √C_loss) *
            Real.exp (-(L * (I_bands.card : ℝ))) * √(F.pairMeasure π π * F.pairMeasure ν ν) := by ring
      _ ≤ C_tail * Real.exp (-(L * (I_bands.card : ℝ))) *
            √(F.pairMeasure π π * F.pairMeasure ν ν) := by
          have hle_Ct : 2 * √(48 * Real.exp (1 / 2 : ℝ)) * √C_loss ≤ C_tail :=
            (le_max_right _ _).trans (le_max_right _ _)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hle_Ct (Real.exp_pos _).le)
            (Real.sqrt_nonneg _)

/-- The fixed-threshold version follows by taking the same loss parameter at every temperature. -/
private lemma lem_A_5_short_arm_for_nu {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ)
    (hPrior : AppAPriorPaperCitations Δ E δ)
    {ν₀ : ℝ} (hν₀ : 0 < ν₀) :
    ∃ cstar C_tail : ℝ, 0 < cstar ∧ 1 ≤ C_tail ∧
      ∀ (L : ℝ), 1 ≤ L → ∃ C_L : ℝ, 1 ≤ C_L ∧
        ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
          let N := firstExcessScale β δ
          ∀ {V : Type} [Fintype V] [DecidableEq V] (F : FiniteGraph V)
            (rc : RandomCurrentModel F) (ι : Site → Option V)
            (z : Site) (C₂ r : ℕ) (I_bands : Finset ℕ),
            60 ≤ C₂ → 20 ≤ r → ((C₂ * r : ℕ) : ℝ) ≤ cstar * (N : ℝ) →
            IsHomogeneousInCube F ι β z (C₂ * r) →
            (∀ m ∈ I_bands, 1 ≤ m ∧ 8 * m ≤ r / 20) →
            (∀ m₁ ∈ I_bands, ∀ m₂ ∈ I_bands, m₁ < m₂ → 2 ^ 18 * m₁ ≤ m₂) →
            let HighLoss (D : Finset V) : Prop :=
              C_L * (I_bands.card : ℝ) < ∑ m ∈ I_bands, bandLoss F (F.deleteVertices D) ι z m ν₀
            (∀ (π α : V → ℝ),
              (∀ v, 0 ≤ π v ∧ 0 ≤ α v) →
              (∀ v, π v ≠ 0 → ∃ x ∈ closedCube z (r / 20), ι x = some v) →
              (∀ x ∈ closedCube z (2 * r), ∀ vx, ι x = some vx → α vx = 0) →
              let N_α := F.pairMeasure (embeddedUniform ι (closedCube z r)) α
              (∑ D : Finset V, if HighLoss D then compWeightMeasure rc π α D else 0) ≤
                C_tail * Real.exp (-(L * (I_bands.card : ℝ))) *
                  √(F.pairMeasure π π / criticalA r) * N_α) ∧
            (∀ (π ν : V → ℝ),
              (∀ v, 0 ≤ π v ∧ 0 ≤ ν v) →
              (∑ D : Finset V, if HighLoss D then compWeightMeasure rc π ν D else 0) ≤
                C_tail * Real.exp (-(L * (I_bands.card : ℝ))) *
                  √(F.pairMeasure π π * F.pairMeasure ν ν)) := by
  obtain ⟨cstar, C_tail, v_loss, C_loss, hc, ht, hv, hC, hev⟩ :=
    lem_A_5_uniform_in_loss h hPrior hν₀
  refine ⟨cstar, C_tail, hc, ht, ?_⟩
  intro L hL
  refine ⟨1 + (C_loss + L) / v_loss, le_add_of_nonneg_right
    (div_nonneg (add_nonneg (zero_le_one.trans hC) (zero_le_one.trans hL)) hv.le), ?_⟩
  filter_upwards [hev] with β hβ
  exact hβ L hL

theorem lem_A_5_short_arm {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ)
    (hPrior : AppAPriorPaperCitations Δ E δ) :
    ∃ ν₀ cstar : ℝ, 0 < ν₀ ∧ 0 < cstar ∧
      ∀ (L : ℝ), 1 ≤ L → ∃ C_L C_tail : ℝ, 1 ≤ C_L ∧ 1 ≤ C_tail ∧
        ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
          let N := firstExcessScale β δ
          ∀ {V : Type} [Fintype V] [DecidableEq V] (F : FiniteGraph V)
            (rc : RandomCurrentModel F) (ι : Site → Option V)
            (z : Site) (C₂ r : ℕ) (I_bands : Finset ℕ),
            60 ≤ C₂ → 20 ≤ r → ((C₂ * r : ℕ) : ℝ) ≤ cstar * (N : ℝ) →
            IsHomogeneousInCube F ι β z (C₂ * r) →
            (∀ m ∈ I_bands, 1 ≤ m ∧ 8 * m ≤ r / 20) →
            (∀ m₁ ∈ I_bands, ∀ m₂ ∈ I_bands, m₁ < m₂ → 2 ^ 18 * m₁ ≤ m₂) →
            let HighLoss (D : Finset V) : Prop :=
              C_L * (I_bands.card : ℝ) < ∑ m ∈ I_bands, bandLoss F (F.deleteVertices D) ι z m ν₀
            (∀ (π α : V → ℝ),
              (∀ v, 0 ≤ π v ∧ 0 ≤ α v) →
              (∀ v, π v ≠ 0 → ∃ x ∈ closedCube z (r / 20), ι x = some v) →
              (∀ x ∈ closedCube z (2 * r), ∀ vx, ι x = some vx → α vx = 0) →
              let N_α := F.pairMeasure (embeddedUniform ι (closedCube z r)) α
              (∑ D : Finset V, if HighLoss D then compWeightMeasure rc π α D else 0) ≤
                C_tail * Real.exp (-(L * (I_bands.card : ℝ))) *
                  √(F.pairMeasure π π / criticalA r) * N_α) ∧
            (∀ (π ν : V → ℝ),
              (∀ v, 0 ≤ π v ∧ 0 ≤ ν v) →
              (∑ D : Finset V, if HighLoss D then compWeightMeasure rc π ν D else 0) ≤
                C_tail * Real.exp (-(L * (I_bands.card : ℝ))) *
                  √(F.pairMeasure π π * F.pairMeasure ν ν)) := by
  obtain ⟨_, _, _, _, ν₀, _, _, _, _, hν₀, _⟩ := lem_A_3_band_cut h hPrior
  obtain ⟨cstar, C_tail, hc, hCt, hgen⟩ := lem_A_5_short_arm_for_nu h hPrior hν₀
  refine ⟨ν₀, cstar, hν₀, hc, fun L hL => ?_⟩
  obtain ⟨C_L, hCL, hev⟩ := hgen L hL
  exact ⟨C_L, C_tail, hCL, hCt, hev⟩

/-- **Lemma A.6 (`join:pairtail`, Exact `p * (1 - p)` Two-Ghost Disconnection & Band-Loss Tails):**
Proved from `exp_bandLoss_le_twoCopyMean_deleted`, `twoCopyMean_pqP_ne_zero_eq_half`,
`LowTemp` eq. `(A.5)`, two-copy `(J3)` shell comparability, `Ordered` Lemma 5.2(iv), and Markov's
inequality (keeping the exact factor `p * (1 - p)` with `p = signMatchProb F s g`):
1. `W_F(π, s){g ∉ D} ≤ C_pairtail * p * (1 - p) * √(F.pairMeasure π π)`,
2. `W_F(π, s){g ∉ D ∧ ∑_{m ∈ I_bands} K_m(F - D) > C_L * |I_bands|} ≤ C_pairtail * exp(-L * |I_bands|) * p * (1 - p) * √(F.pairMeasure π π)`. -/
private lemma lem_A_6_crossing_for_nu {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ)
    (hPrior : AppAPriorPaperCitations Δ E δ)
    {ν₀ : ℝ} (hν₀ : 0 < ν₀) :
    ∃ cstar C_pairtail : ℝ, 0 < cstar ∧ 1 ≤ C_pairtail ∧
      ∀ (L : ℝ), 1 ≤ L → ∃ C_L : ℝ, 1 ≤ C_L ∧
        ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
          let N := firstExcessScale β δ
          ∀ {V : Type} [Fintype V] [DecidableEq V] (F : FiniteGraph V)
            (rc : RandomCurrentModel F) (ι : Site → Option V)
            (z : Site) (C₂ r : ℕ) (I_bands : Finset ℕ) (π : V → ℝ) (s g : V),
            60 ≤ C₂ → 20 ≤ r → ((C₂ * r : ℕ) : ℝ) ≤ cstar * (N : ℝ) →
            IsHomogeneousInCube F ι β z (C₂ * r) →
            (∀ m ∈ I_bands, 1 ≤ m ∧ 8 * m ≤ r / 20) →
            (∀ m₁ ∈ I_bands, ∀ m₂ ∈ I_bands, m₁ < m₂ → 2 ^ 18 * m₁ ≤ m₂) →
            (∀ v, 0 ≤ π v) →
            (∀ v, π v ≠ 0 → ∃ x ∈ closedCube z (r / 20), ι x = some v) →
            (∀ x ∈ closedCube z (2 * r), ι x ≠ some s ∧ ι x ≠ some g) →
            let p := signMatchProb F s g
            let δ_s : V → ℝ := fun v => if v = s then 1 else 0
            let HighLoss (D : Finset V) : Prop :=
              C_L * (I_bands.card : ℝ) < ∑ m ∈ I_bands, bandLoss F (F.deleteVertices D) ι z m ν₀
            (∑ D : Finset V, if g ∉ D then compWeightMeasure rc π δ_s D else 0) ≤
              C_pairtail * p * (1 - p) * √(F.pairMeasure π π) ∧
            (∑ D : Finset V, if g ∉ D ∧ HighLoss D then compWeightMeasure rc π δ_s D else 0) ≤
              C_pairtail * Real.exp (-(L * (I_bands.card : ℝ))) * p * (1 - p) *
                √(F.pairMeasure π π) := by
  obtain ⟨cstar_loss, v_loss, C_loss, hc_loss, hv_loss, hC_loss, hev_loss⟩ :=
    a5_two_copy_loss_of_ordered_exp h hPrior.ordered_lem_5_2_iv_exp_quad ν₀ hν₀
  obtain ⟨cstar_ghost, C_ghost, hc_ghost, hC_ghost, hev_ghost⟩ :=
    a6_ghost_bounds_of_local h.upstream.local_est
  let C_pairtail : ℝ := max (4 * C_ghost) (2 * C_ghost ^ 2 * √C_loss)
  have hCp_ge1 : 1 ≤ C_pairtail := (by linarith : 1 ≤ 4 * C_ghost).trans (le_max_left _ _)
  refine ⟨min cstar_loss cstar_ghost, C_pairtail, lt_min hc_loss hc_ghost, hCp_ge1, ?_⟩
  intro L hL1
  let C_L : ℝ := 1 + (C_loss + L) / v_loss
  have hCL1 : 1 ≤ C_L := by
    dsimp [C_L]
    linarith [div_nonneg (by linarith [zero_le_one.trans hC_loss] : 0 ≤ C_loss + L) hv_loss.le]
  refine ⟨C_L, hCL1, ?_⟩
  filter_upwards [hev_loss, hev_ghost] with β hlossβ hghostβ
  classical
  intro N V _ _ F rc ι z C₂ r I_bands π s g hC₂ hr20 hC2r_N hHom hI_range hI_sep
    hπ_nn hπ_supp hsg_out p δ_s HighLoss
  have h60r : 60 * r ≤ C₂ * r := Nat.mul_le_mul_right r hC₂
  let R_κ : ℕ := r / 20
  have hRκ_1 : 1 ≤ R_κ := by dsimp [R_κ]; omega
  have h20Rκ_sub : closedCube z (20 * R_κ) ⊆ closedCube z (C₂ * r) :=
    AppA1Local261GProof.closedCube_mono z (by dsimp [R_κ]; omega)
  have hHom_κ : IsHomogeneousInCube F ι β z (20 * R_κ) :=
    isHomogeneousInCube_mono (by omega) h20Rκ_sub hHom
  have h20Rκ_N_loss : ((20 * R_κ : ℕ) : ℝ) ≤ cstar_loss * (N : ℝ) :=
    (Nat.cast_le.mpr (by dsimp [R_κ]; omega : 20 * R_κ ≤ C₂ * r)).trans
      (hC2r_N.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg N)))
  have h20Rκ_N_ghost : ((20 * R_κ : ℕ) : ℝ) ≤ cstar_ghost * (N : ℝ) :=
    (Nat.cast_le.mpr (by dsimp [R_κ]; omega : 20 * R_κ ≤ C₂ * r)).trans
      (hC2r_N.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg N)))
  have hΦ2_ub := hlossβ F ι z R_κ I_bands hRκ_1 h20Rκ_N_loss hHom_κ hI_range hI_sep
  obtain ⟨hJ3_rhs, hJ3_lhs⟩ := hghostβ F ι z R_κ hRκ_1 h20Rκ_N_ghost hHom_κ
  have hsg_20Rκ : ∀ x ∈ closedCube z (20 * R_κ), ι x ≠ some s ∧ ι x ≠ some g :=
    fun x hx => hsg_out x (AppA1Local261GProof.closedCube_mono z (by dsimp [R_κ]; omega) hx)
  -- Helper summing `component_two_copy F rc i s f` over `π i`:
  have hA5_π : ∀ f : (V → ℝ) → ℝ, (∀ q, 0 ≤ f q) → (∀ q, f (-q) = f q) →
      ∑ D : Finset V, compWeightMeasure rc π δ_s D *
          twoCopyMean (F.deleteVertices D).J (fun _ => 0) (fun q => f (pqPDeleted D q.1 q.2)) =
      2 * twoCopyMean F.J (fun _ => 0)
        (fun q => (∑ i : V, π i * pqQ q.1 q.2 i) * pqQ q.1 q.2 s * f (pqP q.1 q.2)) := by
    intro f hf_nn hf_ev
    have hcomp_eq : ∀ D : Finset V,
        compWeightMeasure rc π δ_s D = ∑ i : V, π i * rc.compWeight i s D := by
      intro D
      unfold compWeightMeasure
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single s
        (fun b _ hb => by simp [δ_s, hb])
        (fun h0 => absurd (Finset.mem_univ _) h0)]
      simp [δ_s]
    simp_rw [hcomp_eq, Finset.sum_mul]
    rw [Finset.sum_comm]
    have h1 : (∑ i : V, ∑ D : Finset V,
        π i * rc.compWeight i s D *
          twoCopyMean (F.deleteVertices D).J (fun _ => 0) (fun q => f (pqPDeleted D q.1 q.2))) =
        ∑ i : V, π i * (2 * twoCopyMean F.J (fun _ => 0)
          (fun q => pqQ q.1 q.2 i * pqQ q.1 q.2 s * f (pqP q.1 q.2))) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp_rw [mul_assoc (π i), ← Finset.mul_sum, ← component_two_copy F rc i s f hf_nn hf_ev]
    rw [h1]
    unfold twoCopyMean
    simp_rw [← mul_div_assoc, ← Finset.sum_div]
    congr 1
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    exact Finset.sum_congr rfl fun i _ => by ring
  have hcomp_nn : ∀ D : Finset V, 0 ≤ compWeightMeasure rc π δ_s D := fun D =>
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      mul_nonneg (mul_nonneg (hπ_nn a) (by dsimp [δ_s]; split_ifs <;> positivity))
        (rc.compWeight_nonneg a b D)
  have hp_bounds : 0 ≤ p ∧ p ≤ 1 := by
    dsimp [p, signMatchProb]; unfold FiniteGraph.expect
    refine ⟨?_, ?_⟩
    · unfold gibbsMean
      exact div_nonneg (Finset.sum_nonneg fun σ _ =>
        mul_nonneg (weight_pos _ _ σ).le (by dsimp only; split_ifs <;> positivity))
        (partitionFn_pos _ _).le
    · exact (gibbsMean_mono F.J (fun _ => 0) fun σ => by split_ifs <;> norm_num).trans_eq
        (gibbsMean_const F.J (fun _ => 0) 1)
  have hp1p_nn : 0 ≤ p * (1 - p) := mul_nonneg hp_bounds.1 (sub_nonneg.mpr hp_bounds.2)
  constructor
  · -- Part 1: `g ∉ D` via `f₁(q) = (if q g ≠ 0 then 1 else 0) * 1`
    let f₁ : (V → ℝ) → ℝ := fun q => (if q g ≠ 0 then 1 else 0) * 1
    have hf₁_nn : ∀ q, 0 ≤ f₁ q := fun q => by dsimp [f₁]; split_ifs <;> positivity
    have hf₁_ev : ∀ q, f₁ (-q) = f₁ q := fun q => by
      dsimp [f₁]; simp [neg_eq_zero]
    have hrhs_lb1 :
        (1 / 2 : ℝ) * (∑ D : Finset V, if g ∉ D then compWeightMeasure rc π δ_s D else 0) ≤
        ∑ D : Finset V, compWeightMeasure rc π δ_s D *
          twoCopyMean (F.deleteVertices D).J (fun _ => 0) (fun q => f₁ (pqPDeleted D q.1 q.2)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun D _ => ?_
      by_cases hgD : g ∉ D
      · rw [if_pos hgD]
        have hg_in : ¬ (g ∈ D) := hgD
        have heq_del : (fun q : (V → Bool) × (V → Bool) => f₁ (pqPDeleted D q.1 q.2)) =
            (fun q => if pqP q.1 q.2 g ≠ 0 then 1 else 0) := by
          funext q
          simp [f₁, pqPDeleted, hg_in]
        rw [heq_del, twoCopyMean_pqP_ne_zero_eq_half (F.deleteVertices D) g, mul_comm]
      · rw [if_neg hgD, mul_zero]
        refine mul_nonneg (hcomp_nn D) ?_
        unfold twoCopyMean
        exact div_nonneg (Finset.sum_nonneg fun q _ =>
          mul_nonneg (mul_nonneg (weight_pos _ _ q.1).le (weight_pos _ _ q.2).le) (hf₁_nn _))
          (mul_pos (partitionFn_pos _ _) (partitionFn_pos _ _)).le
    have hlhs_ub1 := hJ3_lhs π s g hπ_nn hπ_supp hsg_20Rκ
      (fun _ => 1) (fun _ => zero_le_one) (fun _ => rfl) (fun _ _ _ => rfl)
    have htc_1 : twoCopyMean F.J (fun _ => 0) (fun _ => (1 : ℝ) ^ 2) = 1 := by
      unfold twoCopyMean
      simp only [one_pow, mul_one, Fintype.sum_prod_type]
      have hfac : (∑ σ : V → Bool, ∑ τ : V → Bool,
          weight F.J (fun _ => 0) σ * weight F.J (fun _ => 0) τ) =
          partitionFn F.J (fun _ => 0) * partitionFn F.J (fun _ => 0) := by
        unfold partitionFn
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
      rw [hfac, div_self (mul_pos (partitionFn_pos _ _) (partitionFn_pos _ _)).ne']
    rw [htc_1, Real.sqrt_one, mul_one] at hlhs_ub1
    have hcomb1 :
        (1 / 2 : ℝ) * (∑ D : Finset V, if g ∉ D then compWeightMeasure rc π δ_s D else 0) ≤
        2 * (C_ghost * (p * (1 - p)) * √(F.pairMeasure π π)) :=
      hrhs_lb1.trans ((hA5_π f₁ hf₁_nn hf₁_ev).trans_le
        (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hlhs_ub1) zero_le_two))
    calc (∑ D : Finset V, if g ∉ D then compWeightMeasure rc π δ_s D else 0)
        ≤ (4 * C_ghost) * p * (1 - p) * √(F.pairMeasure π π) := by linarith
      _ ≤ C_pairtail * p * (1 - p) * √(F.pairMeasure π π) :=
          mul_le_mul_of_nonneg_right
            (by
              have h1 : (4 * C_ghost) * (p * (1 - p)) ≤ C_pairtail * (p * (1 - p)) :=
                mul_le_mul_of_nonneg_right (le_max_left _ _) hp1p_nn
              linarith)
            (Real.sqrt_nonneg _)
  · -- Part 2: `g ∉ D ∧ HighLoss D` via `f₂(q) = (if q g ≠ 0 then 1 else 0) * Φ(q)`
    let B_mat := bandLossMat ι z ν₀ I_bands
    let Φ : (V → ℝ) → ℝ := fun q =>
      Real.exp (v_loss * ∑ u : V, ∑ w : V, B_mat u w * (F.pair u w - 2 * q u * q w))
    let f₂ : (V → ℝ) → ℝ := fun q => (if q g ≠ 0 then 1 else 0) * Φ q
    have hΦ_nn : ∀ q, 0 ≤ Φ q := fun _ => (Real.exp_pos _).le
    have hΦ_ev : ∀ q, Φ (-q) = Φ q := fun q => by
      dsimp [Φ]; congr 2
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => by simp
    have hf₂_nn : ∀ q, 0 ≤ f₂ q := fun q =>
      mul_nonneg (by split_ifs <;> positivity) (hΦ_nn q)
    have hf₂_ev : ∀ q, f₂ (-q) = f₂ q := fun q => by
      dsimp [f₂]; rw [hΦ_ev]; simp [neg_eq_zero]
    -- Show `Φ` depends only on `closedCube z (8 * R_κ)`
    have hΦ_dep : ∀ q₁ q₂ : V → ℝ,
        (∀ x ∈ closedCube z (8 * R_κ), ∀ vx, ι x = some vx → q₁ vx = q₂ vx) → Φ q₁ = Φ q₂ := by
      intro q₁ q₂ hEq
      dsimp [Φ, B_mat, bandLossMat]
      congr 2
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
      by_cases hBuw : (∑ m ∈ I_bands, ∑ j ∈ Finset.range (Nat.log 2 m + 1),
          (((2 ^ j : ℕ) : ℝ) / (m : ℝ)) ^ (3 + ν₀) / criticalA m *
            ∑ x ∈ bandGridCorners z m (2 ^ j),
              (∑ y ∈ bandCell x (2 ^ j), if ι y = some u then uniformWeight (bandCell x (2 ^ j)) y else 0) *
              (∑ y ∈ bandCell x (2 ^ j), if ι y = some w then uniformWeight (bandCell x (2 ^ j)) y else 0)) = 0
      · rw [hBuw, zero_mul, zero_mul]
      · -- `B_mat u w ≠ 0` implies both `u` and `w` lie in `ι(closedCube z (8 * R_κ))`!
        have hex_uw : (∃ x ∈ closedCube z (8 * R_κ), ι x = some u) ∧
            (∃ x ∈ closedCube z (8 * R_κ), ι x = some w) := by
          by_contra hnot
          apply hBuw
          refine Finset.sum_eq_zero fun m hm => Finset.sum_eq_zero fun j hj => ?_
          have hm_rng := hI_range m hm
          have hj_le : j ≤ Nat.log 2 m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have h2j_le_m : 2 ^ j ≤ m :=
            (Nat.pow_le_pow_right two_pos hj_le).trans (Nat.pow_log_le_self 2 (by omega))
          have h0_sum : (∑ x ∈ bandGridCorners z m (2 ^ j),
              (∑ y ∈ bandCell x (2 ^ j), if ι y = some u then uniformWeight (bandCell x (2 ^ j)) y else 0) *
              (∑ y ∈ bandCell x (2 ^ j), if ι y = some w then uniformWeight (bandCell x (2 ^ j)) y else 0)) = 0 := by
            refine Finset.sum_eq_zero fun x hx => ?_
            have hsub_8R : bandCell x (2 ^ j) ⊆ closedCube z (8 * R_κ) := by
              intro y hy
              have hyB : y ∈ bandSet z m := (Finset.mem_filter.mp hx).2.2 hy
              exact AppA1Local261GProof.closedCube_mono z (by omega : 6 * m ≤ 8 * R_κ)
                (Finset.mem_sdiff.mp hyB).1
            by_cases hu : ∃ qx ∈ closedCube z (8 * R_κ), ι qx = some u
            · have hw : ¬ ∃ qy ∈ closedCube z (8 * R_κ), ι qy = some w := fun hw => hnot ⟨hu, hw⟩
              have hw0 : (∑ y ∈ bandCell x (2 ^ j),
                  if ι y = some w then uniformWeight (bandCell x (2 ^ j)) y else 0) = 0 :=
                Finset.sum_eq_zero fun y hy => by
                  have hne_w : ι y ≠ some w := fun hιw => hw ⟨y, hsub_8R hy, hιw⟩
                  simp only [hne_w, ↓reduceIte]
              rw [hw0, mul_zero]
            · have hu0 : (∑ y ∈ bandCell x (2 ^ j),
                  if ι y = some u then uniformWeight (bandCell x (2 ^ j)) y else 0) = 0 :=
                Finset.sum_eq_zero fun y hy => by
                  have hne_u : ι y ≠ some u := fun hιu => hu ⟨y, hsub_8R hy, hιu⟩
                  simp only [hne_u, ↓reduceIte]
              rw [hu0, zero_mul]
          rw [h0_sum, mul_zero]
        obtain ⟨⟨xu, hxu, hιu⟩, ⟨xw, hxw, hιw⟩⟩ := hex_uw
        rw [hEq xu hxu u hιu, hEq xw hxw w hιw]
    have hA_pos : ∀ m ∈ I_bands, 0 < criticalA m := fun m _ => h.critical.criticalA_pos m
    have hrhs_lb2 :
        (C_ghost⁻¹ * Real.exp ((C_loss + L) * (I_bands.card : ℝ))) *
          (∑ D : Finset V, if g ∉ D ∧ HighLoss D then compWeightMeasure rc π δ_s D else 0) ≤
        ∑ D : Finset V, compWeightMeasure rc π δ_s D *
          twoCopyMean (F.deleteVertices D).J (fun _ => 0) (fun q => f₂ (pqPDeleted D q.1 q.2)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun D _ => ?_
      split_ifs with hcond
      · obtain ⟨hgD, hH⟩ := hcond
        have hsum_sub :
            ∑ m ∈ I_bands, (bandLoss F (F.deleteVertices D) ι z m ν₀ - 1) =
            (∑ m ∈ I_bands, bandLoss F (F.deleteVertices D) ι z m ν₀) - (I_bands.card : ℝ) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hgt : (C_loss + L) * (I_bands.card : ℝ) ≤
            v_loss * ∑ m ∈ I_bands, (bandLoss F (F.deleteVertices D) ι z m ν₀ - 1) := by
          rw [hsum_sub]
          dsimp [HighLoss, C_L] at hH
          have h1 : ((C_loss + L) / v_loss) * (I_bands.card : ℝ) <
              (∑ m ∈ I_bands, bandLoss F (F.deleteVertices D) ι z m ν₀) - (I_bands.card : ℝ) := by
            linarith
          have hm := mul_le_mul_of_nonneg_left h1.le hv_loss.le
          rwa [← mul_assoc, mul_div_cancel₀ _ hv_loss.ne'] at hm
        have hjens := exp_bandLoss_le_twoCopyMean_deleted F D ι z ν₀ v_loss I_bands hv_loss.le hA_pos
        have hg_20R : ∀ x ∈ closedCube z (20 * R_κ), ι x ≠ some g := fun x hx => (hsg_20Rκ x hx).2
        have hj3 := hJ3_rhs D g hg_20R hgD Φ hΦ_nn hΦ_dep
        have hCg_nn : 0 ≤ C_ghost⁻¹ := inv_nonneg.mpr (zero_le_one.trans hC_ghost)
        have hstep : C_ghost⁻¹ * Real.exp ((C_loss + L) * (I_bands.card : ℝ)) ≤
            twoCopyMean (F.deleteVertices D).J (fun _ => 0) (fun q => f₂ (pqPDeleted D q.1 q.2)) :=
          (mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr hgt).trans hjens) hCg_nn).trans hj3
        calc (C_ghost⁻¹ * Real.exp ((C_loss + L) * (I_bands.card : ℝ))) * compWeightMeasure rc π δ_s D
            = compWeightMeasure rc π δ_s D * (C_ghost⁻¹ * Real.exp ((C_loss + L) * (I_bands.card : ℝ))) :=
              mul_comm _ _
          _ ≤ compWeightMeasure rc π δ_s D *
                twoCopyMean (F.deleteVertices D).J (fun _ => 0) (fun q => f₂ (pqPDeleted D q.1 q.2)) :=
              mul_le_mul_of_nonneg_left hstep (hcomp_nn D)
      · rw [mul_zero]
        refine mul_nonneg (hcomp_nn D) ?_
        unfold twoCopyMean
        exact div_nonneg (Finset.sum_nonneg fun q _ =>
          mul_nonneg (mul_nonneg (weight_pos _ _ q.1).le (weight_pos _ _ q.2).le) (hf₂_nn _))
          (mul_pos (partitionFn_pos _ _) (partitionFn_pos _ _)).le
    have hlhs_ub2 := (hJ3_lhs π s g hπ_nn hπ_supp hsg_20Rκ Φ hΦ_nn hΦ_ev hΦ_dep).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hΦ2_ub) (by positivity))
    have hcomb2 :
        (C_ghost⁻¹ * Real.exp ((C_loss + L) * (I_bands.card : ℝ))) *
          (∑ D : Finset V, if g ∉ D ∧ HighLoss D then compWeightMeasure rc π δ_s D else 0) ≤
        2 * (C_ghost * (p * (1 - p)) * √(F.pairMeasure π π) *
          √(C_loss * Real.exp (C_loss * (I_bands.card : ℝ)))) :=
      hrhs_lb2.trans ((hA5_π f₂ hf₂_nn hf₂_ev).trans_le
        (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hlhs_ub2) zero_le_two))
    have hCl_pos : 0 < C_loss := lt_of_lt_of_le zero_lt_one hC_loss
    have hCg_pos : 0 < C_ghost := lt_of_lt_of_le zero_lt_one hC_ghost
    have hden_pos : 0 < C_ghost⁻¹ * Real.exp ((C_loss + L) * (I_bands.card : ℝ)) :=
      mul_pos (inv_pos.mpr hCg_pos) (Real.exp_pos _)
    have hdiv2 := (le_div_iff₀' hden_pos).mpr hcomb2
    refine hdiv2.trans ?_
    rw [Real.sqrt_mul hCl_pos.le]
    have hexp_le : √(Real.exp (C_loss * (I_bands.card : ℝ))) ≤
        Real.exp (C_loss * (I_bands.card : ℝ)) := by
      have hge1 : 1 ≤ Real.exp (C_loss * (I_bands.card : ℝ)) :=
        Real.one_le_exp (mul_nonneg hCl_pos.le (Nat.cast_nonneg _))
      rw [Real.sqrt_le_left (zero_le_one.trans hge1)]
      nlinarith
    have hrat_exp :
        (√C_loss * √(Real.exp (C_loss * (I_bands.card : ℝ)))) /
          (C_ghost⁻¹ * Real.exp ((C_loss + L) * (I_bands.card : ℝ))) ≤
        C_ghost * √C_loss * Real.exp (-(L * (I_bands.card : ℝ))) := by
      calc (√C_loss * √(Real.exp (C_loss * (I_bands.card : ℝ)))) /
            (C_ghost⁻¹ * Real.exp ((C_loss + L) * (I_bands.card : ℝ)))
          ≤ (√C_loss * Real.exp (C_loss * (I_bands.card : ℝ))) /
              (C_ghost⁻¹ * Real.exp ((C_loss + L) * (I_bands.card : ℝ))) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hexp_le (Real.sqrt_nonneg _)) hden_pos.le
        _ = C_ghost * √C_loss *
              (Real.exp (C_loss * (I_bands.card : ℝ)) /
                Real.exp ((C_loss + L) * (I_bands.card : ℝ))) := by
            field_simp [hCg_pos.ne', (Real.exp_pos ((C_loss + L) * (I_bands.card : ℝ))).ne']
        _ = C_ghost * √C_loss * Real.exp (-(L * (I_bands.card : ℝ))) := by
            rw [← Real.exp_sub]; congr 2; ring
    calc (2 * (C_ghost * (p * (1 - p)) * √(F.pairMeasure π π) *
            (√C_loss * √(Real.exp (C_loss * (I_bands.card : ℝ)))))) /
            (C_ghost⁻¹ * Real.exp ((C_loss + L) * (I_bands.card : ℝ)))
        = (2 * C_ghost * (p * (1 - p)) * √(F.pairMeasure π π)) *
            ((√C_loss * √(Real.exp (C_loss * (I_bands.card : ℝ)))) /
              (C_ghost⁻¹ * Real.exp ((C_loss + L) * (I_bands.card : ℝ)))) := by ring
      _ ≤ (2 * C_ghost * (p * (1 - p)) * √(F.pairMeasure π π)) *
            (C_ghost * √C_loss * Real.exp (-(L * (I_bands.card : ℝ)))) :=
          mul_le_mul_of_nonneg_left hrat_exp (by positivity)
      _ = (2 * C_ghost ^ 2 * √C_loss) * Real.exp (-(L * (I_bands.card : ℝ))) *
            p * (1 - p) * √(F.pairMeasure π π) := by ring
      _ ≤ C_pairtail * Real.exp (-(L * (I_bands.card : ℝ))) *
            p * (1 - p) * √(F.pairMeasure π π) := by
          have h1 : (2 * C_ghost ^ 2 * √C_loss) * Real.exp (-(L * (I_bands.card : ℝ))) * (p * (1 - p)) ≤
              C_pairtail * Real.exp (-(L * (I_bands.card : ℝ))) * (p * (1 - p)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
              hp1p_nn
          refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
          linarith

theorem lem_A_6_crossing {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ)
    (hPrior : AppAPriorPaperCitations Δ E δ) :
    ∃ ν₀ cstar : ℝ, 0 < ν₀ ∧ 0 < cstar ∧
      ∀ (L : ℝ), 1 ≤ L → ∃ C_L C_pairtail : ℝ, 1 ≤ C_L ∧ 1 ≤ C_pairtail ∧
        ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
          let N := firstExcessScale β δ
          ∀ {V : Type} [Fintype V] [DecidableEq V] (F : FiniteGraph V)
            (rc : RandomCurrentModel F) (ι : Site → Option V)
            (z : Site) (C₂ r : ℕ) (I_bands : Finset ℕ) (π : V → ℝ) (s g : V),
            60 ≤ C₂ → 20 ≤ r → ((C₂ * r : ℕ) : ℝ) ≤ cstar * (N : ℝ) →
            IsHomogeneousInCube F ι β z (C₂ * r) →
            (∀ m ∈ I_bands, 1 ≤ m ∧ 8 * m ≤ r / 20) →
            (∀ m₁ ∈ I_bands, ∀ m₂ ∈ I_bands, m₁ < m₂ → 2 ^ 18 * m₁ ≤ m₂) →
            (∀ v, 0 ≤ π v) →
            (∀ v, π v ≠ 0 → ∃ x ∈ closedCube z (r / 20), ι x = some v) →
            (∀ x ∈ closedCube z (2 * r), ι x ≠ some s ∧ ι x ≠ some g) →
            let p := signMatchProb F s g
            let δ_s : V → ℝ := fun v => if v = s then 1 else 0
            let HighLoss (D : Finset V) : Prop :=
              C_L * (I_bands.card : ℝ) < ∑ m ∈ I_bands, bandLoss F (F.deleteVertices D) ι z m ν₀
            (∑ D : Finset V, if g ∉ D then compWeightMeasure rc π δ_s D else 0) ≤
              C_pairtail * p * (1 - p) * √(F.pairMeasure π π) ∧
            (∑ D : Finset V, if g ∉ D ∧ HighLoss D then compWeightMeasure rc π δ_s D else 0) ≤
              C_pairtail * Real.exp (-(L * (I_bands.card : ℝ))) * p * (1 - p) *
                √(F.pairMeasure π π) := by
  obtain ⟨_, _, _, _, ν₀, _, _, _, _, hν₀, _⟩ := lem_A_3_band_cut h hPrior
  obtain ⟨cstar, C_pairtail, hc, hCp, hgen⟩ := lem_A_6_crossing_for_nu h hPrior hν₀
  refine ⟨ν₀, cstar, hν₀, hc, fun L hL => ?_⟩
  obtain ⟨C_L, hCL, hev⟩ := hgen L hL
  exact ⟨C_L, C_pairtail, hCL, hCp, hev⟩

/-- **Lemma A.7 (`join:bond`, Full Local Integration with `AppA1_Local261GProof`):**
Combines `AppA1Local261GProof.lemma_A_7_exists_thresholds`,
`AppA1Local261GProof.local_261G_step4_heated_cov_lower_and_upper` (our local proof of Part Eight
Prop 4.1 Step 4!), and `AppA1Local261GProof.lemma_A_7_join_bond` to prove BOTH parts (i) and (ii)
of version 3 Lemma A.7 on EVERY finite ferromagnetic graph `F : FiniteGraph V` homogeneous
in `Q_{C₂ r}(z)` (`C₂_min ≤ C₂`, `r₀ ≤ r`, `⌊ratio_min⌋ ≤ s`, `ratio_min * s ≤ r`, `(C₂ * r : ℝ) ≤ cstar * N`)! -/
theorem lem_A_7_join_bond_full {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ)
    (hPrior : AppAPriorPaperCitations Δ E δ) :
    ∃ (cstar ω C_ope c_b C_b c_I C_X : ℝ) (C₂_min r₀ : ℕ) (ratio_min : ℝ),
      0 < cstar ∧ 0 < ω ∧ 0 < C_ope ∧ 0 < c_b ∧ 0 < C_b ∧ 0 < c_I ∧ 0 < C_X ∧
      60 ≤ C₂_min ∧ 20 ≤ r₀ ∧ 8 ≤ ratio_min ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        let N := firstExcessScale β δ
        ∀ {V : Type} [Fintype V] [DecidableEq V] (F : FiniteGraph V) (ι : Site → Option V)
          (z : Site) (dir : Fin 3) (s r C₂ : ℕ),
          C₂_min ≤ C₂ → r₀ ≤ r → 1 ≤ s → ⌊ratio_min⌋₊ ≤ s → ratio_min * (s : ℝ) ≤ (r : ℝ) →
          ((C₂ * r : ℕ) : ℝ) ≤ cstar * (N : ℝ) →
          IsHomogeneousInCube F ι β z (C₂ * r) →
          ∃ (S_π₁ S_π₂ S_ν₁ S_ν₂ : Finset Site) (π₁ π₂ ν₁ ν₂ : Site → ℝ) (b c_star : ℝ),
            Disjoint S_π₁ S_π₂ ∧ Disjoint S_ν₁ S_ν₂ ∧
            S_π₁ ⊆ closedCube z s ∧ S_π₂ ⊆ closedCube z s ∧
            (∀ x, 0 ≤ π₁ x ∧ 0 ≤ π₂ x ∧ 0 ≤ ν₁ x ∧ 0 ≤ ν₂ x) ∧
            (∀ x, x ∉ S_π₁ → π₁ x = 0) ∧ (∀ x, x ∉ S_π₂ → π₂ x = 0) ∧
            (∀ x, x ∉ S_ν₁ → ν₁ x = 0) ∧ (∀ x, x ∉ S_ν₂ → ν₂ x = 0) ∧
            (∑ x ∈ S_π₁, π₁ x = 1) ∧ (∑ x ∈ S_π₂, π₂ x = 1) ∧
            (∑ x ∈ S_ν₁, ν₁ x = 1) ∧ (∑ x ∈ S_ν₂, ν₂ x = 1) ∧
            (∀ x, π₁ x ≤ C_ope / (s : ℝ) ^ 3 ∧ π₂ x ≤ C_ope / (s : ℝ) ^ 3) ∧
            (∀ x, ν₁ x ≤ C_X / (r : ℝ) ^ 3 ∧ ν₂ x ≤ C_X / (r : ℝ) ^ 3) ∧
            (∀ x ∈ S_ν₁ ∪ S_ν₂, x ∈ closedCube z (2 * r) ∧ x ∉ closedCube z (r / 4) ∧
              r ≤ 3 * supDist x z) ∧
            0 < b ∧
            c_b * (criticalA s / bondNorm (s : ℝ)) ≤ b ∧
            b ≤ C_b * (criticalA s / bondNorm (s : ℝ)) ∧
            (let U := AppA1Local261GProof.ballSites z (C₂ * r) ((r : ℝ) / 8)
             let p : V → Prop := fun v => ∃ x ∈ U, ι x = some v
             let π₁_F := embeddedWeight ι S_π₁ π₁
             let π₂_F := embeddedWeight ι S_π₂ π₂
             let ν₁_F := embeddedWeight ι S_ν₁ ν₁
             let ν₂_F := embeddedWeight ι S_ν₂ ν₂
             let e_F : (V → Bool) → ℝ :=
               fun σ => edgeSpin (z, dir) (AppA1Local261GProof.pullConfig ι σ)
             (∀ η : {v : V // ¬ p v} → Bool,
               |AppA1Local261GProof.condMeanOn F p
                 (fun σ => linearSpin π₁_F σ * linearSpin π₂_F σ - b * e_F σ) η - c_star| ≤
                 C_ope * b * bondNorm (r : ℝ) * ((s : ℝ) / (r : ℝ)) ^ ω) ∧
             c_I * b * bondNorm (r : ℝ) * criticalA r ≤
               F.cov (fun σ => linearSpin π₁_F σ * linearSpin π₂_F σ)
                 (fun σ => linearSpin ν₁_F σ * linearSpin ν₂_F σ)) := by
  obtain ⟨cstar_ope, ω, C_ope, c_b, C_b, L, hL, hc_ope, hω, hC_ope, hcb, hCb, hev_ope⟩ :=
    hPrior.hot_lem_3_1_3_heated_ope
  obtain ⟨cstar_cov, c₄, C_X, r₀_raw, hc_cov, hc₄_pos, hCX, hr₀_4, hev_cov⟩ :=
    hPrior.part8_prop_4_1_step4_cov
  obtain ⟨cstar_u, C_u, hc_u, hCu, hev_u⟩ :=
    a7_cond_bond_norm_of_prop41 h
  obtain ⟨cstar_dens, C_dens, hc_dens, hCdens, hev_dens⟩ :=
    a7_marginal_density_of_local h
  obtain ⟨C₂_th, ratio_min, hC₂_4, hrat_8, hth_C2, hth_rat⟩ :=
    AppA1Local261GProof.lemma_A_7_exists_thresholds h.critical hCdens hc₄_pos hCu hCX hC_ope hω
  let C₂_min : ℕ := max 60 C₂_th
  let r₀ : ℕ := max 20 r₀_raw
  let cstar : ℝ := min (min cstar_ope cstar_cov) (min cstar_u cstar_dens)
  refine ⟨cstar, ω, C_ope, c_b, C_b, c₄ / 4, C_X, C₂_min, r₀, max L ratio_min,
    lt_min (lt_min hc_ope hc_cov) (lt_min hc_u hc_dens), hω, hC_ope, hcb, hCb, by positivity, hCX,
    le_max_left _ _, le_max_left _ _, hL.trans (le_max_left _ _), ?_⟩
  filter_upwards [hev_ope, hev_cov, hev_u, hev_dens] with β hopeβ hcovβ huβ hdensβ
  intro N V _ _ F ι z dir s r C₂ hC₂ hr_r0 hs1 hsmin hmaxrat hC2r_N hHom
  have hrat : ratio_min * (s : ℝ) ≤ (r : ℝ) :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg s)).trans hmaxrat
  have hLs : ⌊L⌋₊ ≤ s := (Nat.floor_mono (le_max_left _ _)).trans hsmin
  have hLr : L * (s : ℝ) ≤ (r : ℝ) :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg s)).trans hmaxrat
  have hC₂_th : C₂_th ≤ C₂ := (le_max_right 60 C₂_th).trans hC₂
  have hC₂_60 : 60 ≤ C₂ := (le_max_left 60 C₂_th).trans hC₂
  have hr_raw : r₀_raw ≤ r := (le_max_right 20 r₀_raw).trans hr_r0
  have hr_20 : 20 ≤ r := (le_max_left 20 r₀_raw).trans hr_r0
  have h8s_le_r : 8 * s ≤ r := by
    have : (8 : ℝ) * (s : ℝ) ≤ (r : ℝ) :=
      (mul_le_mul_of_nonneg_right hrat_8 (Nat.cast_nonneg s)).trans hrat
    exact_mod_cast this
  have hC2r_N_ope : ((C₂ * r : ℕ) : ℝ) ≤ cstar_ope * (N : ℝ) :=
    hC2r_N.trans (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) (Nat.cast_nonneg N))
  have hC2r_N_cov : ((C₂ * r : ℕ) : ℝ) ≤ cstar_cov * (N : ℝ) :=
    hC2r_N.trans (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) (Nat.cast_nonneg N))
  have hC2r_N_u : ((C₂ * r : ℕ) : ℝ) ≤ cstar_u * (N : ℝ) :=
    hC2r_N.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (Nat.cast_nonneg N))
  have hC2r_Nd : ((C₂ * r : ℕ) : ℝ) ≤ cstar_dens * (N : ℝ) :=
    hC2r_N.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (Nat.cast_nonneg N))
  have hr_le_C2r : (r : ℝ) ≤ ((C₂ * r : ℕ) : ℝ) :=
    Nat.cast_le.mpr (Nat.le_mul_of_pos_left r (by omega : 0 < C₂))
  have hr_N_ope : (r : ℝ) ≤ cstar_ope * (N : ℝ) := hr_le_C2r.trans hC2r_N_ope
  have hr_N_cov : (r : ℝ) ≤ cstar_cov * (N : ℝ) := hr_le_C2r.trans hC2r_N_cov
  have hr_N_u : (r : ℝ) ≤ cstar_u * (N : ℝ) := hr_le_C2r.trans hC2r_N_u
  -- 1. Large-scale `Hot` Lemma 3.1(3) heated lattice OPE + `ballSites_eq_of_le`
  obtain ⟨S_π₁, S_π₂, π₁, π₂, b, c_star, hdisj_π, hSπ₁_s, hSπ₂_s, hSπ₁_ball, hSπ₂_ball,
    hπ_nn, hπ₁_supp, hπ₂_supp, hπ₁_sum, hπ₂_sum, hπ_dens, hb_lo, hb_hi, hOPE_r⟩ :=
    hopeβ z dir s r hLs hLr hr_N_ope
  have hOPE :
      let U := AppA1Local261GProof.ballSites z (C₂ * r) ((r : ℝ) / 8)
      let Y : (Site → Bool) → ℝ := fun τ =>
        weightedSpin S_π₁ π₁ τ * weightedSpin S_π₂ π₂ τ
      ∀ τ : Site → Bool,
        |boxExpect β U (boundaryField β U (fun y => spin (τ y)))
          (fun σ => Y σ - b * edgeSpin (z, dir) σ) - c_star| ≤
          C_ope * b * bondNorm (r : ℝ) * ((s : ℝ) / (r : ℝ)) ^ ω := by
    intro U Y τ
    have hU : U = AppA1Local261GProof.ballSites z r ((r : ℝ) / 8) :=
      ballSites_eq_of_le z r C₂ (by omega)
    simpa only [hU] using hOPE_r τ
  -- 2. Verbatim Part Eight Prop. 4.1 steps 1 & 4 smooth-ball covariance + Wick `L²` bound
  obtain ⟨S_ν₁, S_ν₂, ν₁, ν₂, hdisj_ν, hsm₁, hsm₂, hν_dens, hX_norm, hCov_μ_lb⟩ :=
    hcovβ z dir r hr_raw hr_N_cov
  have hd_pos_all : ∀ r' : ℕ, r₀_raw ≤ r' → 0 < bondNorm (r' : ℝ) := fun r' hr' =>
    h.critical.bondNorm_pos (r' : ℝ) (by exact_mod_cast (by omega : 1 ≤ r'))
  have hA_pos_all : ∀ r' : ℕ, r₀_raw ≤ r' → 0 < criticalA r' := fun r' _ =>
    h.critical.criticalA_pos r'
  -- 3. Locally discharged `L²(μ)` conditional bond norm (`AppA_A7Bounds`) and `Q_{3r}(z)` marginal density (`AppA_A7Density`)
  have hu_norm := huβ z dir r (by omega) hr_N_u
  obtain ⟨D, hD_bdry, hD_margin, hD_close⟩ :=
    hdensβ z r C₂ (by omega) (by omega) hC2r_Nd F ι hHom
  -- 4. Call our local proof `AppA1Local261GProof.lemma_A_7_join_bond`!
  let Y : (Site → Bool) → ℝ := fun τ => weightedSpin S_π₁ π₁ τ * weightedSpin S_π₂ π₂ τ
  have hY_supp : ∀ τ₁ τ₂ : Site → Bool,
      (∀ x : Site, ‖scaled 1 (x - z)‖ ≤ (s : ℝ) → τ₁ x = τ₂ x) → Y τ₁ = Y τ₂ := by
    intro τ₁ τ₂ hEq
    dsimp [Y, weightedSpin]
    congr 1
    · exact Finset.sum_congr rfl fun x hx => by rw [hEq x (hSπ₁_ball x hx)]
    · exact Finset.sum_congr rfl fun x hx => by rw [hEq x (hSπ₂_ball x hx)]
  have hA7 := AppA1Local261GProof.lemma_A_7_join_bond
    F ι β z dir s r C₂ hs1 h8s_le_r (by omega) hHom Y hY_supp
    hω hC_ope hcb hCb
    (h.critical.bondNorm_pos (s : ℝ) (by exact_mod_cast hs1))
    (h.critical.criticalA_pos s)
    (hd_pos_all r hr_raw) (hA_pos_all r hr_raw)
    ⟨hb_lo, hb_hi⟩ hOPE
    hsm₁ hsm₂ hc₄_pos hCu hCX hCdens.le
    (h.critical.criticalA_pos (3 * r)) (h.critical.criticalA_pos (C₂ * r)).le
    hCov_μ_lb hu_norm hX_norm D hD_bdry hD_margin hD_close
    (hth_C2 C₂ r hC₂_th (by omega))
    (hth_rat s r hs1 hrat)
  -- Identify `weightedSpin S ( · ∘ pullConfig ι)` with `linearSpin (embeddedWeight ι S w)`!
  have hw_pull_eq : ∀ (S : Finset Site) (w : Site → ℝ),
      S ⊆ closedCube z (C₂ * r) →
      ∀ σ : V → Bool,
        weightedSpin S w (AppA1Local261GProof.pullConfig ι σ) =
        linearSpin (embeddedWeight ι S w) σ := by
    intro S w hS_C2r σ
    unfold weightedSpin linearSpin embeddedWeight
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx => ?_
    let vx : V := (ι x).get (hHom.emb_some x (hS_C2r hx))
    have hιx : ι x = some vx := (Option.some_get (hHom.emb_some x (hS_C2r hx))).symm
    rw [Finset.sum_eq_single vx
      (fun v _ hv => by
        have hne : ι x ≠ some v := fun hEq => hv (Option.some.inj (hEq.symm.trans hιx))
        simp only [hne, ↓reduceIte, zero_mul])
      (fun h0 => absurd (Finset.mem_univ _) h0)]
    simp [AppA1Local261GProof.pullConfig, hιx]
  have hs_le_C2r : s ≤ C₂ * r :=
    (by omega : s ≤ r).trans (Nat.le_mul_of_pos_left r (by omega : 0 < C₂))
  have h2r_le_C2r : 2 * r ≤ C₂ * r := Nat.mul_le_mul_right r (by omega : 2 ≤ C₂)
  have hSπ₁_C2r : S_π₁ ⊆ closedCube z (C₂ * r) :=
    hSπ₁_s.trans (AppA1Local261GProof.closedCube_mono z hs_le_C2r)
  have hSπ₂_C2r : S_π₂ ⊆ closedCube z (C₂ * r) :=
    hSπ₂_s.trans (AppA1Local261GProof.closedCube_mono z hs_le_C2r)
  have hSν_range : ∀ x ∈ S_ν₁ ∪ S_ν₂,
      x ∈ closedCube z (2 * r) ∧ x ∉ closedCube z (r / 4) ∧ r ≤ 3 * supDist x z := by
    intro x hx
    have hdist : (r : ℝ) ≤ ‖scaled 1 (x - z)‖ ∧ (supDist x z : ℝ) ≤ 2 * (r : ℝ) := by
      rcases Finset.mem_union.mp hx with hx1 | hx2
      · exact ⟨(hsm₁.dist_range x hx1).1, (hsm₁.dist_range x hx1).2.2⟩
      · exact ⟨(hsm₂.dist_range x hx2).1, (hsm₂.dist_range x hx2).2.2⟩
    have hdecomp : scaled 1 (x - z) =
        EuclideanSpace.single (0 : Fin 3) (((x - z) 0 : ℤ) : ℝ) +
        EuclideanSpace.single (1 : Fin 3) (((x - z) 1 : ℤ) : ℝ) +
        EuclideanSpace.single (2 : Fin 3) (((x - z) 2 : ℤ) : ℝ) := by
      ext i
      fin_cases i <;> simp [scaled]
    have hcoord_le : ∀ i : Fin 3, |(((x - z) i : ℤ) : ℝ)| ≤ (supDist x z : ℝ) := by
      intro i
      have h1 : ((x - z) i).natAbs ≤ supDist x z :=
        Finset.le_sup (f := fun k : Fin 3 => ((x - z) k).natAbs) (Finset.mem_univ i)
      have h2 : |(((x - z) i : ℤ) : ℝ)| = (((x - z) i).natAbs : ℝ) := by
        have hi : ((|((x - z) i)| : ℤ) : ℝ) = ((((x - z) i).natAbs : ℤ) : ℝ) :=
          congrArg Int.cast (Int.abs_eq_natAbs ((x - z) i))
        simpa only [Int.cast_abs, Int.cast_natCast] using hi
      rw [h2]
      exact Nat.cast_le.mpr h1
    have hnorm_le3 : ‖scaled 1 (x - z)‖ ≤ 3 * (supDist x z : ℝ) := by
      rw [hdecomp]
      calc ‖EuclideanSpace.single (0 : Fin 3) (((x - z) 0 : ℤ) : ℝ) +
              EuclideanSpace.single (1 : Fin 3) (((x - z) 1 : ℤ) : ℝ) +
              EuclideanSpace.single (2 : Fin 3) (((x - z) 2 : ℤ) : ℝ)‖
          ≤ ‖EuclideanSpace.single (0 : Fin 3) (((x - z) 0 : ℤ) : ℝ) +
              EuclideanSpace.single (1 : Fin 3) (((x - z) 1 : ℤ) : ℝ)‖ +
            ‖EuclideanSpace.single (2 : Fin 3) (((x - z) 2 : ℤ) : ℝ)‖ := norm_add_le _ _
        _ ≤ ‖EuclideanSpace.single (0 : Fin 3) (((x - z) 0 : ℤ) : ℝ)‖ +
            ‖EuclideanSpace.single (1 : Fin 3) (((x - z) 1 : ℤ) : ℝ)‖ +
            ‖EuclideanSpace.single (2 : Fin 3) (((x - z) 2 : ℤ) : ℝ)‖ :=
            add_le_add (norm_add_le _ _) le_rfl
        _ = |(((x - z) 0 : ℤ) : ℝ)| + |(((x - z) 1 : ℤ) : ℝ)| + |(((x - z) 2 : ℤ) : ℝ)| := by
            simp only [PiLp.norm_single, Real.norm_eq_abs]
        _ ≤ 3 * (supDist x z : ℝ) := by
            linarith [hcoord_le 0, hcoord_le 1, hcoord_le 2]
    have hr_le3 : r ≤ 3 * supDist x z := by
      have : (r : ℝ) ≤ ((3 * supDist x z : ℕ) : ℝ) := by
        push_cast; exact hdist.1.trans hnorm_le3
      exact Nat.cast_le.mp this
    refine ⟨(mem_closedCube_iff_supDist z x (2 * r)).mpr (by exact_mod_cast hdist.2), ?_, hr_le3⟩
    intro hx_in
    have hsup : supDist x z ≤ r / 4 := (mem_closedCube_iff_supDist z x (r / 4)).mp hx_in
    omega
  have hSν₁_C2r : S_ν₁ ⊆ closedCube z (C₂ * r) := fun x hx =>
    AppA1Local261GProof.closedCube_mono z h2r_le_C2r
      (hSν_range x (Finset.mem_union_left _ hx)).1
  have hSν₂_C2r : S_ν₂ ⊆ closedCube z (C₂ * r) := fun x hx =>
    AppA1Local261GProof.closedCube_mono z h2r_le_C2r
      (hSν_range x (Finset.mem_union_right _ hx)).1
  refine ⟨S_π₁, S_π₂, S_ν₁, S_ν₂, π₁, π₂, ν₁, ν₂, b, c_star,
    hdisj_π, hdisj_ν, hSπ₁_s, hSπ₂_s,
    fun x => ⟨(hπ_nn x).1, (hπ_nn x).2, hsm₁.nonneg x, hsm₂.nonneg x⟩,
    hπ₁_supp, hπ₂_supp, hsm₁.supp, hsm₂.supp,
    hπ₁_sum, hπ₂_sum, hsm₁.sum_one, hsm₂.sum_one,
    hπ_dens, hν_dens, hSν_range,
    hA7.1, hb_lo, hb_hi, ?_, ?_⟩
  · intro η
    have hfun : (fun σ : V → Bool =>
        linearSpin (embeddedWeight ι S_π₁ π₁) σ * linearSpin (embeddedWeight ι S_π₂ π₂) σ -
          b * edgeSpin (z, dir) (AppA1Local261GProof.pullConfig ι σ)) =
        (fun σ => Y (AppA1Local261GProof.pullConfig ι σ) -
          b * edgeSpin (z, dir) (AppA1Local261GProof.pullConfig ι σ)) := by
      funext σ
      dsimp [Y]
      rw [hw_pull_eq S_π₁ π₁ hSπ₁_C2r σ, hw_pull_eq S_π₂ π₂ hSπ₂_C2r σ]
    rw [hfun]
    exact (hA7.2.1 η).2
  · have hY_eq : (fun σ : V → Bool =>
        linearSpin (embeddedWeight ι S_π₁ π₁) σ * linearSpin (embeddedWeight ι S_π₂ π₂) σ) =
        (fun σ => Y (AppA1Local261GProof.pullConfig ι σ)) := by
      funext σ
      dsimp [Y]
      rw [hw_pull_eq S_π₁ π₁ hSπ₁_C2r σ, hw_pull_eq S_π₂ π₂ hSπ₂_C2r σ]
    have hX_eq : (fun σ : V → Bool =>
        linearSpin (embeddedWeight ι S_ν₁ ν₁) σ * linearSpin (embeddedWeight ι S_ν₂ ν₂) σ) =
        (fun σ => weightedSpin S_ν₁ ν₁ (AppA1Local261GProof.pullConfig ι σ) *
                  weightedSpin S_ν₂ ν₂ (AppA1Local261GProof.pullConfig ι σ)) := by
      funext σ
      rw [hw_pull_eq S_ν₁ ν₁ hSν₁_C2r σ, hw_pull_eq S_ν₂ ν₂ hSν₂_C2r σ]
    rw [hY_eq, hX_eq]
    exact hA7.2.2.2.2.2.2.2

end IsingOrderedGap.AppAFull
