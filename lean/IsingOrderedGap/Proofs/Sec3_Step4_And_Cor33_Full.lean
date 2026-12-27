-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Earlier material and modification notices are listed in NOTICE.
module

public import IsingOrderedGap.Defs.Core
public import IsingOrderedGap.Defs.Inputs
public import IsingOrderedGap.Proofs.SpinNormAsymp
public import IsingOrderedGap.Proofs.RealAnalysisTools
public import IsingOrderedGap.Proofs.Sec3_Assembly
public import IsingOrderedGap.Proofs.FieldConstruction
public import IsingOrderedGap.Proofs.Ising.Griffiths
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Complete Proofs of Theorem 3.1 Step 4 and Corollary 3.3 (`pure:numbers`) (version 3)

Formalization of Section 3 Step 4 and Corollary 3.3 of
Version 3 (`3d_ising_ordered_phase_mass_gap_v3.tex`, lines 305–355):

1. `lengthScale_spec_and_asymptotics`:
   - `Tendsto (fun β => (lengthScale β : ℝ)) (𝓝[>] criticalCoupling) atTop`,
   - `Tendsto (fun t => t * energyResponse (lengthScale (criticalCoupling + t))) (𝓝[>] 0) (𝓝 1)`,
   - `IsRegularlyVaryingAtZero (fun t => (lengthScale (criticalCoupling + t) : ℝ)) (-(1 / (3 - E)))`,
   - `IsRegularlyVaryingAtZero (fun t => spinNorm (lengthScale (criticalCoupling + t) : ℝ)) (-(Δ / (3 - E)))`.
2. `thm_3_1_step4_mag_limit_and_regVar`:
   From Corollary B.13 (`tilt:dense`) and Step 3 convergence on good temperatures `IsGoodTemp δ' β`,
   proves unrestricted convergence `m(β) b_{R(β)} → M`, regular variation of `m(β_c + t)` at `0⁺`
   with index `Δ / (3 - E)`, and that all near-critical temperatures satisfy `IsGoodTemp δ₀ β` for
   some `δ₀ ∈ (0, 1/2]`.
3. `cor_3_3_susceptibility_and_corr_length`:
   From the conclusions of Theorem 3.1 (`IsOrderedScalingLimit X M`, `m(β) b_{R(β)} → M`, and
   piecewise covariance decay eq. `(3.1)`), constructs compactly supported smooth Schwartz bump
   approximants `φ_{L, η} ∈ 𝓢(Space, ℝ)` (`cubeBumpSchwartz L η`) with
   `1_{[η, L - η]³} ≤ φ_{L, η} ≤ 1_{[0, L]³}` and proves the full statement of Corollary 3.3
   (`pure:numbers`): summability of `truncPair β 0`, rescaled susceptibility limit `χ̂ > 0`,
   correlation-length convergence and comparability `c' R(β) ≤ 1 / pureCorrLengthInv β ≤ C' R(β)`,
   and regular variation of `pureChi (β_c + t)` with index `-(3 - 2 Δ) / (3 - E)`.
-/

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped SchwartzMap BigOperators ContDiff

namespace IsingOrderedGap

/-! ### 1. Basic filter shifts, regular-variation algebra, and `lengthScale` properties -/

private theorem tendsto_add_criticalCoupling :
    Tendsto (fun t : ℝ => criticalCoupling + t) (𝓝[>] (0 : ℝ)) (𝓝[>] criticalCoupling) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have h0 : Tendsto (fun t : ℝ => criticalCoupling + t)
        (𝓝 (0 : ℝ)) (𝓝 (criticalCoupling + 0)) :=
      (continuous_const.add continuous_id).continuousAt
    rw [add_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    change criticalCoupling < criticalCoupling + t
    linarith [show (0 : ℝ) < t from ht]

private theorem tendsto_sub_criticalCoupling :
    Tendsto (fun β : ℝ => β - criticalCoupling) (𝓝[>] criticalCoupling) (𝓝[>] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have h0 : Tendsto (fun β : ℝ => β - criticalCoupling)
        (𝓝 criticalCoupling) (𝓝 (criticalCoupling - criticalCoupling)) :=
      (continuous_id.sub continuous_const).continuousAt
    rw [sub_self] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with β hβ
    change (0 : ℝ) < β - criticalCoupling
    linarith [show criticalCoupling < β from hβ]

private theorem tendsto_const_mul_nhdsGT_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ => c * t) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have h0 : Tendsto (fun t : ℝ => c * t) (𝓝 (0 : ℝ)) (𝓝 (c * 0)) :=
      (continuous_const.mul continuous_id).continuousAt
    rw [mul_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_pos hc ht

private theorem regVarAtZero_inv {f : ℝ → ℝ} {α : ℝ}
    (hf : IsRegularlyVaryingAtZero f α) :
    IsRegularlyVaryingAtZero (fun t => (f t)⁻¹) (-α) := by
  refine ⟨hf.1.mono fun t ht => inv_pos.mpr ht, fun c hc => ?_⟩
  have h1 := (hf.2 c hc).inv₀ (Real.rpow_pos_of_pos hc α).ne'
  rw [← Real.rpow_neg hc.le] at h1
  refine h1.congr fun t => ?_
  calc (f (c * t) / f t)⁻¹
      = f t / f (c * t) := inv_div _ _
    _ = f t * (f (c * t))⁻¹ := div_eq_mul_inv _ _
    _ = (f (c * t))⁻¹ * ((f t)⁻¹)⁻¹ := by rw [inv_inv, mul_comm]
    _ = (f (c * t))⁻¹ / (f t)⁻¹ := (div_eq_mul_inv _ _).symm

private theorem regVarAtZero_mul {f g : ℝ → ℝ} {α β_idx : ℝ}
    (hf : IsRegularlyVaryingAtZero f α) (hg : IsRegularlyVaryingAtZero g β_idx) :
    IsRegularlyVaryingAtZero (fun t => f t * g t) (α + β_idx) := by
  refine ⟨(hf.1.and hg.1).mono fun t h => mul_pos h.1 h.2, fun c hc => ?_⟩
  have h1 := (hf.2 c hc).mul (hg.2 c hc)
  rw [← Real.rpow_add hc] at h1
  exact h1.congr fun t => by ring

private theorem regVarAtZero_pow {f : ℝ → ℝ} {α : ℝ}
    (hf : IsRegularlyVaryingAtZero f α) :
    ∀ n : ℕ, IsRegularlyVaryingAtZero (fun t => f t ^ n) ((n : ℝ) * α)
  | 0 => ⟨Eventually.of_forall fun _ => by simp, fun c _ => by simp⟩
  | n + 1 => by
      have ih := regVarAtZero_pow hf n
      have hmul := regVarAtZero_mul ih hf
      have hidx : (n : ℝ) * α + α = ((n + 1 : ℕ) : ℝ) * α := by push_cast; ring
      rw [hidx] at hmul
      refine ⟨hmul.1.mono fun t ht => ?_, fun c hc => (hmul.2 c hc).congr fun t => ?_⟩
      · simpa only [pow_succ] using ht
      · dsimp only
        rw [← pow_succ, ← pow_succ]

private theorem energyResponse_pos {Δ E : ℝ} (hcrit : CriticalTheoryInputs Δ E)
    {r : ℕ} (hr : 1 ≤ r) : 0 < energyResponse r := by
  unfold energyResponse
  have hr_real : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hb := hcrit.bondNorm_pos (r : ℝ) hr_real
  positivity

private theorem lengthScale_set_bddAbove {Δ E : ℝ} (hcrit : CriticalTheoryInputs Δ E)
    {t : ℝ} (ht : 0 < t) :
    BddAbove {r : ℕ | 1 ≤ r ∧ t * energyResponse r ≤ 1} := by
  obtain ⟨c_W, _, hc_W, _, hW_growth⟩ := hcrit.energyResponse_growth
  have hW1 : 0 < energyResponse 1 := energyResponse_pos hcrit le_rfl
  let M : ℝ := (max 1 (1 / (c_W * t * energyResponse 1))) ^ ((1 : ℝ) / 0.28)
  refine ⟨⌈M⌉₊, fun r hr => ?_⟩
  rcases hr with ⟨hr1, htr⟩
  have hrat : energyResponse r / energyResponse 1 ≤ 1 / (t * energyResponse 1) := by
    rw [div_le_div_iff₀ hW1 (mul_pos ht hW1)]
    calc energyResponse r * (t * energyResponse 1)
        = (t * energyResponse r) * energyResponse 1 := by ring
      _ ≤ 1 * energyResponse 1 := mul_le_mul_of_nonneg_right htr hW1.le
  have hg := (hW_growth 1 r le_rfl hr1).1
  simp only [Nat.cast_one, div_one] at hg
  have hpow : (r : ℝ) ^ (0.28 : ℝ) ≤ max 1 (1 / (c_W * t * energyResponse 1)) := by
    have h1 : c_W * (r : ℝ) ^ (0.28 : ℝ) ≤ 1 / (t * energyResponse 1) := hg.trans hrat
    have h2 : (r : ℝ) ^ (0.28 : ℝ) ≤ 1 / (c_W * t * energyResponse 1) := by
      rw [le_div_iff₀ (by positivity)]
      calc (r : ℝ) ^ (0.28 : ℝ) * (c_W * t * energyResponse 1)
          = (c_W * (r : ℝ) ^ (0.28 : ℝ)) * (t * energyResponse 1) := by ring
        _ ≤ (1 / (t * energyResponse 1)) * (t * energyResponse 1) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 1 := one_div_mul_cancel (by positivity)
    exact h2.trans (le_max_right _ _)
  have hpow2 := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 0.28)
  rw [← Real.rpow_mul (Nat.cast_nonneg r), show (0.28 : ℝ) * ((1 : ℝ) / 0.28) = 1 by norm_num,
    Real.rpow_one] at hpow2
  exact Nat.cast_le.mp (hpow2.trans (Nat.le_ceil M))

private theorem lengthScale_spec_small {Δ E : ℝ} (hcrit : CriticalTheoryInputs Δ E)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ (energyResponse 1)⁻¹) :
    1 ≤ lengthScale (criticalCoupling + t) ∧
    t * energyResponse (lengthScale (criticalCoupling + t)) ≤ 1 ∧
    1 < t * energyResponse (lengthScale (criticalCoupling + t) + 1) := by
  have hW1 : 0 < energyResponse 1 := energyResponse_pos hcrit le_rfl
  let S : Set ℕ := {r : ℕ | 1 ≤ r ∧ t * energyResponse r ≤ 1}
  have heq : lengthScale (criticalCoupling + t) = sSup S := by
    unfold lengthScale
    simp only [add_sub_cancel_left, S]
  have hne : S.Nonempty := ⟨1, le_rfl,
    (mul_le_mul_of_nonneg_right ht1 hW1.le).trans_eq (inv_mul_cancel₀ hW1.ne')⟩
  have hbdd : BddAbove S := lengthScale_set_bddAbove hcrit ht0
  have hmem : sSup S ∈ S := Nat.sSup_mem hne hbdd
  rw [heq]
  refine ⟨hmem.1, hmem.2, ?_⟩
  by_contra hnot
  push Not at hnot
  have hmem_succ : sSup S + 1 ∈ S := ⟨by omega, hnot⟩
  have hle : sSup S + 1 ≤ sSup S := le_csSup hbdd hmem_succ
  omega

private theorem lengthScale_antitone_small {Δ E : ℝ} (hcrit : CriticalTheoryInputs Δ E)
    {u v : ℝ} (hu0 : 0 < u) (huv : u ≤ v) (hv1 : v ≤ (energyResponse 1)⁻¹) :
    lengthScale (criticalCoupling + v) ≤ lengthScale (criticalCoupling + u) := by
  have hW1 : 0 < energyResponse 1 := energyResponse_pos hcrit le_rfl
  let Su : Set ℕ := {r : ℕ | 1 ≤ r ∧ u * energyResponse r ≤ 1}
  let Sv : Set ℕ := {r : ℕ | 1 ≤ r ∧ v * energyResponse r ≤ 1}
  have hequ : lengthScale (criticalCoupling + u) = sSup Su := by
    unfold lengthScale; simp only [add_sub_cancel_left, Su]
  have heqv : lengthScale (criticalCoupling + v) = sSup Sv := by
    unfold lengthScale; simp only [add_sub_cancel_left, Sv]
  rw [heqv, hequ]
  have hnev : Sv.Nonempty := ⟨1, le_rfl,
    (mul_le_mul_of_nonneg_right hv1 hW1.le).trans_eq (inv_mul_cancel₀ hW1.ne')⟩
  have hbddu : BddAbove Su := lengthScale_set_bddAbove hcrit hu0
  refine csSup_le_csSup hbddu hnev fun r hr => ⟨hr.1, ?_⟩
  have hWr : 0 ≤ energyResponse r := (energyResponse_pos hcrit hr.1).le
  exact (mul_le_mul_of_nonneg_right huv hWr).trans hr.2

/-! ### 2. Monotonicity of `bondNorm` (antitone) and `criticalScale` (monotone) -/

private theorem antitoneOn_bondNorm {Δ E : ℝ} (hcrit : CriticalTheoryInputs Δ E) :
    AntitoneOn bondNorm (Ici (1 : ℝ)) := by
  intro r₁ hr₁ r₂ hr₂ hle
  let S : ℝ → Set ℝ := fun r =>
    {u : ℝ | ∃ F : (Site → Bool) → ℝ, IsLocal F ∧
      DependsOn F {y : Site | r < ‖scaled 1 (y - (0, 0).1)‖} ∧
      couplingMean (coupling criticalCoupling) (fun σ => F σ ^ 2) ≤ 1 ∧
      u = ProbabilityTheory.covariance (edgeSpin (0, 0)) F
        (couplingState (coupling criticalCoupling) : Measure (Site → Bool))}
  change sSup (S r₂) ≤ sSup (S r₁)
  have hpos₁ : 0 < sSup (S r₁) := hcrit.bondNorm_pos r₁ hr₁
  have hpos₂ : 0 < sSup (S r₂) := hcrit.bondNorm_pos r₂ hr₂
  have hne₂ : (S r₂).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, Real.sSup_empty] at hpos₂
    exact lt_irrefl 0 hpos₂
  have hbdd₁ : BddAbove (S r₁) := by
    by_contra hnb
    rw [Real.sSup_of_not_bddAbove hnb] at hpos₁
    exact lt_irrefl 0 hpos₁
  refine csSup_le_csSup hbdd₁ hne₂ fun u hu => ?_
  rcases hu with ⟨F, hloc, hdep, hmean, hu_eq⟩
  refine ⟨F, hloc, fun σ₁ σ₂ hagree => hdep fun y hy => hagree y (lt_of_le_of_lt hle hy),
    hmean, hu_eq⟩

private theorem criticalCoupling_nonneg : 0 ≤ criticalCoupling := by
  unfold criticalCoupling
  let S := {β : ℝ | 0 ≤ β ∧ ∃ c : ℝ, 0 < c ∧ ∀ r : ℕ, c ≤ plusMean β r}
  change 0 ≤ sInf S
  by_cases hne : S.Nonempty
  · exact le_csInf hne fun β hβ => hβ.1
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

private theorem mem_cube_iff_supNorm_le (z : Site) (n : ℕ) :
    z ∈ cube n ↔ supNorm z ≤ n := by
  rw [cube, Fintype.mem_piFinset]
  simp only [Finset.mem_Icc, supNorm, Finset.sup_le_iff, Finset.mem_univ, forall_true_left]
  refine forall_congr' fun i => ?_
  omega

private theorem abs_spin_mul_spin_le_one (a b : Bool) : |spin a * spin b| ≤ 1 := by
  cases a <;> cases b <;> norm_num [spin]

private theorem criticalCorr_pair_mem_Icc {Δ E : ℝ} (hcrit : CriticalTheoryInputs Δ E)
    (x y : Site) :
    0 ≤ criticalCorr 2 ![x, y] ∧ criticalCorr 2 ![x, y] ≤ 1 := by
  let F : (Site → Bool) → ℝ := fun σ => ∏ i : Fin 2, spin (σ (![x, y] i))
  have hF_cont : Continuous F :=
    continuous_finsetProd _ fun i _ =>
      (continuous_of_discreteTopology (f := spin)).comp (continuous_apply (![x, y] i))
  have hF_bd : ∀ σ : Site → Bool, |F σ| ≤ 1 := fun σ => by
    dsimp [F]
    rw [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact abs_spin_mul_spin_le_one (σ x) (σ y)
  let bcf : BoundedContinuousFunction (Site → Bool) ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup F hF_cont 1 hF_bd
  have hlim_int := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    hcrit.critical_state_exists bcf
  have hint_eq : ∀ n : ℕ,
      (∫ σ, bcf σ ∂(boxLaw criticalCoupling (cube n) 0 : Measure (Site → Bool))) =
        boxExpect criticalCoupling (cube n) 0 F := fun n => by
    change ∫ σ, F σ ∂(∑ τ : (cube n) → Bool,
      ENNReal.ofReal (weight (fun u v : cube n => coupling criticalCoupling u v)
          (fun _ : cube n => (0 : ℝ)) τ /
        partitionFn (fun u v : cube n => coupling criticalCoupling u v)
          (fun _ : cube n => (0 : ℝ))) •
      Measure.dirac (extend (cube n) τ)) = _
    have hZ := partitionFn_pos (fun u v : cube n => coupling criticalCoupling u v)
      (fun _ : cube n => (0 : ℝ))
    rw [integral_finsetSum_measure]
    · simp_rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal
        (div_nonneg (weight_pos _ _ _).le hZ.le), smul_eq_mul, div_mul_eq_mul_div,
        ← Finset.sum_div]
      rfl
    · intro τ _
      exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  simp_rw [hint_eq] at hlim_int
  have hval : criticalCorr 2 ![x, y] =
      ∫ σ, bcf σ ∂(fieldState criticalCoupling 0 : Measure (Site → Bool)) :=
    hlim_int.limUnder_eq
  rw [hval]
  let N₀ : ℕ := max (supNorm x) (supNorm y)
  have hJ_nn : ∀ (n : ℕ) (u v : cube n), 0 ≤ coupling criticalCoupling u v := fun n u v => by
    unfold coupling
    split_ifs
    · exact criticalCoupling_nonneg
    · exact le_rfl
  have hev : ∀ᶠ n : ℕ in atTop,
      0 ≤ boxExpect criticalCoupling (cube n) 0 F ∧
      boxExpect criticalCoupling (cube n) 0 F ≤ 1 := by
    filter_upwards [eventually_ge_atTop N₀] with n hn
    have hx : x ∈ cube n := (mem_cube_iff_supNorm_le x n).mpr ((le_max_left _ _).trans hn)
    have hy : y ∈ cube n := (mem_cube_iff_supNorm_le y n).mpr ((le_max_right _ _).trans hn)
    let pts : Fin 2 → cube n := ![⟨x, hx⟩, ⟨y, hy⟩]
    have hfun : (fun τ : cube n → Bool => F (extend (cube n) τ)) =
        fun τ : cube n → Bool => ∏ i : Fin 2, spin (τ (pts i)) := by
      funext τ
      dsimp [F, pts]
      rw [Fin.prod_univ_two, Fin.prod_univ_two]
      simp [extend, hx, hy]
    unfold boxExpect
    rw [hfun]
    have h1 : 0 ≤ gibbsMean (fun u v : cube n => coupling criticalCoupling u v)
        (fun _ : cube n => (0 : ℝ)) (fun τ => ∏ i : Fin 2, spin (τ (pts i))) := by
      simp_rw [prod_spin_eq_spinProd pts]
      exact gibbsMean_spinProd_nonneg _ (hJ_nn n) _ (fun _ => le_rfl) _
    have h2 : gibbsMean (fun u v : cube n => coupling criticalCoupling u v)
        (fun _ : cube n => (0 : ℝ)) (fun τ => ∏ i : Fin 2, spin (τ (pts i))) ≤ 1 :=
      (le_abs_self _).trans (abs_gibbsMean_le _ _ _ 1 fun τ => by
        rw [Fin.prod_univ_two]
        exact abs_spin_mul_spin_le_one (τ (pts 0)) (τ (pts 1)))
    exact ⟨h1, h2⟩
  exact ⟨ge_of_tendsto hlim_int (hev.mono fun _ h => h.1),
    le_of_tendsto hlim_int (hev.mono fun _ h => h.2)⟩

private theorem gauss_le_sixteen_decayWeight (x : Space) :
    gauss x ≤ 16 * decayWeight x := by
  let u : ℝ := ‖x‖
  have hu : 0 ≤ u := norm_nonneg x
  have h1 : 1 + u ≤ 2 * (1 + u ^ 2 / 4) := by
    nlinarith [sq_nonneg (u - 2)]
  have h2 : (1 + u) ^ 4 ≤ 16 * (1 + u ^ 2 / 4) ^ 4 := by
    calc (1 + u) ^ 4 ≤ (2 * (1 + u ^ 2 / 4)) ^ 4 := pow_le_pow_left₀ (by positivity) h1 4
      _ = 16 * (1 + u ^ 2 / 4) ^ 4 := by ring
  have h3 : (1 + u ^ 2 / 4) ^ 4 ≤ Real.exp (u ^ 2) := by
    calc (1 + u ^ 2 / 4) ^ 4
        ≤ (Real.exp (u ^ 2 / 4)) ^ 4 :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (u ^ 2 / 4)]) 4
      _ = Real.exp (4 * (u ^ 2 / 4)) := (Real.exp_nat_mul (u ^ 2 / 4) 4).symm
      _ = Real.exp (u ^ 2) := by ring_nf
  have h4 : (1 + u) ^ 4 ≤ 16 * Real.exp (u ^ 2) := h2.trans (by linarith)
  unfold gauss decayWeight
  have hpow : (1 + ‖x‖) ^ (-(4 : ℝ)) = ((1 + u) ^ 4)⁻¹ := by
    rw [Real.rpow_neg (by positivity)]; norm_cast
  rw [hpow, Real.exp_neg]
  change (Real.exp (u ^ 2))⁻¹ ≤ 16 * ((1 + u) ^ 4)⁻¹
  have hexp_pos : 0 < Real.exp (u ^ 2) := Real.exp_pos _
  have hu4_pos : 0 < (1 + u) ^ 4 := by positivity
  rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ hexp_pos hu4_pos, one_mul]
  exact h4

private theorem summable_prod_self_of_nonneg {f : Site → ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hf : Summable f) :
    Summable fun z : Site × Site => f z.1 * f z.2 := by
  refine summable_of_sum_le (c := (∑' x, f x) * (∑' y, f y))
    (fun z => mul_nonneg (hf_nn z.1) (hf_nn z.2)) fun s => ?_
  classical
  have hsub : s ⊆ s.image Prod.fst ×ˢ s.image Prod.snd := fun z hz =>
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hz, Finset.mem_image_of_mem _ hz⟩
  calc ∑ z ∈ s, f z.1 * f z.2
      ≤ ∑ z ∈ s.image Prod.fst ×ˢ s.image Prod.snd, f z.1 * f z.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => mul_nonneg (hf_nn z.1) (hf_nn z.2)
    _ = (∑ x ∈ s.image Prod.fst, f x) * (∑ y ∈ s.image Prod.snd, f y) := by
        rw [Finset.sum_product, Finset.sum_mul_sum]
    _ ≤ (∑' x, f x) * (∑' y, f y) :=
        mul_le_mul (hf.sum_le_tsum _ fun x _ => hf_nn x) (hf.sum_le_tsum _ fun y _ => hf_nn y)
          (Finset.sum_nonneg fun y _ => hf_nn y) (tsum_nonneg hf_nn)

private theorem monotoneOn_criticalScale {Δ E : ℝ} (hcrit : CriticalTheoryInputs Δ E) :
    MonotoneOn criticalScale (Ici (1 : ℝ)) := by
  intro R₁ hR₁ R₂ hR₂ hle
  have hR₁_pos : 0 < R₁ := lt_of_lt_of_le zero_lt_one hR₁
  have hR₂_pos : 0 < R₂ := lt_of_lt_of_le hR₁_pos hle
  unfold criticalScale blockScale
  apply Real.sqrt_le_sqrt
  have hdom : ∀ {R : ℝ}, 1 ≤ R →
      Summable fun z : Site × Site =>
        gauss (scaled R z.1) * gauss (scaled R z.2) * criticalCorr 2 ![z.1, z.2] := by
    intro R hR
    have hg : Summable fun x : Site => 16 * decayWeight (scaled R x) :=
      (summable_decayWeight hR).mul_left 16
    refine Summable.of_nonneg_of_le
      (fun z => mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
        (criticalCorr_pair_mem_Icc hcrit z.1 z.2).1)
      (fun z => ?_)
      (summable_prod_self_of_nonneg (fun x => by positivity [decayWeight_pos (scaled R x)]) hg)
    have hc := criticalCorr_pair_mem_Icc hcrit z.1 z.2
    calc gauss (scaled R z.1) * gauss (scaled R z.2) * criticalCorr 2 ![z.1, z.2]
        ≤ gauss (scaled R z.1) * gauss (scaled R z.2) * 1 :=
          mul_le_mul_of_nonneg_left hc.2 (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      _ = gauss (scaled R z.1) * gauss (scaled R z.2) := mul_one _
      _ ≤ (16 * decayWeight (scaled R z.1)) * (16 * decayWeight (scaled R z.2)) :=
          mul_le_mul (gauss_le_sixteen_decayWeight _) (gauss_le_sixteen_decayWeight _)
            (Real.exp_pos _).le (by positivity [decayWeight_pos (scaled R z.1)])
  refine (hdom hR₁).tsum_le_tsum (fun z => ?_) (hdom hR₂)
  have hnorm : ∀ x : Site, ‖scaled R₂ x‖ ≤ ‖scaled R₁ x‖ := fun x => by
    have hsmul : scaled R₂ x = (R₁ / R₂) • scaled R₁ x := by
      ext i
      change (x i : ℝ) / R₂ = (R₁ / R₂) * ((x i : ℝ) / R₁)
      field_simp [hR₁_pos.ne', hR₂_pos.ne']
    rw [hsmul, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hR₁_pos hR₂_pos)]
    exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hR₂_pos).mpr hle)
  have hgauss : ∀ x : Site, gauss (scaled R₁ x) ≤ gauss (scaled R₂ x) := fun x => by
    unfold gauss
    apply Real.exp_le_exp.mpr
    have hsq : ‖scaled R₂ x‖ ^ 2 ≤ ‖scaled R₁ x‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hnorm x) 2
    linarith
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (hgauss z.1) (hgauss z.2) (Real.exp_pos _).le (Real.exp_pos _).le)
    (criticalCorr_pair_mem_Icc hcrit z.1 z.2).1

/-! ### 3. Theorem 1: `lengthScale_spec_and_asymptotics` -/

private theorem exists_geom_interval_mem {a q x : ℝ} (ha : 0 < a) (hq : 1 < q) :
    ∀ K : ℕ, 1 ≤ K → a ≤ x → x ≤ a * q ^ K →
      ∃ k : ℕ, k < K ∧ x ∈ Icc (a * q ^ k) (a * q ^ (k + 1))
  | 0, hK, _, _ => absurd hK (by omega)
  | 1, _, hlo, hhi => ⟨0, by omega, by simpa using hlo, by simpa using hhi⟩
  | K + 2, _, hlo, hhi => by
      by_cases hmid : x ≤ a * q ^ (K + 1)
      · obtain ⟨k, hk, hmem⟩ := exists_geom_interval_mem ha hq (K + 1) (by omega) hlo hmid
        exact ⟨k, by omega, hmem⟩
      · push Not at hmid
        exact ⟨K + 1, by omega, hmid.le, hhi⟩

/-- **Theorem 1 (`lengthScale_spec_and_asymptotics`)**:
From `h.critical.energyResponse_growth`, `h.critical.energyResponse_step`,
`h.critical.energyResponse_reg_var`, and `h.p261G_prop41.part_i` (together with
`h.upstream.firstExcess_atTop` and `h.critical.spinNorm_reg_var`), establishes:
1. `lengthScale β → +∞` as `β ↓ β_c`,
2. `t * energyResponse (lengthScale (β_c + t)) → 1` as `t ↓ 0`,
3. `t ↦ (lengthScale (β_c + t) : ℝ)` is regularly varying at `0⁺` with index `-(1 / (3 - E))`,
4. `t ↦ spinNorm (lengthScale (β_c + t) : ℝ)` is regularly varying at `0⁺` with index
   `-(Δ / (3 - E))`. -/
theorem lengthScale_spec_and_asymptotics {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ) :
    Tendsto (fun β : ℝ => (lengthScale β : ℝ)) (𝓝[>] criticalCoupling) atTop ∧
    Tendsto (fun t : ℝ => t * energyResponse (lengthScale (criticalCoupling + t)))
      (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) ∧
    IsRegularlyVaryingAtZero
      (fun t : ℝ => (lengthScale (criticalCoupling + t) : ℝ)) (-(1 / (3 - E))) ∧
    IsRegularlyVaryingAtZero
      (fun t : ℝ => spinNorm (lengthScale (criticalCoupling + t) : ℝ))
      (-(Δ / (3 - E))) := by
  -- Clause 1: `(lengthScale β : ℝ) → atTop` as `β ↓ β_c`.
  have hR_atTop : Tendsto (fun β : ℝ => (lengthScale β : ℝ)) (𝓝[>] criticalCoupling) atTop := by
    obtain ⟨c_N, _, hc_N, _, hcomp⟩ := h.p261G_prop41.part_i
    rw [Filter.tendsto_atTop]
    intro B
    have hN := h.upstream.firstExcess_atTop.eventually (eventually_ge_atTop (max 0 (B / c_N)))
    filter_upwards [hcomp, hN] with β hβ hNβ
    have h1 : B / c_N ≤ (firstExcessScale β δ : ℝ) := (le_max_right _ _).trans hNβ
    have h2 : B ≤ c_N * (firstExcessScale β δ : ℝ) := (div_le_iff₀' hc_N).mp h1
    exact h2.trans hβ.2.2.1
  have hRt_atTop : Tendsto (fun t : ℝ => (lengthScale (criticalCoupling + t) : ℝ))
      (𝓝[>] (0 : ℝ)) atTop := hR_atTop.comp tendsto_add_criticalCoupling
  have hRt_nat_atTop : Tendsto (fun t : ℝ => lengthScale (criticalCoupling + t))
      (𝓝[>] (0 : ℝ)) atTop := by
    rw [Filter.tendsto_atTop]
    intro N
    filter_upwards [hRt_atTop.eventually (eventually_ge_atTop (N : ℝ))] with t ht
    exact Nat.cast_le.mp ht
  -- Clause 2: `t * energyResponse (lengthScale (criticalCoupling + t)) → 1` as `t ↓ 0`.
  have hprod_one : Tendsto (fun t : ℝ => t * energyResponse (lengthScale (criticalCoupling + t)))
      (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
    have hW1_pos : 0 < energyResponse 1 := energyResponse_pos h.critical le_rfl
    have ht_small : ∀ᶠ (t : ℝ) in 𝓝[>] (0 : ℝ), t ≤ (energyResponse 1)⁻¹ :=
      eventually_nhdsWithin_of_eventually_nhds
        (Filter.mem_of_superset (Iio_mem_nhds (inv_pos.mpr hW1_pos)) fun _ ht => le_of_lt ht)
    have hlow_lim : Tendsto
        (fun t : ℝ => (energyResponse (lengthScale (criticalCoupling + t) + 1) /
          energyResponse (lengthScale (criticalCoupling + t)))⁻¹)
        (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
      simpa using (h.critical.energyResponse_step.comp hRt_nat_atTop).inv₀ one_ne_zero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, ht_small] with t ht0 ht1
      obtain ⟨hR1, _, hgt⟩ := lengthScale_spec_small h.critical ht0 ht1
      have hWR_pos : 0 < energyResponse (lengthScale (criticalCoupling + t)) :=
        energyResponse_pos h.critical hR1
      have hWR1_pos : 0 < energyResponse (lengthScale (criticalCoupling + t) + 1) :=
        energyResponse_pos h.critical (by omega)
      rw [inv_div]
      rw [div_le_iff₀ hWR1_pos]
      calc energyResponse (lengthScale (criticalCoupling + t))
          = 1 * energyResponse (lengthScale (criticalCoupling + t)) := (one_mul _).symm
        _ ≤ (t * energyResponse (lengthScale (criticalCoupling + t) + 1)) *
              energyResponse (lengthScale (criticalCoupling + t)) :=
            mul_le_mul_of_nonneg_right hgt.le hWR_pos.le
        _ = (t * energyResponse (lengthScale (criticalCoupling + t))) *
              energyResponse (lengthScale (criticalCoupling + t) + 1) := by ring
    · filter_upwards [self_mem_nhdsWithin, ht_small] with t ht0 ht1
      exact (lengthScale_spec_small h.critical ht0 ht1).2.1
  -- Clause 3: `t ↦ (lengthScale (β_c + t) : ℝ)` is regularly varying at `0⁺` of index `-(1/(3-E))`.
  have hα_pos : 0 < 3 - E := by linarith [h.critical.energy_lt]
  let R : ℝ → ℝ := fun t => (lengthScale (criticalCoupling + t) : ℝ)
  let W : ℝ → ℝ := fun r => r ^ 3 * bondNorm r
  have hR_pos_ev : ∀ᶠ (t : ℝ) in 𝓝[>] (0 : ℝ), 0 < R t :=
    (hRt_atTop.eventually (eventually_ge_atTop (1 : ℝ))).mono fun t ht =>
      lt_of_lt_of_le zero_lt_one ht
  -- Key one-sided upper bound for ANY `c > 0` and `δ_up > 0`:
  -- eventually `R (c * t) / R t < c ^ (-(1 / (3 - E))) + δ_up`.
  have hR_upper : ∀ (c : ℝ), 0 < c → ∀ (δ_up : ℝ), 0 < δ_up →
      ∀ᶠ (t : ℝ) in 𝓝[>] (0 : ℝ), R (c * t) / R t < c ^ (-(1 / (3 - E))) + δ_up := by
    intro c hc δ_up hδ_up
    have hscale := tendsto_const_mul_nhdsGT_zero hc
    have hW_rat_lim : Tendsto (fun t : ℝ => W (R (c * t)) / W (R t))
        (𝓝[>] (0 : ℝ)) (𝓝 (c⁻¹)) := by
      have h1 := hprod_one.comp hscale
      have h2 := hprod_one.const_mul c
      have h3 := h1.div h2 (mul_ne_zero hc.ne' one_ne_zero)
      rw [mul_one, one_div] at h3
      refine h3.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht_pos : 0 < t := ht
      dsimp only [Function.comp_apply, W, R]
      change ((c * t) * energyResponse (lengthScale (criticalCoupling + c * t))) /
          (c * (t * energyResponse (lengthScale (criticalCoupling + t)))) =
        energyResponse (lengthScale (criticalCoupling + c * t)) /
          energyResponse (lengthScale (criticalCoupling + t))
      field_simp [hc.ne', ht_pos.ne']
    obtain ⟨c_W, _, hc_W, _, hW_growth⟩ := h.critical.energyResponse_growth
    let M_hi : ℝ := max 1 ((2 * c⁻¹ / c_W) ^ ((1 : ℝ) / 0.28))
    have hrat_bdd : ∀ᶠ (t : ℝ) in 𝓝[>] (0 : ℝ), R (c * t) / R t ≤ M_hi := by
      filter_upwards [hRt_nat_atTop.eventually (eventually_ge_atTop 1),
        (hRt_nat_atTop.comp hscale).eventually (eventually_ge_atTop 1),
        hW_rat_lim.eventually (Iio_mem_nhds (by
          have : 0 < c⁻¹ := inv_pos.mpr hc; linarith : c⁻¹ < 2 * c⁻¹))] with
        t hR1 _ hW_lt
      have hRt_pos : 0 < R t := by dsimp [R]; exact_mod_cast (lt_of_lt_of_le zero_lt_one hR1)
      by_cases hle : lengthScale (criticalCoupling + c * t) ≤ lengthScale (criticalCoupling + t)
      · have hdiv1 : R (c * t) / R t ≤ 1 := (div_le_one hRt_pos).mpr (Nat.cast_le.mpr hle)
        exact hdiv1.trans (le_max_left _ _)
      · push Not at hle
        have hg := (hW_growth _ _ hR1 hle.le).1
        have hpow : (R (c * t) / R t) ^ (0.28 : ℝ) ≤ 2 * c⁻¹ / c_W := by
          have h1 : c_W * (R (c * t) / R t) ^ (0.28 : ℝ) ≤ 2 * c⁻¹ :=
            hg.trans (le_of_lt hW_lt)
          exact (le_div_iff₀' hc_W).mpr h1
        have hpow2 := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 0.28)
        rw [← Real.rpow_mul (by positivity), show (0.28 : ℝ) * ((1 : ℝ) / 0.28) = 1 by norm_num,
          Real.rpow_one] at hpow2
        exact hpow2.trans (le_max_right _ _)
    let lam₀ : ℝ := c ^ (-(1 / (3 - E)))
    have hlam₀_pos : 0 < lam₀ := Real.rpow_pos_of_pos hc _
    have hlam₀_pow : lam₀ ^ (3 - E) = c⁻¹ := by
      dsimp [lam₀]
      rw [← Real.rpow_mul hc.le]
      have hmul : -(1 / (3 - E)) * (3 - E) = -1 := by field_simp [hα_pos.ne']
      rw [hmul, Real.rpow_neg_one]
    let a : ℝ := lam₀ + δ_up / 2
    have ha_pos : 0 < a := by dsimp [a]; positivity
    have hlam₀_lt_a : lam₀ < a := by dsimp [a]; linarith
    have ha_pow_gt : c⁻¹ < a ^ (3 - E) := by
      rw [← hlam₀_pow]
      exact Real.rpow_lt_rpow hlam₀_pos.le hlam₀_lt_a hα_pos
    let u : ℝ := c * a ^ (3 - E)
    have hu_gt1 : 1 < u := by
      dsimp [u]
      have := mul_lt_mul_of_pos_left ha_pow_gt hc
      rwa [mul_inv_cancel₀ hc.ne'] at this
    let q : ℝ := u ^ ((1 : ℝ) / 6)
    have hq_gt1 : 1 < q := Real.one_lt_rpow hu_gt1 (by norm_num)
    have hq_pos : 0 < q := lt_trans zero_lt_one hq_gt1
    have hq_gap : c⁻¹ < q ^ (-3 : ℝ) * a ^ (3 - E) := by
      have hq3 : q ^ (-3 : ℝ) = u ^ (-(1 / 2 : ℝ)) := by
        dsimp [q]
        rw [← Real.rpow_mul (le_trans zero_le_one hu_gt1.le)]
        norm_num
      have ha_u : a ^ (3 - E) = c⁻¹ * u := by
        dsimp [u]; rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
      rw [hq3, ha_u, ← mul_assoc, mul_comm (u ^ _), mul_assoc]
      have hu_prod : u ^ (-(1 / 2 : ℝ)) * u = u ^ (1 / 2 : ℝ) := by
        calc u ^ (-(1 / 2 : ℝ)) * u
            = u ^ (-(1 / 2 : ℝ)) * u ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = u ^ (-(1 / 2 : ℝ) + 1) := (Real.rpow_add (lt_trans zero_lt_one hu_gt1) _ _).symm
          _ = u ^ (1 / 2 : ℝ) := by norm_num
      rw [hu_prod]
      have hu_half : 1 < u ^ (1 / 2 : ℝ) := Real.one_lt_rpow hu_gt1 (by norm_num)
      exact lt_mul_of_one_lt_right (inv_pos.mpr hc) hu_half
    obtain ⟨K₀, hK₀⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hq_gt1).eventually
      (eventually_gt_atTop (M_hi / a))).exists
    let K : ℕ := max K₀ 1
    have hK1 : 1 ≤ K := le_max_right _ _
    have hK_cover : M_hi < a * q ^ K := by
      have h1 : M_hi / a < q ^ K :=
        lt_of_lt_of_le hK₀ (pow_le_pow_right₀ hq_gt1.le (le_max_left _ _))
      have h2 := (div_lt_iff₀ ha_pos).mp h1
      linarith
    have hanti := antitoneOn_bondNorm h.critical
    have hnot_in : ∀ k ∈ Finset.range K,
        ∀ᶠ (t : ℝ) in 𝓝[>] (0 : ℝ),
          R (c * t) / R t ∉ Icc (a * q ^ k) (a * q ^ (k + 1)) := by
      intro k _
      let a_k : ℝ := a * q ^ k
      let b_k : ℝ := a * q ^ (k + 1)
      have ha_k_ge : a ≤ a_k := le_mul_of_one_le_right ha_pos.le (one_le_pow₀ hq_gt1.le)
      have ha_k_pos : 0 < a_k := lt_of_lt_of_le ha_pos ha_k_ge
      have hb_k_ge : a ≤ b_k := le_mul_of_one_le_right ha_pos.le (one_le_pow₀ hq_gt1.le)
      have hb_k_pos : 0 < b_k := lt_of_lt_of_le ha_pos hb_k_ge
      have hb_pow_ge : a ^ (3 - E) ≤ b_k ^ (3 - E) :=
        Real.rpow_le_rpow ha_pos.le hb_k_ge hα_pos.le
      have hgap_k : c⁻¹ < q ^ (-3 : ℝ) * b_k ^ (3 - E) :=
        lt_of_lt_of_le hq_gap (mul_le_mul_of_nonneg_left hb_pow_ge (Real.rpow_nonneg hq_pos.le _))
      let mid : ℝ := (c⁻¹ + q ^ (-3 : ℝ) * b_k ^ (3 - E)) / 2
      have hmid_lo : c⁻¹ < mid := by dsimp [mid]; linarith
      have hmid_hi : mid < q ^ (-3 : ℝ) * b_k ^ (3 - E) := by dsimp [mid]; linarith
      have hrv_bk : Tendsto (fun t : ℝ => q ^ (-3 : ℝ) * (W (b_k * R t) / W (R t)))
          (𝓝[>] (0 : ℝ)) (𝓝 (q ^ (-3 : ℝ) * b_k ^ (3 - E))) :=
        ((h.critical.energyResponse_reg_var.2 b_k hb_k_pos).comp hRt_atTop).const_mul _
      filter_upwards [hRt_atTop.eventually (eventually_ge_atTop (max 1 (1 / a_k))),
        hRt_atTop.eventually h.critical.energyResponse_reg_var.1,
        hW_rat_lim.eventually (Iio_mem_nhds hmid_lo),
        hrv_bk.eventually (Ioi_mem_nhds hmid_hi)] with t hR_big hWR_pos hW_lt hbk_gt hmem
      have hR1 : 1 ≤ R t := (le_max_left _ _).trans hR_big
      have hRt_pos : 0 < R t := lt_of_lt_of_le zero_lt_one hR1
      have hakR1 : 1 ≤ a_k * R t :=
        (div_le_iff₀' ha_k_pos).mp ((le_max_right _ _).trans hR_big)
      have hlo_R : a_k * R t ≤ R (c * t) := (le_div_iff₀ hRt_pos).mp hmem.1
      have hhi_R : R (c * t) ≤ b_k * R t := (div_le_iff₀ hRt_pos).mp hmem.2
      have hRct1 : 1 ≤ R (c * t) := hakR1.trans hlo_R
      have hbkR1 : 1 ≤ b_k * R t := hRct1.trans hhi_R
      have hd_le : bondNorm (b_k * R t) ≤ bondNorm (R (c * t)) := hanti hRct1 hbkR1 hhi_R
      have hbk_eq : b_k = q * a_k := by dsimp [a_k, b_k]; rw [pow_succ]; ring
      have hcube : q ^ (-3 : ℝ) * (b_k * R t) ^ 3 ≤ R (c * t) ^ 3 := by
        have h1 : (a_k * R t) ^ 3 ≤ R (c * t) ^ 3 :=
          pow_le_pow_left₀ (by positivity) hlo_R 3
        have h2 : q ^ (-3 : ℝ) * (b_k * R t) ^ 3 = (a_k * R t) ^ 3 := by
          have hqneg : q ^ (-3 : ℝ) = (q ^ 3)⁻¹ := by
            rw [Real.rpow_neg hq_pos.le]; norm_cast
          rw [hqneg, hbk_eq]
          field_simp [hq_pos.ne']
        linarith
      have hW_ge : q ^ (-3 : ℝ) * W (b_k * R t) ≤ W (R (c * t)) := by
        dsimp [W]
        have hbd_nn : 0 ≤ bondNorm (b_k * R t) := (h.critical.bondNorm_pos _ hbkR1).le
        calc q ^ (-3 : ℝ) * ((b_k * R t) ^ 3 * bondNorm (b_k * R t))
            = (q ^ (-3 : ℝ) * (b_k * R t) ^ 3) * bondNorm (b_k * R t) := by ring
          _ ≤ R (c * t) ^ 3 * bondNorm (b_k * R t) :=
              mul_le_mul_of_nonneg_right hcube hbd_nn
          _ ≤ R (c * t) ^ 3 * bondNorm (R (c * t)) :=
              mul_le_mul_of_nonneg_left hd_le (by positivity)
      have hdiv_ge : q ^ (-3 : ℝ) * (W (b_k * R t) / W (R t)) ≤ W (R (c * t)) / W (R t) := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right hW_ge hWR_pos.le
      have hlt1 : W (R (c * t)) / W (R t) < mid := hW_lt
      have hgt1 : mid < q ^ (-3 : ℝ) * (W (b_k * R t) / W (R t)) := hbk_gt
      linarith
    have hall_not : ∀ᶠ (t : ℝ) in 𝓝[>] (0 : ℝ),
        ∀ k ∈ Finset.range K, R (c * t) / R t ∉ Icc (a * q ^ k) (a * q ^ (k + 1)) :=
      (eventually_all_finset (Finset.range K)).mpr hnot_in
    filter_upwards [hrat_bdd, hall_not] with t hbdd hnone
    suffices hlt_a : R (c * t) / R t < a by
      dsimp [a] at hlt_a; linarith
    by_contra hge_a
    push Not at hge_a
    obtain ⟨k, hk, hmem⟩ :=
      exists_geom_interval_mem ha_pos hq_gt1 K hK1 hge_a (hbdd.trans hK_cover.le)
    exact hnone k (Finset.mem_range.mpr hk) hmem
  have hR_rv : IsRegularlyVaryingAtZero R (-(1 / (3 - E))) := by
    refine ⟨hR_pos_ev, fun c hc => ?_⟩
    rw [Metric.tendsto_nhds]
    intro ε hε
    let lam₀ : ℝ := c ^ (-(1 / (3 - E)))
    have hlam₀_pos : 0 < lam₀ := Real.rpow_pos_of_pos hc _
    have hhi := hR_upper c hc ε hε
    have hscale := tendsto_const_mul_nhdsGT_zero hc
    have hlo : ∀ᶠ (t : ℝ) in 𝓝[>] (0 : ℝ), lam₀ - ε < R (c * t) / R t := by
      by_cases hpos_sub : 0 < lam₀ - ε
      · let δ_inv : ℝ := (lam₀ - ε)⁻¹ - lam₀⁻¹
        have hδ_inv_pos : 0 < δ_inv := by
          dsimp [δ_inv]
          exact sub_pos.mpr (inv_strictAnti₀ hpos_sub (by linarith))
        have hcinv := hscale.eventually (hR_upper c⁻¹ (inv_pos.mpr hc) δ_inv hδ_inv_pos)
        have hcinv_pow : (c⁻¹) ^ (-(1 / (3 - E))) = lam₀⁻¹ :=
          Real.inv_rpow hc.le _
        filter_upwards [hR_pos_ev, hscale.eventually hR_pos_ev, hcinv] with t hRt hRct hinv_lt
        have hc_cancel : c⁻¹ * (c * t) = t := inv_mul_cancel_left₀ hc.ne' t
        rw [hc_cancel, hcinv_pow] at hinv_lt
        have hsum_eq : lam₀⁻¹ + δ_inv = (lam₀ - ε)⁻¹ := by dsimp [δ_inv]; ring
        rw [hsum_eq] at hinv_lt
        have hpos_q : 0 < R t / R (c * t) := div_pos hRt hRct
        have hlt_inv := inv_strictAnti₀ hpos_q hinv_lt
        simpa [inv_inv, inv_div] using hlt_inv
      · push Not at hpos_sub
        filter_upwards [hR_pos_ev, hscale.eventually hR_pos_ev] with t hRt hRct
        exact lt_of_le_of_lt hpos_sub (div_pos hRct hRt)
    filter_upwards [hlo, hhi] with t ht_lo ht_hi
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  -- Clause 4: `t ↦ spinNorm (R t)` is regularly varying at `0⁺` of index `-(Δ / (3 - E))`.
  have hS_pos : ∀ r : ℝ, 1 ≤ r → 0 < criticalScale r := by
    intro r hr
    have hb : 0 < spinNorm r := h.critical.spinNorm_pos r hr
    unfold spinNorm at hb
    have hnn : 0 ≤ criticalScale r := Real.sqrt_nonneg _
    rcases eq_or_lt_of_le hnn with heq | hlt
    · exfalso; rw [← heq, div_zero] at hb; exact lt_irrefl 0 hb
    · exact hlt
  have hS_eq : ∀ r : ℝ, 1 ≤ r → criticalScale r = r ^ 3 / spinNorm r := by
    intro r hr
    have hSp := (hS_pos r hr).ne'
    have hbp := (h.critical.spinNorm_pos r hr).ne'
    unfold spinNorm
    field_simp [hSp, hbp]
  have hS_rv : IsRegularlyVaryingAtTop criticalScale (3 - Δ) := by
    refine ⟨(eventually_ge_atTop (1 : ℝ)).mono fun r hr => hS_pos r hr, fun c hc => ?_⟩
    have hb_rv := (h.critical.spinNorm_reg_var.2 c hc).inv₀ (Real.rpow_pos_of_pos hc Δ).ne'
    have hlim := hb_rv.const_mul (c ^ 3)
    have hpow_eq : c ^ 3 * (c ^ Δ)⁻¹ = c ^ (3 - Δ) := by
      have hc3 : (c ^ 3 : ℝ) = c ^ (3 : ℝ) := (Real.rpow_natCast c 3).symm
      rw [hc3, ← Real.rpow_neg hc.le, ← Real.rpow_add hc]
      ring_nf
    rw [hpow_eq] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (max (1 : ℝ) (1 / c))] with r hr
    have hr1 : 1 ≤ r := (le_max_left _ _).trans hr
    have hcr1 : 1 ≤ c * r := (div_le_iff₀' hc).mp ((le_max_right _ _).trans hr)
    have hbr : spinNorm r ≠ 0 := (h.critical.spinNorm_pos r hr1).ne'
    have hbcr : spinNorm (c * r) ≠ 0 := (h.critical.spinNorm_pos (c * r) hcr1).ne'
    have hr0 : r ≠ 0 := (lt_of_lt_of_le zero_lt_one hr1).ne'
    rw [hS_eq r hr1, hS_eq (c * r) hcr1]
    field_simp [hbr, hbcr, hr0, hc.ne']
  have hSR_rv : IsRegularlyVaryingAtZero (fun t => criticalScale (R t))
      ((3 - Δ) * (-(1 / (3 - E)))) :=
    RealAnalysisTools.regVarAtZero_comp_of_monotone hS_rv ⟨1, monotoneOn_criticalScale h.critical⟩
      hRt_atTop hR_rv
  have hspin_rv : IsRegularlyVaryingAtZero (fun t => spinNorm (R t)) (-(Δ / (3 - E))) := by
    have hR3 := regVarAtZero_pow hR_rv 3
    have hinvS := regVarAtZero_inv hSR_rv
    have hcomb := regVarAtZero_mul hR3 hinvS
    have hidx : ((3 : ℕ) : ℝ) * (-(1 / (3 - E))) + -((3 - Δ) * (-(1 / (3 - E)))) =
        -(Δ / (3 - E)) := by
      push_cast; ring
    rw [hidx] at hcomb
    refine ⟨(hRt_atTop.eventually (eventually_ge_atTop (1 : ℝ))).mono fun t ht =>
      h.critical.spinNorm_pos (R t) ht, fun c hc => ?_⟩
    refine (hcomb.2 c hc).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    unfold spinNorm
    simp only [div_eq_mul_inv]
  exact ⟨hR_atTop, hprod_one, hR_rv, hspin_rv⟩

/-! ### 4. Theorem 2: `thm_3_1_step4_mag_limit_and_regVar` -/

/-- **Theorem 2 (`thm_3_1_step4_mag_limit_and_regVar`)**:
Given Corollary B.13 (`tilt:dense`) and Step 3 convergence `m(β) b_{R(β)} → M > 0` along
`β ↓ β_c` restricted to `IsGoodTemp δ' β` for every `δ' ∈ (0, 1/2]`, proves Theorem 3.1 Step 4:
1. Unrestricted convergence `spontMag β * spinNorm (lengthScale β : ℝ) → M` as `β ↓ β_c`,
2. Regular variation `IsRegularlyVaryingAtZero (fun t => spontMag (criticalCoupling + t)) (Δ / (3 - E))`,
3. Existence of `δ₀ ∈ (0, 1/2]` such that `IsGoodTemp δ₀ β` holds eventually as `β ↓ β_c`. -/
theorem thm_3_1_step4_mag_limit_and_regVar {Δ E δ M : ℝ}
    (h : Stage1PublishedInputs Δ E δ)
    (hDense : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ δ' : ℝ, 0 < δ' ∧ δ' ≤ 1 / 2 ∧
      ∀ᶠ (t₀ : ℝ) in 𝓝[>] (0 : ℝ),
        ∃ t ∈ Icc t₀ ((1 + ε) * t₀), IsGoodTemp δ' (criticalCoupling + t))
    (hM : 0 < M)
    (hGoodLim : ∀ δ' : ℝ, 0 < δ' → δ' ≤ 1 / 2 →
      Tendsto (fun β : ℝ => spontMag β * spinNorm (lengthScale β : ℝ))
        (𝓝[>] criticalCoupling ⊓ Filter.principal {β : ℝ | IsGoodTemp δ' β}) (𝓝 M)) :
    Tendsto (fun β : ℝ => spontMag β * spinNorm (lengthScale β : ℝ))
      (𝓝[>] criticalCoupling) (𝓝 M) ∧
    IsRegularlyVaryingAtZero (fun t : ℝ => spontMag (criticalCoupling + t)) (Δ / (3 - E)) ∧
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 / 2 ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, IsGoodTemp δ₀ β := by
  obtain ⟨hR_atTop, _, hR_rv, hspin_rv⟩ := lengthScale_spec_and_asymptotics h
  have hα_pos : 0 < 3 - E := by linarith [h.critical.energy_lt]
  let R : ℝ → ℝ := fun t => (lengthScale (criticalCoupling + t) : ℝ)
  have hRt_atTop : Tendsto R (𝓝[>] (0 : ℝ)) atTop := hR_atTop.comp tendsto_add_criticalCoupling
  have hS_mono := monotoneOn_criticalScale h.critical
  have hS_pos : ∀ r : ℝ, 1 ≤ r → 0 < criticalScale r := by
    intro r hr
    have hb : 0 < spinNorm r := h.critical.spinNorm_pos r hr
    unfold spinNorm at hb
    have hnn : 0 ≤ criticalScale r := Real.sqrt_nonneg _
    rcases eq_or_lt_of_le hnn with heq | hlt
    · exfalso; rw [← heq, div_zero] at hb; exact lt_irrefl 0 hb
    · exact hlt
  have hmag_t : Tendsto (fun t : ℝ => spontMag (criticalCoupling + t) * spinNorm (R t))
      (𝓝[>] (0 : ℝ)) (𝓝 M) := by
    rw [Metric.tendsto_nhds]
    intro η_err hη_err
    let η' : ℝ := min (η_err / 2) (M / 2)
    have hη'_pos : 0 < η' := lt_min (half_pos hη_err) (half_pos hM)
    have hM_sub_pos : 0 < M - η' := by
      have : η' ≤ M / 2 := min_le_right _ _
      linarith
    have h2η' : 2 * η' ≤ η_err := by
      have : η' ≤ η_err / 2 := min_le_left _ _
      linarith
    have hcont_hi : ContinuousAt (fun x : ℝ => ((1 + 2 * x) ^ (1 / (3 - E))) ^ (3 : ℝ)) 0 := by
      have h1 : ContinuousAt (fun x : ℝ => 1 + 2 * x) 0 :=
        (continuous_const.add (continuous_const.mul continuous_id)).continuousAt
      have h2 : ContinuousAt (fun x : ℝ => (1 + 2 * x) ^ (1 / (3 - E))) 0 :=
        h1.rpow_const (Or.inl (by norm_num))
      exact h2.rpow_const (Or.inl (by simp))
    have hcont_lo : ContinuousAt (fun x : ℝ => ((1 + 2 * x) ^ (1 / (3 - E))) ^ (-3 : ℝ)) 0 := by
      have h1 : ContinuousAt (fun x : ℝ => 1 + 2 * x) 0 :=
        (continuous_const.add (continuous_const.mul continuous_id)).continuousAt
      have h2 : ContinuousAt (fun x : ℝ => (1 + 2 * x) ^ (1 / (3 - E))) 0 :=
        h1.rpow_const (Or.inl (by norm_num))
      exact h2.rpow_const (Or.inl (by simp))
    have hhi_gt1 : (1 : ℝ) < (M + 2 * η') / (M + η') :=
      (one_lt_div (by positivity)).mpr (by linarith)
    have hlo_lt1 : (M - 2 * η') / (M - η') < (1 : ℝ) :=
      (div_lt_one hM_sub_pos).mpr (by linarith)
    have hev_eps : ∀ᶠ x : ℝ in 𝓝 (0 : ℝ),
        ((1 + 2 * x) ^ (1 / (3 - E))) ^ (3 : ℝ) < (M + 2 * η') / (M + η') ∧
        (M - 2 * η') / (M - η') < ((1 + 2 * x) ^ (1 / (3 - E))) ^ (-3 : ℝ) := by
      have h1 := hcont_hi.eventually
        (show ∀ᶠ y : ℝ in 𝓝 (((1 + 2 * (0 : ℝ)) ^ (1 / (3 - E))) ^ (3 : ℝ)),
          y < (M + 2 * η') / (M + η') by
            simp only [mul_zero, add_zero, Real.one_rpow]; exact Iio_mem_nhds hhi_gt1)
      have h2 := hcont_lo.eventually
        (show ∀ᶠ y : ℝ in 𝓝 (((1 + 2 * (0 : ℝ)) ^ (1 / (3 - E))) ^ (-3 : ℝ)),
          (M - 2 * η') / (M - η') < y by
            simp only [mul_zero, add_zero, Real.one_rpow]; exact Ioi_mem_nhds hlo_lt1)
      exact h1.and h2
    obtain ⟨r_eps, hr_eps_pos, hr_eps⟩ := Metric.mem_nhds_iff.mp hev_eps
    let ε : ℝ := min 1 (r_eps / 2)
    have hε0 : 0 < ε := lt_min zero_lt_one (half_pos hr_eps_pos)
    have hε1 : ε ≤ 1 := min_le_left _ _
    have h1ε_pos : 0 < 1 + ε := by linarith
    have hε_ball : ε ∈ Metric.ball (0 : ℝ) r_eps := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε0]
      linarith [min_le_right (1 : ℝ) (r_eps / 2)]
    obtain ⟨hμ_hi, hμ_lo⟩ := hr_eps hε_ball
    let μ : ℝ := (1 + 2 * ε) ^ (1 / (3 - E))
    have hμ_gt1 : 1 < μ := Real.one_lt_rpow (by linarith) (by positivity)
    have hμ_pos : 0 < μ := lt_trans zero_lt_one hμ_gt1
    obtain ⟨δ', hδ'0, hδ'1, hdense_ev⟩ := hDense ε hε0 hε1
    have hgood_ev : ∀ᶠ β : ℝ in 𝓝[>] criticalCoupling,
        IsGoodTemp δ' β →
          M - η' < spontMag β * spinNorm (lengthScale β : ℝ) ∧
          spontMag β * spinNorm (lengthScale β : ℝ) < M + η' :=
      Filter.mem_inf_principal.mp ((hGoodLim δ' hδ'0 hδ'1).eventually
        (Ioo_mem_nhds (by linarith : M - η' < M) (by linarith : M < M + η')))
    obtain ⟨r_good, hr_good_pos, hr_good⟩ := Metric.mem_nhdsWithin_iff.mp hgood_ev
    have hscale_inv := tendsto_const_mul_nhdsGT_zero (inv_pos.mpr h1ε_pos)
    have hscale_mul := tendsto_const_mul_nhdsGT_zero h1ε_pos
    have hrat_1 : ∀ᶠ (t : ℝ) in 𝓝[>] (0 : ℝ), R ((1 + ε)⁻¹ * t) / R t < μ := by
      have hlim := hR_rv.2 (1 + ε)⁻¹ (inv_pos.mpr h1ε_pos)
      have hlt : ((1 + ε)⁻¹) ^ (-(1 / (3 - E))) < μ := by
        rw [Real.inv_rpow h1ε_pos.le, Real.rpow_neg h1ε_pos.le, inv_inv]
        exact Real.rpow_lt_rpow h1ε_pos.le (by linarith) (by positivity)
      exact hlim.eventually (Iio_mem_nhds hlt)
    have hrat_2 : ∀ᶠ (t : ℝ) in 𝓝[>] (0 : ℝ), μ⁻¹ < R ((1 + ε) * t) / R t := by
      have hlim := hR_rv.2 (1 + ε) h1ε_pos
      have hgt : μ⁻¹ < (1 + ε) ^ (-(1 / (3 - E))) := by
        have hμ_inv : μ⁻¹ = (1 + 2 * ε) ^ (-(1 / (3 - E))) := by
          dsimp [μ]; rw [Real.rpow_neg (by positivity)]
        rw [hμ_inv]
        exact Real.rpow_lt_rpow_of_neg h1ε_pos (by linarith) (by linarith [one_div_pos.mpr hα_pos])
      exact hlim.eventually (Ioi_mem_nhds hgt)
    have hW1_pos : 0 < energyResponse 1 := energyResponse_pos h.critical le_rfl
    have ht_small : ∀ᶠ (t : ℝ) in 𝓝[>] (0 : ℝ),
        (1 + ε) * t < min r_good (energyResponse 1)⁻¹ := by
      have h0 : Tendsto (fun t : ℝ => (1 + ε) * t) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
        have h1 : Tendsto (fun t : ℝ => (1 + ε) * t) (𝓝 (0 : ℝ)) (𝓝 ((1 + ε) * 0)) :=
          (continuous_const.mul continuous_id).continuousAt
        rw [mul_zero] at h1
        exact h1.mono_left nhdsWithin_le_nhds
      exact h0.eventually (Iio_mem_nhds (lt_min hr_good_pos (inv_pos.mpr hW1_pos)))
    filter_upwards [self_mem_nhdsWithin, ht_small,
      hscale_inv.eventually hdense_ev, hdense_ev,
      hrat_1, hrat_2,
      (hRt_atTop.comp hscale_mul).eventually (eventually_ge_atTop (1 : ℝ))] with
      t ht0 hsmall hden1 hden2 hr1 hr2 hR2_big
    have ht_pos : 0 < t := ht0
    obtain ⟨t₁, ht₁_mem, ht₁_good⟩ := hden1
    obtain ⟨t₂, ht₂_mem, ht₂_good⟩ := hden2
    have hright1 : (1 + ε) * ((1 + ε)⁻¹ * t) = t := mul_inv_cancel_left₀ h1ε_pos.ne' t
    rw [hright1] at ht₁_mem
    have ht₁_pos : 0 < t₁ := lt_of_lt_of_le (mul_pos (inv_pos.mpr h1ε_pos) ht_pos) ht₁_mem.1
    have ht₂_pos : 0 < t₂ := lt_of_lt_of_le ht_pos ht₂_mem.1
    have h1εt_lt_rg : (1 + ε) * t < r_good := lt_of_lt_of_le hsmall (min_le_left _ _)
    have h1εt_le_W1 : (1 + ε) * t ≤ (energyResponse 1)⁻¹ :=
      (lt_of_lt_of_le hsmall (min_le_right _ _)).le
    have ht₂_le_1εt : t₂ ≤ (1 + ε) * t := ht₂_mem.2
    have ht₁_le_t : t₁ ≤ t := ht₁_mem.2
    have ht_le_t₂ : t ≤ t₂ := ht₂_mem.1
    have ht_le_1εt : t ≤ (1 + ε) * t := le_mul_of_one_le_left ht_pos.le (by linarith)
    have hg1 : M - η' < spontMag (criticalCoupling + t₁) * spinNorm (R t₁) ∧
        spontMag (criticalCoupling + t₁) * spinNorm (R t₁) < M + η' := by
      apply hr_good ⟨?_, ?_⟩ ht₁_good
      · rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos ht₁_pos]
        exact lt_of_le_of_lt (ht₁_le_t.trans ht_le_1εt) h1εt_lt_rg
      · change criticalCoupling < criticalCoupling + t₁; linarith
    have hg2 : M - η' < spontMag (criticalCoupling + t₂) * spinNorm (R t₂) ∧
        spontMag (criticalCoupling + t₂) * spinNorm (R t₂) < M + η' := by
      apply hr_good ⟨?_, ?_⟩ ht₂_good
      · rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos ht₂_pos]
        exact lt_of_le_of_lt ht₂_le_1εt h1εt_lt_rg
      · change criticalCoupling < criticalCoupling + t₂; linarith
    have hR_2_ge1 : 1 ≤ R ((1 + ε) * t) := hR2_big
    have hord_2 : R ((1 + ε) * t) ≤ R t₂ :=
      Nat.cast_le.mpr (lengthScale_antitone_small h.critical ht₂_pos ht₂_le_1εt h1εt_le_W1)
    have hord_t2 : R t₂ ≤ R t :=
      Nat.cast_le.mpr (lengthScale_antitone_small h.critical ht_pos ht_le_t₂
        (ht₂_le_1εt.trans h1εt_le_W1))
    have hord_t1 : R t ≤ R t₁ :=
      Nat.cast_le.mpr (lengthScale_antitone_small h.critical ht₁_pos ht₁_le_t
        (ht_le_1εt.trans h1εt_le_W1))
    have hord_1 : R t₁ ≤ R ((1 + ε)⁻¹ * t) :=
      Nat.cast_le.mpr (lengthScale_antitone_small h.critical
        (mul_pos (inv_pos.mpr h1ε_pos) ht_pos) ht₁_mem.1
        (ht₁_le_t.trans (ht_le_1εt.trans h1εt_le_W1)))
    have hRt2_ge1 : 1 ≤ R t₂ := hR_2_ge1.trans hord_2
    have hRt_ge1 : 1 ≤ R t := hRt2_ge1.trans hord_t2
    have hRt1_ge1 : 1 ≤ R t₁ := hRt_ge1.trans hord_t1
    have hRt_pos : 0 < R t := lt_of_lt_of_le zero_lt_one hRt_ge1
    have hRt1_pos : 0 < R t₁ := lt_of_lt_of_le zero_lt_one hRt1_ge1
    have hRt2_pos : 0 < R t₂ := lt_of_lt_of_le zero_lt_one hRt2_ge1
    have hRt1_le_μR : R t₁ ≤ μ * R t :=
      hord_1.trans ((div_lt_iff₀ hRt_pos).mp hr1).le
    have hμinvR_le_Rt2 : μ⁻¹ * R t ≤ R t₂ :=
      ((lt_div_iff₀ hRt_pos).mp hr2).le.trans hord_2
    have hb_rat_lo : μ ^ (-3 : ℝ) ≤ spinNorm (R t) / spinNorm (R t₁) := by
      have hSR_le : criticalScale (R t) ≤ criticalScale (R t₁) :=
        hS_mono hRt_ge1 hRt1_ge1 hord_t1
      have hSR_pos : 0 < criticalScale (R t) := hS_pos (R t) hRt_ge1
      have hSR1_pos : 0 < criticalScale (R t₁) := hS_pos (R t₁) hRt1_ge1
      have h1 : (1 : ℝ) ≤ criticalScale (R t₁) / criticalScale (R t) :=
        (one_le_div hSR_pos).mpr hSR_le
      have h2 : μ⁻¹ ≤ R t / R t₁ := by
        rw [inv_eq_one_div, div_le_div_iff₀ hμ_pos hRt1_pos, one_mul]
        linarith [hRt1_le_μR]
      have h3 : μ ^ (-3 : ℝ) ≤ (R t / R t₁) ^ 3 := by
        have hpow : μ ^ (-3 : ℝ) = (μ⁻¹) ^ 3 := by
          rw [Real.rpow_neg hμ_pos.le, inv_pow,
            show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        rw [hpow]
        exact pow_le_pow_left₀ (inv_nonneg.mpr hμ_pos.le) h2 3
      have hrew : spinNorm (R t) / spinNorm (R t₁) =
          (R t / R t₁) ^ 3 * (criticalScale (R t₁) / criticalScale (R t)) := by
        unfold spinNorm
        field_simp [hSR_pos.ne', hSR1_pos.ne', hRt_pos.ne', hRt1_pos.ne']
      rw [hrew]
      calc μ ^ (-3 : ℝ) = μ ^ (-3 : ℝ) * 1 := (mul_one _).symm
        _ ≤ (R t / R t₁) ^ 3 * (criticalScale (R t₁) / criticalScale (R t)) :=
            mul_le_mul h3 h1 zero_le_one (by positivity)
    have hb_rat_hi : spinNorm (R t) / spinNorm (R t₂) ≤ μ ^ (3 : ℝ) := by
      have hSR2_le : criticalScale (R t₂) ≤ criticalScale (R t) :=
        hS_mono hRt2_ge1 hRt_ge1 hord_t2
      have hSR_pos : 0 < criticalScale (R t) := hS_pos (R t) hRt_ge1
      have hSR2_pos : 0 < criticalScale (R t₂) := hS_pos (R t₂) hRt2_ge1
      have h1 : criticalScale (R t₂) / criticalScale (R t) ≤ 1 :=
        (div_le_one hSR_pos).mpr hSR2_le
      have h2 : R t / R t₂ ≤ μ := by
        rw [div_le_iff₀ hRt2_pos]
        have := mul_le_mul_of_nonneg_left hμinvR_le_Rt2 hμ_pos.le
        rw [← mul_assoc, mul_inv_cancel₀ hμ_pos.ne', one_mul] at this
        linarith
      have h3 : (R t / R t₂) ^ 3 ≤ μ ^ (3 : ℝ) := by
        have hpow : μ ^ (3 : ℝ) = μ ^ 3 := by
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        rw [hpow]
        exact pow_le_pow_left₀ (by positivity) h2 3
      have hrew : spinNorm (R t) / spinNorm (R t₂) =
          (R t / R t₂) ^ 3 * (criticalScale (R t₂) / criticalScale (R t)) := by
        unfold spinNorm
        field_simp [hSR_pos.ne', hSR2_pos.ne', hRt_pos.ne', hRt2_pos.ne']
      rw [hrew]
      calc (R t / R t₂) ^ 3 * (criticalScale (R t₂) / criticalScale (R t))
          ≤ μ ^ (3 : ℝ) * 1 := mul_le_mul h3 h1 (by positivity) (Real.rpow_nonneg hμ_pos.le _)
        _ = μ ^ (3 : ℝ) := mul_one _
    have hm_1_le : spontMag (criticalCoupling + t₁) ≤ spontMag (criticalCoupling + t) :=
      h.upstream.mag_monotone (by change criticalCoupling < _; linarith)
        (by change criticalCoupling < _; linarith) (by linarith)
    have hm_le_2 : spontMag (criticalCoupling + t) ≤ spontMag (criticalCoupling + t₂) :=
      h.upstream.mag_monotone (by change criticalCoupling < _; linarith)
        (by change criticalCoupling < _; linarith) (by linarith)
    have hbR_pos : 0 < spinNorm (R t) := h.critical.spinNorm_pos (R t) hRt_ge1
    have hbR1_pos : 0 < spinNorm (R t₁) := h.critical.spinNorm_pos (R t₁) hRt1_ge1
    have hbR2_pos : 0 < spinNorm (R t₂) := h.critical.spinNorm_pos (R t₂) hRt2_ge1
    have hlow_prod : M - η_err < spontMag (criticalCoupling + t) * spinNorm (R t) := by
      have h1 : (M - η') * μ ^ (-3 : ℝ) <
          (spontMag (criticalCoupling + t₁) * spinNorm (R t₁)) *
            (spinNorm (R t) / spinNorm (R t₁)) := by
        calc (M - η') * μ ^ (-3 : ℝ)
            < (spontMag (criticalCoupling + t₁) * spinNorm (R t₁)) * μ ^ (-3 : ℝ) :=
              mul_lt_mul_of_pos_right hg1.1 (Real.rpow_pos_of_pos hμ_pos _)
          _ ≤ (spontMag (criticalCoupling + t₁) * spinNorm (R t₁)) *
                (spinNorm (R t) / spinNorm (R t₁)) :=
              mul_le_mul_of_nonneg_left hb_rat_lo (by linarith)
      have h2 : (spontMag (criticalCoupling + t₁) * spinNorm (R t₁)) *
          (spinNorm (R t) / spinNorm (R t₁)) =
          spontMag (criticalCoupling + t₁) * spinNorm (R t) := by
        field_simp [hbR1_pos.ne']
      rw [h2] at h1
      have h3 : spontMag (criticalCoupling + t₁) * spinNorm (R t) ≤
          spontMag (criticalCoupling + t) * spinNorm (R t) :=
        mul_le_mul_of_nonneg_right hm_1_le hbR_pos.le
      have h4 : M - 2 * η' < (M - η') * μ ^ (-3 : ℝ) :=
        (div_lt_iff₀' hM_sub_pos).mp hμ_lo
      linarith
    have hhigh_prod : spontMag (criticalCoupling + t) * spinNorm (R t) < M + η_err := by
      have hm2_nn : 0 ≤ spontMag (criticalCoupling + t₂) :=
        h.upstream.mag_nonneg _ (by linarith)
      have h1 : spontMag (criticalCoupling + t) * spinNorm (R t) ≤
          (spontMag (criticalCoupling + t₂) * spinNorm (R t₂)) *
            (spinNorm (R t) / spinNorm (R t₂)) := by
        have hrew : (spontMag (criticalCoupling + t₂) * spinNorm (R t₂)) *
            (spinNorm (R t) / spinNorm (R t₂)) =
            spontMag (criticalCoupling + t₂) * spinNorm (R t) := by
          field_simp [hbR2_pos.ne']
        rw [hrew]
        exact mul_le_mul_of_nonneg_right hm_le_2 hbR_pos.le
      have h2 : (spontMag (criticalCoupling + t₂) * spinNorm (R t₂)) *
          (spinNorm (R t) / spinNorm (R t₂)) < (M + η') * μ ^ (3 : ℝ) := by
        calc (spontMag (criticalCoupling + t₂) * spinNorm (R t₂)) *
              (spinNorm (R t) / spinNorm (R t₂))
            ≤ (spontMag (criticalCoupling + t₂) * spinNorm (R t₂)) * μ ^ (3 : ℝ) :=
              mul_le_mul_of_nonneg_left hb_rat_hi (mul_nonneg hm2_nn hbR2_pos.le)
          _ < (M + η') * μ ^ (3 : ℝ) :=
              mul_lt_mul_of_pos_right hg2.2 (Real.rpow_pos_of_pos hμ_pos _)
      have h3 : (M + η') * μ ^ (3 : ℝ) < M + 2 * η' :=
        (lt_div_iff₀' (by positivity : 0 < M + η')).mp hμ_hi
      linarith
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hmag_β : Tendsto (fun β : ℝ => spontMag β * spinNorm (lengthScale β : ℝ))
      (𝓝[>] criticalCoupling) (𝓝 M) := by
    have hcomp := hmag_t.comp tendsto_sub_criticalCoupling
    exact hcomp.congr fun β => by dsimp [R]; rw [add_sub_cancel]
  have hmag_rv : IsRegularlyVaryingAtZero (fun t : ℝ => spontMag (criticalCoupling + t))
      (Δ / (3 - E)) := by
    have hg_rv := regVarAtZero_inv hspin_rv
    rw [neg_neg] at hg_rv
    refine RealAnalysisTools.regVarAtZero_of_asymp hM hg_rv ?_
    exact hmag_t.congr fun t => (div_inv_eq_mul _ _).symm
  obtain ⟨δ_raw, hδ_raw_pos, hδ_raw_lt1, hgood_raw⟩ :=
    RealAnalysisTools.good_all_of_regVarAtZero hmag_rv (1 / 2 : ℝ) (by norm_num)
  let δ₀ : ℝ := min δ_raw (1 / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min hδ_raw_pos (by norm_num)
  have hδ₀_le : δ₀ ≤ 1 / 2 := min_le_right _ _
  have hgood_t : ∀ᶠ (t : ℝ) in 𝓝[>] (0 : ℝ), IsGoodTemp δ₀ (criticalCoupling + t) := by
    filter_upwards [self_mem_nhdsWithin, hgood_raw] with t ht hgt
    have ht_pos : 0 < t := ht
    unfold IsGoodTemp
    have heq : criticalCoupling + t - δ₀ * (criticalCoupling + t - criticalCoupling) =
        criticalCoupling + (1 - δ₀) * t := by ring
    rw [heq]
    have hδ₀_le_raw : δ₀ ≤ δ_raw := min_le_left _ _
    have hmono : spontMag (criticalCoupling + (1 - δ_raw) * t) ≤
        spontMag (criticalCoupling + (1 - δ₀) * t) :=
      h.upstream.mag_monotone
        (by change criticalCoupling < _; nlinarith)
        (by change criticalCoupling < _; nlinarith)
        (by nlinarith)
    have h12 : (1 : ℝ) + 1 / 2 = 3 / 2 := by norm_num
    rw [h12] at hgt
    linarith
  have hgood_all : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, IsGoodTemp δ₀ β := by
    filter_upwards [tendsto_sub_criticalCoupling.eventually hgood_t] with β hβ
    simpa only [add_sub_cancel] using hβ
  exact ⟨hmag_β, hmag_rv, δ₀, hδ₀_pos, hδ₀_le, hgood_all⟩

/-! ### 5. Smooth compactly supported Schwartz cube-bump approximants `φ_{L, η} ∈ 𝓢(Space, ℝ)` -/

/-- 1D `C^∞` bump profile on `[0, L]` with transition width `η`:
`0` outside `(0, L)`, `1` on `[η, L - η]`, and `∈ [0, 1]` everywhere. -/
noncomputable def intervalBump1D (L η : ℝ) (u : ℝ) : ℝ :=
  Real.smoothTransition (u / η) * Real.smoothTransition ((L - u) / η)

theorem intervalBump1D_contDiff (L η : ℝ) :
    ContDiff ℝ ∞ (intervalBump1D L η) := by
  unfold intervalBump1D
  have h1 : ContDiff ℝ ∞ (fun u : ℝ => u / η) := contDiff_id.div_const η
  have h2 : ContDiff ℝ ∞ (fun u : ℝ => (L - u) / η) := (contDiff_const.sub contDiff_id).div_const η
  exact (Real.smoothTransition.contDiff.comp h1).mul (Real.smoothTransition.contDiff.comp h2)

private theorem intervalBump1D_nonneg (L η u : ℝ) : 0 ≤ intervalBump1D L η u :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

private theorem intervalBump1D_le_one (L η u : ℝ) : intervalBump1D L η u ≤ 1 :=
  calc intervalBump1D L η u
      ≤ 1 * 1 := mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
          (Real.smoothTransition.nonneg _) zero_le_one
    _ = 1 := one_mul 1

private theorem intervalBump1D_eq_one {L η u : ℝ} (hη : 0 < η)
    (hlo : η ≤ u) (hhi : u ≤ L - η) : intervalBump1D L η u = 1 := by
  unfold intervalBump1D
  rw [Real.smoothTransition.one_of_one_le ((one_le_div hη).mpr hlo),
    Real.smoothTransition.one_of_one_le ((one_le_div hη).mpr (by linarith)), one_mul]

private theorem intervalBump1D_eq_zero_of_not_mem {L η u : ℝ} (hη : 0 < η)
    (hu : ¬ (0 ≤ u ∧ u ≤ L)) : intervalBump1D L η u = 0 := by
  unfold intervalBump1D
  by_cases h0 : 0 ≤ u
  · have hL : L < u := not_le.mp fun hle => hu ⟨h0, hle⟩
    have hz : Real.smoothTransition ((L - u) / η) = 0 :=
      Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le)
    rw [hz, mul_zero]
  · have hneg : u ≤ 0 := le_of_not_ge h0
    have hz : Real.smoothTransition (u / η) = 0 :=
      Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg hneg hη.le)
    rw [hz, zero_mul]

/-- 3D smooth bump function `x ↦ ∏_{i=0}^2 intervalBump1D L η (x i)` on `Space = ℝ³`. -/
noncomputable def cubeBumpFun (L η : ℝ) (x : Space) : ℝ :=
  ∏ i : Fin 3, intervalBump1D L η (x i)

theorem cubeBumpFun_contDiff (L η : ℝ) : ContDiff ℝ ∞ (cubeBumpFun L η) := by
  have hcoord : ∀ i : Fin 3, ContDiff ℝ ∞ (fun x : Space => intervalBump1D L η (x i)) := fun i =>
    (intervalBump1D_contDiff L η).comp (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff
  have h3 : cubeBumpFun L η = fun x : Space =>
      intervalBump1D L η (x 0) * intervalBump1D L η (x 1) * intervalBump1D L η (x 2) :=
    funext fun x => Fin.prod_univ_three fun i => intervalBump1D L η (x i)
  rw [h3]
  exact ((hcoord 0).mul (hcoord 1)).mul (hcoord 2)

theorem cubeBumpFun_hasCompactSupport {L η : ℝ} (hη : 0 < η) (hηL : 2 * η < L) :
    HasCompactSupport (cubeBumpFun L η) := by
  have hL_pos : 0 < L := by linarith
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space) (2 * L)) ?_
  intro x hx
  rw [Function.mem_support] at hx
  have hmem : ∀ i : Fin 3, 0 ≤ x i ∧ x i ≤ L := by
    intro i
    by_contra hnot
    apply hx
    unfold cubeBumpFun
    exact Finset.prod_eq_zero (Finset.mem_univ i) (intervalBump1D_eq_zero_of_not_mem hη hnot)
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖x‖ ^ 2 ≤ (2 * L) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    have hbd : ∀ i : Fin 3, ‖x i‖ ^ 2 ≤ L ^ 2 := fun i => by
      rw [Real.norm_eq_abs]
      have hi := hmem i
      have habs : |x i| ≤ L := abs_le.mpr ⟨by linarith, hi.2⟩
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    calc ∑ i : Fin 3, ‖x i‖ ^ 2
        ≤ ∑ _i : Fin 3, L ^ 2 := Finset.sum_le_sum fun i _ => hbd i
      _ = 3 * L ^ 2 := by simp
      _ ≤ (2 * L) ^ 2 := by nlinarith
  nlinarith [norm_nonneg x]

/-- Compactly supported smooth Schwartz function `φ_{L, η} ∈ 𝓢(Space, ℝ)` approximating `1_{[0, L]³}`
with `1_{[η, L - η]³} ≤ φ_{L, η} ≤ 1_{[0, L]³}`. -/
noncomputable def cubeBumpSchwartz (L η : ℝ) (hη : 0 < η) (hηL : 2 * η < L) : 𝓢(Space, ℝ) where
  toFun := cubeBumpFun L η
  smooth' := cubeBumpFun_contDiff L η
  decay' := ((cubeBumpFun_hasCompactSupport hη hηL).toSchwartzMap (cubeBumpFun_contDiff L η)).decay'

theorem cubeBumpSchwartz_nonneg_and_le_one {L η : ℝ} (hη : 0 < η) (hηL : 2 * η < L) (x : Space) :
    0 ≤ cubeBumpSchwartz L η hη hηL x ∧ cubeBumpSchwartz L η hη hηL x ≤ 1 := by
  change 0 ≤ cubeBumpFun L η x ∧ cubeBumpFun L η x ≤ 1
  unfold cubeBumpFun
  rw [Fin.prod_univ_three]
  have h0_0 := intervalBump1D_nonneg L η (x 0)
  have h0_1 := intervalBump1D_nonneg L η (x 1)
  have h0_2 := intervalBump1D_nonneg L η (x 2)
  have h1_0 := intervalBump1D_le_one L η (x 0)
  have h1_1 := intervalBump1D_le_one L η (x 1)
  have h1_2 := intervalBump1D_le_one L η (x 2)
  refine ⟨mul_nonneg (mul_nonneg h0_0 h0_1) h0_2, ?_⟩
  calc intervalBump1D L η (x 0) * intervalBump1D L η (x 1) * intervalBump1D L η (x 2)
      ≤ (1 * 1) * 1 :=
        mul_le_mul (mul_le_mul h1_0 h1_1 h0_1 zero_le_one) h1_2 h0_2 (by norm_num)
    _ = 1 := by norm_num

theorem cubeBumpSchwartz_eq_one {L η : ℝ} (hη : 0 < η) (hηL : 2 * η < L) {x : Space}
    (hx : ∀ i : Fin 3, η ≤ x i ∧ x i ≤ L - η) :
    cubeBumpSchwartz L η hη hηL x = 1 := by
  change cubeBumpFun L η x = 1
  unfold cubeBumpFun
  exact Finset.prod_eq_one fun i _ => intervalBump1D_eq_one hη (hx i).1 (hx i).2

theorem cubeBumpSchwartz_eq_zero {L η : ℝ} (hη : 0 < η) (hηL : 2 * η < L) {x : Space}
    (hx : ¬ (∀ i : Fin 3, 0 ≤ x i ∧ x i ≤ L)) :
    cubeBumpSchwartz L η hη hηL x = 0 := by
  change cubeBumpFun L η x = 0
  unfold cubeBumpFun
  push Not at hx
  obtain ⟨i, hi⟩ := hx
  exact Finset.prod_eq_zero (Finset.mem_univ i)
    (intervalBump1D_eq_zero_of_not_mem hη fun h => (hi h.1).not_ge h.2)

/-! ### 6. Modular Lattice-Sum, Variance, Susceptibility, and Correlation-Length Helpers -/

private theorem sum_inter_add_sum_sdiff_eq {α : Type*} [DecidableEq α]
    (s t : Finset α) (f : α → ℝ) :
    ∑ z ∈ s, f z = ∑ z ∈ s ∩ t, f z + ∑ z ∈ s \ t, f z := by
  have hdisj : Disjoint (s ∩ t) (s \ t) :=
    Finset.disjoint_left.mpr fun z h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hunion : (s ∩ t) ∪ (s \ t) = s := by
    ext z
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    by_cases hzt : z ∈ t <;> simp [hzt]
  rw [← Finset.sum_union hdisj, hunion]

private theorem exists_tendsto_of_forall_eventually_close {ι : Type*} {l : Filter ι} [NeBot l]
    (Q : ι → ℝ) (happrox : ∀ ε : ℝ, 0 < ε → ∃ v : ℝ, ∀ᶠ i in l, |Q i - v| < ε / 2) :
    ∃ L : ℝ, Tendsto Q l (𝓝 L) := by
  rw [← cauchy_map_iff_exists_tendsto, Metric.cauchy_iff]
  refine ⟨Filter.map_neBot, fun ε hε => ?_⟩
  obtain ⟨v, hv⟩ := happrox ε hε
  refine ⟨{x : ℝ | |x - v| < ε / 2}, hv, fun x hx y hy => ?_⟩
  rw [Real.dist_eq]
  have hx' : |x - v| < ε / 2 := hx
  have hy' : |y - v| < ε / 2 := hy
  have htri : |x - y| ≤ |x - v| + |y - v| := by
    calc |x - y| = |(x - v) - (y - v)| := by ring_nf
      _ ≤ |x - v| + |y - v| := abs_sub _ _
  linarith

private theorem supDist_zero_eq_supNorm (z : Site) : supDist 0 z = supNorm z := by
  unfold supDist supNorm
  refine congrArg (Finset.univ.sup ·) (funext fun i => ?_)
  change (0 - z i).natAbs = (z i).natAbs
  simp

private theorem supNorm_axisPoint (k : ℕ) : supNorm (axisPoint k) = k := by
  unfold supNorm axisPoint
  apply le_antisymm
  · rw [Finset.sup_le_iff]
    intro i _
    by_cases h0 : i = 0
    · subst h0; simp
    · simp [Pi.single_eq_of_ne h0]
  · have h0 := Finset.le_sup (f := fun i : Fin 3 => ((Pi.single 0 (k : ℤ) : Site) i).natAbs)
      (Finset.mem_univ (0 : Fin 3))
    simpa using h0

private theorem card_cube_eq (k : ℕ) : (cube k).card = (2 * k + 1) ^ 3 := by
  unfold cube
  rw [Fintype.card_piFinset]
  simp [Int.card_Icc]
  omega

private theorem shell_card_le (m : ℕ) (hm : 1 ≤ m) :
    (((cube m \ cube (m - 1)).card : ℝ)) ≤ 26 * (m : ℝ) ^ 2 := by
  have hsub : cube (m - 1) ⊆ cube m := fun z hz =>
    (mem_cube_iff_supNorm_le z m).mpr (((mem_cube_iff_supNorm_le z (m - 1)).mp hz).trans (by omega))
  rw [Finset.card_sdiff_of_subset hsub, card_cube_eq m, card_cube_eq (m - 1)]
  have hsub_nat : (2 * (m - 1) + 1) ^ 3 ≤ (2 * m + 1) ^ 3 :=
    Nat.pow_le_pow_left (by omega) 3
  rw [Nat.cast_sub hsub_nat]
  push_cast
  have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hm
  have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  rw [hm1]
  nlinarith

private def latticeBox (a b : ℕ) : Finset Site :=
  Fintype.piFinset fun _ : Fin 3 => Finset.Icc (a : ℤ) (b : ℤ)

private theorem mem_latticeBox_iff {a b : ℕ} {z : Site} :
    z ∈ latticeBox a b ↔ ∀ i : Fin 3, (a : ℤ) ≤ z i ∧ z i ≤ (b : ℤ) := by
  simp [latticeBox, Fintype.mem_piFinset]

private theorem latticeBox_subset {a₁ b₁ a₂ b₂ : ℕ} (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) :
    latticeBox a₁ b₁ ⊆ latticeBox a₂ b₂ := fun z hz => by
  rw [mem_latticeBox_iff] at hz ⊢
  intro i
  have hi := hz i
  omega

private theorem card_latticeBox {a b : ℕ} (hab : a ≤ b) :
    (latticeBox a b).card = (b - a + 1) ^ 3 := by
  unfold latticeBox
  rw [Fintype.card_piFinset]
  simp [Int.card_Icc]
  omega

/-- Short-range finite-cube bound `∑ z ∈ cube R, truncPair β 0 z ≤ 27 * C * C_A * R³ * A_R`. -/
private theorem sum_truncPair_cube_le {β C C_A pPlus : ℝ}
    (hC : 0 < C) (hC_A : 0 < C_A) (hpP_le2 : pPlus ≤ 2)
    (hAR_pos : 0 < criticalA (lengthScale β))
    (hR1 : 1 ≤ lengthScale β)
    (hA_ratio : ∀ r r' : ℕ, 1 ≤ r → r ≤ r' →
      criticalA r / criticalA r' ≤ C_A * ((r' : ℝ) / (r : ℝ)) ^ pPlus)
    (hdec_short : ∀ z : Site, supDist 0 z ≤ lengthScale β →
      truncPair β 0 z ≤ C * criticalA (max (supDist 0 z) 1)) :
    ∑ z ∈ cube (lengthScale β), truncPair β 0 z ≤
      (27 * C * C_A) * (lengthScale β : ℝ) ^ 3 * criticalA (lengthScale β) := by
  set R : ℕ := lengthScale β
  have hR1_real : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
  have hA_le_sq : ∀ m : ℕ, 1 ≤ m → m ≤ R →
      criticalA m ≤ C_A * ((R : ℝ) ^ 2 / (m : ℝ) ^ 2) * criticalA R := by
    intro m hm1 hmR
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm1)
    have hrat_ge1 : (1 : ℝ) ≤ (R : ℝ) / (m : ℝ) := (one_le_div hm_pos).mpr (Nat.cast_le.mpr hmR)
    have hr := hA_ratio m R hm1 hmR
    have hpow : ((R : ℝ) / (m : ℝ)) ^ pPlus ≤ ((R : ℝ) / (m : ℝ)) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hrat_ge1 hpP_le2
    have hpow2 : ((R : ℝ) / (m : ℝ)) ^ (2 : ℝ) = (R : ℝ) ^ 2 / (m : ℝ) ^ 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow]
    rw [hpow2] at hpow
    have hdiv : criticalA m / criticalA R ≤ C_A * ((R : ℝ) ^ 2 / (m : ℝ) ^ 2) :=
      hr.trans (mul_le_mul_of_nonneg_left hpow hC_A.le)
    exact (div_le_iff₀ hAR_pos).mp hdiv
  have hind : ∀ k : ℕ, k ≤ R →
      ∑ z ∈ cube k, truncPair β 0 z ≤
        (C * C_A * (R : ℝ) ^ 2 + (k : ℝ) * (26 * C * C_A * (R : ℝ) ^ 2)) * criticalA R := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : cube 0 = {0} := by
        ext z; rw [mem_cube_iff_supNorm_le, Finset.mem_singleton]
        constructor
        · intro hz
          funext i
          have hi : (z i).natAbs ≤ supNorm z :=
            Finset.le_sup (f := fun j : Fin 3 => (z j).natAbs) (Finset.mem_univ i)
          have hzero : (z i).natAbs = 0 := by omega
          simpa using Int.natAbs_eq_zero.mp hzero
        · rintro rfl; simp [supNorm]
      rw [h0, Finset.sum_singleton, Nat.cast_zero, zero_mul, add_zero]
      have hd0 := hdec_short 0 (by simp [supDist_zero_eq_supNorm, supNorm])
      simp only [supDist_zero_eq_supNorm, show supNorm (0 : Site) = 0 by simp [supNorm],
        Nat.zero_max] at hd0
      have hA1 := hA_le_sq 1 le_rfl hR1
      simp only [Nat.cast_one, one_pow, div_one] at hA1
      calc truncPair β 0 0 ≤ C * criticalA 1 := hd0
        _ ≤ C * (C_A * (R : ℝ) ^ 2 * criticalA R) := mul_le_mul_of_nonneg_left hA1 hC.le
        _ = C * C_A * (R : ℝ) ^ 2 * criticalA R := by ring
    | succ k ih =>
      intro hkR
      have hsub : cube k ⊆ cube (k + 1) := fun z hz =>
        (mem_cube_iff_supNorm_le z (k + 1)).mpr
          (((mem_cube_iff_supNorm_le z k).mp hz).trans (by omega))
      rw [← Finset.sum_sdiff hsub]
      have hm1 : 1 ≤ k + 1 := by omega
      have hm_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hshell : ∑ z ∈ cube (k + 1) \ cube k, truncPair β 0 z ≤
          (26 * C * C_A * (R : ℝ) ^ 2) * criticalA R := by
        have hpt : ∀ z ∈ cube (k + 1) \ cube k,
            truncPair β 0 z ≤ C * C_A * ((R : ℝ) ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2) * criticalA R := by
          intro z hz
          rw [Finset.mem_sdiff, mem_cube_iff_supNorm_le, mem_cube_iff_supNorm_le] at hz
          have hd_eq : supDist 0 z = k + 1 := by rw [supDist_zero_eq_supNorm]; omega
          have hd := hdec_short z (by omega)
          rw [hd_eq, max_eq_left hm1] at hd
          exact hd.trans (by
            calc C * criticalA (k + 1)
                ≤ C * (C_A * ((R : ℝ) ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2) * criticalA R) :=
                  mul_le_mul_of_nonneg_left (hA_le_sq (k + 1) hm1 hkR) hC.le
              _ = C * C_A * ((R : ℝ) ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2) * criticalA R := by ring)
        have hcard := shell_card_le (k + 1) hm1
        simp only [Nat.add_sub_cancel] at hcard
        calc ∑ z ∈ cube (k + 1) \ cube k, truncPair β 0 z
            ≤ ∑ _z ∈ cube (k + 1) \ cube k,
                C * C_A * ((R : ℝ) ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2) * criticalA R :=
              Finset.sum_le_sum hpt
          _ = ((cube (k + 1) \ cube k).card : ℝ) *
                (C * C_A * ((R : ℝ) ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2) * criticalA R) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (26 * ((k + 1 : ℕ) : ℝ) ^ 2) *
                (C * C_A * ((R : ℝ) ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2) * criticalA R) :=
              mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = (26 * C * C_A * (R : ℝ) ^ 2) * criticalA R := by
              field_simp [hm_pos.ne']
      have ihk := ih (by omega)
      push_cast
      linarith
  have hR_ind := hind R le_rfl
  have hR2_le_R3 : C * C_A * (R : ℝ) ^ 2 ≤ C * C_A * (R : ℝ) ^ 3 :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  nlinarith

/-- Long-range finite-sum bound on sites `M₀ ≤ supNorm z` (`M₀ ≥ R ≥ 1`) from eq. `(3.1)`. -/
private theorem sum_truncPair_long_range_le {β c C : ℝ} {R : ℕ} (hc : 0 < c) (hC : 0 < C)
    (hA_pos : 0 < criticalA R)
    (hR1 : 1 ≤ R)
    (hdec : ∀ x y : Site,
      0 ≤ truncPair β x y ∧
      (supDist x y ≤ R →
        truncPair β x y ≤ C * criticalA (max (supDist x y) 1)) ∧
      (R ≤ supDist x y →
        truncPair β x y ≤
          C * criticalA R *
            Real.exp (-(c * (supDist x y : ℝ) / (R : ℝ)))))
    {M₀ : ℕ} (hM₀ : R ≤ M₀) (s : Finset Site) (hs : ∀ z ∈ s, M₀ ≤ supNorm z) :
    ∑ z ∈ s, truncPair β 0 z ≤
      (416 * C * Real.exp (c / 2) / c ^ 3) * (R : ℝ) ^ 3 *
        criticalA R *
        Real.exp (-(c * (M₀ : ℝ) / (2 * (R : ℝ)))) := by
  have _hCA_pos : 0 < C * criticalA R := mul_pos hC hA_pos
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hR1)
  have hM₀_ge1 : 1 ≤ M₀ := hR1.trans hM₀
  let N : ℕ := max M₀ (s.sup supNorm)
  have hs_sub : s ⊆ (Finset.Icc M₀ N).biUnion (fun m => cube m \ cube (m - 1)) := by
    intro z hz
    rw [Finset.mem_biUnion]
    refine ⟨supNorm z, Finset.mem_Icc.mpr ⟨hs z hz, ?_⟩, ?_⟩
    · exact (Finset.le_sup hz).trans (le_max_right _ _)
    · rw [Finset.mem_sdiff, mem_cube_iff_supNorm_le, mem_cube_iff_supNorm_le]
      have hz1 : 1 ≤ supNorm z := hM₀_ge1.trans (hs z hz)
      omega
  have hdisj : Set.PairwiseDisjoint (Finset.Icc M₀ N : Set ℕ)
      (fun m => cube m \ cube (m - 1)) := by
    intro m₁ hm₁ m₂ hm₂ hne
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => ?_
    have h1 : supNorm z = m₁ := by
      have hm1_ge1 : 1 ≤ m₁ := hM₀_ge1.trans (Finset.mem_Icc.mp hm₁).1
      rw [Finset.mem_sdiff, mem_cube_iff_supNorm_le, mem_cube_iff_supNorm_le] at hz₁
      omega
    have h2 : supNorm z = m₂ := by
      have hm2_ge1 : 1 ≤ m₂ := hM₀_ge1.trans (Finset.mem_Icc.mp hm₂).1
      rw [Finset.mem_sdiff, mem_cube_iff_supNorm_le, mem_cube_iff_supNorm_le] at hz₂
      omega
    exact hne (h1.symm.trans h2)
  have hsum_shells : ∑ z ∈ s, truncPair β 0 z ≤
      ∑ m ∈ Finset.Icc M₀ N, ∑ z ∈ cube m \ cube (m - 1), truncPair β 0 z := by
    calc ∑ z ∈ s, truncPair β 0 z
        ≤ ∑ z ∈ (Finset.Icc M₀ N).biUnion (fun m => cube m \ cube (m - 1)), truncPair β 0 z :=
          Finset.sum_le_sum_of_subset_of_nonneg hs_sub fun z _ _ => (hdec 0 z).1
      _ = ∑ m ∈ Finset.Icc M₀ N, ∑ z ∈ cube m \ cube (m - 1), truncPair β 0 z :=
          Finset.sum_biUnion hdisj
  let r_g : ℝ := Real.exp (-(c / (2 * (R : ℝ))))
  have hrg_pos : 0 < r_g := Real.exp_pos _
  have hrg_lt1 : r_g < 1 := Real.exp_lt_one_iff.mpr (by
    have : 0 < c / (2 * (R : ℝ)) := by positivity
    linarith)
  have hshell_le : ∀ m ∈ Finset.Icc M₀ N,
      ∑ z ∈ cube m \ cube (m - 1), truncPair β 0 z ≤
        (208 * C * (R : ℝ) ^ 2 / c ^ 2 * criticalA R) * r_g ^ m := by
    intro m hm
    have hm_M₀ : M₀ ≤ m := (Finset.mem_Icc.mp hm).1
    have hm_R : R ≤ m := hM₀.trans hm_M₀
    have hm_1 : 1 ≤ m := hR1.trans hm_R
    have hpt : ∀ z ∈ cube m \ cube (m - 1),
        truncPair β 0 z ≤ C * criticalA R * Real.exp (-(c * (m : ℝ) / (R : ℝ))) := by
      intro z hz
      rw [Finset.mem_sdiff, mem_cube_iff_supNorm_le, mem_cube_iff_supNorm_le] at hz
      have hnorm_eq : supDist 0 z = m := by
        rw [supDist_zero_eq_supNorm]; omega
      have hd := (hdec 0 z).2.2 (by omega)
      rwa [hnorm_eq] at hd
    have h1 : ∑ z ∈ cube m \ cube (m - 1), truncPair β 0 z ≤
        (26 * (m : ℝ) ^ 2) * (C * criticalA R * Real.exp (-(c * (m : ℝ) / (R : ℝ)))) := by
      calc ∑ z ∈ cube m \ cube (m - 1), truncPair β 0 z
          ≤ ∑ _z ∈ cube m \ cube (m - 1),
              C * criticalA R * Real.exp (-(c * (m : ℝ) / (R : ℝ))) :=
            Finset.sum_le_sum hpt
        _ = ((cube m \ cube (m - 1)).card : ℝ) *
              (C * criticalA R * Real.exp (-(c * (m : ℝ) / (R : ℝ)))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (26 * (m : ℝ) ^ 2) * (C * criticalA R * Real.exp (-(c * (m : ℝ) / (R : ℝ)))) :=
            mul_le_mul_of_nonneg_right (shell_card_le m hm_1) (by positivity)
    let u : ℝ := c * (m : ℝ) / (R : ℝ)
    have hu2_exp : u ^ 2 ≤ 8 * Real.exp (u / 2) := by
      have hfac := Real.pow_div_factorial_le_exp (u / 2) (by dsimp [u]; positivity) 2
      have h2fac : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
      rw [h2fac] at hfac
      linarith [show (u / 2) ^ 2 / 2 = u ^ 2 / 8 by ring]
    have hm2_exp : (m : ℝ) ^ 2 * Real.exp (-u) ≤ 8 * ((R : ℝ) / c) ^ 2 * r_g ^ m := by
      have hm_eq : (m : ℝ) ^ 2 = ((R : ℝ) / c) ^ 2 * u ^ 2 := by
        dsimp [u]; field_simp [hc.ne', hR_pos.ne']
      have hpow_rg : Real.exp (-(u / 2)) = r_g ^ m := by
        dsimp [r_g, u]
        rw [← Real.exp_nat_mul]
        congr 1; ring
      have hexp_half : Real.exp (u / 2) * Real.exp (-u) = Real.exp (-(u / 2)) := by
        rw [← Real.exp_add]
        exact congrArg Real.exp (by ring)
      calc (m : ℝ) ^ 2 * Real.exp (-u)
          = ((R : ℝ) / c) ^ 2 * (u ^ 2 * Real.exp (-u)) := by rw [hm_eq]; ring
        _ ≤ ((R : ℝ) / c) ^ 2 * ((8 * Real.exp (u / 2)) * Real.exp (-u)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hu2_exp (Real.exp_pos _).le) (by positivity)
        _ = 8 * ((R : ℝ) / c) ^ 2 * (Real.exp (u / 2) * Real.exp (-u)) := by ring
        _ = 8 * ((R : ℝ) / c) ^ 2 * r_g ^ m := by rw [hexp_half, hpow_rg]
    calc ∑ z ∈ cube m \ cube (m - 1), truncPair β 0 z
        ≤ 26 * C * criticalA R * ((m : ℝ) ^ 2 * Real.exp (-u)) := by
          have heq_u : -(c * (m : ℝ) / (R : ℝ)) = -u := rfl
          rw [heq_u] at h1
          linarith
      _ ≤ 26 * C * criticalA R * (8 * ((R : ℝ) / c) ^ 2 * r_g ^ m) :=
          mul_le_mul_of_nonneg_left hm2_exp (by positivity)
      _ = (208 * C * (R : ℝ) ^ 2 / c ^ 2 * criticalA R) * r_g ^ m := by
          field_simp [hc.ne']; norm_num
  have hgeom_sum : ∑ m ∈ Finset.Icc M₀ N, r_g ^ m ≤
      (2 * Real.exp (c / 2) / c * (R : ℝ)) *
        Real.exp (-(c * (M₀ : ℝ) / (2 * (R : ℝ)))) := by
    have hshift : ∑ m ∈ Finset.Icc M₀ N, r_g ^ m =
        r_g ^ M₀ * ∑ k ∈ Finset.range (N - M₀ + 1), r_g ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun m _ => m - M₀)
        (fun m hm => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hm; omega))
        (fun m₁ hm₁ m₂ hm₂ h => by
          have := Finset.mem_Icc.mp hm₁; have := Finset.mem_Icc.mp hm₂; omega)
        (fun k hk => ⟨M₀ + k, Finset.mem_Icc.mpr ⟨by omega, by
          have := Finset.mem_range.mp hk; omega⟩, by omega⟩)
        (fun m hm => by
          rw [← pow_add, Nat.add_sub_of_le (Finset.mem_Icc.mp hm).1])
    have htsum : ∑ k ∈ Finset.range (N - M₀ + 1), r_g ^ k ≤ (1 - r_g)⁻¹ := by
      have hs : Summable fun k : ℕ => r_g ^ k :=
        summable_geometric_of_lt_one hrg_pos.le hrg_lt1
      calc ∑ k ∈ Finset.range (N - M₀ + 1), r_g ^ k
          ≤ ∑' k : ℕ, r_g ^ k := hs.sum_le_tsum _ fun k _ => by positivity
        _ = (1 - r_g)⁻¹ := tsum_geometric_of_lt_one hrg_pos.le hrg_lt1
    have hinv_le : (1 - r_g)⁻¹ ≤ 2 * Real.exp (c / 2) / c * (R : ℝ) := by
      let u_s : ℝ := c / (2 * (R : ℝ))
      have hus_pos : 0 < u_s := by dsimp [u_s]; positivity
      have hus_le : u_s ≤ c / 2 := by
        dsimp [u_s]
        have hR1_real : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
        exact div_le_div_of_nonneg_left hc.le (by positivity) (by linarith)
      have h1sub : u_s / Real.exp (c / 2) ≤ 1 - r_g := by
        have hexp_ge : u_s + 1 ≤ Real.exp u_s := Real.add_one_le_exp u_s
        have hrg_eq : 1 - r_g = (Real.exp u_s - 1) / Real.exp u_s := by
          dsimp [r_g, u_s]
          rw [Real.exp_neg, sub_div, div_self (Real.exp_pos _).ne', one_div]
        rw [hrg_eq]
        calc u_s / Real.exp (c / 2)
            ≤ u_s / Real.exp u_s :=
              div_le_div_of_nonneg_left hus_pos.le (Real.exp_pos _) (Real.exp_le_exp.mpr hus_le)
          _ ≤ (Real.exp u_s - 1) / Real.exp u_s :=
              div_le_div_of_nonneg_right (by linarith) (Real.exp_pos _).le
      have hinv := inv_anti₀ (by positivity) h1sub
      calc (1 - r_g)⁻¹ ≤ (u_s / Real.exp (c / 2))⁻¹ := hinv
        _ = 2 * Real.exp (c / 2) / c * (R : ℝ) := by
            dsimp [u_s]; field_simp [hc.ne', hR_pos.ne']
    have hrgM : r_g ^ M₀ = Real.exp (-(c * (M₀ : ℝ) / (2 * (R : ℝ)))) := by
      dsimp [r_g]
      rw [← Real.exp_nat_mul]
      congr 1; ring
    rw [hshift]
    calc r_g ^ M₀ * ∑ k ∈ Finset.range (N - M₀ + 1), r_g ^ k
        ≤ r_g ^ M₀ * (1 - r_g)⁻¹ := mul_le_mul_of_nonneg_left htsum (by positivity)
      _ ≤ r_g ^ M₀ * (2 * Real.exp (c / 2) / c * (R : ℝ)) :=
          mul_le_mul_of_nonneg_left hinv_le (by positivity)
      _ = (2 * Real.exp (c / 2) / c * (R : ℝ)) *
            Real.exp (-(c * (M₀ : ℝ) / (2 * (R : ℝ)))) := by
          rw [hrgM, mul_comm]
  calc ∑ z ∈ s, truncPair β 0 z
      ≤ ∑ m ∈ Finset.Icc M₀ N, ∑ z ∈ cube m \ cube (m - 1), truncPair β 0 z := hsum_shells
    _ ≤ ∑ m ∈ Finset.Icc M₀ N, (208 * C * (R : ℝ) ^ 2 / c ^ 2 * criticalA R) * r_g ^ m :=
        Finset.sum_le_sum hshell_le
    _ = (208 * C * (R : ℝ) ^ 2 / c ^ 2 * criticalA R) * ∑ m ∈ Finset.Icc M₀ N, r_g ^ m :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (208 * C * (R : ℝ) ^ 2 / c ^ 2 * criticalA R) *
          ((2 * Real.exp (c / 2) / c * (R : ℝ)) *
            Real.exp (-(c * (M₀ : ℝ) / (2 * (R : ℝ))))) :=
        mul_le_mul_of_nonneg_left hgeom_sum (by positivity)
    _ = (416 * C * Real.exp (c / 2) / c ^ 3) * (R : ℝ) ^ 3 * criticalA R *
          Real.exp (-(c * (M₀ : ℝ) / (2 * (R : ℝ)))) := by
        field_simp [hc.ne']; ring

/-- Exact finite-box variance formula under `orderedLaw β` for any Schwartz test function `φ`
whose lattice samples `z ↦ φ (scaled R z)` vanish outside `B : Finset Site`. -/
private theorem orderedLaw_var_eq_box_sum {β : ℝ} (hR1 : (1 : ℝ) ≤ (lengthScale β : ℝ))
    (hstate_trans : ∀ z : Site,
      (plusState β : Measure (Site → Bool)).map (fun σ x => σ (x + z)) =
        (plusState β : Measure (Site → Bool)))
    (φ : 𝓢(Space, ℝ)) (B : Finset Site)
    (hφ_out : ∀ z : Site, z ∉ B → φ (scaled (lengthScale β : ℝ) z) = 0) :
    (∫ T : TemperedField, (T φ) ^ 2 ∂(orderedLaw β : Measure TemperedField)) -
    (∫ T : TemperedField, T φ ∂(orderedLaw β : Measure TemperedField)) ^ 2 =
      (criticalScale (lengthScale β : ℝ))⁻¹ ^ 2 *
        ∑ x ∈ B, ∑ y ∈ B,
          φ (scaled (lengthScale β : ℝ) x) *
            φ (scaled (lengthScale β : ℝ) y) * truncPair β x y := by
  have hbf_sum : ∀ σ : Site → Bool,
      blockField (criticalScale (lengthScale β : ℝ)) (lengthScale β : ℝ) σ φ =
        (criticalScale (lengthScale β : ℝ))⁻¹ *
          ∑ z ∈ B, φ (scaled (lengthScale β : ℝ) z) * spin (σ z) := by
    intro σ
    rw [blockField_apply _ hR1]
    congr 1
    exact tsum_eq_sum fun z hz => by rw [hφ_out z hz, zero_mul]
  have hspin_mean : ∀ z : Site,
      (∫ σ : Site → Bool, spin (σ z) ∂(plusState β : Measure (Site → Bool))) = spontMag β := by
    intro z
    have hcont0 : Continuous fun σ : Site → Bool => spin (σ 0) :=
      (continuous_of_discreteTopology (f := spin)).comp (continuous_apply 0)
    have hmeas_sh : Measurable (fun (σ : Site → Bool) (x : Site) => σ (x + z)) :=
      (continuous_pi fun x => continuous_apply (x + z)).measurable
    unfold spontMag plusExpect
    conv_rhs => rw [← hstate_trans z]
    rw [integral_map hmeas_sh.aemeasurable hcont0.aestronglyMeasurable]
    simp only [zero_add]
  have hmeas_bf := measurable_blockField (criticalScale (lengthScale β : ℝ)) hR1
  have hcont_eval : Continuous fun T : TemperedField => T φ :=
    (continuous_apply φ).comp
      (PointwiseConvergenceCLM.isEmbedding_coeFn (RingHom.id ℝ) 𝓢(Space, ℝ) ℝ).continuous
  have hcont_sq : Continuous fun T : TemperedField => (T φ) ^ 2 := hcont_eval.pow 2
  have hint_spin1 : ∀ z : Site,
      Integrable (fun σ : Site → Bool =>
        φ (scaled (lengthScale β : ℝ) z) * spin (σ z))
        (plusState β : Measure (Site → Bool)) := fun z => by
    have hc1 : Continuous fun σ : Site → Bool =>
        φ (scaled (lengthScale β : ℝ) z) * spin (σ z) :=
      continuous_const.mul
        ((continuous_of_discreteTopology (f := spin)).comp (continuous_apply z))
    exact Integrable.of_bound hc1.aestronglyMeasurable (|φ (scaled (lengthScale β : ℝ) z)|)
      (Eventually.of_forall fun σ => by
        rw [Real.norm_eq_abs, abs_mul]
        cases σ z <;> simp [spin])
  have hint_spin2 : ∀ x y : Site,
      Integrable (fun σ : Site → Bool => spin (σ x) * spin (σ y))
        (plusState β : Measure (Site → Bool)) := fun x y => by
    have hc2 : Continuous fun σ : Site → Bool => spin (σ x) * spin (σ y) :=
      ((continuous_of_discreteTopology (f := spin)).comp (continuous_apply x)).mul
        ((continuous_of_discreteTopology (f := spin)).comp (continuous_apply y))
    exact Integrable.of_bound hc2.aestronglyMeasurable 1
      (Eventually.of_forall fun σ => by
        rw [Real.norm_eq_abs]
        exact abs_spin_mul_spin_le_one (σ x) (σ y))
  have hm1_eq : (∫ T : TemperedField, T φ ∂(orderedLaw β : Measure TemperedField)) =
      (criticalScale (lengthScale β : ℝ))⁻¹ *
        ∑ z ∈ B, φ (scaled (lengthScale β : ℝ) z) * spontMag β := by
    change ∫ T : TemperedField, T φ
        ∂((plusState β : Measure (Site → Bool)).map
          (blockField (criticalScale (lengthScale β : ℝ)) (lengthScale β : ℝ))) = _
    rw [integral_map hmeas_bf.aemeasurable hcont_eval.aestronglyMeasurable]
    simp_rw [hbf_sum]
    rw [integral_const_mul, integral_finsetSum B fun z _ => hint_spin1 z]
    congr 1
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [integral_const_mul, hspin_mean z]
  have hm2_eq : (∫ T : TemperedField, (T φ) ^ 2 ∂(orderedLaw β : Measure TemperedField)) =
      (criticalScale (lengthScale β : ℝ))⁻¹ ^ 2 *
        ∑ x ∈ B, ∑ y ∈ B,
          φ (scaled (lengthScale β : ℝ) x) *
            φ (scaled (lengthScale β : ℝ) y) * plusPair β x y := by
    change ∫ T : TemperedField, (T φ) ^ 2
        ∂((plusState β : Measure (Site → Bool)).map
          (blockField (criticalScale (lengthScale β : ℝ)) (lengthScale β : ℝ))) = _
    rw [integral_map hmeas_bf.aemeasurable hcont_sq.aestronglyMeasurable]
    have hexpand : ∀ σ : Site → Bool,
        (blockField (criticalScale (lengthScale β : ℝ)) (lengthScale β : ℝ) σ φ) ^ 2 =
          (criticalScale (lengthScale β : ℝ))⁻¹ ^ 2 *
            ∑ x ∈ B, ∑ y ∈ B,
              (φ (scaled (lengthScale β : ℝ) x) * φ (scaled (lengthScale β : ℝ) y)) *
                (spin (σ x) * spin (σ y)) := by
      intro σ
      rw [hbf_sum σ, mul_pow, sq (∑ z ∈ B, _), Finset.sum_mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    simp_rw [hexpand]
    rw [integral_const_mul, integral_finsetSum B fun x _ =>
      integrable_finsetSum B fun y _ => (hint_spin2 x y).const_mul _]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_finsetSum B fun y _ => (hint_spin2 x y).const_mul _]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [integral_const_mul]
    rfl
  rw [hm2_eq, hm1_eq, mul_pow, sq (∑ z ∈ B, _), Finset.sum_mul_sum, ← mul_sub,
    ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  unfold truncPair
  ring

/-- Pointwise `[0, 1]`, support, and plateau properties of `cubeBumpSchwartz (K²) 1`
on the rescaled lattice `scaled R z`. -/
private theorem cubeBumpSchwartz_latticeBox_props {K R : ℕ} (hK5 : 5 ≤ K) (hR1 : 1 ≤ R)
    (h2L : (2 : ℝ) * 1 < ((K ^ 2 : ℕ) : ℝ)) :
    let φ : 𝓢(Space, ℝ) := cubeBumpSchwartz ((K ^ 2 : ℕ) : ℝ) 1 zero_lt_one h2L
    (∀ z : Site, z ∉ latticeBox 0 (K ^ 2 * R) → φ (scaled (R : ℝ) z) = 0) ∧
    (∀ z : Site, 0 ≤ φ (scaled (R : ℝ) z) ∧ φ (scaled (R : ℝ) z) ≤ 1) ∧
    (∀ z ∈ latticeBox R ((K ^ 2 - 1) * R), φ (scaled (R : ℝ) z) = 1) := by
  intro φ
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hR1)
  refine ⟨?_, fun z => cubeBumpSchwartz_nonneg_and_le_one zero_lt_one h2L (scaled (R : ℝ) z), ?_⟩
  · intro z hz
    apply cubeBumpSchwartz_eq_zero zero_lt_one h2L
    intro hall
    apply hz
    rw [mem_latticeBox_iff]
    intro i
    obtain ⟨h1, h2⟩ := hall i
    change 0 ≤ (z i : ℝ) / (R : ℝ) at h1
    change (z i : ℝ) / (R : ℝ) ≤ ((K ^ 2 : ℕ) : ℝ) at h2
    have hz0 : (0 : ℝ) ≤ (z i : ℝ) := by
      have hm := mul_nonneg h1 hR_pos.le
      rwa [div_mul_cancel₀ _ hR_pos.ne'] at hm
    have hzL : (z i : ℝ) ≤ ((K ^ 2 * R : ℕ) : ℝ) := by
      have hle := (div_le_iff₀ hR_pos).mp h2
      simpa [Nat.cast_mul] using hle
    exact ⟨by exact_mod_cast hz0, by exact_mod_cast hzL⟩
  · intro z hz
    apply cubeBumpSchwartz_eq_one zero_lt_one h2L
    intro i
    rw [mem_latticeBox_iff] at hz
    obtain ⟨h1, h2⟩ := hz i
    have hz1 : (R : ℝ) ≤ (z i : ℝ) := by exact_mod_cast h1
    have hz2 : (z i : ℝ) ≤ (((K ^ 2 : ℕ) : ℝ) - 1) * (R : ℝ) := by
      have hK2_25 : 25 ≤ K ^ 2 := by nlinarith [hK5]
      have hK2_ge1 : 1 ≤ K ^ 2 := le_trans (by norm_num) hK2_25
      have hsub : ((K ^ 2 - 1 : ℕ) : ℝ) = ((K ^ 2 : ℕ) : ℝ) - 1 := by
        simpa using Nat.cast_sub (R := ℝ) hK2_ge1
      have hcast : (((K ^ 2 - 1) * R : ℕ) : ℝ) = (((K ^ 2 : ℕ) : ℝ) - 1) * (R : ℝ) := by
        rw [Nat.cast_mul, hsub]
      have hle : (z i : ℝ) ≤ (((K ^ 2 - 1) * R : ℕ) : ℝ) := by exact_mod_cast h2
      linarith
    change 1 ≤ (z i : ℝ) / (R : ℝ) ∧ (z i : ℝ) / (R : ℝ) ≤ ((K ^ 2 : ℕ) : ℝ) - 1
    exact ⟨(one_le_div hR_pos).mpr hz1, (div_le_iff₀ hR_pos).mpr hz2⟩

/-- Pure lattice-box sandwich for the rescaled variance of a `[0, 1]`-valued test profile `f`
equal to `1` on the interior box `[R, (K² - 1) R]³`. -/
private theorem cor_3_3_box_var_sandwich {β c C M_Q C_b L V_box Q_β C_long : ℝ} {K R : ℕ}
    {f : Site → ℝ}
    (hc : 0 < c) (hC : 0 < C) (hK5 : 5 ≤ K) (hR1 : 1 ≤ R)
    (hL : L = (K : ℝ) ^ 2)
    (hC_long : C_long = 416 * C * Real.exp (c / 2) / c ^ 3)
    (hAR_pos : 0 < criticalA R)
    (hb_sq_ub : spinNorm (R : ℝ) ^ 2 * criticalA R ≤ C_b ^ 2)
    (hsum : Summable fun z : Site => truncPair β 0 z)
    (hQ_β : Q_β = spinNorm (R : ℝ) ^ 2 / (R : ℝ) ^ 3 * pureChi β)
    (hQ_ub : Q_β ≤ M_Q)
    (htrans : ∀ x y z : Site,
      plusPair β (x + z) (y + z) = plusPair β x y ∧
      truncPair β (x + z) (y + z) = truncPair β x y)
    (hdec : ∀ x y : Site,
      0 ≤ truncPair β x y ∧
      (supDist x y ≤ R →
        truncPair β x y ≤ C * criticalA (max (supDist x y) 1)) ∧
      (R ≤ supDist x y →
        truncPair β x y ≤
          C * criticalA R *
            Real.exp (-(c * (supDist x y : ℝ) / (R : ℝ)))))
    (hf01 : ∀ z : Site, 0 ≤ f z ∧ f z ≤ 1)
    (hf_in : ∀ z ∈ latticeBox R ((K ^ 2 - 1) * R), f z = 1)
    (hV_box : V_box = (L ^ 3)⁻¹ * ((criticalScale (R : ℝ))⁻¹ ^ 2 *
      ∑ x ∈ latticeBox 0 (K ^ 2 * R), ∑ y ∈ latticeBox 0 (K ^ 2 * R),
        f x * f y * truncPair β x y)) :
    V_box ≤ Q_β + ((1 + 1 / (L * (R : ℝ))) ^ 3 - 1) * M_Q ∧
    Q_β - ((1 - (((K : ℝ) ^ 2 - 2 * (K : ℝ) - 2) / (K : ℝ) ^ 2) ^ 3) * M_Q +
      C_long * C_b ^ 2 * Real.exp (-(c / 2) * (K : ℝ))) ≤ V_box := by
  have hR1_real : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
  have hR_pos : (0 : ℝ) < (R : ℝ) := lt_of_lt_of_le zero_lt_one hR1_real
  have hK_real : (5 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK5
  have hK_pos : (0 : ℝ) < (K : ℝ) := lt_of_lt_of_le (by norm_num) hK_real
  have hL_pos : 0 < L := by rw [hL]; exact pow_pos hK_pos 2
  have hC_long_pos : 0 < C_long := by
    rw [hC_long]
    exact div_pos (mul_pos (mul_pos (by norm_num) hC) (Real.exp_pos _)) (pow_pos hc 3)
  have hSR_scale : (criticalScale (R : ℝ))⁻¹ ^ 2 * (R : ℝ) ^ 3 =
      spinNorm (R : ℝ) ^ 2 / (R : ℝ) ^ 3 := by
    unfold spinNorm
    have hR3_cancel : (R : ℝ) ^ 3 * ((R : ℝ) ^ 3)⁻¹ = 1 :=
      mul_inv_cancel₀ (pow_ne_zero 3 hR_pos.ne')
    calc (criticalScale (R : ℝ))⁻¹ ^ 2 * (R : ℝ) ^ 3
        = (criticalScale (R : ℝ))⁻¹ ^ 2 * (R : ℝ) ^ 3 *
            ((R : ℝ) ^ 3 * ((R : ℝ) ^ 3)⁻¹) := by rw [hR3_cancel, mul_one]
      _ = ((R : ℝ) ^ 3 * (criticalScale (R : ℝ))⁻¹) ^ 2 * ((R : ℝ) ^ 3)⁻¹ := by ring
      _ = ((R : ℝ) ^ 3 / criticalScale (R : ℝ)) ^ 2 / (R : ℝ) ^ 3 := by
          simp only [div_eq_mul_inv]
  have htsum_shift : ∀ x : Site,
      (Summable fun y : Site => truncPair β x y) ∧
      (∑' y : Site, truncPair β x y) = pureChi β := by
    intro x
    have htr_x : ∀ y : Site, truncPair β x y = truncPair β 0 (y - x) := fun y => by
      have h1 := (htrans 0 (y - x) x).2
      simpa [zero_add, sub_add_cancel] using h1
    simp_rw [htr_x]
    let e_x : Site ≃ Site := Equiv.subRight x
    exact ⟨e_x.summable_iff.mpr hsum, e_x.tsum_eq (fun z => truncPair β 0 z)⟩
  have hQ_rew : (criticalScale (R : ℝ))⁻¹ ^ 2 * (R : ℝ) ^ 3 * pureChi β = Q_β := by
    rw [hQ_β, hSR_scale]
  have hV_ub : V_box ≤ Q_β + ((1 + 1 / (L * (R : ℝ))) ^ 3 - 1) * M_Q := by
    have hbox_ub : ∑ x ∈ latticeBox 0 (K ^ 2 * R), ∑ y ∈ latticeBox 0 (K ^ 2 * R),
        f x * f y * truncPair β x y ≤
          ((latticeBox 0 (K ^ 2 * R)).card : ℝ) * pureChi β := by
      have h1 : ∀ x ∈ latticeBox 0 (K ^ 2 * R),
          ∑ y ∈ latticeBox 0 (K ^ 2 * R), f x * f y * truncPair β x y ≤ pureChi β := by
        intro x _
        calc ∑ y ∈ latticeBox 0 (K ^ 2 * R), f x * f y * truncPair β x y
            ≤ ∑ y ∈ latticeBox 0 (K ^ 2 * R), 1 * 1 * truncPair β x y := by
              refine Finset.sum_le_sum fun y _ => ?_
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul (hf01 x).2 (hf01 y).2 (hf01 y).1 zero_le_one) (hdec x y).1
          _ = ∑ y ∈ latticeBox 0 (K ^ 2 * R), truncPair β x y := by simp
          _ ≤ ∑' y : Site, truncPair β x y :=
              (htsum_shift x).1.sum_le_tsum (latticeBox 0 (K ^ 2 * R)) fun y _ => (hdec x y).1
          _ = pureChi β := (htsum_shift x).2
      calc ∑ x ∈ latticeBox 0 (K ^ 2 * R), ∑ y ∈ latticeBox 0 (K ^ 2 * R),
            f x * f y * truncPair β x y
          ≤ ∑ _x ∈ latticeBox 0 (K ^ 2 * R), pureChi β := Finset.sum_le_sum h1
        _ = ((latticeBox 0 (K ^ 2 * R)).card : ℝ) * pureChi β := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_out : ((latticeBox 0 (K ^ 2 * R)).card : ℝ) = (L * (R : ℝ) + 1) ^ 3 := by
      rw [card_latticeBox (Nat.zero_le _), Nat.sub_zero, hL]
      push_cast
      ring
    have hratio_card : (L ^ 3)⁻¹ * (L * (R : ℝ) + 1) ^ 3 =
        (R : ℝ) ^ 3 * (1 + 1 / (L * (R : ℝ))) ^ 3 := by
      have h1 : 1 + 1 / (L * (R : ℝ)) = (L * (R : ℝ) + 1) * (L⁻¹ * (R : ℝ)⁻¹) := by
        have hLR : (L * (R : ℝ)) * (L⁻¹ * (R : ℝ)⁻¹) = 1 := by
          calc (L * (R : ℝ)) * (L⁻¹ * (R : ℝ)⁻¹)
              = (L * L⁻¹) * ((R : ℝ) * (R : ℝ)⁻¹) := by ring
            _ = 1 * 1 := by rw [mul_inv_cancel₀ hL_pos.ne', mul_inv_cancel₀ hR_pos.ne']
            _ = 1 := one_mul 1
        rw [one_div, mul_inv]
        calc 1 + L⁻¹ * (R : ℝ)⁻¹
            = (L * (R : ℝ)) * (L⁻¹ * (R : ℝ)⁻¹) + L⁻¹ * (R : ℝ)⁻¹ := by rw [hLR]
          _ = (L * (R : ℝ) + 1) * (L⁻¹ * (R : ℝ)⁻¹) := by ring
      rw [h1, mul_pow, mul_pow, ← mul_assoc,
        show (R : ℝ) ^ 3 * (L * (R : ℝ) + 1) ^ 3 * (L⁻¹ ^ 3 * (R : ℝ)⁻¹ ^ 3) =
          (L⁻¹ ^ 3 * (L * (R : ℝ) + 1) ^ 3) * ((R : ℝ) * (R : ℝ)⁻¹) ^ 3 by ring,
        mul_inv_cancel₀ hR_pos.ne', one_pow, mul_one, inv_pow]
    have hV1 : V_box ≤ (1 + 1 / (L * (R : ℝ))) ^ 3 * Q_β := by
      rw [hV_box]
      calc (L ^ 3)⁻¹ * ((criticalScale (R : ℝ))⁻¹ ^ 2 *
            ∑ x ∈ latticeBox 0 (K ^ 2 * R), ∑ y ∈ latticeBox 0 (K ^ 2 * R),
              f x * f y * truncPair β x y)
          ≤ (L ^ 3)⁻¹ * ((criticalScale (R : ℝ))⁻¹ ^ 2 *
              (((latticeBox 0 (K ^ 2 * R)).card : ℝ) * pureChi β)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hbox_ub (sq_nonneg _))
              (inv_nonneg.mpr (pow_nonneg hL_pos.le 3))
        _ = ((L ^ 3)⁻¹ * ((latticeBox 0 (K ^ 2 * R)).card : ℝ)) *
              ((criticalScale (R : ℝ))⁻¹ ^ 2 * pureChi β) := by ring
        _ = (1 + 1 / (L * (R : ℝ))) ^ 3 *
              ((criticalScale (R : ℝ))⁻¹ ^ 2 * (R : ℝ) ^ 3 * pureChi β) := by
            rw [hcard_out, hratio_card]; ring
        _ = (1 + 1 / (L * (R : ℝ))) ^ 3 * Q_β := by rw [hQ_rew]
    have hLR_inv_nn : (0 : ℝ) ≤ 1 / (L * (R : ℝ)) :=
      div_nonneg zero_le_one (mul_nonneg hL_pos.le hR_pos.le)
    have h1plus_ge1 : (1 : ℝ) ≤ (1 + 1 / (L * (R : ℝ))) ^ 3 :=
      one_le_pow₀ (le_add_of_nonneg_right hLR_inv_nn)
    have hdiff_ub : ((1 + 1 / (L * (R : ℝ))) ^ 3 - 1) * Q_β ≤
        ((1 + 1 / (L * (R : ℝ))) ^ 3 - 1) * M_Q :=
      mul_le_mul_of_nonneg_left hQ_ub (sub_nonneg.mpr h1plus_ge1)
    calc V_box ≤ (1 + 1 / (L * (R : ℝ))) ^ 3 * Q_β := hV1
      _ = Q_β + ((1 + 1 / (L * (R : ℝ))) ^ 3 - 1) * Q_β := by ring
      _ ≤ Q_β + ((1 + 1 / (L * (R : ℝ))) ^ 3 - 1) * M_Q := add_le_add le_rfl hdiff_ub
  have hV_lb : Q_β - ((1 - (((K : ℝ) ^ 2 - 2 * (K : ℝ) - 2) / (K : ℝ) ^ 2) ^ 3) * M_Q +
      C_long * C_b ^ 2 * Real.exp (-(c / 2) * (K : ℝ))) ≤ V_box := by
    let B_in : Finset Site := latticeBox R ((K ^ 2 - 1) * R)
    let B_core : Finset Site := latticeBox ((K + 1) * R) ((K ^ 2 - (K + 1)) * R)
    have hK_ineq : 2 * (K + 1) < K ^ 2 := by nlinarith only [hK5]
    have hcore_le : (K + 1) * R ≤ (K ^ 2 - (K + 1)) * R :=
      Nat.mul_le_mul_right R (by omega)
    have hcore_sub_in : B_core ⊆ B_in :=
      latticeBox_subset (Nat.le_mul_of_pos_left R (by omega))
        (Nat.mul_le_mul_right R (by omega))
    have hin_sub_out : B_in ⊆ latticeBox 0 (K ^ 2 * R) :=
      latticeBox_subset (Nat.zero_le _) (Nat.mul_le_mul_right R (by omega))
    have hcore_sub_out : B_core ⊆ latticeBox 0 (K ^ 2 * R) := hcore_sub_in.trans hin_sub_out
    have hsep : ∀ x ∈ B_core, ∀ y : Site, y ∉ B_in → K * R ≤ supNorm (y - x) := by
      intro x hx y hy
      rw [mem_latticeBox_iff] at hx hy
      push Not at hy
      obtain ⟨i, hi⟩ := hy
      obtain ⟨hx_lo, hx_hi⟩ := hx i
      have hmul_lo : (((K + 1) * R : ℕ) : ℤ) - (R : ℤ) = ((K * R : ℕ) : ℤ) := by
        push_cast; ring
      have hmul_hi : (((K ^ 2 - 1) * R : ℕ) : ℤ) - (((K ^ 2 - (K + 1)) * R : ℕ) : ℤ) =
          ((K * R : ℕ) : ℤ) := by
        have h1 : 1 ≤ K ^ 2 := by omega
        have h2 : K + 1 ≤ K ^ 2 := by omega
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h1, Nat.cast_sub h2]
        push_cast; ring
      have hi_abs : ((K * R : ℕ) : ℤ) ≤ |y i - x i| := by
        by_cases hlow : (R : ℤ) ≤ y i
        · have hhi_y : (((K ^ 2 - 1) * R : ℕ) : ℤ) < y i := hi hlow
          have hdiff : ((K * R : ℕ) : ℤ) ≤ y i - x i := by
            linarith only [hhi_y, hx_hi, hmul_hi]
          exact hdiff.trans (le_abs_self _)
        · have hdiff : ((K * R : ℕ) : ℤ) ≤ -(y i - x i) := by
            linarith only [hlow, hx_lo, hmul_lo]
          exact hdiff.trans (neg_le_abs _)
      have hi_dist : K * R ≤ (y i - x i).natAbs := by
        have hcast_abs : ((K * R : ℕ) : ℤ) ≤ (((y i - x i).natAbs : ℕ) : ℤ) := by
          simpa only [Int.natCast_natAbs] using hi_abs
        exact Nat.cast_le.mp hcast_abs
      exact hi_dist.trans
        (Finset.le_sup (f := fun j : Fin 3 => ((y - x) j).natAbs) (Finset.mem_univ i))
    let Tail : ℝ := C_long * (R : ℝ) ^ 3 * criticalA R * Real.exp (-(c / 2) * (K : ℝ))
    have hsum_in_lb : ∀ x ∈ B_core,
        pureChi β - Tail ≤ ∑ y ∈ B_in, truncPair β x y := by
      intro x hx
      suffices hle : (∑' y : Site, truncPair β x y) ≤ (∑ y ∈ B_in, truncPair β x y) + Tail by
        rw [(htsum_shift x).2] at hle
        exact sub_le_iff_le_add.mpr hle
      refine Real.tsum_le_of_sum_le (fun y => (hdec x y).1) fun s => ?_
      rw [sum_inter_add_sum_sdiff_eq s B_in]
      have hs1 : ∑ y ∈ s ∩ B_in, truncPair β x y ≤ ∑ y ∈ B_in, truncPair β x y :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun y _ _ => (hdec x y).1
      have hs2 : ∑ y ∈ s \ B_in, truncPair β x y ≤ Tail := by
        let emb : Site ↪ Site := ⟨fun y => y - x, sub_left_injective⟩
        have hrew : ∑ y ∈ s \ B_in, truncPair β x y =
            ∑ z ∈ (s \ B_in).map emb, truncPair β 0 z := by
          rw [Finset.sum_map]
          refine Finset.sum_congr rfl fun y _ => ?_
          have h1 := (htrans 0 (y - x) x).2
          simpa [emb, zero_add, sub_add_cancel] using h1
        rw [hrew]
        have hKR_ge_R : R ≤ K * R := Nat.le_mul_of_pos_left R (by omega)
        have hlong := sum_truncPair_long_range_le hc hC hAR_pos hR1 hdec hKR_ge_R
          ((s \ B_in).map emb) fun z hz => by
            rcases Finset.mem_map.mp hz with ⟨y, hy, rfl⟩
            exact hsep x hx y (Finset.mem_sdiff.mp hy).2
        have hexp_eq : -(c * ((K * R : ℕ) : ℝ) / (2 * (R : ℝ))) = -(c / 2) * (K : ℝ) := by
          rw [Nat.cast_mul, show c * ((K : ℝ) * (R : ℝ)) = (c * (K : ℝ)) * (R : ℝ) by ring,
            mul_div_mul_right _ _ hR_pos.ne']
          ring
        rw [← hC_long, hexp_eq] at hlong
        exact hlong
      exact add_le_add hs1 hs2
    let α_K : ℝ := (((K : ℝ) ^ 2 - 2 * (K : ℝ) - 2) / (K : ℝ) ^ 2) ^ 3
    have hcard_core_lb : α_K * (L ^ 3 * (R : ℝ) ^ 3) ≤ (B_core.card : ℝ) := by
      rw [card_latticeBox hcore_le]
      have hside : (K ^ 2 - 2 * K - 2) * R ≤ (K ^ 2 - (K + 1)) * R - (K + 1) * R + 1 := by
        have h1 : (K ^ 2 - (K + 1)) * R - (K + 1) * R = (K ^ 2 - 2 * K - 2) * R := by
          rw [← Nat.sub_mul]
          congr 1; omega
        omega
      have hside_real : ((K : ℝ) ^ 2 - 2 * (K : ℝ) - 2) * (R : ℝ) ≤
          (((K ^ 2 - (K + 1)) * R - (K + 1) * R + 1 : ℕ) : ℝ) := by
        have hcast_le : (((K ^ 2 - 2 * K - 2) * R : ℕ) : ℝ) ≤
            (((K ^ 2 - (K + 1)) * R - (K + 1) * R + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hside
        have hsub_cast : (((K ^ 2 - 2 * K - 2) : ℕ) : ℝ) = (K : ℝ) ^ 2 - 2 * (K : ℝ) - 2 := by
          have h2k : 2 * K + 2 ≤ K ^ 2 := by nlinarith only [hK5]
          have heq_nat : K ^ 2 - 2 * K - 2 = K ^ 2 - (2 * K + 2) := by omega
          rw [heq_nat, Nat.cast_sub h2k]; push_cast; ring
        rw [Nat.cast_mul, hsub_cast] at hcast_le
        exact hcast_le
      have hlhs_eq : α_K * (L ^ 3 * (R : ℝ) ^ 3) =
          (((K : ℝ) ^ 2 - 2 * (K : ℝ) - 2) * (R : ℝ)) ^ 3 := by
        dsimp [α_K]
        have hK2_cancel : ((K : ℝ) ^ 2)⁻¹ * (K : ℝ) ^ 2 = 1 :=
          inv_mul_cancel₀ (pow_ne_zero 2 hK_pos.ne')
        rw [hL, div_eq_mul_inv]
        calc (((K : ℝ) ^ 2 - 2 * (K : ℝ) - 2) * ((K : ℝ) ^ 2)⁻¹) ^ 3 *
              (((K : ℝ) ^ 2) ^ 3 * (R : ℝ) ^ 3)
            = (((K : ℝ) ^ 2)⁻¹ * (K : ℝ) ^ 2) ^ 3 *
                (((K : ℝ) ^ 2 - 2 * (K : ℝ) - 2) * (R : ℝ)) ^ 3 := by ring
          _ = (((K : ℝ) ^ 2 - 2 * (K : ℝ) - 2) * (R : ℝ)) ^ 3 := by
              rw [hK2_cancel, one_pow, one_mul]
      have hK_poly_nn : 0 ≤ (K : ℝ) ^ 2 - 2 * (K : ℝ) - 2 := by nlinarith only [hK_real]
      rw [hlhs_eq]
      calc (((K : ℝ) ^ 2 - 2 * (K : ℝ) - 2) * (R : ℝ)) ^ 3
          ≤ ((((K ^ 2 - (K + 1)) * R - (K + 1) * R + 1 : ℕ) : ℝ)) ^ 3 :=
            pow_le_pow_left₀ (mul_nonneg hK_poly_nn hR_pos.le) hside_real 3
        _ = (((((K ^ 2 - (K + 1)) * R - (K + 1) * R + 1) ^ 3 : ℕ) : ℝ)) := by norm_cast
    have hcard_core_ub : (B_core.card : ℝ) ≤ L ^ 3 * (R : ℝ) ^ 3 := by
      rw [card_latticeBox hcore_le]
      have hside_ub : (K ^ 2 - (K + 1)) * R - (K + 1) * R + 1 ≤ K ^ 2 * R := by
        have hpos_KR : 1 ≤ (K + 1) * R := Nat.mul_pos (by omega) hR1
        have hle_KR : (K ^ 2 - (K + 1)) * R ≤ K ^ 2 * R :=
          Nat.mul_le_mul_right R (Nat.sub_le _ _)
        omega
      calc (((((K ^ 2 - (K + 1)) * R - (K + 1) * R + 1) ^ 3 : ℕ) : ℝ))
          ≤ (((K ^ 2 * R) ^ 3 : ℕ) : ℝ) :=
            Nat.cast_le.mpr (Nat.pow_le_pow_left hside_ub 3)
        _ = L ^ 3 * (R : ℝ) ^ 3 := by rw [hL]; push_cast; ring
    have hbox_lb : (B_core.card : ℝ) * pureChi β - (L ^ 3 * (R : ℝ) ^ 3) * Tail ≤
        ∑ x ∈ latticeBox 0 (K ^ 2 * R), ∑ y ∈ latticeBox 0 (K ^ 2 * R),
          f x * f y * truncPair β x y := by
      have h1 : ∑ x ∈ B_core, ∑ y ∈ B_in, truncPair β x y ≤
          ∑ x ∈ latticeBox 0 (K ^ 2 * R), ∑ y ∈ latticeBox 0 (K ^ 2 * R),
            f x * f y * truncPair β x y := by
        calc ∑ x ∈ B_core, ∑ y ∈ B_in, truncPair β x y
            = ∑ x ∈ B_core, ∑ y ∈ B_in, f x * f y * truncPair β x y :=
              Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => by
                rw [hf_in x (hcore_sub_in hx), hf_in y hy, one_mul, one_mul]
          _ ≤ ∑ x ∈ B_core, ∑ y ∈ latticeBox 0 (K ^ 2 * R), f x * f y * truncPair β x y :=
              Finset.sum_le_sum fun x _ =>
                Finset.sum_le_sum_of_subset_of_nonneg hin_sub_out fun y _ _ =>
                  mul_nonneg (mul_nonneg (hf01 x).1 (hf01 y).1) (hdec x y).1
          _ ≤ ∑ x ∈ latticeBox 0 (K ^ 2 * R), ∑ y ∈ latticeBox 0 (K ^ 2 * R),
                f x * f y * truncPair β x y :=
              Finset.sum_le_sum_of_subset_of_nonneg hcore_sub_out fun x _ _ =>
                Finset.sum_nonneg fun y _ =>
                  mul_nonneg (mul_nonneg (hf01 x).1 (hf01 y).1) (hdec x y).1
      have hTail_nn : 0 ≤ Tail :=
        mul_nonneg (mul_nonneg (mul_nonneg hC_long_pos.le (pow_nonneg hR_pos.le 3)) hAR_pos.le)
          (Real.exp_pos _).le
      have h2 : (B_core.card : ℝ) * (pureChi β - Tail) ≤
          ∑ x ∈ B_core, ∑ y ∈ B_in, truncPair β x y := by
        calc (B_core.card : ℝ) * (pureChi β - Tail)
            = ∑ _x ∈ B_core, (pureChi β - Tail) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ x ∈ B_core, ∑ y ∈ B_in, truncPair β x y := Finset.sum_le_sum hsum_in_lb
      have h3 : (B_core.card : ℝ) * Tail ≤ (L ^ 3 * (R : ℝ) ^ 3) * Tail :=
        mul_le_mul_of_nonneg_right hcard_core_ub hTail_nn
      calc (B_core.card : ℝ) * pureChi β - (L ^ 3 * (R : ℝ) ^ 3) * Tail
          ≤ (B_core.card : ℝ) * pureChi β - (B_core.card : ℝ) * Tail :=
            sub_le_sub_left h3 _
        _ = (B_core.card : ℝ) * (pureChi β - Tail) := (mul_sub _ _ _).symm
        _ ≤ ∑ x ∈ B_core, ∑ y ∈ B_in, truncPair β x y := h2
        _ ≤ ∑ x ∈ latticeBox 0 (K ^ 2 * R), ∑ y ∈ latticeBox 0 (K ^ 2 * R),
              f x * f y * truncPair β x y := h1
    have hTail_scaled : (criticalScale (R : ℝ))⁻¹ ^ 2 * (R : ℝ) ^ 3 * Tail ≤
        C_long * C_b ^ 2 * Real.exp (-(c / 2) * (K : ℝ)) := by
      have hrew_t : (criticalScale (R : ℝ))⁻¹ ^ 2 * (R : ℝ) ^ 3 * Tail =
          C_long * (spinNorm (R : ℝ) ^ 2 * criticalA R) * Real.exp (-(c / 2) * (K : ℝ)) := by
        dsimp [Tail]
        calc (criticalScale (R : ℝ))⁻¹ ^ 2 * (R : ℝ) ^ 3 *
              (C_long * (R : ℝ) ^ 3 * criticalA R * Real.exp (-(c / 2) * (K : ℝ)))
            = ((criticalScale (R : ℝ))⁻¹ ^ 2 * (R : ℝ) ^ 3) * (R : ℝ) ^ 3 *
                (C_long * criticalA R * Real.exp (-(c / 2) * (K : ℝ))) := by ring
          _ = C_long * (spinNorm (R : ℝ) ^ 2 * criticalA R) * Real.exp (-(c / 2) * (K : ℝ)) := by
              rw [hSR_scale, div_mul_cancel₀ _ (pow_ne_zero 3 hR_pos.ne')]
              ring
      rw [hrew_t]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hb_sq_ub hC_long_pos.le) (Real.exp_pos _).le
    have hV2 : α_K * Q_β - C_long * C_b ^ 2 * Real.exp (-(c / 2) * (K : ℝ)) ≤ V_box := by
      have hchi_nn : 0 ≤ pureChi β := tsum_nonneg fun z => (hdec 0 z).1
      have hL_SR_nn : 0 ≤ (L ^ 3)⁻¹ * (criticalScale (R : ℝ))⁻¹ ^ 2 :=
        mul_nonneg (inv_nonneg.mpr (pow_nonneg hL_pos.le 3)) (sq_nonneg _)
      have hmul1 : (L ^ 3)⁻¹ * (criticalScale (R : ℝ))⁻¹ ^ 2 *
            ((B_core.card : ℝ) * pureChi β - (L ^ 3 * (R : ℝ) ^ 3) * Tail) ≤ V_box := by
        calc (L ^ 3)⁻¹ * (criticalScale (R : ℝ))⁻¹ ^ 2 *
              ((B_core.card : ℝ) * pureChi β - (L ^ 3 * (R : ℝ) ^ 3) * Tail)
            ≤ (L ^ 3)⁻¹ * (criticalScale (R : ℝ))⁻¹ ^ 2 *
                ∑ x ∈ latticeBox 0 (K ^ 2 * R), ∑ y ∈ latticeBox 0 (K ^ 2 * R),
                  f x * f y * truncPair β x y :=
              mul_le_mul_of_nonneg_left hbox_lb hL_SR_nn
          _ = V_box := by rw [hV_box, mul_assoc]
      have hL3_cancel : (L ^ 3)⁻¹ * L ^ 3 = 1 := inv_mul_cancel₀ (pow_ne_zero 3 hL_pos.ne')
      have hfirst : α_K * Q_β ≤
          (L ^ 3)⁻¹ * (criticalScale (R : ℝ))⁻¹ ^ 2 * ((B_core.card : ℝ) * pureChi β) := by
        calc α_K * Q_β
            = α_K * ((criticalScale (R : ℝ))⁻¹ ^ 2 * (R : ℝ) ^ 3 * pureChi β) := by rw [hQ_rew]
          _ = ((L ^ 3)⁻¹ * L ^ 3) *
                (α_K * ((criticalScale (R : ℝ))⁻¹ ^ 2 * (R : ℝ) ^ 3 * pureChi β)) := by
              rw [hL3_cancel, one_mul]
          _ = (L ^ 3)⁻¹ * (criticalScale (R : ℝ))⁻¹ ^ 2 *
                ((α_K * (L ^ 3 * (R : ℝ) ^ 3)) * pureChi β) := by ring
          _ ≤ (L ^ 3)⁻¹ * (criticalScale (R : ℝ))⁻¹ ^ 2 * ((B_core.card : ℝ) * pureChi β) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hcard_core_lb hchi_nn) hL_SR_nn
      have hsecond :
          (L ^ 3)⁻¹ * (criticalScale (R : ℝ))⁻¹ ^ 2 * ((L ^ 3 * (R : ℝ) ^ 3) * Tail) =
          (criticalScale (R : ℝ))⁻¹ ^ 2 * (R : ℝ) ^ 3 * Tail := by
        calc (L ^ 3)⁻¹ * (criticalScale (R : ℝ))⁻¹ ^ 2 * ((L ^ 3 * (R : ℝ) ^ 3) * Tail)
            = ((L ^ 3)⁻¹ * L ^ 3) * ((criticalScale (R : ℝ))⁻¹ ^ 2 * (R : ℝ) ^ 3 * Tail) := by
              ring
          _ = (criticalScale (R : ℝ))⁻¹ ^ 2 * (R : ℝ) ^ 3 * Tail := by
              rw [hL3_cancel, one_mul]
      calc α_K * Q_β - C_long * C_b ^ 2 * Real.exp (-(c / 2) * (K : ℝ))
          ≤ (L ^ 3)⁻¹ * (criticalScale (R : ℝ))⁻¹ ^ 2 * ((B_core.card : ℝ) * pureChi β) -
              (L ^ 3)⁻¹ * (criticalScale (R : ℝ))⁻¹ ^ 2 * ((L ^ 3 * (R : ℝ) ^ 3) * Tail) :=
            sub_le_sub hfirst (hsecond.trans_le hTail_scaled)
        _ = (L ^ 3)⁻¹ * (criticalScale (R : ℝ))⁻¹ ^ 2 *
              ((B_core.card : ℝ) * pureChi β - (L ^ 3 * (R : ℝ) ^ 3) * Tail) :=
            (mul_sub _ _ _).symm
        _ ≤ V_box := hmul1
    have h1sub_α_nn : 0 ≤ 1 - α_K := by
      dsimp [α_K]
      have hK2_pos : 0 < (K : ℝ) ^ 2 := pow_pos hK_pos 2
      have hle1 : ((K : ℝ) ^ 2 - 2 * (K : ℝ) - 2) / (K : ℝ) ^ 2 ≤ 1 :=
        (div_le_one hK2_pos).mpr (by linarith only [hK_pos])
      have hpow_le1 : (((K : ℝ) ^ 2 - 2 * (K : ℝ) - 2) / (K : ℝ) ^ 2) ^ 3 ≤ 1 :=
        pow_le_one₀ (div_nonneg (by nlinarith only [hK_real]) hK2_pos.le) hle1
      exact sub_nonneg.mpr hpow_le1
    have hloss : (1 - α_K) * Q_β ≤ (1 - α_K) * M_Q :=
      mul_le_mul_of_nonneg_left hQ_ub h1sub_α_nn
    calc Q_β - ((1 - α_K) * M_Q + C_long * C_b ^ 2 * Real.exp (-(c / 2) * (K : ℝ)))
        = (α_K * Q_β - C_long * C_b ^ 2 * Real.exp (-(c / 2) * (K : ℝ))) +
            ((1 - α_K) * Q_β - (1 - α_K) * M_Q) := by ring
      _ ≤ V_box + 0 := add_le_add hV2 (sub_nonpos.mpr hloss)
      _ = V_box := add_zero V_box
  exact ⟨hV_ub, hV_lb⟩

/-- Convergence of the rescaled susceptibility `Q(β) = spinNorm R ^ 2 / R ^ 3 * pureChi β`
proved by sandwiching `Q(β)` against the rescaled variances of `cubeBumpSchwartz (K²) 1`
and invoking `IsOrderedScalingLimit.moments` for `k = 1, 2`. -/
private theorem cor_3_3_chi_tendsto {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ)
    (X : ProbabilityMeasure TemperedField) {M c C c_Q M_Q C_b : ℝ}
    (hc : 0 < c) (hC : 0 < C) (hc_Q : 0 < c_Q)
    (hlim : IsOrderedScalingLimit X M)
    (hR_atTop : Tendsto (fun β : ℝ => (lengthScale β : ℝ)) (𝓝[>] criticalCoupling) atTop)
    (hb_sq_ub : ∀ r : ℕ, 1 ≤ r → spinNorm (r : ℝ) ^ 2 * criticalA r ≤ C_b ^ 2)
    (hsum_ev : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, Summable fun z : Site => truncPair β 0 z)
    (hQ_bounds : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
      c_Q ≤ spinNorm (lengthScale β : ℝ) ^ 2 / (lengthScale β : ℝ) ^ 3 * pureChi β ∧
      spinNorm (lengthScale β : ℝ) ^ 2 / (lengthScale β : ℝ) ^ 3 * pureChi β ≤ M_Q)
    (hdecay : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, ∀ x y : Site,
      0 ≤ truncPair β x y ∧
      (supDist x y ≤ lengthScale β →
        truncPair β x y ≤ C * criticalA (max (supDist x y) 1)) ∧
      (lengthScale β ≤ supDist x y →
        truncPair β x y ≤
          C * criticalA (lengthScale β) *
            Real.exp (-(c * (supDist x y : ℝ) / (lengthScale β : ℝ))))) :
    ∃ chiHat : ℝ, 0 < chiHat ∧
      Tendsto (fun β : ℝ =>
        spinNorm (lengthScale β : ℝ) ^ 2 / (lengthScale β : ℝ) ^ 3 * pureChi β)
      (𝓝[>] criticalCoupling) (𝓝 chiHat) := by
  let Q : ℝ → ℝ := fun β =>
    spinNorm (lengthScale β : ℝ) ^ 2 / (lengthScale β : ℝ) ^ 3 * pureChi β
  let C_long : ℝ := 416 * C * Real.exp (c / 2) / c ^ 3
  have hR_nat_atTop : Tendsto lengthScale (𝓝[>] criticalCoupling) atTop := by
    rw [Filter.tendsto_atTop]
    intro N
    filter_upwards [hR_atTop.eventually (eventually_ge_atTop (N : ℝ))] with β hβ
    exact Nat.cast_le.mp hβ
  have hQ_conv : ∃ chiHat : ℝ, Tendsto Q (𝓝[>] criticalCoupling) (𝓝 chiHat) := by
    refine exists_tendsto_of_forall_eventually_close Q fun ε hε => ?_
    have hα_lim : Tendsto
        (fun K : ℕ => (1 - (((K : ℝ) ^ 2 - 2 * (K : ℝ) - 2) / (K : ℝ) ^ 2) ^ 3) * M_Q +
          C_long * C_b ^ 2 * Real.exp (-(c / 2) * (K : ℝ)))
        atTop (𝓝 (0 : ℝ)) := by
      have hrat1 : Tendsto (fun K : ℕ => ((K : ℝ) ^ 2 - 2 * (K : ℝ) - 2) / (K : ℝ) ^ 2)
          atTop (𝓝 (1 : ℝ)) := by
        have hinv1 : Tendsto (fun K : ℕ => 2 / (K : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        have hinv0 : Tendsto (fun K : ℕ => 1 / (K : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        have hinv2 : Tendsto (fun K : ℕ => 2 / (K : ℝ) ^ 2) atTop (𝓝 0) := by
          have hm := hinv1.mul hinv0
          rw [mul_zero] at hm
          exact hm.congr fun K => by ring
        have hsub : Tendsto (fun K : ℕ => (1 : ℝ) - 2 / (K : ℝ) - 2 / (K : ℝ) ^ 2)
            atTop (𝓝 (1 - 0 - 0)) :=
          ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv1).sub hinv2
        simp only [sub_zero] at hsub
        refine hsub.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with K hK
        have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
        field_simp [hK_pos.ne']
      have hexp0 : Tendsto (fun K : ℕ => Real.exp (-(c / 2) * (K : ℝ))) atTop (𝓝 0) := by
        have hlin : Tendsto (fun K : ℕ => (c / 2) * (K : ℝ)) atTop atTop :=
          Filter.Tendsto.const_mul_atTop (half_pos hc) tendsto_natCast_atTop_atTop
        have hcomp := Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin
        exact hcomp.congr fun K => by dsimp; ring_nf
      simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub (hrat1.pow 3)).mul_const M_Q).add
        (hexp0.const_mul (C_long * C_b ^ 2))
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
      (hα_lim.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 6)))
    let K : ℕ := max K₀ 5
    have hK5 : 5 ≤ K := le_max_right _ _
    have hK_err : (1 - (((K : ℝ) ^ 2 - 2 * (K : ℝ) - 2) / (K : ℝ) ^ 2) ^ 3) * M_Q +
        C_long * C_b ^ 2 * Real.exp (-(c / 2) * (K : ℝ)) < ε / 6 :=
      hK₀ K (le_max_left _ _)
    let L : ℝ := ((K ^ 2 : ℕ) : ℝ)
    have h2L : (2 : ℝ) * 1 < L := by
      dsimp [L]
      have : 25 ≤ K ^ 2 := by nlinarith [hK5]
      exact_mod_cast (by omega : 2 < K ^ 2)
    let φ : 𝓢(Space, ℝ) := cubeBumpSchwartz L 1 zero_lt_one h2L
    let v_K : ℝ := (L ^ 3)⁻¹ *
      ((∫ T : TemperedField, (T φ) ^ 2 ∂(X : Measure TemperedField)) -
       (∫ T : TemperedField, T φ ∂(X : Measure TemperedField)) ^ 2)
    have hvar_lim : Tendsto
        (fun β : ℝ => (L ^ 3)⁻¹ *
          ((∫ T : TemperedField, (T φ) ^ 2 ∂(orderedLaw β : Measure TemperedField)) -
           (∫ T : TemperedField, T φ ∂(orderedLaw β : Measure TemperedField)) ^ 2))
        (𝓝[>] criticalCoupling) (𝓝 v_K) := by
      have hm1 := (hlim.moments 1 (fun _ => φ)).2.2
      have hm2 := (hlim.moments 2 (fun _ => φ)).2.2
      have hp1 : ∀ ρ : Measure TemperedField,
          (∫ T : TemperedField, ∏ _i : Fin 1, T φ ∂ρ) = ∫ T : TemperedField, T φ ∂ρ :=
        fun _ => by simp
      have hp2 : ∀ ρ : Measure TemperedField,
          (∫ T : TemperedField, ∏ _i : Fin 2, T φ ∂ρ) = ∫ T : TemperedField, (T φ) ^ 2 ∂ρ :=
        fun _ => integral_congr_ae (Eventually.of_forall fun T => by
          dsimp only; rw [Fin.prod_univ_two, sq])
      simp only [hp1] at hm1
      simp only [hp2] at hm2
      exact (hm2.sub (hm1.pow 2)).const_mul (L ^ 3)⁻¹
    have hout_err : Tendsto
        (fun β : ℝ => (((1 + 1 / (L * (lengthScale β : ℝ))) ^ 3 - 1) * M_Q))
        (𝓝[>] criticalCoupling) (𝓝 (0 : ℝ)) := by
      have hL_pos : 0 < L := by linarith
      have hLR : Tendsto (fun β : ℝ => L * (lengthScale β : ℝ)) (𝓝[>] criticalCoupling) atTop :=
        Filter.Tendsto.const_mul_atTop hL_pos hR_atTop
      have hinv : Tendsto (fun β : ℝ => 1 / (L * (lengthScale β : ℝ)))
          (𝓝[>] criticalCoupling) (𝓝 0) :=
        tendsto_const_nhds.div_atTop hLR
      simpa using ((((tendsto_const_nhds (x := (1 : ℝ))).add hinv).pow 3).sub
        (tendsto_const_nhds (x := (1 : ℝ)))).mul_const M_Q
    refine ⟨v_K, ?_⟩
    filter_upwards [hR_nat_atTop.eventually (eventually_ge_atTop 1),
      hQ_bounds, hsum_ev, hdecay,
      h.upstream.plus_trans_inv, h.upstream.plus_state_trans_inv,
      Metric.tendsto_nhds.mp hvar_lim (ε / 6) (by positivity),
      hout_err.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 6))] with
      β hR1 hQb hsum hdec htrans hstate_trans hvar_close hout_lt
    have hR1_real : (1 : ℝ) ≤ (lengthScale β : ℝ) := by exact_mod_cast hR1
    obtain ⟨hφ_out, hφ_01, hφ_in⟩ :=
      cubeBumpSchwartz_latticeBox_props hK5 hR1 h2L
    have hvar_eq := orderedLaw_var_eq_box_sum hR1_real hstate_trans φ
      (latticeBox 0 (K ^ 2 * lengthScale β)) hφ_out
    let V_β : ℝ := (L ^ 3)⁻¹ *
      ((∫ T : TemperedField, (T φ) ^ 2 ∂(orderedLaw β : Measure TemperedField)) -
       (∫ T : TemperedField, T φ ∂(orderedLaw β : Measure TemperedField)) ^ 2)
    have hV_β_eq : V_β = (L ^ 3)⁻¹ * ((criticalScale (lengthScale β : ℝ))⁻¹ ^ 2 *
        ∑ x ∈ latticeBox 0 (K ^ 2 * lengthScale β),
          ∑ y ∈ latticeBox 0 (K ^ 2 * lengthScale β),
            φ (scaled (lengthScale β : ℝ) x) *
              φ (scaled (lengthScale β : ℝ) y) * truncPair β x y) := by
      dsimp [V_β]
      rw [hvar_eq]
    have hL_eq : L = (K : ℝ) ^ 2 := by dsimp [L]; push_cast; rfl
    obtain ⟨hV_ub, hV_lb⟩ :=
      cor_3_3_box_var_sandwich (f := fun z => φ (scaled (lengthScale β : ℝ) z))
        hc hC hK5 hR1 hL_eq (rfl : C_long = _)
        (h.critical.criticalA_pos (lengthScale β))
        (hb_sq_ub (lengthScale β) hR1)
        hsum (rfl : Q β = _) hQb.2 htrans hdec hφ_01 hφ_in hV_β_eq
    have hvc : |V_β - v_K| < ε / 6 := by
      simpa [Real.dist_eq, V_β] using hvar_close
    have hvc' := abs_lt.mp hvc
    have hout_lt' : ((1 + 1 / (L * (lengthScale β : ℝ))) ^ 3 - 1) * M_Q < ε / 6 := hout_lt
    rw [abs_lt]
    refine ⟨?_, ?_⟩
    · linarith only [hvc'.1, hV_ub, hout_lt', hε]
    · linarith only [hvc'.2, hV_lb, hK_err, hε]
  obtain ⟨chiHat, hchi_lim⟩ := hQ_conv
  have hchiHat_pos : 0 < chiHat :=
    lt_of_lt_of_le hc_Q (ge_of_tendsto hchi_lim (hQ_bounds.mono fun _ h => h.1))
  exact ⟨chiHat, hchiHat_pos, hchi_lim⟩

/-! ### 7. Theorem 3 (`cor_3_3_susceptibility_and_corr_length`) -/

/-- **Theorem 3 (`cor_3_3_susceptibility_and_corr_length`)**:
Given the conclusions of Theorem 3.1 (`IsOrderedScalingLimit X M`, `spontMag β * spinNorm R → M`,
and the piecewise covariance decay eq. `(3.1)`), proves the full statement of
**Corollary 3.3 (`pure:numbers`)** of version 3. -/
theorem cor_3_3_susceptibility_and_corr_length {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ)
    (X : ProbabilityMeasure TemperedField) {M c C : ℝ}
    (hc : 0 < c) (hC : 0 < C)
    (hlim : IsOrderedScalingLimit X M)
    (hmag : Tendsto (fun β : ℝ => spontMag β * spinNorm (lengthScale β : ℝ))
      (𝓝[>] criticalCoupling) (𝓝 M))
    (hdecay : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, ∀ x y : Site,
      0 ≤ truncPair β x y ∧
      (supDist x y ≤ lengthScale β →
        truncPair β x y ≤ C * criticalA (max (supDist x y) 1)) ∧
      (lengthScale β ≤ supDist x y →
        truncPair β x y ≤
          C * criticalA (lengthScale β) *
            Real.exp (-(c * (supDist x y : ℝ) / (lengthScale β : ℝ))))) :
    ∃ chiHat c' C' : ℝ, 0 < chiHat ∧ 0 < c' ∧ 0 < C' ∧
      (∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, Summable fun x : Site => truncPair β 0 x) ∧
      Tendsto (fun β : ℝ =>
          spinNorm (lengthScale β : ℝ) ^ 2 / (lengthScale β : ℝ) ^ 3 * pureChi β)
        (𝓝[>] criticalCoupling) (𝓝 chiHat) ∧
      (∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        Tendsto (fun k : ℕ => -Real.log (truncPair β 0 (axisPoint k)) / (k : ℝ))
          atTop (𝓝 (pureCorrLengthInv β)) ∧
        0 < pureCorrLengthInv β ∧
        c' * (lengthScale β : ℝ) ≤ 1 / pureCorrLengthInv β ∧
        1 / pureCorrLengthInv β ≤ C' * (lengthScale β : ℝ)) ∧
      IsRegularlyVaryingAtZero (fun t : ℝ => pureChi (criticalCoupling + t))
        (-(3 - 2 * Δ) / (3 - E)) := by
  have hM_pos : 0 < M := hlim.mean_pos
  obtain ⟨hR_atTop, _, hR_rv, hspin_rv⟩ := lengthScale_spec_and_asymptotics h
  have hR_nat_atTop : Tendsto lengthScale (𝓝[>] criticalCoupling) atTop := by
    rw [Filter.tendsto_atTop]
    intro N
    filter_upwards [hR_atTop.eventually (eventually_ge_atTop (N : ℝ))] with β hβ
    exact Nat.cast_le.mp hβ
  let pMinus : ℝ := (1 + 2 * Δ) / 2
  let pPlus : ℝ := (2 * Δ + 3 / 2) / 2
  have hpM1 : 1 < pMinus := by dsimp [pMinus]; linarith [h.critical.delta_gt]
  have hpM2 : pMinus < 2 * Δ := by dsimp [pMinus]; linarith [h.critical.delta_gt]
  have hpP1 : 2 * Δ < pPlus := by dsimp [pPlus]; linarith [h.critical.delta_lt]
  have hpP2 : pPlus < 3 / 2 := by dsimp [pPlus]; linarith [h.critical.delta_lt]
  have hpP_le2 : pPlus ≤ 2 := by linarith
  obtain ⟨c_A, C_A, hc_A, hC_A, _, hA_ratio⟩ :=
    h.critical.critical_pair_bounds pMinus pPlus hpM1 hpM2 hpP1 hpP2
  obtain ⟨c_b, C_b, hc_b, _, hb_asymp⟩ := h.critical.spinNorm_asymp
  obtain ⟨c_G, _, hc_G, _, hpair_crit⟩ := h.upstream.pair_near_critical
  -- Step A: Summability and uniform upper bound `pureChi β ≤ C_sum * R³ * A_R`.
  let C_long : ℝ := 416 * C * Real.exp (c / 2) / c ^ 3
  let C_sum : ℝ := 27 * C * C_A + C_long
  have hC_sum_pos : 0 < C_sum := by dsimp [C_sum, C_long]; positivity
  have hsum_and_ub : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
      (Summable fun z : Site => truncPair β 0 z) ∧
      pureChi β ≤ C_sum * (lengthScale β : ℝ) ^ 3 * criticalA (lengthScale β) := by
    filter_upwards [hR_nat_atTop.eventually (eventually_ge_atTop 1), hdecay] with β hR1 hdec
    set R : ℕ := lengthScale β
    have hAR_pos : 0 < criticalA R := h.critical.criticalA_pos R
    have hfin : ∀ s : Finset Site,
        ∑ z ∈ s, truncPair β 0 z ≤ C_sum * (R : ℝ) ^ 3 * criticalA R := by
      intro s
      rw [sum_inter_add_sum_sdiff_eq s (cube R)]
      have h1 : ∑ z ∈ s ∩ cube R, truncPair β 0 z ≤
          (27 * C * C_A) * (R : ℝ) ^ 3 * criticalA R :=
        (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
          fun z _ _ => (hdec 0 z).1).trans
          (sum_truncPair_cube_le hC hC_A hpP_le2 hAR_pos hR1
            (fun r r' hr1 hr2 => (hA_ratio r r' hr1 hr2).2)
            (fun z hz => (hdec 0 z).2.1 hz))
      have h2 : ∑ z ∈ s \ cube R, truncPair β 0 z ≤
          C_long * (R : ℝ) ^ 3 * criticalA R := by
        have hlong := sum_truncPair_long_range_le hc hC hAR_pos hR1 hdec le_rfl (s \ cube R)
          fun z hz => by
            have hnot : z ∉ cube R := (Finset.mem_sdiff.mp hz).2
            rw [mem_cube_iff_supNorm_le] at hnot
            omega
        have hexp_le1 : Real.exp (-(c * (R : ℝ) / (2 * (R : ℝ)))) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by
            have : 0 ≤ c * (R : ℝ) / (2 * (R : ℝ)) := by positivity
            linarith)
        calc ∑ z ∈ s \ cube R, truncPair β 0 z
            ≤ C_long * (R : ℝ) ^ 3 * criticalA R *
                Real.exp (-(c * (R : ℝ) / (2 * (R : ℝ)))) := hlong
          _ ≤ C_long * (R : ℝ) ^ 3 * criticalA R * 1 :=
              mul_le_mul_of_nonneg_left hexp_le1 (by dsimp [C_long]; positivity)
          _ = C_long * (R : ℝ) ^ 3 * criticalA R := mul_one _
      dsimp [C_sum]
      linarith
    exact ⟨summable_of_sum_le (fun z => (hdec 0 z).1) hfin,
      Real.tsum_le_of_sum_le (fun z => (hdec 0 z).1) hfin⟩
  -- Step B: Short-range positivity lower bound and uniform bounds `c_Q ≤ Q(β) ≤ M_Q`.
  let C_m : ℝ := (2 * M / c_b) ^ 2
  have hC_m_pos : 0 < C_m := by dsimp [C_m]; positivity
  let K_req : ℝ := max 2 ((2 * C_m / (c_G * c_A)) ^ (1 / pMinus))
  have hK_req_ge2 : 2 ≤ K_req := le_max_left _ _
  have hK_req_pos : 0 < K_req := lt_of_lt_of_le zero_lt_two hK_req_ge2
  let ε₀ : ℝ := K_req⁻¹
  have hε₀_pos : 0 < ε₀ := inv_pos.mpr hK_req_pos
  have hε₀_le_half : ε₀ ≤ 1 / 2 := by
    dsimp [ε₀]; rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_left zero_le_one zero_lt_two hK_req_ge2
  have hε₀_pow : 2 * C_m ≤ c_G * c_A * (ε₀⁻¹) ^ pMinus := by
    have h1 : (2 * C_m / (c_G * c_A)) ^ (1 / pMinus) ≤ ε₀⁻¹ := by
      dsimp [ε₀]; rw [inv_inv]; exact le_max_right _ _
    have hpM_pos : 0 < pMinus := lt_trans zero_lt_one hpM1
    have h2 := Real.rpow_le_rpow (by positivity) h1 hpM_pos.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hpM_pos.ne', Real.rpow_one] at h2
    have h3 := (div_le_iff₀' (mul_pos hc_G hc_A)).mp h2
    linarith
  have hshort_lb : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
      ∀ x : Site, x ≠ 0 → (supNorm x : ℝ) ≤ ε₀ * (lengthScale β : ℝ) →
        C_m * criticalA (lengthScale β) ≤ truncPair β 0 x := by
    filter_upwards [self_mem_nhdsWithin, hR_nat_atTop.eventually (eventually_ge_atTop 2),
      hpair_crit, hmag.eventually (Iio_mem_nhds (by linarith : M < 2 * M))] with
      β hβ hR2 hp_crit hmag_lt x hx0 hx_le
    set R : ℕ := lengthScale β
    have hR1 : 1 ≤ R := by omega
    have hAR_pos : 0 < criticalA R := h.critical.criticalA_pos R
    have hr1 : 1 ≤ supNorm x := by
      by_contra h0
      apply hx0
      funext i
      have hi : (x i).natAbs ≤ supNorm x :=
        Finset.le_sup (f := fun j : Fin 3 => (x j).natAbs) (Finset.mem_univ i)
      have hzero : (x i).natAbs = 0 := by omega
      simpa using Int.natAbs_eq_zero.mp hzero
    have hr_le_R : supNorm x ≤ R := by
      have hR_nn : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
      have : (supNorm x : ℝ) ≤ 1 * (R : ℝ) :=
        hx_le.trans (mul_le_mul_of_nonneg_right (by linarith) hR_nn)
      rw [one_mul] at this
      exact Nat.cast_le.mp this
    have hm_sq : spontMag β ^ 2 ≤ C_m * criticalA R := by
      have hm_nn : 0 ≤ spontMag β := h.upstream.mag_nonneg β hβ
      have hb_lb := (hb_asymp R hR1).1
      have hm_le : spontMag β ≤ (2 * M / c_b) * (criticalA R) ^ (1 / 2 : ℝ) := by
        have h1 : spontMag β * (c_b * (criticalA R) ^ (-(1 / 2 : ℝ))) ≤ 2 * M :=
          (mul_le_mul_of_nonneg_left hb_lb hm_nn).trans (le_of_lt hmag_lt)
        have h2 : spontMag β * c_b ≤ 2 * M * (criticalA R) ^ (1 / 2 : ℝ) := by
          have hmul := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hAR_pos.le (1 / 2 : ℝ))
          have hcancel : (criticalA R) ^ (-(1 / 2 : ℝ)) * (criticalA R) ^ (1 / 2 : ℝ) = 1 := by
            rw [← Real.rpow_add hAR_pos]; norm_num
          calc spontMag β * c_b
              = spontMag β * c_b *
                  ((criticalA R) ^ (-(1 / 2 : ℝ)) * (criticalA R) ^ (1 / 2 : ℝ)) := by
                rw [hcancel, mul_one]
            _ = (spontMag β * (c_b * (criticalA R) ^ (-(1 / 2 : ℝ)))) *
                  (criticalA R) ^ (1 / 2 : ℝ) := by ring
            _ ≤ 2 * M * (criticalA R) ^ (1 / 2 : ℝ) := hmul
        have h3 := (le_div_iff₀ hc_b).mpr h2
        linarith [show 2 * M * (criticalA R) ^ (1 / 2 : ℝ) / c_b =
          (2 * M / c_b) * (criticalA R) ^ (1 / 2 : ℝ) by ring]
      calc spontMag β ^ 2
          ≤ ((2 * M / c_b) * (criticalA R) ^ (1 / 2 : ℝ)) ^ 2 :=
            pow_le_pow_left₀ hm_nn hm_le 2
        _ = C_m * ((criticalA R) ^ (1 / 2 : ℝ)) ^ 2 := by dsimp [C_m]; ring
        _ = C_m * criticalA R := by
            rw [← Real.rpow_natCast ((criticalA R) ^ _), ← Real.rpow_mul hAR_pos.le]
            norm_num
    have hG_lb : 2 * C_m * criticalA R ≤ plusPair β 0 x := by
      have hp1 := (hp_crit x hx0).1
      have hAr := (hA_ratio (supNorm x) R hr1 hr_le_R).1
      have hr_pos : (0 : ℝ) < (supNorm x : ℝ) := by
        exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hr1)
      have hrat_ge : ε₀⁻¹ ≤ (R : ℝ) / (supNorm x : ℝ) := by
        rw [inv_eq_one_div, div_le_div_iff₀ hε₀_pos hr_pos, one_mul]
        linarith [hx_le]
      have hpow_ge : (ε₀⁻¹) ^ pMinus ≤ ((R : ℝ) / (supNorm x : ℝ)) ^ pMinus :=
        Real.rpow_le_rpow (by positivity) hrat_ge (by linarith)
      have hAx_ge : c_A * (ε₀⁻¹) ^ pMinus * criticalA R ≤ criticalA (supNorm x) := by
        have h1 : c_A * (ε₀⁻¹) ^ pMinus ≤ criticalA (supNorm x) / criticalA R :=
          (mul_le_mul_of_nonneg_left hpow_ge hc_A.le).trans hAr
        exact (le_div_iff₀ hAR_pos).mp h1
      calc 2 * C_m * criticalA R
          ≤ (c_G * c_A * (ε₀⁻¹) ^ pMinus) * criticalA R :=
            mul_le_mul_of_nonneg_right hε₀_pow hAR_pos.le
        _ = c_G * (c_A * (ε₀⁻¹) ^ pMinus * criticalA R) := by ring
        _ ≤ c_G * criticalA (supNorm x) := mul_le_mul_of_nonneg_left hAx_ge hc_G.le
        _ ≤ plusPair β 0 x := hp1
    unfold truncPair
    linarith
  let c_Q : ℝ := c_b ^ 2 * C_m * (ε₀ / 2) ^ 3
  let M_Q : ℝ := C_b ^ 2 * C_sum
  have hc_Q_pos : 0 < c_Q := by dsimp [c_Q]; positivity
  have hb_sq_mul_A : ∀ r : ℕ, 1 ≤ r →
      c_b ^ 2 ≤ spinNorm (r : ℝ) ^ 2 * criticalA r ∧
      spinNorm (r : ℝ) ^ 2 * criticalA r ≤ C_b ^ 2 := by
    intro r hr
    have hAr : 0 < criticalA r := h.critical.criticalA_pos r
    obtain ⟨h1, h2⟩ := hb_asymp r hr
    have hpow_cancel : ((criticalA r) ^ (-(1 / 2 : ℝ))) ^ 2 * criticalA r = 1 := by
      rw [← Real.rpow_natCast ((criticalA r) ^ _), ← Real.rpow_mul hAr.le]
      conv_lhs => rhs; rw [← Real.rpow_one (criticalA r)]
      rw [← Real.rpow_add hAr]
      norm_num
    refine ⟨?_, ?_⟩
    · calc c_b ^ 2 = c_b ^ 2 * (((criticalA r) ^ (-(1 / 2 : ℝ))) ^ 2 * criticalA r) := by
            rw [hpow_cancel, mul_one]
        _ = (c_b * (criticalA r) ^ (-(1 / 2 : ℝ))) ^ 2 * criticalA r := by ring
        _ ≤ spinNorm (r : ℝ) ^ 2 * criticalA r :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h1 2) hAr.le
    · calc spinNorm (r : ℝ) ^ 2 * criticalA r
          ≤ (C_b * (criticalA r) ^ (-(1 / 2 : ℝ))) ^ 2 * criticalA r :=
            mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (h.critical.spinNorm_pos _ (by exact_mod_cast hr)).le h2 2) hAr.le
        _ = C_b ^ 2 * (((criticalA r) ^ (-(1 / 2 : ℝ))) ^ 2 * criticalA r) := by ring
        _ = C_b ^ 2 := by rw [hpow_cancel, mul_one]
  have hQ_bounds : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
      c_Q ≤ spinNorm (lengthScale β : ℝ) ^ 2 / (lengthScale β : ℝ) ^ 3 * pureChi β ∧
      spinNorm (lengthScale β : ℝ) ^ 2 / (lengthScale β : ℝ) ^ 3 * pureChi β ≤ M_Q := by
    filter_upwards [hR_atTop.eventually (eventually_ge_atTop (max 2 (2 / ε₀))),
      hsum_and_ub, hshort_lb, hdecay] with β hR_big hsum hlb hdec
    set R : ℕ := lengthScale β
    have hR1 : 1 ≤ R := by
      have : (2 : ℝ) ≤ (R : ℝ) := (le_max_left _ _).trans hR_big
      have h2 : 2 ≤ R := Nat.cast_le.mp this
      omega
    have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hR1)
    obtain ⟨hbA_lo, hbA_hi⟩ := hb_sq_mul_A R hR1
    refine ⟨?_, ?_⟩
    · let k : ℕ := ⌊ε₀ * (R : ℝ)⌋₊
      have h2_le_εR : 2 ≤ ε₀ * (R : ℝ) :=
        (div_le_iff₀' hε₀_pos).mp ((le_max_right _ _).trans hR_big)
      have hk1 : 1 ≤ k := Nat.le_floor (by push_cast; linarith)
      have hk_real_lb : (ε₀ / 2) * (R : ℝ) ≤ (k : ℝ) := by
        have hlt := Nat.lt_floor_add_one (ε₀ * (R : ℝ))
        linarith
      have hcard_ge : ((ε₀ / 2) ^ 3 * (R : ℝ) ^ 3) ≤ ((cube k \ {0}).card : ℝ) := by
        have h0_mem : (0 : Site) ∈ cube k := by
          rw [mem_cube_iff_supNorm_le]; simp [supNorm]
        rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr h0_mem),
          card_cube_eq k, Finset.card_singleton]
        have hk3_le : k ^ 3 ≤ (2 * k + 1) ^ 3 - 1 := by
          have : k ^ 3 + 1 ≤ (2 * k + 1) ^ 3 := by
            nlinarith [Nat.pow_le_pow_left hk1 2]
          omega
        calc (ε₀ / 2) ^ 3 * (R : ℝ) ^ 3
            = ((ε₀ / 2) * (R : ℝ)) ^ 3 := (mul_pow _ _ 3).symm
          _ ≤ (k : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hk_real_lb 3
          _ = ((k ^ 3 : ℕ) : ℝ) := by norm_cast
          _ ≤ (((2 * k + 1) ^ 3 - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hk3_le
      have hAR_pos : 0 < criticalA R := h.critical.criticalA_pos R
      have hsum_lb : ((ε₀ / 2) ^ 3 * (R : ℝ) ^ 3) * (C_m * criticalA R) ≤ pureChi β := by
        calc ((ε₀ / 2) ^ 3 * (R : ℝ) ^ 3) * (C_m * criticalA R)
            ≤ ((cube k \ {0}).card : ℝ) * (C_m * criticalA R) :=
              mul_le_mul_of_nonneg_right hcard_ge (by positivity)
          _ = ∑ _x ∈ cube k \ {0}, C_m * criticalA R := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ x ∈ cube k \ {0}, truncPair β 0 x := by
              refine Finset.sum_le_sum fun x hx => ?_
              have hx_ne : x ≠ 0 := by simpa using (Finset.mem_sdiff.mp hx).2
              have hx_norm : supNorm x ≤ k :=
                (mem_cube_iff_supNorm_le x k).mp (Finset.mem_sdiff.mp hx).1
              exact hlb x hx_ne ((Nat.cast_le.mpr hx_norm).trans (Nat.floor_le (by positivity)))
          _ ≤ pureChi β := hsum.1.sum_le_tsum (cube k \ {0}) fun x _ => (hdec 0 x).1
      dsimp [c_Q]
      calc c_b ^ 2 * C_m * (ε₀ / 2) ^ 3
          ≤ (spinNorm (R : ℝ) ^ 2 * criticalA R) * C_m * (ε₀ / 2) ^ 3 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbA_lo hC_m_pos.le) (by positivity)
        _ = spinNorm (R : ℝ) ^ 2 / (R : ℝ) ^ 3 *
              (((ε₀ / 2) ^ 3 * (R : ℝ) ^ 3) * (C_m * criticalA R)) := by
            field_simp [hR_pos.ne']
        _ ≤ spinNorm (R : ℝ) ^ 2 / (R : ℝ) ^ 3 * pureChi β :=
            mul_le_mul_of_nonneg_left hsum_lb (by positivity)
    · dsimp [M_Q]
      calc spinNorm (R : ℝ) ^ 2 / (R : ℝ) ^ 3 * pureChi β
          ≤ spinNorm (R : ℝ) ^ 2 / (R : ℝ) ^ 3 * (C_sum * (R : ℝ) ^ 3 * criticalA R) :=
            mul_le_mul_of_nonneg_left hsum.2 (by positivity)
        _ = (spinNorm (R : ℝ) ^ 2 * criticalA R) * C_sum := by
            field_simp [hR_pos.ne']
        _ ≤ C_b ^ 2 * C_sum := mul_le_mul_of_nonneg_right hbA_hi hC_sum_pos.le
  -- Step C: Convergence `spinNorm R ^ 2 / R ^ 3 * pureChi β → chiHat > 0`.
  obtain ⟨chiHat, hchiHat_pos, hchi_lim⟩ :=
    cor_3_3_chi_tendsto h X hc hC hc_Q_pos hlim hR_atTop
      (fun r hr => (hb_sq_mul_A r hr).2)
      (hsum_and_ub.mono fun _ hs => hs.1) hQ_bounds hdecay
  -- Step D: Correlation-length convergence, positivity, and `c' * R ≤ 1 / pureCorrLengthInv β ≤ C' * R`.
  let ratio_pos : ℝ := C_m / (C * C_A * (5 / ε₀) ^ pPlus)
  have hratio_pos : 0 < ratio_pos := by dsimp [ratio_pos]; positivity
  let c' : ℝ := ε₀ / (4 * (|Real.log ratio_pos| + 1))
  let C' : ℝ := 1 / c
  have hc'_pos : 0 < c' := by dsimp [c']; positivity
  have hC'_pos : 0 < C' := by dsimp [C']; positivity
  have hxi_ev : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
      Tendsto (fun k : ℕ => -Real.log (truncPair β 0 (axisPoint k)) / (k : ℝ))
        atTop (𝓝 (pureCorrLengthInv β)) ∧
      0 < pureCorrLengthInv β ∧
      c' * (lengthScale β : ℝ) ≤ 1 / pureCorrLengthInv β ∧
      1 / pureCorrLengthInv β ≤ C' * (lengthScale β : ℝ) := by
    filter_upwards [self_mem_nhdsWithin,
      hR_atTop.eventually (eventually_ge_atTop (max 2 (5 / ε₀))),
      hdecay, hshort_lb, h.upstream.lowtemp_laplace] with
      β hβ hR_big hdec hlb hlap
    obtain ⟨hdcgr_lim, hdcgr_pos⟩ := h.upstream.dcgr_corr_length β hβ
    set R : ℕ := lengthScale β
    have hR1 : 1 ≤ R := by
      have : (2 : ℝ) ≤ (R : ℝ) := (le_max_left _ _).trans hR_big
      have h2 : 2 ≤ R := Nat.cast_le.mp this
      omega
    have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hR1)
    have hAR_pos : 0 < criticalA R := h.critical.criticalA_pos R
    refine ⟨hdcgr_lim, hdcgr_pos, ?_, ?_⟩
    · obtain ⟨⟨μ₀, hμ₀_fin, hμ₀_supp, hμ₀_eq⟩, _⟩ := hlap
      let k : ℕ := ⌊ε₀ * (R : ℝ)⌋₊
      have h5_le : 5 ≤ ε₀ * (R : ℝ) :=
        (div_le_iff₀' hε₀_pos).mp ((le_max_right _ _).trans hR_big)
      have hk5 : 5 ≤ k := Nat.le_floor (by push_cast; linarith)
      let k₀ : ℕ := k / 2
      have hk₀_ge1 : 1 ≤ k₀ := by omega
      have hk₀_le_k : k₀ ≤ k := Nat.div_le_self k 2
      have hk_le_εR : (k : ℝ) ≤ ε₀ * (R : ℝ) := Nat.floor_le (by positivity)
      have hk_le_R : k ≤ R := by
        have : (k : ℝ) ≤ 1 * (R : ℝ) :=
          hk_le_εR.trans (mul_le_mul_of_nonneg_right (by linarith) hR_pos.le)
        rw [one_mul] at this
        exact Nat.cast_le.mp this
      have hk₀_le_R : k₀ ≤ R := hk₀_le_k.trans hk_le_R
      have hdiff_lb : (ε₀ / 4) * (R : ℝ) ≤ ((k - k₀ : ℕ) : ℝ) := by
        have hk_gt : ε₀ * (R : ℝ) - 1 < (k : ℝ) := by
          have := Nat.lt_floor_add_one (ε₀ * (R : ℝ)); linarith
        have hdiff_nat : k ≤ 2 * (k - k₀) := by omega
        have hdiff_real : (k : ℝ) ≤ 2 * ((k - k₀ : ℕ) : ℝ) := by exact_mod_cast hdiff_nat
        linarith
      have hk₀_real_lb : (ε₀ / 5) * (R : ℝ) ≤ (k₀ : ℝ) := by
        have hk_gt : ε₀ * (R : ℝ) - 1 < (k : ℝ) := by
          have := Nat.lt_floor_add_one (ε₀ * (R : ℝ)); linarith
        have hk0_nat : k - 1 ≤ 2 * k₀ := by omega
        have hk0_real : (k : ℝ) - 1 ≤ 2 * (k₀ : ℝ) := by
          have h1 : ((k - 1 : ℕ) : ℝ) ≤ ((2 * k₀ : ℕ) : ℝ) := Nat.cast_le.mpr hk0_nat
          have hsub1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
            simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ k)
          rw [hsub1, Nat.cast_mul, Nat.cast_two] at h1
          exact h1
        linarith
      have haxis_k_ne : axisPoint k ≠ 0 := by
        intro h0
        have h1 := congrFun h0 (0 : Fin 3)
        simp only [axisPoint, Pi.single_eq_same, Pi.zero_apply, Int.natCast_eq_zero] at h1
        omega
      have hTk_lb : C_m * criticalA R ≤ truncPair β 0 (axisPoint k) :=
        hlb (axisPoint k) haxis_k_ne (by rw [supNorm_axisPoint]; exact hk_le_εR)
      have hTk₀_ub : truncPair β 0 (axisPoint k₀) ≤
          (C * C_A * (5 / ε₀) ^ pPlus) * criticalA R := by
        have hd := (hdec 0 (axisPoint k₀)).2.1 (by
          rw [supDist_zero_eq_supNorm, supNorm_axisPoint]; exact hk₀_le_R)
        rw [supDist_zero_eq_supNorm, supNorm_axisPoint, max_eq_left hk₀_ge1] at hd
        have hk₀_pos : (0 : ℝ) < (k₀ : ℝ) := by positivity
        have hrat_ub : (R : ℝ) / (k₀ : ℝ) ≤ 5 / ε₀ := by
          rw [div_le_div_iff₀ hk₀_pos hε₀_pos]
          linarith
        have hAr := (hA_ratio k₀ R hk₀_ge1 hk₀_le_R).2
        have hpow_ub : ((R : ℝ) / (k₀ : ℝ)) ^ pPlus ≤ (5 / ε₀) ^ pPlus :=
          Real.rpow_le_rpow (by positivity) hrat_ub (by linarith)
        have hAk₀ : criticalA k₀ ≤ C_A * (5 / ε₀) ^ pPlus * criticalA R :=
          (div_le_iff₀ hAR_pos).mp (hAr.trans (mul_le_mul_of_nonneg_left hpow_ub hC_A.le))
        calc truncPair β 0 (axisPoint k₀)
            ≤ C * criticalA k₀ := hd
          _ ≤ C * (C_A * (5 / ε₀) ^ pPlus * criticalA R) := mul_le_mul_of_nonneg_left hAk₀ hC.le
          _ = (C * C_A * (5 / ε₀) ^ pPlus) * criticalA R := by ring
      have hlap_ineq : truncPair β 0 (axisPoint k) ≤
          truncPair β 0 (axisPoint k₀) *
            Real.exp (-((k - k₀ : ℕ) : ℝ) * pureCorrLengthInv β) := by
        rw [hμ₀_eq k (by omega), hμ₀_eq k₀ hk₀_ge1]
        exact @Sec3Assembly.laplace_decay_of_positive_measure μ₀ hμ₀_fin
          (pureCorrLengthInv β) hμ₀_supp k₀ k hk₀_ge1 hk₀_le_k
      have hexp_ge : ratio_pos ≤ Real.exp (-((k - k₀ : ℕ) : ℝ) * pureCorrLengthInv β) := by
        have hcomb : C_m * criticalA R ≤
            ((C * C_A * (5 / ε₀) ^ pPlus) * criticalA R) *
              Real.exp (-((k - k₀ : ℕ) : ℝ) * pureCorrLengthInv β) :=
          hTk_lb.trans (hlap_ineq.trans
            (mul_le_mul_of_nonneg_right hTk₀_ub (Real.exp_pos _).le))
        dsimp [ratio_pos]
        rw [div_le_iff₀' (by positivity : 0 < C * C_A * (5 / ε₀) ^ pPlus)]
        have h1 : C_m * criticalA R / criticalA R ≤
            (C * C_A * (5 / ε₀) ^ pPlus) *
              Real.exp (-((k - k₀ : ℕ) : ℝ) * pureCorrLengthInv β) := by
          rw [div_le_iff₀ hAR_pos]
          linarith
        rwa [mul_div_cancel_right₀ C_m hAR_pos.ne'] at h1
      have hlog_le : Real.log ratio_pos ≤ -((k - k₀ : ℕ) : ℝ) * pureCorrLengthInv β := by
        simpa using Real.log_le_log hratio_pos hexp_ge
      have hprod_ub : (ε₀ / 4) * (R : ℝ) * pureCorrLengthInv β ≤ |Real.log ratio_pos| + 1 := by
        have h1 : (ε₀ / 4) * (R : ℝ) * pureCorrLengthInv β ≤
            ((k - k₀ : ℕ) : ℝ) * pureCorrLengthInv β :=
          mul_le_mul_of_nonneg_right hdiff_lb hdcgr_pos.le
        have h2 : -Real.log ratio_pos ≤ |Real.log ratio_pos| := neg_le_abs _
        linarith
      dsimp [c']
      rw [le_div_iff₀ hdcgr_pos]
      have hden_pos : 0 < 4 * (|Real.log ratio_pos| + 1) := by positivity
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hden_pos]
      linarith
    · have hTk_pos_ev : ∀ᶠ k : ℕ in atTop, 0 < truncPair β 0 (axisPoint k) := by
        filter_upwards [hdcgr_lim.eventually (Ioi_mem_nhds hdcgr_pos)] with k hk
        have hnn : 0 ≤ truncPair β 0 (axisPoint k) := (hdec 0 (axisPoint k)).1
        rcases eq_or_lt_of_le hnn with heq | hlt
        · exfalso
          rw [← heq, Real.log_zero, neg_zero, zero_div] at hk
          exact lt_irrefl 0 hk
        · exact hlt
      have hrhs_lim : Tendsto
          (fun k : ℕ => c / (R : ℝ) - Real.log (C * criticalA R) / (k : ℝ))
          atTop (𝓝 (c / (R : ℝ))) := by
        have h0 : Tendsto (fun k : ℕ => Real.log (C * criticalA R) / (k : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        simpa using tendsto_const_nhds.sub h0
      have hinv_ge : c / (R : ℝ) ≤ pureCorrLengthInv β := by
        refine le_of_tendsto_of_tendsto hrhs_lim hdcgr_lim ?_
        filter_upwards [eventually_ge_atTop R, hTk_pos_ev] with k hkR hTk_pos
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le hR1 hkR)
        have hd := (hdec 0 (axisPoint k)).2.2 (by
          rw [supDist_zero_eq_supNorm, supNorm_axisPoint]; exact hkR)
        rw [supDist_zero_eq_supNorm, supNorm_axisPoint] at hd
        have hlog := Real.log_le_log hTk_pos hd
        rw [Real.log_mul (mul_pos hC hAR_pos).ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
        have hneg : c * (k : ℝ) / (R : ℝ) - Real.log (C * criticalA R) ≤
            -Real.log (truncPair β 0 (axisPoint k)) := by linarith
        have hdiv_k := div_le_div_of_nonneg_right hneg hk_pos.le
        have hlhs_eq : (c * (k : ℝ) / (R : ℝ) - Real.log (C * criticalA R)) / (k : ℝ) =
            c / (R : ℝ) - Real.log (C * criticalA R) / (k : ℝ) := by
          field_simp [hk_pos.ne', hR_pos.ne']
        rwa [hlhs_eq] at hdiv_k
      dsimp [C']
      rw [div_le_iff₀ hdcgr_pos]
      have h1 : c ≤ pureCorrLengthInv β * (R : ℝ) := (div_le_iff₀ hR_pos).mp hinv_ge
      have h2 : (1 : ℝ) ≤ (pureCorrLengthInv β * (R : ℝ)) / c := (one_le_div hc).mpr h1
      linarith [show 1 / c * (R : ℝ) * pureCorrLengthInv β =
        (pureCorrLengthInv β * (R : ℝ)) / c by ring]
  -- Step E: Regular variation of `t ↦ pureChi (criticalCoupling + t)` with index `-(3 - 2 Δ)/(3 - E)`.
  have hchi_rv : IsRegularlyVaryingAtZero (fun t : ℝ => pureChi (criticalCoupling + t))
      (-(3 - 2 * Δ) / (3 - E)) := by
    have hR3 := regVarAtZero_pow hR_rv 3
    have hb2_inv := regVarAtZero_inv (regVarAtZero_pow hspin_rv 2)
    have hg_rv := regVarAtZero_mul hR3 hb2_inv
    have hidx : ((3 : ℕ) : ℝ) * (-(1 / (3 - E))) + -(((2 : ℕ) : ℝ) * (-(Δ / (3 - E)))) =
        -(3 - 2 * Δ) / (3 - E) := by
      push_cast; ring
    rw [hidx] at hg_rv
    have hlim_t := hchi_lim.comp tendsto_add_criticalCoupling
    refine RealAnalysisTools.regVarAtZero_of_asymp hchiHat_pos hg_rv ?_
    refine hlim_t.congr' ?_
    filter_upwards [(hR_atTop.comp tendsto_add_criticalCoupling).eventually
      (eventually_ge_atTop (1 : ℝ))] with t hRt1
    have hRt_pos : (0 : ℝ) < (lengthScale (criticalCoupling + t) : ℝ) :=
      lt_of_lt_of_le zero_lt_one hRt1
    have hb_pos : 0 < spinNorm (lengthScale (criticalCoupling + t) : ℝ) :=
      h.critical.spinNorm_pos _ hRt1
    dsimp only [Function.comp_apply]
    field_simp [hRt_pos.ne', hb_pos.ne']
  exact ⟨chiHat, c', C', hchiHat_pos, hc'_pos, hC'_pos,
    hsum_and_ub.mono fun _ h => h.1, hchi_lim, hxi_ev, hchi_rv⟩

/-- Convenience wrapper deducing Corollary 3.3 directly from the existential Theorem 3.1 tuple. -/
theorem cor_3_3_of_thm_3_1 {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ)
    (h31 : ∃ (X : ProbabilityMeasure TemperedField) (M c C : ℝ),
      0 < c ∧ 0 < C ∧
      IsOrderedScalingLimit X M ∧
      Tendsto (fun β : ℝ => spontMag β * spinNorm (lengthScale β : ℝ))
        (𝓝[>] criticalCoupling) (𝓝 M) ∧
      IsRegularlyVaryingAtZero (fun t : ℝ => spontMag (criticalCoupling + t)) (Δ / (3 - E)) ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, ∀ x y : Site,
        0 ≤ truncPair β x y ∧
        (supDist x y ≤ lengthScale β →
          truncPair β x y ≤ C * criticalA (max (supDist x y) 1)) ∧
        (lengthScale β ≤ supDist x y →
          truncPair β x y ≤
            C * criticalA (lengthScale β) *
              Real.exp (-(c * (supDist x y : ℝ) / (lengthScale β : ℝ))))) :
    ∃ chiHat c' C' : ℝ, 0 < chiHat ∧ 0 < c' ∧ 0 < C' ∧
      (∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, Summable fun x : Site => truncPair β 0 x) ∧
      Tendsto (fun β : ℝ =>
          spinNorm (lengthScale β : ℝ) ^ 2 / (lengthScale β : ℝ) ^ 3 * pureChi β)
        (𝓝[>] criticalCoupling) (𝓝 chiHat) ∧
      (∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        Tendsto (fun k : ℕ => -Real.log (truncPair β 0 (axisPoint k)) / (k : ℝ))
          atTop (𝓝 (pureCorrLengthInv β)) ∧
        0 < pureCorrLengthInv β ∧
        c' * (lengthScale β : ℝ) ≤ 1 / pureCorrLengthInv β ∧
        1 / pureCorrLengthInv β ≤ C' * (lengthScale β : ℝ)) ∧
      IsRegularlyVaryingAtZero (fun t : ℝ => pureChi (criticalCoupling + t))
        (-(3 - 2 * Δ) / (3 - E)) := by
  obtain ⟨X, M, c, C, hc, hC, hlim, hmag, _, hdecay⟩ := h31
  exact cor_3_3_susceptibility_and_corr_length h X hc hC hlim hmag hdecay

end IsingOrderedGap
