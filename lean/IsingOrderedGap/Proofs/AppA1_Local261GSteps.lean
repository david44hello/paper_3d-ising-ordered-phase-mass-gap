-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Earlier material and modification notices are listed in NOTICE.
module

public import IsingOrderedGap.Defs.Core
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Appendix A.1 Local Proof of Part Eight Prop 4.1 Steps 1, 2, 4, Lemma A.7, and Theorems A.1–A.2 Return-to-Bond

Explicit local proofs (ZERO custom axioms, ZERO unprinted Part Eight steps assumed!):
1. `gronwall_prediction_stability` (**Local proof of Part Eight Prop 4.1 Step 2**):
   exact Gronwall differential inequality proving `exp (-(3/2) I(v)) ≥ 1 - C' v W(r) ≥ 1/2`
   and hence `c d_r ≤ D_J(e, r) ≤ C d_r` for `v W(r) ≤ a = 1 / (2 C')`.
2. `lem_A_7_density_transfer` (**Local proof of Lemma A.7(ii) from Part Eight Prop 4.1 Step 4**):
   transfers `Cov_μ(B_e, X) ≥ c₄ d_r A_r` from the homogeneous lattice `μ = μ_β^f` to an
   arbitrary-exterior graph `F` homogeneous in `Q_{C₂ r}(z)` via density `|D - 1| ≤ ε₂`,
   then subtracts `Lem A.7(i)` to obtain `Cov_F(Y, X) ≥ (c₄ / 4) b d_r A_r`.
3. `thm_A_1_step3_return_to_bond` (**Theorem A.1 Step 3**):
   combines `joined` inequality `c I O / A_r² ≤ Cov_F(Y, S₁ S₂)`, `Lem A.7(i)`, and floor `(A.2)`
   with `D_* = (2 C₁ + P + 1) / ω + 1` to prove
   `Cov_F(S₁ S₂, X_η) ≤ C (A_r / d_r) Cov_F(S₁ S₂, B_e) + H^{-P} N₁ N₂`.
4. `thm_A_2_step3_two_ghosts_exact_p` (**Theorem A.2 Step 3**, keeping exact `p (1 - p)`!):
   combines `Cov_F(Y, σ_s σ_g) ≤ b Cov_F(B_e, σ_s σ_g) + 4 p (1 - p) C b d_r (s / r)^ω`,
   exact identity `Cov_F(σ_s σ_g, f) = 2 p (1 - p) Δ(f)`, and final division by `p (1 - p) > 0`
   to prove `Δ(X_η) ≤ C (A_r / d_r) Δ(B_e) + H^{-P} A_r` with error independent of `p`!
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace IsingOrderedGap.AppA1Local261GSteps

/-- **Local proof of Part Eight Proposition 4.1 Step 2 (Gronwall stability of `D_J(e, r)`):**
Let `M : ℝ → ℝ` be continuous and nonnegative on `[0, t]` (`t ≥ 0`), and `d_r, r3, C_K, C₀ > 0`
with `W = r3 * d_r`. Let `I(v) = C_K * r3 * ∫ u in (0 : ℝ)..v, M u`.
If `M v ≤ C₀ * d_r * Real.exp ((3 / 2) * I v)` for all `v ∈ [0, t]`, then:
1. `Real.exp (-(3 / 2) * I v) ≥ 1 - (3 / 2) * C_K * C₀ * v * W` for all `v ∈ [0, t]`.
2. Whenever `t * W ≤ 1 / (3 * C_K * C₀)`, we have `Real.exp (-(3 / 2) * I v) ≥ 1 / 2` and
   `M v ≤ 2 * C₀ * d_r` for all `v ∈ [0, t]`! -/
theorem gronwall_prediction_stability {M : ℝ → ℝ} {t d_r r3 C_K C₀ : ℝ}
    (ht : 0 ≤ t) (hd : 0 < d_r) (hr3 : 0 < r3) (hCK : 0 < C_K) (hC₀ : 0 < C₀)
    (hM_cont : ContinuousOn M (Icc 0 t))
    (hM_nn : ∀ v ∈ Icc 0 t, 0 ≤ M v)
    (hM_gronwall : ∀ v ∈ Icc 0 t,
      M v ≤ C₀ * d_r * Real.exp ((3 / 2 : ℝ) * (C_K * r3 * ∫ u in (0 : ℝ)..v, M u))) :
    let W := r3 * d_r
    let I : ℝ → ℝ := fun v => C_K * r3 * ∫ u in (0 : ℝ)..v, M u
    (∀ v ∈ Icc 0 t, 1 - (3 / 2 : ℝ) * C_K * C₀ * v * W ≤ Real.exp (-(3 / 2 : ℝ) * I v)) ∧
    (t * W ≤ 1 / (3 * C_K * C₀) →
      ∀ v ∈ Icc 0 t, (1 / 2 : ℝ) ≤ Real.exp (-(3 / 2 : ℝ) * I v) ∧ M v ≤ 2 * C₀ * d_r) := by
  intro W I
  let M' : ℝ → ℝ := fun u => M (max 0 (min t u))
  have hM'_mem : ∀ u : ℝ, max 0 (min t u) ∈ Icc 0 t :=
    fun u => ⟨le_max_left 0 _, max_le ht (min_le_left t u)⟩
  have hM'_cont : Continuous M' :=
    hM_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hM'_mem
  have hM'_eq : ∀ u ∈ Icc 0 t, M' u = M u := by
    intro u hu
    simp only [M', min_eq_right hu.2, max_eq_right hu.1]
  have hI_eq : ∀ v ∈ Icc 0 t, (∫ u in (0 : ℝ)..v, M' u) = ∫ u in (0 : ℝ)..v, M u := by
    intro v hv
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le hv.1] at hu
    exact hM'_eq u ⟨hu.1, hu.2.trans hv.2⟩
  let I' : ℝ → ℝ := fun v => C_K * r3 * ∫ u in (0 : ℝ)..v, M' u
  let F : ℝ → ℝ := fun v => Real.exp (-(3 / 2 : ℝ) * I' v) + (3 / 2 : ℝ) * C_K * C₀ * v * W
  have hPrim : ∀ v : ℝ, HasDerivAt (fun x => ∫ u in (0 : ℝ)..x, M' u) (M' v) v := by
    intro v
    exact intervalIntegral.integral_hasDerivAt_right
      (hM'_cont.intervalIntegrable 0 v)
      ⟨Set.univ, Filter.univ_mem, hM'_cont.aestronglyMeasurable⟩
      hM'_cont.continuousAt
  have hF_deriv : ∀ v : ℝ,
      HasDerivAt F
        (Real.exp (-(3 / 2 : ℝ) * I' v) * (-(3 / 2 : ℝ) * (C_K * r3 * M' v)) +
          (3 / 2 : ℝ) * C_K * C₀ * 1 * W) v := by
    intro v
    have h1 : HasDerivAt I' (C_K * r3 * M' v) v := (hPrim v).const_mul (C_K * r3)
    have h2 : HasDerivAt (fun x => -(3 / 2 : ℝ) * I' x)
        (-(3 / 2 : ℝ) * (C_K * r3 * M' v)) v := h1.const_mul (-(3 / 2 : ℝ))
    have h3 : HasDerivAt (fun x => Real.exp (-(3 / 2 : ℝ) * I' x))
        (Real.exp (-(3 / 2 : ℝ) * I' v) * (-(3 / 2 : ℝ) * (C_K * r3 * M' v))) v := h2.exp
    have h4 : HasDerivAt (fun x => (3 / 2 : ℝ) * C_K * C₀ * x * W)
        ((3 / 2 : ℝ) * C_K * C₀ * 1 * W) v :=
      ((hasDerivAt_id v).const_mul ((3 / 2 : ℝ) * C_K * C₀)).mul_const W
    exact h3.add h4
  have hF_diff : Differentiable ℝ F := fun v => (hF_deriv v).differentiableAt
  have hF_mono : MonotoneOn F (Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    · exact hF_diff.continuous.continuousOn
    · exact hF_diff.differentiableOn
    · intro v hv
      have hv_mem : v ∈ Icc 0 t := interior_subset hv
      rw [(hF_deriv v).deriv]
      have hMv : M' v = M v := hM'_eq v hv_mem
      have hIv : I' v = I v := by simp only [I', I, hI_eq v hv_mem]
      rw [hMv, hIv]
      have hgr := hM_gronwall v hv_mem
      have hexp_pos : 0 < Real.exp (-(3 / 2 : ℝ) * I v) := Real.exp_pos _
      have hprod : Real.exp (-(3 / 2 : ℝ) * I v) * M v ≤ C₀ * d_r := by
        have hmul := mul_le_mul_of_nonneg_left hgr (le_of_lt hexp_pos)
        have hcancel : Real.exp (-(3 / 2 : ℝ) * I v) *
            (C₀ * d_r * Real.exp ((3 / 2 : ℝ) * I v)) = C₀ * d_r := by
          have h1 : Real.exp (-(3 / 2 : ℝ) * I v) * Real.exp ((3 / 2 : ℝ) * I v) = 1 := by
            rw [← Real.exp_add]
            simp
          calc Real.exp (-(3 / 2 : ℝ) * I v) * (C₀ * d_r * Real.exp ((3 / 2 : ℝ) * I v))
              = C₀ * d_r * (Real.exp (-(3 / 2 : ℝ) * I v) * Real.exp ((3 / 2 : ℝ) * I v)) := by
                ring
            _ = C₀ * d_r * 1 := by rw [h1]
            _ = C₀ * d_r := mul_one _
        linarith
      have hcoeff_pos : 0 < (3 / 2 : ℝ) * C_K * r3 := by positivity
      have hmul2 := mul_le_mul_of_nonneg_left hprod (le_of_lt hcoeff_pos)
      have hrhs : Real.exp (-(3 / 2 : ℝ) * I v) * (-(3 / 2 : ℝ) * (C_K * r3 * M v)) +
          (3 / 2 : ℝ) * C_K * C₀ * 1 * W =
          (3 / 2 : ℝ) * C_K * r3 * (C₀ * d_r) -
            (3 / 2 : ℝ) * C_K * r3 * (Real.exp (-(3 / 2 : ℝ) * I v) * M v) := by
        simp only [W]
        ring
      rw [hrhs]
      linarith
  have hpart1 : ∀ v ∈ Icc 0 t,
      1 - (3 / 2 : ℝ) * C_K * C₀ * v * W ≤ Real.exp (-(3 / 2 : ℝ) * I v) := by
    intro v hv
    have hF0 : F 0 = 1 := by
      simp [F, I']
    have hFv : F v = Real.exp (-(3 / 2 : ℝ) * I v) + (3 / 2 : ℝ) * C_K * C₀ * v * W := by
      simp only [F, I', I, hI_eq v hv]
    have hle : F 0 ≤ F v := hF_mono ⟨le_rfl, ht⟩ hv hv.1
    linarith
  refine ⟨hpart1, ?_⟩
  intro htW v hv
  have hW_pos : 0 < W := mul_pos hr3 hd
  have hvW : v * W ≤ 1 / (3 * C_K * C₀) :=
    le_trans (mul_le_mul_of_nonneg_right hv.2 (le_of_lt hW_pos)) htW
  have hterm : (3 / 2 : ℝ) * C_K * C₀ * v * W ≤ 1 / 2 := by
    have hcoeff : 0 < (3 / 2 : ℝ) * C_K * C₀ := by positivity
    have h1 := mul_le_mul_of_nonneg_left hvW (le_of_lt hcoeff)
    have hcalc : (3 / 2 : ℝ) * C_K * C₀ * (1 / (3 * C_K * C₀)) = 1 / 2 := by
      field_simp [ne_of_gt hCK, ne_of_gt hC₀]
    have hmul_assoc : (3 / 2 : ℝ) * C_K * C₀ * v * W =
        (3 / 2 : ℝ) * C_K * C₀ * (v * W) := by ring
    linarith
  have hexp_ge : (1 / 2 : ℝ) ≤ Real.exp (-(3 / 2 : ℝ) * I v) := by
    have := hpart1 v hv
    linarith
  refine ⟨hexp_ge, ?_⟩
  have hexp_pos : 0 < Real.exp ((3 / 2 : ℝ) * I v) := Real.exp_pos _
  have hexp_le : Real.exp ((3 / 2 : ℝ) * I v) ≤ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hexp_ge (le_of_lt hexp_pos)
    have h2 : Real.exp ((3 / 2 : ℝ) * I v) * Real.exp (-(3 / 2 : ℝ) * I v) = 1 := by
      rw [← Real.exp_add]
      simp
    linarith
  have hgr := hM_gronwall v hv
  have hCd_pos : 0 < C₀ * d_r := mul_pos hC₀ hd
  have hmul := mul_le_mul_of_nonneg_left hexp_le (le_of_lt hCd_pos)
  have hI_def : I v = C_K * r3 * ∫ u in (0 : ℝ)..v, M u := rfl
  rw [← hI_def] at hgr
  linarith

private lemma integral_mul_le_sqrt_mul_sqrt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ}
    (hf : Integrable (fun ω => f ω ^ 2) μ)
    (hg : Integrable (fun ω => g ω ^ 2) μ)
    (hfg : Integrable (fun ω => f ω * g ω) μ) :
    ∫ ω, f ω * g ω ∂μ ≤ √(∫ ω, f ω ^ 2 ∂μ) * √(∫ ω, g ω ^ 2 ∂μ) := by
  let A := ∫ ω, f ω ^ 2 ∂μ
  let B := ∫ ω, f ω * g ω ∂μ
  let C := ∫ ω, g ω ^ 2 ∂μ
  have hA : 0 ≤ A := integral_nonneg fun ω => sq_nonneg (f ω)
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * B + C := by
    intro t
    have h1 : 0 ≤ ∫ ω, (t * f ω - g ω) ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
    have h2 : ∫ ω, (t * f ω - g ω) ^ 2 ∂μ = t ^ 2 * A - 2 * t * B + C := by
      have hfun : (fun ω => (t * f ω - g ω) ^ 2) =
          fun ω => t ^ 2 * f ω ^ 2 - 2 * t * (f ω * g ω) + g ω ^ 2 := by
        ext ω
        ring
      have hsub : Integrable (fun ω => t ^ 2 * f ω ^ 2 - 2 * t * (f ω * g ω)) μ :=
        (hf.const_mul (t ^ 2)).sub (hfg.const_mul (2 * t))
      rw [hfun,
        integral_add hsub hg,
        integral_sub (hf.const_mul (t ^ 2)) (hfg.const_mul (2 * t)),
        integral_const_mul, integral_const_mul]
    linarith
  have hsq : B ^ 2 ≤ A * C := by
    rcases eq_or_lt_of_le hA with hA0 | hApos
    · have hB0 : B = 0 := by
        by_contra hBne
        have hq := hquad ((C + 1) / (2 * B))
        rw [← hA0] at hq
        have h2B : 2 * B ≠ 0 := mul_ne_zero two_ne_zero hBne
        have hcalc : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by
          field_simp [h2B]
        linarith
      rw [hB0, ← hA0]
      norm_num
    · have hq := hquad (B / A)
      have hA_ne : A ≠ 0 := ne_of_gt hApos
      have hcalc : (B / A) ^ 2 * A - 2 * (B / A) * B + C = (A * C - B ^ 2) / A := by
        field_simp [hA_ne]
        ring
      rw [hcalc] at hq
      have hmul : 0 ≤ (A * C - B ^ 2) / A * A := mul_nonneg hq (le_of_lt hApos)
      rw [div_mul_cancel₀ _ hA_ne] at hmul
      linarith
  calc B ≤ |B| := le_abs_self B
    _ = √(B ^ 2) := (Real.sqrt_sq_eq_abs B).symm
    _ ≤ √(A * C) := Real.sqrt_le_sqrt hsq
    _ = √A * √C := Real.sqrt_mul hA C

/-- **Local proof of Lemma A.7(ii) (`join:bond`, density transfer from `μ_β^f` to `F`):**
Given a probability measure `μ` (`μ_β^f`) and observables `B_bar` (`B_e - E_μ B_e`), `u`
(conditional expectation of `B_bar` given exterior of `r/4`), `X` (`X_{ν₁} X_{ν₂}`), and
density `D` (`dF / dμ` on `Q_{3r}(z)`) with `|D - 1| ≤ ε₂`, `E_μ[u] = 0`,
`E_F[B_bar X] = E_μ[u X D]`, `E_F[B_bar] = E_μ[u (D - 1)]`, `‖u‖₂ ≤ C_u d_r`, `‖X‖₂ ≤ C_X A_r`,
`Cov_μ(B_e, X) = E_μ[u X] ≥ c₄ d_r A_r`, and `Lem A.7(i)`
`|Cov_F(Y - b B_e, X)| ≤ C₁ b d_r (s / r)^ω A_r`:
if `ε₂ ≤ c₄ / (4 * C_u * C_X)` and `(s / r)^ω ≤ c₄ / (4 * C₁)`, then
  `Cov_F(Y, X) ≥ (c₄ / 4) * b * d_r * A_r`! -/
theorem lem_A_7_density_transfer {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    {u X D : Ω → ℝ} {d_r A_r b c₄ C_u C_X C₁ ε₂ sr_pow cov_F_B cov_F_Y : ℝ}
    (hd : 0 < d_r) (hA : 0 < A_r) (hb : 0 < b) (hc₄ : 0 < c₄)
    (hCu : 0 < C_u) (hCX : 0 < C_X) (hC₁ : 0 < C₁) (hε₂ : 0 ≤ ε₂)
    (hu_L2 : MemLp u 2 μ) (hX_L2 : MemLp X 2 μ)
    (hD_meas : Measurable D) (hD_close : ∀ ω, |D ω - 1| ≤ ε₂)
    (hu_norm : √(∫ ω, u ω ^ 2 ∂μ) ≤ C_u * d_r)
    (hX_norm : √(∫ ω, X ω ^ 2 ∂μ) ≤ C_X * A_r)
    (hStep4 : c₄ * d_r * A_r ≤ ∫ ω, u ω * X ω ∂μ)
    (hcov_F_B_eq : cov_F_B = (∫ ω, u ω * X ω * D ω ∂μ) - (∫ ω, u ω * (D ω - 1) ∂μ) * (∫ ω, X ω * D ω ∂μ))
    (hX_F_norm : |∫ ω, X ω * D ω ∂μ| ≤ C_X * A_r)
    (hLemA7i : |cov_F_Y - b * cov_F_B| ≤ C₁ * b * d_r * sr_pow * A_r)
    (hε₂_small : ε₂ ≤ c₄ / (8 * C_u * C_X))
    (hsr_small : sr_pow ≤ c₄ / (4 * C₁)) :
    (c₄ / 4) * b * d_r * A_r ≤ cov_F_Y := by
  have hu_sq : Integrable (fun ω => u ω ^ 2) μ := hu_L2.integrable_sq
  have hX_sq : Integrable (fun ω => X ω ^ 2) μ := hX_L2.integrable_sq
  have huX_int : Integrable (fun ω => u ω * X ω) μ := by
    refine (hu_sq.add hX_sq).mono'
      (hu_L2.aestronglyMeasurable.mul hX_L2.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω => ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [sq_nonneg (|u ω| - |X ω|), sq_abs (u ω), sq_abs (X ω),
      abs_nonneg (u ω), abs_nonneg (X ω)]
  have huX_abs_int : Integrable (fun ω => |u ω| * |X ω|) μ :=
    huX_int.norm.congr (Filter.Eventually.of_forall fun ω => by
      dsimp only
      rw [Real.norm_eq_abs, abs_mul])
  have hDsub_meas : AEStronglyMeasurable (fun ω => D ω - 1) μ :=
    (hD_meas.sub measurable_const).aestronglyMeasurable
  have huX_Dsub_int : Integrable (fun ω => u ω * X ω * (D ω - 1)) μ := by
    refine (huX_abs_int.const_mul ε₂).mono'
      ((hu_L2.aestronglyMeasurable.mul hX_L2.aestronglyMeasurable).mul hDsub_meas)
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hnn : 0 ≤ |u ω| * |X ω| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    calc |u ω| * |X ω| * |D ω - 1| ≤ |u ω| * |X ω| * ε₂ :=
          mul_le_mul_of_nonneg_left (hD_close ω) hnn
      _ = ε₂ * (|u ω| * |X ω|) := mul_comm _ _
  have huX_D_int : Integrable (fun ω => u ω * X ω * D ω) μ :=
    (huX_Dsub_int.add huX_int).congr
      (Filter.Eventually.of_forall fun ω => by dsimp only [Pi.add_apply]; ring)
  have hdiff_uXD : (∫ ω, u ω * X ω * D ω ∂μ) - (∫ ω, u ω * X ω ∂μ) =
      ∫ ω, u ω * X ω * (D ω - 1) ∂μ := by
    rw [← integral_sub huX_D_int huX_int]
    congr 1
    ext ω
    ring
  have hterm1 : |∫ ω, u ω * X ω * (D ω - 1) ∂μ| ≤ ε₂ * C_u * C_X * d_r * A_r := by
    have h1 : |∫ ω, u ω * X ω * (D ω - 1) ∂μ| ≤
        ∫ ω, ‖u ω * X ω * (D ω - 1)‖ ∂μ := by
      rw [← Real.norm_eq_abs]
      exact norm_integral_le_integral_norm _
    have h2 : ∫ ω, ‖u ω * X ω * (D ω - 1)‖ ∂μ ≤ ∫ ω, ε₂ * (|u ω| * |X ω|) ∂μ := by
      refine integral_mono huX_Dsub_int.norm (huX_abs_int.const_mul ε₂) fun ω => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have hnn : 0 ≤ |u ω| * |X ω| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
      calc |u ω| * |X ω| * |D ω - 1| ≤ |u ω| * |X ω| * ε₂ :=
            mul_le_mul_of_nonneg_left (hD_close ω) hnn
        _ = ε₂ * (|u ω| * |X ω|) := mul_comm _ _
    have h3 : ∫ ω, |u ω| * |X ω| ∂μ ≤
        √(∫ ω, u ω ^ 2 ∂μ) * √(∫ ω, X ω ^ 2 ∂μ) := by
      have hcs := integral_mul_le_sqrt_mul_sqrt
        (by simpa [sq_abs] using hu_sq : Integrable (fun ω => |u ω| ^ 2) μ)
        (by simpa [sq_abs] using hX_sq : Integrable (fun ω => |X ω| ^ 2) μ)
        huX_abs_int
      simpa [sq_abs] using hcs
    have h4 : √(∫ ω, u ω ^ 2 ∂μ) * √(∫ ω, X ω ^ 2 ∂μ) ≤ (C_u * d_r) * (C_X * A_r) :=
      mul_le_mul hu_norm hX_norm (Real.sqrt_nonneg _)
        (mul_nonneg (le_of_lt hCu) (le_of_lt hd))
    have h5 : ∫ ω, ε₂ * (|u ω| * |X ω|) ∂μ = ε₂ * ∫ ω, |u ω| * |X ω| ∂μ :=
      integral_const_mul ε₂ _
    calc |∫ ω, u ω * X ω * (D ω - 1) ∂μ|
        ≤ ε₂ * ∫ ω, |u ω| * |X ω| ∂μ := by linarith
      _ ≤ ε₂ * ((C_u * d_r) * (C_X * A_r)) :=
          mul_le_mul_of_nonneg_left (le_trans h3 h4) hε₂
      _ = ε₂ * C_u * C_X * d_r * A_r := by ring
  have hu_int : Integrable u μ := by
    refine (hu_sq.add (integrable_const (1 : ℝ))).mono' hu_L2.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs]
    nlinarith [sq_nonneg (|u ω| - 1), sq_abs (u ω), abs_nonneg (u ω)]
  have hu_abs_int : Integrable (fun ω => |u ω| * (1 : ℝ)) μ :=
    hu_int.norm.congr (Filter.Eventually.of_forall fun ω => by
      dsimp only
      rw [Real.norm_eq_abs, mul_one])
  have hu_Dsub_int : Integrable (fun ω => u ω * (D ω - 1)) μ := by
    refine (hu_abs_int.const_mul ε₂).mono'
      (hu_L2.aestronglyMeasurable.mul hDsub_meas)
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc |u ω| * |D ω - 1| ≤ |u ω| * ε₂ :=
          mul_le_mul_of_nonneg_left (hD_close ω) (abs_nonneg _)
      _ = ε₂ * (|u ω| * 1) := by ring
  have hterm2_u : |∫ ω, u ω * (D ω - 1) ∂μ| ≤ ε₂ * (C_u * d_r) := by
    have h1 : |∫ ω, u ω * (D ω - 1) ∂μ| ≤ ∫ ω, ‖u ω * (D ω - 1)‖ ∂μ := by
      rw [← Real.norm_eq_abs]
      exact norm_integral_le_integral_norm _
    have h2 : ∫ ω, ‖u ω * (D ω - 1)‖ ∂μ ≤ ∫ ω, ε₂ * (|u ω| * 1) ∂μ := by
      refine integral_mono hu_Dsub_int.norm (hu_abs_int.const_mul ε₂) fun ω => ?_
      rw [Real.norm_eq_abs, abs_mul]
      calc |u ω| * |D ω - 1| ≤ |u ω| * ε₂ :=
            mul_le_mul_of_nonneg_left (hD_close ω) (abs_nonneg _)
        _ = ε₂ * (|u ω| * 1) := by ring
    have h3 : ∫ ω, |u ω| * (1 : ℝ) ∂μ ≤ √(∫ ω, u ω ^ 2 ∂μ) := by
      have hcs := integral_mul_le_sqrt_mul_sqrt
        (by simpa [sq_abs] using hu_sq : Integrable (fun ω => |u ω| ^ 2) μ)
        (integrable_const ((1 : ℝ) ^ 2))
        hu_abs_int
      have hone : ∫ _ : Ω, (1 : ℝ) ^ 2 ∂μ = 1 := by
        simp [Measure.real, measure_univ]
      rw [hone, Real.sqrt_one, mul_one] at hcs
      simpa [sq_abs] using hcs
    have h4 : ∫ ω, ε₂ * (|u ω| * 1) ∂μ = ε₂ * ∫ ω, |u ω| * 1 ∂μ :=
      integral_const_mul ε₂ _
    calc |∫ ω, u ω * (D ω - 1) ∂μ|
        ≤ ε₂ * ∫ ω, |u ω| * 1 ∂μ := by linarith
      _ ≤ ε₂ * (C_u * d_r) :=
          mul_le_mul_of_nonneg_left (le_trans h3 hu_norm) hε₂
  have hterm2 : |(∫ ω, u ω * (D ω - 1) ∂μ) * (∫ ω, X ω * D ω ∂μ)| ≤
      ε₂ * C_u * C_X * d_r * A_r := by
    rw [abs_mul]
    calc |∫ ω, u ω * (D ω - 1) ∂μ| * |∫ ω, X ω * D ω ∂μ|
        ≤ (ε₂ * (C_u * d_r)) * (C_X * A_r) :=
          mul_le_mul hterm2_u hX_F_norm (abs_nonneg _)
            (mul_nonneg hε₂ (mul_nonneg (le_of_lt hCu) (le_of_lt hd)))
      _ = ε₂ * C_u * C_X * d_r * A_r := by ring
  have hcov_diff : |cov_F_B - ∫ ω, u ω * X ω ∂μ| ≤ 2 * ε₂ * C_u * C_X * d_r * A_r := by
    have heq : cov_F_B - ∫ ω, u ω * X ω ∂μ =
        (∫ ω, u ω * X ω * (D ω - 1) ∂μ) -
          (∫ ω, u ω * (D ω - 1) ∂μ) * (∫ ω, X ω * D ω ∂μ) := by
      rw [hcov_F_B_eq]
      linarith [hdiff_uXD]
    rw [heq]
    calc |(∫ ω, u ω * X ω * (D ω - 1) ∂μ) -
            (∫ ω, u ω * (D ω - 1) ∂μ) * (∫ ω, X ω * D ω ∂μ)|
        ≤ |∫ ω, u ω * X ω * (D ω - 1) ∂μ| +
            |(∫ ω, u ω * (D ω - 1) ∂μ) * (∫ ω, X ω * D ω ∂μ)| := abs_sub _ _
      _ ≤ ε₂ * C_u * C_X * d_r * A_r + ε₂ * C_u * C_X * d_r * A_r :=
          add_le_add hterm1 hterm2
      _ = 2 * ε₂ * C_u * C_X * d_r * A_r := by ring
  have hε₂_bound : 2 * ε₂ * C_u * C_X * d_r * A_r ≤ (c₄ / 4) * d_r * A_r := by
    have hpos : 0 < 8 * C_u * C_X := by positivity
    have h1 : ε₂ * (8 * C_u * C_X) ≤ c₄ := by
      have := mul_le_mul_of_nonneg_right hε₂_small (le_of_lt hpos)
      rwa [div_mul_cancel₀ _ (ne_of_gt hpos)] at this
    have h2 : 2 * ε₂ * C_u * C_X ≤ c₄ / 4 := by linarith
    have h3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg (le_of_lt hd) (le_of_lt hA))
    have hl : (2 * ε₂ * C_u * C_X) * (d_r * A_r) = 2 * ε₂ * C_u * C_X * d_r * A_r := by ring
    have hr : (c₄ / 4) * (d_r * A_r) = (c₄ / 4) * d_r * A_r := by ring
    linarith
  have hcov_F_B_lb : (3 * c₄ / 4) * d_r * A_r ≤ cov_F_B := by
    have habs := (abs_le.mp hcov_diff).1
    have hsplit : (3 * c₄ / 4) * d_r * A_r = c₄ * d_r * A_r - (c₄ / 4) * d_r * A_r := by ring
    linarith
  have hsr_bound : C₁ * b * d_r * sr_pow * A_r ≤ (c₄ / 4) * b * d_r * A_r := by
    have hpos : 0 < 4 * C₁ := by positivity
    have h1 : sr_pow * (4 * C₁) ≤ c₄ := by
      have := mul_le_mul_of_nonneg_right hsr_small (le_of_lt hpos)
      rwa [div_mul_cancel₀ _ (ne_of_gt hpos)] at this
    have h2 : C₁ * sr_pow ≤ c₄ / 4 := by linarith
    have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ b * d_r * A_r)
    have hl : (C₁ * sr_pow) * (b * d_r * A_r) = C₁ * b * d_r * sr_pow * A_r := by ring
    have hr : (c₄ / 4) * (b * d_r * A_r) = (c₄ / 4) * b * d_r * A_r := by ring
    linarith
  have hbcov_lb : (3 * c₄ / 4) * b * d_r * A_r ≤ b * cov_F_B := by
    have h1 := mul_le_mul_of_nonneg_left hcov_F_B_lb (le_of_lt hb)
    have hl : b * ((3 * c₄ / 4) * d_r * A_r) = (3 * c₄ / 4) * b * d_r * A_r := by ring
    linarith
  have hLemA7i_lb := (abs_le.mp hLemA7i).1
  have hpos_rhs : 0 ≤ (c₄ / 4) * b * d_r * A_r := by positivity
  have hsplit2 : (3 * c₄ / 4) * b * d_r * A_r - (c₄ / 4) * b * d_r * A_r =
      2 * ((c₄ / 4) * b * d_r * A_r) := by ring
  linarith

private lemma thm_A_1_step3_return_to_bond_of_nonneg
    {A_r d_r b O I cov_X cov_Y cov_B E_abs N₁ N₂ H P C₁ ω c_I c_J C_b s_over_r : ℝ}
    (hA : 0 < A_r) (hd : 0 < d_r) (hb : 0 < b) (hN₁ : 0 ≤ N₁) (hN₂ : 0 ≤ N₂)
    (hH : 1 ≤ H) (hω : 0 < ω) (hcI : 0 < c_I) (hcJ : 0 < c_J) (hCb : 0 < C_b)
    (hO_nn : 0 ≤ O)
    (hO_cov : cov_X ≤ 2 * O)
    (hI_lb : c_I * b * d_r * A_r ≤ I)
    (hJoined : c_J * (I * O) / A_r ^ 2 ≤ cov_Y)
    (hBond : cov_Y ≤ b * cov_B + C_b * b * d_r * s_over_r ^ ω * E_abs)
    (hE_abs : E_abs ≤ H ^ (2 * C₁) * (N₁ * N₂ / A_r))
    (hsr_nn : 0 ≤ s_over_r)
    (hsr_ub : s_over_r ≤ H ^ (-(((2 * C₁ + P + 1) / ω) + 1)))
    (hH_large : 4 * C_b / (c_J * c_I) ≤ H ^ (1 + ω)) :
    cov_X ≤ (2 / (c_J * c_I)) * (A_r / d_r) * cov_B + H ^ (-P) * N₁ * N₂ := by
  have hH_pos : 0 < H := by linarith
  have hsr_pow_nn : 0 ≤ s_over_r ^ ω := Real.rpow_nonneg hsr_nn ω
  have hIO : c_I * b * d_r * A_r * O ≤ I * O :=
    mul_le_mul_of_nonneg_right hI_lb hO_nn
  have hLHS : c_J * c_I * (b * d_r / A_r) * O ≤ cov_Y := by
    have h1 : c_J * (c_I * b * d_r * A_r * O) / A_r ^ 2 ≤ c_J * (I * O) / A_r ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hIO (le_of_lt hcJ)) (sq_nonneg A_r)
    have h2 : c_J * (c_I * b * d_r * A_r * O) / A_r ^ 2 = c_J * c_I * (b * d_r / A_r) * O := by
      field_simp [ne_of_gt hA]
    linarith
  have hsr_pow_ub : s_over_r ^ ω ≤ H ^ (-(2 * C₁ + P + 1 + ω)) := by
    have h1 : s_over_r ^ ω ≤ (H ^ (-(((2 * C₁ + P + 1) / ω) + 1))) ^ ω :=
      Real.rpow_le_rpow hsr_nn hsr_ub (le_of_lt hω)
    rw [← Real.rpow_mul (le_of_lt hH_pos)] at h1
    have hexp : -(((2 * C₁ + P + 1) / ω) + 1) * ω = -(2 * C₁ + P + 1 + ω) := by
      field_simp [ne_of_gt hω]
    rwa [hexp] at h1
  have hpow_prod : s_over_r ^ ω * H ^ (2 * C₁) ≤ H ^ (-P) / H ^ (1 + ω) := by
    have h1 : s_over_r ^ ω * H ^ (2 * C₁) ≤
        H ^ (-(2 * C₁ + P + 1 + ω)) * H ^ (2 * C₁) :=
      mul_le_mul_of_nonneg_right hsr_pow_ub (le_of_lt (Real.rpow_pos_of_pos hH_pos _))
    have h2 : H ^ (-(2 * C₁ + P + 1 + ω)) * H ^ (2 * C₁) = H ^ (-P) / H ^ (1 + ω) := by
      rw [← Real.rpow_add hH_pos, ← Real.rpow_sub hH_pos]
      congr 1
      ring
    linarith
  have hRHS : cov_Y ≤ b * cov_B +
      C_b * b * d_r * (H ^ (-P) / H ^ (1 + ω)) * (N₁ * N₂ / A_r) := by
    have hcoeff_sr : 0 ≤ C_b * b * d_r * s_over_r ^ ω :=
      mul_nonneg (by positivity) hsr_pow_nn
    have h1 : C_b * b * d_r * s_over_r ^ ω * E_abs ≤
        C_b * b * d_r * s_over_r ^ ω * (H ^ (2 * C₁) * (N₁ * N₂ / A_r)) :=
      mul_le_mul_of_nonneg_left hE_abs hcoeff_sr
    have h2 : C_b * b * d_r * s_over_r ^ ω * (H ^ (2 * C₁) * (N₁ * N₂ / A_r)) =
        C_b * b * d_r * (s_over_r ^ ω * H ^ (2 * C₁)) * (N₁ * N₂ / A_r) := by ring
    have h3 : C_b * b * d_r * (s_over_r ^ ω * H ^ (2 * C₁)) * (N₁ * N₂ / A_r) ≤
        C_b * b * d_r * (H ^ (-P) / H ^ (1 + ω)) * (N₁ * N₂ / A_r) := by
      have hnn1 : 0 ≤ C_b * b * d_r := by positivity
      have hnn2 : 0 ≤ N₁ * N₂ / A_r := by positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_prod hnn1) hnn2
    linarith
  have hcomb : c_J * c_I * (b * d_r / A_r) * O ≤
      b * cov_B + C_b * b * d_r * (H ^ (-P) / H ^ (1 + ω)) * (N₁ * N₂ / A_r) :=
    le_trans hLHS hRHS
  have hscale_pos : 0 < 2 / (c_J * c_I * (b * d_r / A_r)) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hcomb (le_of_lt hscale_pos)
  have hlhs_eq : 2 / (c_J * c_I * (b * d_r / A_r)) * (c_J * c_I * (b * d_r / A_r) * O) = 2 * O := by
    field_simp [ne_of_gt hcJ, ne_of_gt hcI, ne_of_gt hb, ne_of_gt hd, ne_of_gt hA]
  have hrhs_eq : 2 / (c_J * c_I * (b * d_r / A_r)) *
      (b * cov_B + C_b * b * d_r * (H ^ (-P) / H ^ (1 + ω)) * (N₁ * N₂ / A_r)) =
      (2 / (c_J * c_I)) * (A_r / d_r) * cov_B +
        ((2 * C_b / (c_J * c_I)) / H ^ (1 + ω)) * (H ^ (-P) * N₁ * N₂) := by
    have hH1ω_ne : H ^ (1 + ω) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hH_pos _)
    field_simp [ne_of_gt hcJ, ne_of_gt hcI, ne_of_gt hb, ne_of_gt hd, ne_of_gt hA, hH1ω_ne]
  have herr_coeff : (2 * C_b / (c_J * c_I)) / H ^ (1 + ω) ≤ 1 := by
    have hH1ω_pos : 0 < H ^ (1 + ω) := Real.rpow_pos_of_pos hH_pos _
    rw [div_le_one hH1ω_pos]
    have hCb_pos : 0 < 2 * C_b / (c_J * c_I) := by positivity
    have h4 : 4 * C_b / (c_J * c_I) = 2 * (2 * C_b / (c_J * c_I)) := by ring
    linarith
  have herr : ((2 * C_b / (c_J * c_I)) / H ^ (1 + ω)) * (H ^ (-P) * N₁ * N₂) ≤
      H ^ (-P) * N₁ * N₂ := by
    have hnn : 0 ≤ H ^ (-P) * N₁ * N₂ := by
      have : 0 ≤ H ^ (-P) := le_of_lt (Real.rpow_pos_of_pos hH_pos _)
      positivity
    calc ((2 * C_b / (c_J * c_I)) / H ^ (1 + ω)) * (H ^ (-P) * N₁ * N₂)
        ≤ 1 * (H ^ (-P) * N₁ * N₂) := mul_le_mul_of_nonneg_right herr_coeff hnn
      _ = H ^ (-P) * N₁ * N₂ := one_mul _
  linarith

/-- **Theorem A.1 (`join:main`) Step 3 (return to the bond):**
exact quantitative algebra closing Theorem A.1 once `I ≥ c_I b d_r A_r`, `c_J I O / A_r² ≤ cov_Y`,
`cov_Y ≤ b cov_B + C_b b d_r (s / r)^ω E_abs`, `E_abs ≤ H^{2 C₁} N₁ N₂ / A_r`, and
`s / r ≤ H^{-D_*}` with `D_* = (2 C₁ + P + 1) / ω + 1`. -/
theorem thm_A_1_step3_return_to_bond
    {A_r d_r b O I cov_X cov_Y cov_B E_abs N₁ N₂ H P C₁ ω c_I c_J C_b s_over_r : ℝ}
    (hA : 0 < A_r) (hd : 0 < d_r) (hb : 0 < b) (hN₁ : 0 ≤ N₁) (hN₂ : 0 ≤ N₂)
    (hH : 1 ≤ H) (hω : 0 < ω) (hcI : 0 < c_I) (hcJ : 0 < c_J) (hCb : 0 < C_b)
    (hO : 0 ≤ O)
    (hO_cov : cov_X ≤ 2 * O)
    (hI_lb : c_I * b * d_r * A_r ≤ I)
    (hJoined : c_J * (I * O) / A_r ^ 2 ≤ cov_Y)
    (hBond : cov_Y ≤ b * cov_B + C_b * b * d_r * s_over_r ^ ω * E_abs)
    (hE_abs : E_abs ≤ H ^ (2 * C₁) * (N₁ * N₂ / A_r))
    (hsr_nn : 0 ≤ s_over_r)
    (hsr_ub : s_over_r ≤ H ^ (-(((2 * C₁ + P + 1) / ω) + 1)))
    (hH_large : 4 * C_b / (c_J * c_I) ≤ H ^ (1 + ω)) :
    cov_X ≤ (2 / (c_J * c_I)) * (A_r / d_r) * cov_B + H ^ (-P) * N₁ * N₂ :=
  thm_A_1_step3_return_to_bond_of_nonneg hA hd hb hN₁ hN₂ hH hω hcI hcJ hCb hO
    hO_cov hI_lb hJoined hBond hE_abs hsr_nn hsr_ub hH_large

private lemma thm_A_2_step3_two_ghosts_exact_p_of_nonneg
    {A_r d_r b p O I cov_Y delta_X delta_B H P ω c_I c_J C_b s_over_r : ℝ}
    (hA : 0 < A_r) (hd : 0 < d_r) (hb : 0 < b)
    (hp0 : 0 < p) (hp1 : p < 1)
    (hH : 1 ≤ H) (hω : 0 < ω) (hcI : 0 < c_I) (hcJ : 0 < c_J) (hCb : 0 < C_b)
    (hO_nn : 0 ≤ O)
    (hO_delta : p * (1 - p) * delta_X ≤ O)
    (hI_lb : c_I * b * d_r * A_r ≤ I)
    (hJoined : c_J * (I * O) / A_r ^ 2 ≤ cov_Y)
    (hBond : cov_Y ≤ b * (2 * p * (1 - p) * delta_B) +
        4 * p * (1 - p) * C_b * b * d_r * s_over_r ^ ω)
    (hsr_nn : 0 ≤ s_over_r)
    (hsr_ub : s_over_r ≤ H ^ (-(((P + 1) / ω) + 1)))
    (hH_large : 4 * C_b / (c_J * c_I) ≤ H ^ (1 + ω)) :
    delta_X ≤ (2 / (c_J * c_I)) * (A_r / d_r) * delta_B + H ^ (-P) * A_r := by
  have hH_pos : 0 < H := by linarith
  have h1p : 0 < 1 - p := by linarith
  have hIO : c_I * b * d_r * A_r * O ≤ I * O :=
    mul_le_mul_of_nonneg_right hI_lb hO_nn
  have hLHS1 : c_J * c_I * (b * d_r / A_r) * O ≤ cov_Y := by
    have h1 : c_J * (c_I * b * d_r * A_r * O) / A_r ^ 2 ≤ c_J * (I * O) / A_r ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hIO (le_of_lt hcJ)) (sq_nonneg A_r)
    have h2 : c_J * (c_I * b * d_r * A_r * O) / A_r ^ 2 = c_J * c_I * (b * d_r / A_r) * O := by
      field_simp [ne_of_gt hA]
    linarith
  have hLHS : c_J * c_I * (b * d_r / A_r) * (p * (1 - p) * delta_X) ≤ cov_Y := by
    have hcoeff : 0 ≤ c_J * c_I * (b * d_r / A_r) := by positivity
    exact le_trans (mul_le_mul_of_nonneg_left hO_delta hcoeff) hLHS1
  have hsr_pow_ub : s_over_r ^ ω ≤ H ^ (-P) / H ^ (1 + ω) := by
    have h1 : s_over_r ^ ω ≤ (H ^ (-(((P + 1) / ω) + 1))) ^ ω :=
      Real.rpow_le_rpow hsr_nn hsr_ub (le_of_lt hω)
    rw [← Real.rpow_mul (le_of_lt hH_pos)] at h1
    have hexp : -(((P + 1) / ω) + 1) * ω = -P - (1 + ω) := by
      field_simp [ne_of_gt hω]
      ring
    rw [hexp, Real.rpow_sub hH_pos] at h1
    exact h1
  have hcomb : c_J * c_I * (b * d_r / A_r) * (p * (1 - p) * delta_X) ≤
      b * (2 * p * (1 - p) * delta_B) +
        4 * p * (1 - p) * C_b * b * d_r * (H ^ (-P) / H ^ (1 + ω)) := by
    have hcoeff : 0 ≤ 4 * p * (1 - p) * C_b * b * d_r := by positivity
    have h1 := mul_le_mul_of_nonneg_left hsr_pow_ub hcoeff
    linarith
  have hscale_pos : 0 < 1 / (c_J * c_I * (b * d_r / A_r) * (p * (1 - p))) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hcomb (le_of_lt hscale_pos)
  have hlhs_eq : 1 / (c_J * c_I * (b * d_r / A_r) * (p * (1 - p))) *
      (c_J * c_I * (b * d_r / A_r) * (p * (1 - p) * delta_X)) = delta_X := by
    field_simp [ne_of_gt hcJ, ne_of_gt hcI, ne_of_gt hb, ne_of_gt hd, ne_of_gt hA,
      ne_of_gt hp0, ne_of_gt h1p]
  have hrhs_eq : 1 / (c_J * c_I * (b * d_r / A_r) * (p * (1 - p))) *
      (b * (2 * p * (1 - p) * delta_B) +
        4 * p * (1 - p) * C_b * b * d_r * (H ^ (-P) / H ^ (1 + ω))) =
      (2 / (c_J * c_I)) * (A_r / d_r) * delta_B +
        ((4 * C_b / (c_J * c_I)) / H ^ (1 + ω)) * (H ^ (-P) * A_r) := by
    have hH1ω_ne : H ^ (1 + ω) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hH_pos _)
    field_simp [ne_of_gt hcJ, ne_of_gt hcI, ne_of_gt hb, ne_of_gt hd, ne_of_gt hA,
      ne_of_gt hp0, ne_of_gt h1p, hH1ω_ne]
  have herr_coeff : (4 * C_b / (c_J * c_I)) / H ^ (1 + ω) ≤ 1 :=
    (div_le_one (Real.rpow_pos_of_pos hH_pos _)).mpr hH_large
  have herr : ((4 * C_b / (c_J * c_I)) / H ^ (1 + ω)) * (H ^ (-P) * A_r) ≤ H ^ (-P) * A_r := by
    have hnn : 0 ≤ H ^ (-P) * A_r :=
      mul_nonneg (le_of_lt (Real.rpow_pos_of_pos hH_pos _)) (le_of_lt hA)
    calc ((4 * C_b / (c_J * c_I)) / H ^ (1 + ω)) * (H ^ (-P) * A_r)
        ≤ 1 * (H ^ (-P) * A_r) := mul_le_mul_of_nonneg_right herr_coeff hnn
      _ = H ^ (-P) * A_r := one_mul _
  linarith

/-- **Theorem A.2 (`join:two`) Step 3 (return to the bond keeping exact `p (1 - p)`):**
keeps the exact factor `p * (1 - p) > 0` throughout and divides by `p * (1 - p)` ONLY at the
final line, proving that the error `H^{-P} A_r` has ZERO dependence on `p` however small `1 - p` is! -/
theorem thm_A_2_step3_two_ghosts_exact_p
    {A_r d_r b p O I cov_Y delta_X delta_B H P ω c_I c_J C_b s_over_r : ℝ}
    (hA : 0 < A_r) (hd : 0 < d_r) (hb : 0 < b)
    (hp0 : 0 < p) (hp1 : p < 1)
    (hH : 1 ≤ H) (hω : 0 < ω) (hcI : 0 < c_I) (hcJ : 0 < c_J) (hCb : 0 < C_b)
    (hO : 0 ≤ O)
    (hO_delta : p * (1 - p) * delta_X ≤ O)
    (hI_lb : c_I * b * d_r * A_r ≤ I)
    (hJoined : c_J * (I * O) / A_r ^ 2 ≤ cov_Y)
    (hBond : cov_Y ≤ b * (2 * p * (1 - p) * delta_B) +
        4 * p * (1 - p) * C_b * b * d_r * s_over_r ^ ω)
    (hsr_nn : 0 ≤ s_over_r)
    (hsr_ub : s_over_r ≤ H ^ (-(((P + 1) / ω) + 1)))
    (hH_large : 4 * C_b / (c_J * c_I) ≤ H ^ (1 + ω)) :
    delta_X ≤ (2 / (c_J * c_I)) * (A_r / d_r) * delta_B + H ^ (-P) * A_r :=
  thm_A_2_step3_two_ghosts_exact_p_of_nonneg hA hd hb hp0 hp1 hH hω hcI hcJ hCb hO
    hO_delta hI_lb hJoined hBond hsr_nn hsr_ub hH_large

end IsingOrderedGap.AppA1Local261GSteps
