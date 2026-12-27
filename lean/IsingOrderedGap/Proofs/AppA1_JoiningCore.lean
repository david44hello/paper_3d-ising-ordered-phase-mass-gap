-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Earlier material and modification notices are listed in NOTICE.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators

/-!
# Appendix A.1 Joining, Band Regularity & Local Part Eight Prop 4.1 Step 4 Core (version 3)

Self-contained algebraic and analytic lemmas for Appendix A.1 (`sec:joining`) including the
local proof of Part Eight Prop 4.1 Step 4 (dyadic step-doubling upper bound `(β - β_c) W(N) ≤ C`):
1. `local_261G_prop41_step4_dyadic`: local proof of Part Eight Prop 4.1 Step 4 — if
   `0 < f 0 < a`, `f (k + 1) ≤ M * f k`, and `f k ≤ a → f k ≤ b` with `M * b < a`, then
   `f k ≤ b` for ALL `k : ℕ` (so `(β - β_c) W(r)` can never cross from `≤ C₂ δ` to `> a`!).
2. `lem_A_3_shift_bound`: Lemma A.3 (`join:transfer`, eq. `(A.3)`) — combining the shifted-cube
   error `C₁ (v/u) A_u` and the boundary error `C₂ A_{C₂ r}` with `A_{C₂ r} ≤ C₃ A_m` and
   `A_m / A_u ≤ C₄ (u/m)^{p_-} = C₄ 2^{-p_- j}` yields `≤ C ((v/u) + 2^{-p_- j}) A_u`.
3. `thm_A_1_band_variation`: Theorem A.1 (`join:main`, Step 1(b)) — from
   `a_m ≤ C₁ H^{C₂} A_r`, `b_m ≤ C₃ N₁`, and `H^{-P₁} N₁ ≤ C₄ K^P' a_m b_m / A_m`,
   deduce `|log (a_m / A_r)| + |log (b_m / N₁)| ≤ C (1 + log H + log K)`.
4. `thm_A_1_excluded_arms`: Theorem A.1 Step 1(a) — for `n ≥ c ε log H`, `P₁ > P`, and large `L`,
   the excluded weights `C H^{-P₁} N₁ N₂` and `C e^{-L n} H^{C₁/2} N₁ N₂` are each `≤ (1/8) H^{-P} N₁ N₂`.
5. `thm_A_2_two_ghost_excluded`: Theorem A.2 Step (a) — exact `p (1 - p)` factoring for
   excluded arms, keeping `p (1 - p)` uncancelled until final division so the error is
   independent of `p (1 - p)`.
-/

@[expose] public section

open Filter Topology Finset BigOperators

namespace IsingOrderedGap.AppA1JoiningCore

/-- **Local proof of Part Eight Proposition 4.1 Step 4 (dyadic barrier induction):**
if `f : ℕ → ℝ` starts at `f 0 ≤ b`, grows by at most `f (k + 1) ≤ M * f k` at each doubling
step, and obeys the self-improvement `f k ≤ a → f k ≤ b` with `M * b ≤ a`, then `f k ≤ b`
for every `k : ℕ`! -/
theorem local_261G_prop41_step4_dyadic {a b M : ℝ} (hM : 0 ≤ M) (hMb : M * b ≤ a)
    (f : ℕ → ℝ) (h0 : f 0 ≤ b) (hstep : ∀ k, f (k + 1) ≤ M * f k)
    (himprove : ∀ k, f k ≤ a → f k ≤ b) :
    ∀ k : ℕ, f k ≤ b := by
  intro k
  induction k with
  | zero => exact h0
  | succ k ih =>
    exact himprove (k + 1) ((hstep k).trans ((mul_le_mul_of_nonneg_left ih hM).trans hMb))

/-- `lem_A_3_shift_bound` is false without `0 ≤ v / u`: taking `C₁ = 0`, `C₂ = C₃ = C₄ = 1`,
`v = -2`, `u = 1`, `pMinus = 0`, `j = 0`, `A_u = 1`, and `A_m = A_big = diff = 0` satisfies all
hypotheses while the right-hand side equals `-1 < 0 = diff`. -/
private theorem lem_A_3_shift_bound_counterexample :
    ¬ (∀ (C₁ C₂ C₃ C₄ v u pMinus A_u A_m A_big diff : ℝ) (j : ℕ),
      0 ≤ C₁ → 0 ≤ C₂ → 0 ≤ C₃ → 0 ≤ C₄ →
      0 ≤ A_u → 0 ≤ A_m →
      diff ≤ C₁ * (v / u) * A_u + C₂ * A_big →
      A_big ≤ C₃ * A_m →
      A_m ≤ C₄ * (2 : ℝ) ^ (-(pMinus * (j : ℝ))) * A_u →
      diff ≤ max C₁ (C₂ * C₃ * C₄) * (v / u + (2 : ℝ) ^ (-(pMinus * (j : ℝ)))) * A_u) := by
  intro H
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have hpow : (2 : ℝ) ^ (-((0 : ℝ) * ((0 : ℕ) : ℝ))) = 1 := by
    rw [Nat.cast_zero, mul_zero, neg_zero, Real.rpow_zero]
  have hdiff : (0 : ℝ) ≤ 0 * ((-2 : ℝ) / 1) * 1 + 1 * 0 := by norm_num
  have hbig : (0 : ℝ) ≤ 1 * 0 := by norm_num
  have hratio : (0 : ℝ) ≤ 1 * (2 : ℝ) ^ (-((0 : ℝ) * ((0 : ℕ) : ℝ))) * 1 := by
    rw [hpow]
    norm_num
  have h := H 0 1 1 1 (-2) 1 0 1 0 0 0 0 le_rfl h01 h01 h01 h01 le_rfl hdiff hbig hratio
  have hmax : max (0 : ℝ) (1 * 1 * 1) = 1 := by
    have h111 : (1 : ℝ) * 1 * 1 = 1 := by norm_num
    rw [h111, max_eq_right zero_le_one]
  rw [hmax, hpow] at h
  have hrhs : (1 : ℝ) * ((-2 : ℝ) / 1 + 1) * 1 = -1 := by norm_num
  linarith

/-- Corrected version of `lem_A_3_shift_bound` under the additional hypothesis `0 ≤ v / u`. -/
private theorem lem_A_3_shift_bound_of_nonneg {C₁ C₂ C₃ C₄ v u pMinus A_u A_m A_big diff : ℝ}
    {j : ℕ} (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hAu : 0 ≤ A_u) (hvu : 0 ≤ v / u)
    (hdiff : diff ≤ C₁ * (v / u) * A_u + C₂ * A_big)
    (hbig : A_big ≤ C₃ * A_m)
    (hratio : A_m ≤ C₄ * (2 : ℝ) ^ (-(pMinus * (j : ℝ))) * A_u) :
    diff ≤ max C₁ (C₂ * C₃ * C₄) * (v / u + (2 : ℝ) ^ (-(pMinus * (j : ℝ)))) * A_u := by
  have h1 : C₁ * (v / u) * A_u ≤ max C₁ (C₂ * C₃ * C₄) * (v / u) * A_u := by
    have hm1 : C₁ ≤ max C₁ (C₂ * C₃ * C₄) := le_max_left C₁ (C₂ * C₃ * C₄)
    have hm2 : C₁ * (v / u) ≤ max C₁ (C₂ * C₃ * C₄) * (v / u) :=
      mul_le_mul_of_nonneg_right hm1 hvu
    exact mul_le_mul_of_nonneg_right hm2 hAu
  have h2 : C₂ * A_big ≤ (C₂ * C₃ * C₄) * (2 : ℝ) ^ (-(pMinus * (j : ℝ))) * A_u := by
    have hb1 : C₂ * A_big ≤ C₂ * (C₃ * A_m) := mul_le_mul_of_nonneg_left hbig hC₂
    have hb2 : (C₂ * C₃) * A_m ≤
        (C₂ * C₃) * (C₄ * (2 : ℝ) ^ (-(pMinus * (j : ℝ))) * A_u) :=
      mul_le_mul_of_nonneg_left hratio (mul_nonneg hC₂ hC₃)
    have heq1 : C₂ * (C₃ * A_m) = (C₂ * C₃) * A_m := by ring
    have heq2 : (C₂ * C₃) * (C₄ * (2 : ℝ) ^ (-(pMinus * (j : ℝ))) * A_u) =
        (C₂ * C₃ * C₄) * (2 : ℝ) ^ (-(pMinus * (j : ℝ))) * A_u := by ring
    rw [heq1] at hb1
    rw [heq2] at hb2
    exact hb1.trans hb2
  have h3 : (C₂ * C₃ * C₄) * (2 : ℝ) ^ (-(pMinus * (j : ℝ))) * A_u ≤
      max C₁ (C₂ * C₃ * C₄) * (2 : ℝ) ^ (-(pMinus * (j : ℝ))) * A_u := by
    have hp : 0 ≤ (2 : ℝ) ^ (-(pMinus * (j : ℝ))) :=
      Real.rpow_nonneg (by norm_num) (-(pMinus * (j : ℝ)))
    have hm1 : C₂ * C₃ * C₄ ≤ max C₁ (C₂ * C₃ * C₄) := le_max_right C₁ (C₂ * C₃ * C₄)
    have hm2 : (C₂ * C₃ * C₄) * (2 : ℝ) ^ (-(pMinus * (j : ℝ))) ≤
        max C₁ (C₂ * C₃ * C₄) * (2 : ℝ) ^ (-(pMinus * (j : ℝ))) :=
      mul_le_mul_of_nonneg_right hm1 hp
    exact mul_le_mul_of_nonneg_right hm2 hAu
  have hfact : max C₁ (C₂ * C₃ * C₄) * (v / u) * A_u +
      max C₁ (C₂ * C₃ * C₄) * (2 : ℝ) ^ (-(pMinus * (j : ℝ))) * A_u =
      max C₁ (C₂ * C₃ * C₄) * (v / u + (2 : ℝ) ^ (-(pMinus * (j : ℝ)))) * A_u := by
    ring
  linarith

/-- **Lemma A.3 (`join:transfer`, eq. `(A.3)`):** shift error combining `C₁ (v / u) A_u` and
`C₂ A_big` where `A_big ≤ C₃ A_m` and `A_m ≤ C₄ * (2 : ℝ) ^ (-(pMinus * (j : ℝ))) * A_u`. -/
theorem lem_A_3_shift_bound {C₁ C₂ C₃ C₄ v u pMinus A_u A_m A_big diff : ℝ} {j : ℕ}
    (_hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (_hC₄ : 0 ≤ C₄)
    (hAu : 0 ≤ A_u) (_hAm : 0 ≤ A_m) (hvu : 0 ≤ v / u)
    (hdiff : diff ≤ C₁ * (v / u) * A_u + C₂ * A_big)
    (hbig : A_big ≤ C₃ * A_m)
    (hratio : A_m ≤ C₄ * (2 : ℝ) ^ (-(pMinus * (j : ℝ))) * A_u) :
    diff ≤ max C₁ (C₂ * C₃ * C₄) * (v / u + (2 : ℝ) ^ (-(pMinus * (j : ℝ)))) * A_u :=
  lem_A_3_shift_bound_of_nonneg hC₂ hC₃ hAu hvu hdiff hbig hratio

/-- `thm_A_1_band_variation` is false as stated because `A_m ≤ C₅ * A_r` has the reversed
direction relative to `A_r ≤ C₅ * A_m`: for any `C > 0`, taking `H = 2`, `K = 1`,
`A_r = N₁ = b_m = 1`, and `a_m = A_m = exp (-(C * (1 + log 2) + 1))` satisfies every
hypothesis while `|log (a_m / A_r)| = C * (1 + log 2) + 1 > C * (1 + log 2 + log 1)`. -/
private theorem thm_A_1_band_variation_false {C₁ C₂ C₃ C₄ C₅ P₁ P' : ℝ}
    (hC₁ : 1 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 1 ≤ C₃) (hC₄ : 1 ≤ C₄) (hC₅ : 1 ≤ C₅)
    (hP₁ : 0 ≤ P₁) :
    ¬ (∃ C : ℝ, 0 < C ∧ ∀ (H K A_r A_m N₁ a_m b_m : ℝ),
      2 ≤ H → 1 ≤ K → 0 < A_r → 0 < A_m → 0 < N₁ → 0 < a_m → 0 < b_m →
      A_m ≤ C₅ * A_r →
      a_m ≤ C₁ * H ^ C₂ * A_r →
      b_m ≤ C₃ * N₁ →
      H ^ (-P₁) * N₁ ≤ C₄ * K ^ P' * a_m * b_m / A_m →
      |Real.log (a_m / A_r)| + |Real.log (b_m / N₁)| ≤ C * (1 + Real.log H + Real.log K)) := by
  rintro ⟨C, hC, H⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1log2 : 0 < 1 + Real.log 2 := by linarith
  have hCM : 0 < C * (1 + Real.log 2) := mul_pos hC h1log2
  have hM_pos : 0 < C * (1 + Real.log 2) + 1 := by linarith
  have he_pos : 0 < Real.exp (-(C * (1 + Real.log 2) + 1)) := Real.exp_pos _
  have he_le1 : Real.exp (-(C * (1 + Real.log 2) + 1)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  have hAm : Real.exp (-(C * (1 + Real.log 2) + 1)) ≤ C₅ * 1 := by linarith
  have h2C2 : 1 ≤ (2 : ℝ) ^ C₂ := Real.one_le_rpow (by norm_num) hC₂
  have hC1_pow : 1 ≤ C₁ * (2 : ℝ) ^ C₂ := by
    have h1 : (1 : ℝ) ≤ C₁ * 1 := by linarith
    have h2 : C₁ * 1 ≤ C₁ * (2 : ℝ) ^ C₂ :=
      mul_le_mul_of_nonneg_left h2C2 (by linarith)
    exact h1.trans h2
  have ham : Real.exp (-(C * (1 + Real.log 2) + 1)) ≤ C₁ * (2 : ℝ) ^ C₂ * 1 := by linarith
  have hbm : (1 : ℝ) ≤ C₃ * 1 := by linarith
  have h2P1 : (2 : ℝ) ^ (-P₁) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have hrhs_eq :
      C₄ * (1 : ℝ) ^ P' * Real.exp (-(C * (1 + Real.log 2) + 1)) * 1 /
        Real.exp (-(C * (1 + Real.log 2) + 1)) = C₄ := by
    rw [Real.one_rpow, mul_one, mul_one, mul_div_cancel_right₀ _ (ne_of_gt he_pos)]
  have hlow :
      (2 : ℝ) ^ (-P₁) * 1 ≤
        C₄ * (1 : ℝ) ^ P' * Real.exp (-(C * (1 + Real.log 2) + 1)) * 1 /
          Real.exp (-(C * (1 + Real.log 2) + 1)) := by
    linarith
  have hconc := H 2 1 1 (Real.exp (-(C * (1 + Real.log 2) + 1))) 1
    (Real.exp (-(C * (1 + Real.log 2) + 1))) 1
    le_rfl le_rfl zero_lt_one he_pos zero_lt_one he_pos zero_lt_one
    hAm ham hbm hlow
  simp only [div_one, Real.log_exp, abs_neg, abs_of_pos hM_pos, Real.log_one, abs_zero,
    add_zero] at hconc
  linarith

/-- Corrected version of `thm_A_1_band_variation` under `A_r ≤ C₅ * A_m` (instead of the
reversed hypothesis `A_m ≤ C₅ * A_r`). -/
private theorem thm_A_1_band_variation_of_ar_le {C₁ C₂ C₃ C₄ C₅ P₁ P' : ℝ}
    (hC₁ : 1 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 1 ≤ C₃) (hC₄ : 1 ≤ C₄) (hC₅ : 1 ≤ C₅)
    (hP₁ : 0 ≤ P₁) (hP' : 0 ≤ P') :
    ∃ C : ℝ, 0 < C ∧ ∀ (H K A_r A_m N₁ a_m b_m : ℝ),
      2 ≤ H → 1 ≤ K → 0 < A_r → 0 < A_m → 0 < N₁ → 0 < a_m → 0 < b_m →
      A_r ≤ C₅ * A_m →
      a_m ≤ C₁ * H ^ C₂ * A_r →
      b_m ≤ C₃ * N₁ →
      H ^ (-P₁) * N₁ ≤ C₄ * K ^ P' * a_m * b_m / A_m →
      |Real.log (a_m / A_r)| + |Real.log (b_m / N₁)| ≤ C * (1 + Real.log H + Real.log K) := by
  let B : ℝ := Real.log C₁ + Real.log C₃ + Real.log C₄ + Real.log C₅ + C₂ + P₁ + P' + 1
  have hB_eq :
      B = Real.log C₁ + Real.log C₃ + Real.log C₄ + Real.log C₅ + C₂ + P₁ + P' + 1 := rfl
  have hlogC1 : 0 ≤ Real.log C₁ := Real.log_nonneg hC₁
  have hlogC3 : 0 ≤ Real.log C₃ := Real.log_nonneg hC₃
  have hlogC4 : 0 ≤ Real.log C₄ := Real.log_nonneg hC₄
  have hlogC5 : 0 ≤ Real.log C₅ := Real.log_nonneg hC₅
  refine ⟨2 * B, by linarith, ?_⟩
  intro H K A_r A_m N₁ a_m b_m hH hK hAr hAm hN₁ ham hbm hAr_le ham_le hbm_le hlower
  have hH_pos : 0 < H := by linarith
  have hH_gt1 : 1 < H := by linarith
  have hK_pos : 0 < K := by linarith
  have hlogH_nonneg : 0 ≤ Real.log H := le_of_lt (Real.log_pos hH_gt1)
  have hlogK_nonneg : 0 ≤ Real.log K := Real.log_nonneg hK
  have hC1_pos : 0 < C₁ := by linarith
  have hC3_pos : 0 < C₃ := by linarith
  have hC4_pos : 0 < C₄ := by linarith
  have hC5_pos : 0 < C₅ := by linarith
  have hHC2_pos : 0 < H ^ C₂ := Real.rpow_pos_of_pos hH_pos C₂
  have hHP1_pos : 0 < H ^ (-P₁) := Real.rpow_pos_of_pos hH_pos (-P₁)
  have hKP_pos : 0 < K ^ P' := Real.rpow_pos_of_pos hK_pos P'
  have hu1 : Real.log (a_m / A_r) ≤ Real.log C₁ + C₂ * Real.log H := by
    have ham_div : a_m / A_r ≤ C₁ * H ^ C₂ := (div_le_iff₀ hAr).mpr ham_le
    have hlog := Real.log_le_log (div_pos ham hAr) ham_div
    rw [Real.log_mul (ne_of_gt hC1_pos) (ne_of_gt hHC2_pos), Real.log_rpow hH_pos] at hlog
    exact hlog
  have hu2 : Real.log (b_m / N₁) ≤ Real.log C₃ :=
    Real.log_le_log (div_pos hbm hN₁) ((div_le_iff₀ hN₁).mpr hbm_le)
  have hlow2 : H ^ (-P₁) * N₁ * A_r ≤ C₅ * (C₄ * K ^ P' * a_m * b_m) := by
    have hlow1 : H ^ (-P₁) * N₁ * A_m ≤ C₄ * K ^ P' * a_m * b_m := (le_div_iff₀ hAm).mp hlower
    have hHP1_N1_nonneg : 0 ≤ H ^ (-P₁) * N₁ :=
      mul_nonneg (le_of_lt hHP1_pos) (le_of_lt hN₁)
    have step1 : H ^ (-P₁) * N₁ * A_r ≤ H ^ (-P₁) * N₁ * (C₅ * A_m) :=
      mul_le_mul_of_nonneg_left hAr_le hHP1_N1_nonneg
    have step2 : C₅ * (H ^ (-P₁) * N₁ * A_m) ≤ C₅ * (C₄ * K ^ P' * a_m * b_m) :=
      mul_le_mul_of_nonneg_left hlow1 (le_of_lt hC5_pos)
    have heq : H ^ (-P₁) * N₁ * (C₅ * A_m) = C₅ * (H ^ (-P₁) * N₁ * A_m) := by ring
    rw [heq] at step1
    exact step1.trans step2
  have hlhs_pos : 0 < H ^ (-P₁) * N₁ * A_r := mul_pos (mul_pos hHP1_pos hN₁) hAr
  have hlog_lhs : Real.log (H ^ (-P₁) * N₁ * A_r) =
      -(P₁ * Real.log H) + Real.log N₁ + Real.log A_r := by
    rw [Real.log_mul (ne_of_gt (mul_pos hHP1_pos hN₁)) (ne_of_gt hAr),
      Real.log_mul (ne_of_gt hHP1_pos) (ne_of_gt hN₁),
      Real.log_rpow hH_pos, neg_mul]
  have hl1 : -(P₁ * Real.log H) + Real.log N₁ + Real.log A_r ≤
      Real.log C₃ + Real.log C₄ + Real.log C₅ + P' * Real.log K +
        Real.log a_m + Real.log N₁ := by
    have hlow_a : H ^ (-P₁) * N₁ * A_r ≤ C₃ * C₄ * C₅ * K ^ P' * a_m * N₁ := by
      have hcoef : 0 ≤ C₅ * (C₄ * K ^ P' * a_m) :=
        mul_nonneg (le_of_lt hC5_pos)
          (mul_nonneg (mul_nonneg (le_of_lt hC4_pos) (le_of_lt hKP_pos)) (le_of_lt ham))
      have hmul : (C₅ * (C₄ * K ^ P' * a_m)) * b_m ≤
          (C₅ * (C₄ * K ^ P' * a_m)) * (C₃ * N₁) :=
        mul_le_mul_of_nonneg_left hbm_le hcoef
      have heq1 : C₅ * (C₄ * K ^ P' * a_m * b_m) = (C₅ * (C₄ * K ^ P' * a_m)) * b_m := by ring
      have heq2 : (C₅ * (C₄ * K ^ P' * a_m)) * (C₃ * N₁) =
          C₃ * C₄ * C₅ * K ^ P' * a_m * N₁ := by ring
      have hlow2' := hlow2
      rw [heq1] at hlow2'
      rw [heq2] at hmul
      exact hlow2'.trans hmul
    have hp1 : 0 < C₃ * C₄ := mul_pos hC3_pos hC4_pos
    have hp2 : 0 < C₃ * C₄ * C₅ := mul_pos hp1 hC5_pos
    have hp3 : 0 < C₃ * C₄ * C₅ * K ^ P' := mul_pos hp2 hKP_pos
    have hp4 : 0 < C₃ * C₄ * C₅ * K ^ P' * a_m := mul_pos hp3 ham
    have hlog := Real.log_le_log hlhs_pos hlow_a
    rw [hlog_lhs,
      Real.log_mul (ne_of_gt hp4) (ne_of_gt hN₁),
      Real.log_mul (ne_of_gt hp3) (ne_of_gt ham),
      Real.log_mul (ne_of_gt hp2) (ne_of_gt hKP_pos),
      Real.log_mul (ne_of_gt hp1) (ne_of_gt hC5_pos),
      Real.log_mul (ne_of_gt hC3_pos) (ne_of_gt hC4_pos),
      Real.log_rpow hK_pos] at hlog
    exact hlog
  have hl2 : -(P₁ * Real.log H) + Real.log N₁ + Real.log A_r ≤
      Real.log C₁ + Real.log C₄ + Real.log C₅ + C₂ * Real.log H +
        P' * Real.log K + Real.log b_m + Real.log A_r := by
    have hlow_b : H ^ (-P₁) * N₁ * A_r ≤ C₁ * C₄ * C₅ * H ^ C₂ * K ^ P' * b_m * A_r := by
      have hcoef : 0 ≤ C₅ * (C₄ * K ^ P' * b_m) :=
        mul_nonneg (le_of_lt hC5_pos)
          (mul_nonneg (mul_nonneg (le_of_lt hC4_pos) (le_of_lt hKP_pos)) (le_of_lt hbm))
      have hmul : (C₅ * (C₄ * K ^ P' * b_m)) * a_m ≤
          (C₅ * (C₄ * K ^ P' * b_m)) * (C₁ * H ^ C₂ * A_r) :=
        mul_le_mul_of_nonneg_left ham_le hcoef
      have heq1 : C₅ * (C₄ * K ^ P' * a_m * b_m) = (C₅ * (C₄ * K ^ P' * b_m)) * a_m := by ring
      have heq2 : (C₅ * (C₄ * K ^ P' * b_m)) * (C₁ * H ^ C₂ * A_r) =
          C₁ * C₄ * C₅ * H ^ C₂ * K ^ P' * b_m * A_r := by ring
      have hlow2' := hlow2
      rw [heq1] at hlow2'
      rw [heq2] at hmul
      exact hlow2'.trans hmul
    have hq1 : 0 < C₁ * C₄ := mul_pos hC1_pos hC4_pos
    have hq2 : 0 < C₁ * C₄ * C₅ := mul_pos hq1 hC5_pos
    have hq3 : 0 < C₁ * C₄ * C₅ * H ^ C₂ := mul_pos hq2 hHC2_pos
    have hq4 : 0 < C₁ * C₄ * C₅ * H ^ C₂ * K ^ P' := mul_pos hq3 hKP_pos
    have hq5 : 0 < C₁ * C₄ * C₅ * H ^ C₂ * K ^ P' * b_m := mul_pos hq4 hbm
    have hlog := Real.log_le_log hlhs_pos hlow_b
    rw [hlog_lhs,
      Real.log_mul (ne_of_gt hq5) (ne_of_gt hAr),
      Real.log_mul (ne_of_gt hq4) (ne_of_gt hbm),
      Real.log_mul (ne_of_gt hq3) (ne_of_gt hKP_pos),
      Real.log_mul (ne_of_gt hq2) (ne_of_gt hHC2_pos),
      Real.log_mul (ne_of_gt hq1) (ne_of_gt hC5_pos),
      Real.log_mul (ne_of_gt hC1_pos) (ne_of_gt hC4_pos),
      Real.log_rpow hH_pos,
      Real.log_rpow hK_pos] at hlog
    exact hlog
  have hB_nonneg : 0 ≤ B := by linarith
  have hBK_nonneg : 0 ≤ B * Real.log K := mul_nonneg hB_nonneg hlogK_nonneg
  have hBK : P' * Real.log K ≤ B * Real.log K :=
    mul_le_mul_of_nonneg_right (by linarith) hlogK_nonneg
  have hB_expand : B * (1 + Real.log H + Real.log K) =
      B + B * Real.log H + B * Real.log K := by ring
  have habs_a : |Real.log (a_m / A_r)| ≤ B * (1 + Real.log H + Real.log K) := by
    refine abs_le.mpr ⟨?_, ?_⟩
    · have hlog_div_a : Real.log (a_m / A_r) = Real.log a_m - Real.log A_r :=
        Real.log_div (ne_of_gt ham) (ne_of_gt hAr)
      have hBH_P1 : P₁ * Real.log H ≤ B * Real.log H :=
        mul_le_mul_of_nonneg_right (by linarith) hlogH_nonneg
      linarith
    · have hBH_C2 : C₂ * Real.log H ≤ B * Real.log H :=
        mul_le_mul_of_nonneg_right (by linarith) hlogH_nonneg
      linarith
  have habs_b : |Real.log (b_m / N₁)| ≤ B * (1 + Real.log H + Real.log K) := by
    refine abs_le.mpr ⟨?_, ?_⟩
    · have hlog_div_b : Real.log (b_m / N₁) = Real.log b_m - Real.log N₁ :=
        Real.log_div (ne_of_gt hbm) (ne_of_gt hN₁)
      have hBH_sum : P₁ * Real.log H + C₂ * Real.log H ≤ B * Real.log H := by
        have hsum_eq : P₁ * Real.log H + C₂ * Real.log H = (P₁ + C₂) * Real.log H := by ring
        rw [hsum_eq]
        exact mul_le_mul_of_nonneg_right (by linarith) hlogH_nonneg
      linarith
    · have hBH_nonneg : 0 ≤ B * Real.log H := mul_nonneg hB_nonneg hlogH_nonneg
      linarith
  have htwoB : B * (1 + Real.log H + Real.log K) + B * (1 + Real.log H + Real.log K) =
      (2 * B) * (1 + Real.log H + Real.log K) := by ring
  linarith

/-- **Theorem A.1 (`join:main`, Step 1(b)) row log-variation:**
if `0 < a_m ≤ C₁ H^{C₂} A_r`, `0 < b_m ≤ C₃ N₁`, `A_r ≤ C₅ A_m`, `1 ≤ K`, `H ≥ 2`,
and `H^{-P₁} N₁ ≤ C₄ K^{P'} a_m b_m / A_m`, then
`|Real.log (a_m / A_r)| + |Real.log (b_m / N₁)|` is bounded by `C * (1 + Real.log H + Real.log K)`. -/
theorem thm_A_1_band_variation {C₁ C₂ C₃ C₄ C₅ P₁ P' : ℝ}
    (hC₁ : 1 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 1 ≤ C₃) (hC₄ : 1 ≤ C₄) (hC₅ : 1 ≤ C₅)
    (hP₁ : 0 ≤ P₁) (hP' : 0 ≤ P') :
    ∃ C : ℝ, 0 < C ∧ ∀ (H K A_r A_m N₁ a_m b_m : ℝ),
      2 ≤ H → 1 ≤ K → 0 < A_r → 0 < A_m → 0 < N₁ → 0 < a_m → 0 < b_m →
      A_r ≤ C₅ * A_m →
      a_m ≤ C₁ * H ^ C₂ * A_r →
      b_m ≤ C₃ * N₁ →
      H ^ (-P₁) * N₁ ≤ C₄ * K ^ P' * a_m * b_m / A_m →
      |Real.log (a_m / A_r)| + |Real.log (b_m / N₁)| ≤ C * (1 + Real.log H + Real.log K) :=
  thm_A_1_band_variation_of_ar_le hC₁ hC₂ hC₃ hC₄ hC₅ hP₁ hP'

/-- **Theorem A.1 Step 1(a) & Theorem A.2 Step (a) excluded-arm decay:**
for `ε > 0`, `P ≥ 1`, `C₁ ≥ 1`, `c_n > 0`, `C₀ > 0`, choosing `P₁ = P + C₁ + 2` and `L` large
in terms of `ε, c_n, P, C₁`, every `H ≥ H₀` with `n ≥ c_n * ε * Real.log H` satisfies
`C₀ * H ^ (-P₁ + C₁ / 2) + C₀ * Real.exp (-(L * n)) * H ^ (C₁ / 2) ≤ (1 / 4) * H ^ (-P)`. -/
theorem thm_A_1_2_excluded_arms {ε P C₁ c_n C₀ : ℝ}
    (hε : 0 < ε) (hP : 1 ≤ P) (hC₁ : 1 ≤ C₁) (hcn : 0 < c_n) (hC₀ : 0 < C₀) :
    ∃ P₁ L H₀ : ℝ, P < P₁ ∧ 1 ≤ L ∧ 2 ≤ H₀ ∧
      ∀ (H n : ℝ), H₀ ≤ H → c_n * ε * Real.log H ≤ n →
        C₀ * H ^ (-P₁ + C₁ / 2) + C₀ * Real.exp (-(L * n)) * H ^ (C₁ / 2) ≤
          (1 / 4 : ℝ) * H ^ (-P) := by
  have hnum : 0 < P + C₁ / 2 + 1 := by linarith
  have hden : 0 < c_n * ε := mul_pos hcn hε
  have hdiv : 0 < (P + C₁ / 2 + 1) / (c_n * ε) := div_pos hnum hden
  refine ⟨P + C₁ / 2 + 1, 1 + (P + C₁ / 2 + 1) / (c_n * ε), 2 + 8 * C₀, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · intro H n hH hn
    have hH_pos : 0 < H := by linarith
    have hH_gt1 : 1 < H := by linarith
    have hlogH : 0 < Real.log H := Real.log_pos hH_gt1
    have hprod_nonneg : 0 ≤ c_n * ε * Real.log H :=
      mul_nonneg (le_of_lt hden) (le_of_lt hlogH)
    have hL_nonneg : 0 ≤ 1 + (P + C₁ / 2 + 1) / (c_n * ε) := by linarith
    have hL_ge : (P + C₁ / 2 + 1) / (c_n * ε) ≤ 1 + (P + C₁ / 2 + 1) / (c_n * ε) := by
      linarith
    have hLn1 : ((P + C₁ / 2 + 1) / (c_n * ε)) * (c_n * ε * Real.log H) ≤
        (1 + (P + C₁ / 2 + 1) / (c_n * ε)) * (c_n * ε * Real.log H) :=
      mul_le_mul_of_nonneg_right hL_ge hprod_nonneg
    have hLn2 : (1 + (P + C₁ / 2 + 1) / (c_n * ε)) * (c_n * ε * Real.log H) ≤
        (1 + (P + C₁ / 2 + 1) / (c_n * ε)) * n :=
      mul_le_mul_of_nonneg_left hn hL_nonneg
    have hcancel : ((P + C₁ / 2 + 1) / (c_n * ε)) * (c_n * ε * Real.log H) =
        (P + C₁ / 2 + 1) * Real.log H := by
      rw [← mul_assoc, div_mul_cancel₀ _ (ne_of_gt hden)]
    have hLn : (P + C₁ / 2 + 1) * Real.log H ≤
        (1 + (P + C₁ / 2 + 1) / (c_n * ε)) * n := by
      rw [← hcancel]
      exact hLn1.trans hLn2
    have hexp_eq : -((P + C₁ / 2 + 1) * Real.log H) = Real.log H * (-P - C₁ / 2 - 1) := by
      ring
    have hexp_arg : -((1 + (P + C₁ / 2 + 1) / (c_n * ε)) * n) ≤
        Real.log H * (-P - C₁ / 2 - 1) := by
      rw [← hexp_eq]
      exact neg_le_neg hLn
    have hexp : Real.exp (-((1 + (P + C₁ / 2 + 1) / (c_n * ε)) * n)) ≤
        H ^ (-P - C₁ / 2 - 1) := by
      rw [Real.rpow_def_of_pos hH_pos]
      exact Real.exp_le_exp.mpr hexp_arg
    have hH_half_nonneg : 0 ≤ H ^ (C₁ / 2) :=
      le_of_lt (Real.rpow_pos_of_pos hH_pos (C₁ / 2))
    have hterm2_rpow :
        Real.exp (-((1 + (P + C₁ / 2 + 1) / (c_n * ε)) * n)) * H ^ (C₁ / 2) ≤
          H ^ (-P - 1) := by
      have hmul :
          Real.exp (-((1 + (P + C₁ / 2 + 1) / (c_n * ε)) * n)) * H ^ (C₁ / 2) ≤
            H ^ (-P - C₁ / 2 - 1) * H ^ (C₁ / 2) :=
        mul_le_mul_of_nonneg_right hexp hH_half_nonneg
      have hexp2 : -P - C₁ / 2 - 1 + C₁ / 2 = -P - 1 := by ring
      have hadd : H ^ (-P - C₁ / 2 - 1) * H ^ (C₁ / 2) = H ^ (-P - 1) := by
        rw [← Real.rpow_add hH_pos, hexp2]
      rwa [hadd] at hmul
    have hterm2 :
        C₀ * Real.exp (-((1 + (P + C₁ / 2 + 1) / (c_n * ε)) * n)) * H ^ (C₁ / 2) ≤
          C₀ * H ^ (-P - 1) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hterm2_rpow (le_of_lt hC₀)
    have hexp1 : -(P + C₁ / 2 + 1) + C₁ / 2 = -P - 1 := by ring
    have hterm1 : C₀ * H ^ (-(P + C₁ / 2 + 1) + C₁ / 2) = C₀ * H ^ (-P - 1) := by
      rw [hexp1]
    have hsplit : H ^ (-P - 1) = H⁻¹ * H ^ (-P) := by
      have hsub : -P - 1 = (-1 : ℝ) + (-P) := by ring
      rw [hsub, Real.rpow_add hH_pos, Real.rpow_neg_one]
    have h2C₀ : (2 * C₀) * H⁻¹ ≤ (1 / 4 : ℝ) := by
      rw [← div_eq_mul_inv, div_le_iff₀ hH_pos]
      linarith
    have hHP_nonneg : 0 ≤ H ^ (-P) := le_of_lt (Real.rpow_pos_of_pos hH_pos (-P))
    have hbound : (2 * C₀) * (H⁻¹ * H ^ (-P)) ≤ (1 / 4 : ℝ) * H ^ (-P) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h2C₀ hHP_nonneg
    have hsum : C₀ * H ^ (-(P + C₁ / 2 + 1) + C₁ / 2) +
        C₀ * Real.exp (-((1 + (P + C₁ / 2 + 1) / (c_n * ε)) * n)) * H ^ (C₁ / 2) ≤
        (2 * C₀) * (H⁻¹ * H ^ (-P)) := by
      rw [hterm1]
      have htwo : C₀ * H ^ (-P - 1) + C₀ * H ^ (-P - 1) =
          (2 * C₀) * (H⁻¹ * H ^ (-P)) := by
        rw [hsplit]
        ring
      linarith
    exact hsum.trans hbound

end IsingOrderedGap.AppA1JoiningCore
