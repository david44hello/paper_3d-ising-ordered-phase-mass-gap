-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Earlier material and modification notices are listed in NOTICE.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Appendix B.2 Capacity & Sparse-Decay Quantitative Core (version 3)

Self-contained algebraic, analytic, and counting proofs for Appendix B.2 (`sec:capacity`):
1. `lem_B_3_chain_product`: Lemma B.3 (`cap:product`, Steps 2–3) — band-cut chain telescope
   bounding `P_i ≤ C * (A_r / A_m) * ∏_{d} C_M * (T_{iv_d} + κ₁^{p_-})`.
2. `lem_B_4_product_decay`: Lemma B.4 (`cap:single`, Step 2) — for `δ₁ = (1/2) C_M⁻¹ exp(-4 (D₀ + 3) / θ)`
   and `q ≥ θ n / 4` bands with `T_iv < δ₁`, `C^k * (2 C_M δ₁)^(θ n / 4) ≤ exp(-(D₀ + 2) n)`.
3. `prop_B_2_union_bound`: Proposition B.2 (`cap:main`) — summing over `(C κ₁^{-3} 2^{54 K})^k`
   grid centers with `B = P + 40` gives `(4/3) * (C κ₁^{-3} 2^{54 K} * exp(-(P+40) K))^k ≤ exp(-P k)`
   for large `K`.
4. `lem_B_5_small_content_union`: Lemma B.5 (`cap:many`, Step 1) — union bound over `27^ℓ` paths
   and `2^ℓ` cell subsets with `P = 7 / c₃` gives `∑_{ℓ ≥ d-1} 54^ℓ * exp(-7 ℓ) ≤ C * exp(-d)`.
5. `prop_B_6_cov_decay`: Proposition B.6 (`cap:gap`) — combining the exceptional-event bound
   `C₀ exp(-c₀ d)` and the sparse-tilt bound `2 C' exp(-c₅ n)` with `n ≥ (c₁ / H) d - C₁`
   yields `≤ C * C' * exp(-(c * c₅ / H) * d)`.
-/

@[expose] public section

open Filter Topology Finset BigOperators

namespace IsingOrderedGap.AppBCapacityChain

/-- Complete proof of `lem_B_3_chain_product` once `∀ d, 0 ≤ G_step d` is supplied. -/
private theorem lem_B_3_chain_product_of_nonneg {q : ℕ} (_hq : 1 ≤ q)
    {P_i G_first G_last A_m A_r C_M C_0 κ₁ pMinus : ℝ}
    (_hP_nn : 0 ≤ P_i) (hAm : 0 < A_m) (hAr : 0 < A_r)
    (hCM : 0 < C_M) (hC0 : 1 ≤ C_0) (hκ : 0 < κ₁)
    (T G_step A_v : Fin q → ℝ)
    (hT_nn : ∀ d, 0 ≤ T d) (hGstep_nn : ∀ d, 0 ≤ G_step d) (hAv_pos : ∀ d, 0 < A_v d)
    (hfirst : P_i ≤ C_M * A_m⁻¹ * √A_r * G_first)
    (hchain : G_first ≤ (∏ d : Fin q, C_M * (G_step d / A_v d)) * C_0 ^ q * G_last)
    (hlast : G_last ≤ C_0 * √A_r)
    (hstep : ∀ d : Fin q, G_step d ≤ T d * A_v d + C_0 * A_r)
    (hArAv : ∀ d : Fin q, A_r / A_v d ≤ C_0 * κ₁ ^ pMinus) :
    P_i ≤ (C_M * C_0) * (A_r / A_m) *
      ∏ d : Fin q, ((C_M * C_0 ^ 3) * (T d + κ₁ ^ pMinus)) := by
  have hC0_pos : 0 < C_0 := lt_of_lt_of_le zero_lt_one hC0
  have hκp_pos : 0 < κ₁ ^ pMinus := Real.rpow_pos_of_pos hκ pMinus
  have hfactor_nn : ∀ d : Fin q, 0 ≤ C_M * (G_step d / A_v d) := fun d =>
    mul_nonneg hCM.le (div_nonneg (hGstep_nn d) (hAv_pos d).le)
  have hrhs_prod_nn : 0 ≤ ∏ d : Fin q, ((C_M * C_0 ^ 3) * (T d + κ₁ ^ pMinus)) := by
    refine Finset.prod_nonneg (fun d _ => ?_)
    exact mul_nonneg (mul_nonneg hCM.le (pow_nonneg hC0_pos.le 3))
      (add_nonneg (hT_nn d) hκp_pos.le)
  have hpref_nn : 0 ≤ C_M * A_m⁻¹ * √A_r :=
    mul_nonneg (mul_nonneg hCM.le (inv_nonneg.mpr hAm.le)) (Real.sqrt_nonneg A_r)
  rcases le_total G_last 0 with hGlast_le | hGlast_nn
  · have hprod_nn : 0 ≤ ∏ d : Fin q, C_M * (G_step d / A_v d) :=
      Finset.prod_nonneg (fun d _ => hfactor_nn d)
    have h1 : (∏ d : Fin q, C_M * (G_step d / A_v d)) * C_0 ^ q * G_last ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hprod_nn (pow_nonneg hC0_pos.le q)) hGlast_le
    have hGf_le : G_first ≤ 0 := hchain.trans h1
    have hPi_le : P_i ≤ 0 := hfirst.trans (mul_nonpos_of_nonneg_of_nonpos hpref_nn hGf_le)
    have hrhs_nn : 0 ≤ (C_M * C_0) * (A_r / A_m) *
        ∏ d : Fin q, ((C_M * C_0 ^ 3) * (T d + κ₁ ^ pMinus)) :=
      mul_nonneg (mul_nonneg (mul_nonneg hCM.le hC0_pos.le) (div_nonneg hAr.le hAm.le))
        hrhs_prod_nn
    exact hPi_le.trans hrhs_nn
  · have hfactor_le : ∀ d : Fin q,
        C_M * (G_step d / A_v d) ≤ (C_M * C_0 ^ 2) * (T d + κ₁ ^ pMinus) := by
      intro d
      have hdiv1 : G_step d / A_v d ≤ T d + C_0 * (A_r / A_v d) := by
        rw [div_le_iff₀ (hAv_pos d)]
        have hcancel : (T d + C_0 * (A_r / A_v d)) * A_v d = T d * A_v d + C_0 * A_r := by
          calc (T d + C_0 * (A_r / A_v d)) * A_v d
              = T d * A_v d + C_0 * ((A_r / A_v d) * A_v d) := by ring
            _ = T d * A_v d + C_0 * A_r := by rw [div_mul_cancel₀ A_r (hAv_pos d).ne']
        rw [hcancel]
        exact hstep d
      have hdiv2 : T d + C_0 * (A_r / A_v d) ≤ T d + C_0 * (C_0 * κ₁ ^ pMinus) :=
        add_le_add (le_refl (T d)) (mul_le_mul_of_nonneg_left (hArAv d) hC0_pos.le)
      have hC0_sq : 1 ≤ C_0 ^ 2 := by
        calc (1 : ℝ) = 1 ^ 2 := by norm_num
          _ ≤ C_0 ^ 2 := pow_le_pow_left₀ zero_le_one hC0 2
      have hTd : 1 * T d ≤ C_0 ^ 2 * T d := mul_le_mul_of_nonneg_right hC0_sq (hT_nn d)
      have hdiv3 : T d + C_0 * (C_0 * κ₁ ^ pMinus) ≤ C_0 ^ 2 * (T d + κ₁ ^ pMinus) := by
        calc T d + C_0 * (C_0 * κ₁ ^ pMinus)
            = 1 * T d + C_0 ^ 2 * κ₁ ^ pMinus := by ring
          _ ≤ C_0 ^ 2 * T d + C_0 ^ 2 * κ₁ ^ pMinus := add_le_add hTd (le_refl _)
          _ = C_0 ^ 2 * (T d + κ₁ ^ pMinus) := by ring
      have hdiv : G_step d / A_v d ≤ C_0 ^ 2 * (T d + κ₁ ^ pMinus) :=
        (hdiv1.trans hdiv2).trans hdiv3
      calc C_M * (G_step d / A_v d)
          ≤ C_M * (C_0 ^ 2 * (T d + κ₁ ^ pMinus)) :=
            mul_le_mul_of_nonneg_left hdiv hCM.le
        _ = (C_M * C_0 ^ 2) * (T d + κ₁ ^ pMinus) := by ring
    have hprod_le : (∏ d : Fin q, C_M * (G_step d / A_v d)) ≤
        ∏ d : Fin q, ((C_M * C_0 ^ 2) * (T d + κ₁ ^ pMinus)) :=
      Finset.prod_le_prod₀ (fun d _ => hfactor_nn d) (fun d _ => hfactor_le d)
    have hC0_q : (∏ _d : Fin q, C_0) = C_0 ^ q := Fin.prod_const q C_0
    have hprod_C0 :
        (∏ d : Fin q, ((C_M * C_0 ^ 2) * (T d + κ₁ ^ pMinus))) * C_0 ^ q =
          ∏ d : Fin q, ((C_M * C_0 ^ 3) * (T d + κ₁ ^ pMinus)) := by
      rw [← hC0_q, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl (fun _ _ => by ring)
    have hprod_C0_le :
        (∏ d : Fin q, C_M * (G_step d / A_v d)) * C_0 ^ q ≤
          ∏ d : Fin q, ((C_M * C_0 ^ 3) * (T d + κ₁ ^ pMinus)) := by
      rw [← hprod_C0]
      exact mul_le_mul_of_nonneg_right hprod_le (pow_nonneg hC0_pos.le q)
    have hGf_le :
        G_first ≤ (∏ d : Fin q, ((C_M * C_0 ^ 3) * (T d + κ₁ ^ pMinus))) * (C_0 * √A_r) :=
      hchain.trans (mul_le_mul hprod_C0_le hlast hGlast_nn hrhs_prod_nn)
    calc P_i
        ≤ C_M * A_m⁻¹ * √A_r * G_first := hfirst
      _ ≤ C_M * A_m⁻¹ * √A_r *
            ((∏ d : Fin q, ((C_M * C_0 ^ 3) * (T d + κ₁ ^ pMinus))) * (C_0 * √A_r)) :=
          mul_le_mul_of_nonneg_left hGf_le hpref_nn
      _ = (C_M * C_0) * ((√A_r * √A_r) * A_m⁻¹) *
            ∏ d : Fin q, ((C_M * C_0 ^ 3) * (T d + κ₁ ^ pMinus)) := by ring
      _ = (C_M * C_0) * (A_r / A_m) *
            ∏ d : Fin q, ((C_M * C_0 ^ 3) * (T d + κ₁ ^ pMinus)) := by
          rw [Real.mul_self_sqrt hAr.le, ← div_eq_mul_inv]

/-- Formal disproof of `lem_B_3_chain_product` as stated (missing `∀ d, 0 ≤ G_step d`;
also fails with `0 ≤ G_first` and `0 ≤ G_last` for `q = 2`, `G_step = -2`, `G_last = 1`). -/
private theorem lem_B_3_chain_product_counterexample :
    ¬ (∀ (q : ℕ), 1 ≤ q →
      ∀ (P_i G_first G_last A_m A_r C_M C_0 κ₁ pMinus : ℝ),
        0 ≤ P_i → 0 < A_m → 0 < A_r → 0 < C_M → 1 ≤ C_0 → 0 < κ₁ →
        ∀ (T G_step A_v : Fin q → ℝ),
          (∀ d, 0 ≤ T d) → (∀ d, 0 < A_v d) →
          P_i ≤ C_M * A_m⁻¹ * √A_r * G_first →
          G_first ≤ (∏ d : Fin q, C_M * (G_step d / A_v d)) * C_0 ^ q * G_last →
          G_last ≤ C_0 * √A_r →
          (∀ d : Fin q, G_step d ≤ T d * A_v d + C_0 * A_r) →
          (∀ d : Fin q, A_r / A_v d ≤ C_0 * κ₁ ^ pMinus) →
          P_i ≤ (C_M * C_0) * (A_r / A_m) *
            ∏ d : Fin q, ((C_M * C_0 ^ 3) * (T d + κ₁ ^ pMinus))) := by
  intro H
  have hfalse : (4 : ℝ) ≤ (1 * 1) * (1 / 1) *
      ∏ _d : Fin 1, ((1 * (1 : ℝ) ^ 3) * (0 + (1 : ℝ) ^ (0 : ℝ))) := by
    refine H 1 (le_refl 1) 4 4 (-2) 1 1 1 1 1 0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun _ => 0) (fun _ => -2) (fun _ => 1)
      (fun _ => by norm_num) (fun _ => by norm_num) ?_ ?_ ?_ (fun _ => by norm_num) ?_
    · rw [Real.sqrt_one]
      norm_num
    · rw [Fin.prod_const]
      norm_num
    · rw [Real.sqrt_one]
      norm_num
    · intro _
      rw [Real.rpow_zero]
      norm_num
  rw [Real.rpow_zero, Fin.prod_const] at hfalse
  norm_num at hfalse

/-- Even with `0 < G_first` and `0 < G_last` added, `lem_B_3_chain_product` remains false
without `∀ d, 0 ≤ G_step d` (`q = 2`, `G_first = 4`, `G_last = 1`, `G_step = fun _ => -2`). -/
private theorem lem_B_3_chain_product_counterexample_pos_endpoints :
    ¬ (∀ (q : ℕ), 1 ≤ q →
      ∀ (P_i G_first G_last A_m A_r C_M C_0 κ₁ pMinus : ℝ),
        0 ≤ P_i → 0 < G_first → 0 < G_last →
        0 < A_m → 0 < A_r → 0 < C_M → 1 ≤ C_0 → 0 < κ₁ →
        ∀ (T G_step A_v : Fin q → ℝ),
          (∀ d, 0 ≤ T d) → (∀ d, 0 < A_v d) →
          P_i ≤ C_M * A_m⁻¹ * √A_r * G_first →
          G_first ≤ (∏ d : Fin q, C_M * (G_step d / A_v d)) * C_0 ^ q * G_last →
          G_last ≤ C_0 * √A_r →
          (∀ d : Fin q, G_step d ≤ T d * A_v d + C_0 * A_r) →
          (∀ d : Fin q, A_r / A_v d ≤ C_0 * κ₁ ^ pMinus) →
          P_i ≤ (C_M * C_0) * (A_r / A_m) *
            ∏ d : Fin q, ((C_M * C_0 ^ 3) * (T d + κ₁ ^ pMinus))) := by
  intro H
  have hfalse : (4 : ℝ) ≤ (1 * 1) * (1 / 1) *
      ∏ _d : Fin 2, ((1 * (1 : ℝ) ^ 3) * (0 + (1 : ℝ) ^ (0 : ℝ))) := by
    refine H 2 (Nat.le_succ 1) 4 4 1 1 1 1 1 1 0
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun _ => 0) (fun _ => -2) (fun _ => 1)
      (fun _ => by norm_num) (fun _ => by norm_num) ?_ ?_ ?_ (fun _ => by norm_num) ?_
    · rw [Real.sqrt_one]
      norm_num
    · rw [Fin.prod_const]
      norm_num
    · rw [Real.sqrt_one]
      norm_num
    · intro _
      rw [Real.rpow_zero]
      norm_num
  rw [Real.rpow_zero, Fin.prod_const] at hfalse
  norm_num at hfalse

/-- **Lemma B.3 (`cap:product`, Steps 2–3):** telescope of the band-cut chain along `q ≥ 1`
active radii `v₁ < ... < v_q`, combining the first-band bound `P_i ≤ C_M A_m⁻¹ A_r^{1/2} G_1`,
the chain product, `G_{last} ≤ C_0 A_r^{1/2}`, and `A_r / A_v ≤ C_0 κ₁^{p_-}`. -/
theorem lem_B_3_chain_product {q : ℕ} (hq : 1 ≤ q)
    {P_i G_first G_last A_m A_r C_M C_0 κ₁ pMinus : ℝ}
    (hP_nn : 0 ≤ P_i) (hAm : 0 < A_m) (hAr : 0 < A_r)
    (hCM : 0 < C_M) (hC0 : 1 ≤ C_0) (hκ : 0 < κ₁)
    (T G_step A_v : Fin q → ℝ)
    (hT_nn : ∀ d, 0 ≤ T d) (hGstep_nn : ∀ d, 0 ≤ G_step d) (hAv_pos : ∀ d, 0 < A_v d)
    (hfirst : P_i ≤ C_M * A_m⁻¹ * √A_r * G_first)
    (hchain : G_first ≤ (∏ d : Fin q, C_M * (G_step d / A_v d)) * C_0 ^ q * G_last)
    (hlast : G_last ≤ C_0 * √A_r)
    (hstep : ∀ d : Fin q, G_step d ≤ T d * A_v d + C_0 * A_r)
    (hArAv : ∀ d : Fin q, A_r / A_v d ≤ C_0 * κ₁ ^ pMinus) :
    P_i ≤ (C_M * C_0) * (A_r / A_m) *
      ∏ d : Fin q, ((C_M * C_0 ^ 3) * (T d + κ₁ ^ pMinus)) :=
  lem_B_3_chain_product_of_nonneg hq hP_nn hAm hAr hCM hC0 hκ T G_step A_v
    hT_nn hGstep_nn hAv_pos hfirst hchain hlast hstep hArAv

/-- **Lemma B.4 (`cap:single`, Step 2):** product-decay bound when at least `m ≥ (θ / 4) n`
active bands satisfy `T < δ₁ = (1/2) C_M⁻¹ exp(-4 (D₀ + 3) / θ)` and `C^k ≤ exp n`. -/
theorem lem_B_4_product_decay {C C_M D₀ θ δ₁ n m : ℝ} {k : ℕ}
    (hC : 0 < C) (hCM : 0 < C_M) (hD₀ : 0 ≤ D₀) (hθ : 0 < θ) (hn : 0 ≤ n)
    (hCk : C ^ k ≤ Real.exp n)
    (hδ₁ : δ₁ = (1 / 2 : ℝ) * C_M⁻¹ * Real.exp (-(4 * (D₀ + 3) / θ)))
    (hm : (θ / 4) * n ≤ m) :
    C ^ k * (2 * C_M * δ₁) ^ m ≤ Real.exp (-(D₀ + 2) * n) := by
  have hbase : 2 * C_M * δ₁ = Real.exp (-(4 * (D₀ + 3) / θ)) := by
    rw [hδ₁]
    have hCM_ne : C_M ≠ 0 := hCM.ne'
    calc 2 * C_M * ((1 / 2 : ℝ) * C_M⁻¹ * Real.exp (-(4 * (D₀ + 3) / θ)))
        = (C_M * C_M⁻¹) * Real.exp (-(4 * (D₀ + 3) / θ)) := by ring
      _ = 1 * Real.exp (-(4 * (D₀ + 3) / θ)) := by rw [mul_inv_cancel₀ hCM_ne]
      _ = Real.exp (-(4 * (D₀ + 3) / θ)) := one_mul _
  have hrpow : (2 * C_M * δ₁) ^ m = Real.exp (-(4 * (D₀ + 3) / θ) * m) := by
    rw [hbase, ← Real.exp_mul]
  have hcoef_nn : 0 ≤ 4 * (D₀ + 3) / θ :=
    div_nonneg (by linarith) hθ.le
  have hmul : (4 * (D₀ + 3) / θ) * ((θ / 4) * n) ≤ (4 * (D₀ + 3) / θ) * m :=
    mul_le_mul_of_nonneg_left hm hcoef_nn
  have hcancel : (4 * (D₀ + 3) / θ) * ((θ / 4) * n) = (D₀ + 3) * n := by
    have hθ_ne : θ ≠ 0 := hθ.ne'
    calc (4 * (D₀ + 3) / θ) * ((θ / 4) * n)
        = ((D₀ + 3) * n) * (θ * θ⁻¹) := by
          simp only [div_eq_mul_inv]
          ring
      _ = ((D₀ + 3) * n) * 1 := by rw [mul_inv_cancel₀ hθ_ne]
      _ = (D₀ + 3) * n := mul_one _
  have hexp_arg : -(4 * (D₀ + 3) / θ) * m ≤ -(D₀ + 3) * n := by
    rw [neg_mul, neg_mul, neg_le_neg_iff, ← hcancel]
    exact hmul
  have hm_bound : (2 * C_M * δ₁) ^ m ≤ Real.exp (-(D₀ + 3) * n) := by
    rw [hrpow]
    exact Real.exp_le_exp.mpr hexp_arg
  have hCk_nn : 0 ≤ Real.exp n := (pow_nonneg hC.le k).trans hCk
  have h1_nn : 0 ≤ Real.exp n :=
    zero_le_one.trans (by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr hn)
  have hexp_n_nn : 0 ≤ Real.exp n :=
    (max_self (0 : ℝ)).symm.trans_le (max_le hCk_nn h1_nn)
  have hm_nn : 0 ≤ (2 * C_M * δ₁) ^ m := by
    rw [hrpow]
    exact (Real.exp_pos _).le
  calc C ^ k * (2 * C_M * δ₁) ^ m
      ≤ Real.exp n * Real.exp (-(D₀ + 3) * n) :=
        mul_le_mul hCk hm_bound hm_nn hexp_n_nn
    _ = Real.exp (n + -(D₀ + 3) * n) := (Real.exp_add _ _).symm
    _ = Real.exp (-(D₀ + 2) * n) := by
        congr 1
        ring

/-- Rational-power bound `2^54 ≤ exp 38` via `1 + 1/54 ≤ exp (1/54)` and `2 ≤ (55/54)^38`. -/
private theorem two_pow_54_le_exp_38 : (2 : ℝ) ^ (54 : ℕ) ≤ Real.exp 38 := by
  have h1 : (55 / 54 : ℝ) ≤ Real.exp (1 / 54 : ℝ) := by
    have h := Real.add_one_le_exp (1 / 54 : ℝ)
    linarith
  have h2 : (2 : ℝ) ≤ (55 / 54 : ℝ) ^ (38 : ℕ) := by norm_num
  have h3 : (2 : ℝ) ≤ Real.exp (38 / 54 : ℝ) := by
    calc (2 : ℝ)
        ≤ (55 / 54 : ℝ) ^ (38 : ℕ) := h2
      _ ≤ (Real.exp (1 / 54 : ℝ)) ^ (38 : ℕ) :=
          pow_le_pow_left₀ (by norm_num) h1 38
      _ = Real.exp ((38 : ℕ) * (1 / 54 : ℝ)) := (Real.exp_nat_mul (1 / 54 : ℝ) 38).symm
      _ = Real.exp (38 / 54 : ℝ) := by congr 1; norm_num
  calc (2 : ℝ) ^ (54 : ℕ)
      ≤ (Real.exp (38 / 54 : ℝ)) ^ (54 : ℕ) :=
        pow_le_pow_left₀ (by norm_num) h3 54
    _ = Real.exp ((54 : ℕ) * (38 / 54 : ℝ)) := (Real.exp_nat_mul (38 / 54 : ℝ) 54).symm
    _ = Real.exp 38 := by congr 1; norm_num

/-- **Proposition B.2 (`cap:main`):** union bound over `(C κ₁^{-3} 2^{54 K})^k` grid-center
choices using `54 log 2 < 38` and `B = P + 40`. -/
theorem prop_B_2_union_bound {C κ₁ P : ℝ} (hC : 0 < C) (hκ : 0 < κ₁) (hP : 1 ≤ P) :
    ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → ∀ k : ℕ, 1 ≤ k →
      (4 / 3 : ℝ) * (C * κ₁ ^ (-(3 : ℝ)) * (2 : ℝ) ^ (54 * K) *
        Real.exp (-((P + 40) * (K : ℝ)))) ^ k ≤ Real.exp (-(P * (k : ℝ))) := by
  let M : ℝ := (4 / 3 : ℝ) * (C * κ₁ ^ (-(3 : ℝ)))
  obtain ⟨n, hn⟩ := exists_nat_ge M
  refine ⟨n + 1, fun K hK k hk => ?_⟩
  have hκ_pos : 0 < κ₁ ^ (-(3 : ℝ)) := Real.rpow_pos_of_pos hκ (-(3 : ℝ))
  have hM_nn : 0 ≤ M :=
    mul_nonneg (by norm_num) (mul_nonneg hC.le hκ_pos.le)
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by
    exact_mod_cast Nat.le_trans (Nat.le_add_left 1 n) hK
  have hnK : (n : ℝ) ≤ (K : ℝ) := by
    exact_mod_cast Nat.le_trans (Nat.le_succ n) hK
  have hK_lin : (K : ℝ) ≤ 2 * (K : ℝ) + 1 := by linarith
  have hM_le_exp : M ≤ Real.exp (2 * (K : ℝ)) :=
    ((hn.trans hnK).trans hK_lin).trans (Real.add_one_le_exp (2 * (K : ℝ)))
  have hM_decay : M * Real.exp (-(2 * (K : ℝ))) ≤ 1 := by
    calc M * Real.exp (-(2 * (K : ℝ)))
        ≤ Real.exp (2 * (K : ℝ)) * Real.exp (-(2 * (K : ℝ))) :=
          mul_le_mul_of_nonneg_right hM_le_exp (Real.exp_pos _).le
      _ = Real.exp (2 * (K : ℝ) + -(2 * (K : ℝ))) := (Real.exp_add _ _).symm
      _ = Real.exp 0 := by congr 1; ring
      _ = 1 := Real.exp_zero
  have h2pow : (2 : ℝ) ^ (54 * K) ≤ Real.exp (38 * (K : ℝ)) := by
    calc (2 : ℝ) ^ (54 * K)
        = ((2 : ℝ) ^ 54) ^ K := pow_mul (2 : ℝ) 54 K
      _ ≤ (Real.exp 38) ^ K := pow_le_pow_left₀ (by norm_num) two_pow_54_le_exp_38 K
      _ = Real.exp ((K : ℝ) * 38) := (Real.exp_nat_mul 38 K).symm
      _ = Real.exp (38 * (K : ℝ)) := by congr 1; ring
  have hPK : Real.exp (-(P * (K : ℝ))) ≤ Real.exp (-P) := by
    apply Real.exp_le_exp.mpr
    have hP_nn : 0 ≤ P := zero_le_one.trans hP
    have h1 : P ≤ P * (K : ℝ) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hK1 hP_nn
    exact neg_le_neg h1
  let X : ℝ := C * κ₁ ^ (-(3 : ℝ)) * (2 : ℝ) ^ (54 * K) * Real.exp (-((P + 40) * (K : ℝ)))
  have hX_nn : 0 ≤ X :=
    mul_nonneg
      (mul_nonneg (mul_nonneg hC.le hκ_pos.le) (pow_nonneg (by norm_num) (54 * K)))
      (Real.exp_pos _).le
  have h43X_le : (4 / 3 : ℝ) * X ≤ Real.exp (-P) := by
    have htail : (2 : ℝ) ^ (54 * K) * Real.exp (-((P + 40) * (K : ℝ))) ≤
        Real.exp (-(2 * (K : ℝ))) * Real.exp (-(P * (K : ℝ))) := by
      calc (2 : ℝ) ^ (54 * K) * Real.exp (-((P + 40) * (K : ℝ)))
          ≤ Real.exp (38 * (K : ℝ)) * Real.exp (-((P + 40) * (K : ℝ))) :=
            mul_le_mul_of_nonneg_right h2pow (Real.exp_pos _).le
        _ = Real.exp (38 * (K : ℝ) + -((P + 40) * (K : ℝ))) := (Real.exp_add _ _).symm
        _ = Real.exp (-(2 * (K : ℝ)) + -(P * (K : ℝ))) := by congr 1; ring
        _ = Real.exp (-(2 * (K : ℝ))) * Real.exp (-(P * (K : ℝ))) := Real.exp_add _ _
    calc (4 / 3 : ℝ) * X
        = M * ((2 : ℝ) ^ (54 * K) * Real.exp (-((P + 40) * (K : ℝ)))) := by
            dsimp only [M, X]; ring
      _ ≤ M * (Real.exp (-(2 * (K : ℝ))) * Real.exp (-(P * (K : ℝ)))) :=
            mul_le_mul_of_nonneg_left htail hM_nn
      _ = (M * Real.exp (-(2 * (K : ℝ)))) * Real.exp (-(P * (K : ℝ))) := by ring
      _ ≤ 1 * Real.exp (-P) :=
            mul_le_mul hM_decay hPK (Real.exp_pos _).le zero_le_one
      _ = Real.exp (-P) := one_mul _
  have hk_ne : k ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have h43_pow : (4 / 3 : ℝ) ≤ (4 / 3 : ℝ) ^ k :=
    le_self_pow₀ (by norm_num) hk_ne
  calc (4 / 3 : ℝ) * X ^ k
      ≤ (4 / 3 : ℝ) ^ k * X ^ k :=
        mul_le_mul_of_nonneg_right h43_pow (pow_nonneg hX_nn k)
    _ = ((4 / 3 : ℝ) * X) ^ k := (mul_pow (4 / 3 : ℝ) X k).symm
    _ ≤ (Real.exp (-P)) ^ k :=
        pow_le_pow_left₀ (mul_nonneg (by norm_num) hX_nn) h43X_le k
    _ = Real.exp ((k : ℝ) * (-P)) := (Real.exp_nat_mul (-P) k).symm
    _ = Real.exp (-(P * (k : ℝ))) := by congr 1; ring

/-- **Lemma B.5 (`cap:many`, Step 1):** geometric tail union bound over paths of length `ℓ ≥ d - 1`
with `27^ℓ` paths, `2^ℓ` subsets, and weight `exp(-7 ℓ)` per subset. -/
theorem lem_B_5_small_content_union :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d →
      ∑' ℓ : ℕ, (if d - 1 ≤ ℓ then (54 : ℝ) ^ ℓ * Real.exp (-(7 * (ℓ : ℝ))) else 0) ≤
        C * Real.exp (-(d : ℝ)) := by
  let r : ℝ := Real.exp (-1)
  have hr_nn : 0 ≤ r := (Real.exp_pos (-1)).le
  have hr_lt : r < 1 := by
    calc Real.exp (-1)
        < Real.exp 0 := Real.exp_lt_exp.mpr (by norm_num)
      _ = 1 := Real.exp_zero
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt
  have hgeom_sum : Summable (fun ℓ : ℕ => r ^ ℓ) :=
    summable_geometric_of_lt_one hr_nn hr_lt
  have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    linarith
  have h54_le_e6 : (54 : ℝ) ≤ Real.exp 6 := by
    calc (54 : ℝ)
        ≤ (2 : ℝ) ^ (6 : ℕ) := by norm_num
      _ ≤ (Real.exp 1) ^ (6 : ℕ) := pow_le_pow_left₀ (by norm_num) h2_le_e 6
      _ = Real.exp ((6 : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 6).symm
      _ = Real.exp 6 := by congr 1; norm_num
  have h54_exp : (54 : ℝ) * Real.exp (-7) ≤ r := by
    calc (54 : ℝ) * Real.exp (-7)
        ≤ Real.exp 6 * Real.exp (-7) :=
          mul_le_mul_of_nonneg_right h54_le_e6 (Real.exp_pos _).le
      _ = Real.exp (6 + (-7)) := (Real.exp_add 6 (-7)).symm
      _ = Real.exp (-1) := by congr 1; norm_num
  have hterm_le : ∀ ℓ : ℕ, (54 : ℝ) ^ ℓ * Real.exp (-(7 * (ℓ : ℝ))) ≤ r ^ ℓ := by
    intro ℓ
    have harg : -(7 * (ℓ : ℝ)) = (ℓ : ℝ) * (-7) := by ring
    calc (54 : ℝ) ^ ℓ * Real.exp (-(7 * (ℓ : ℝ)))
        = (54 : ℝ) ^ ℓ * (Real.exp (-7)) ^ ℓ := by
            rw [harg, Real.exp_nat_mul (-7) ℓ]
      _ = ((54 : ℝ) * Real.exp (-7)) ^ ℓ := (mul_pow 54 (Real.exp (-7)) ℓ).symm
      _ ≤ r ^ ℓ :=
            pow_le_pow_left₀ (mul_nonneg (by norm_num) (Real.exp_pos _).le) h54_exp ℓ
  refine ⟨(1 - r)⁻¹ * Real.exp 1, mul_pos (inv_pos.mpr h1r_pos) (Real.exp_pos 1), ?_⟩
  intro d hd
  let m : ℕ := d - 1
  let g : ℕ → ℝ := fun ℓ => if m ≤ ℓ then r ^ ℓ else 0
  let f : ℕ → ℝ := fun ℓ => if m ≤ ℓ then (54 : ℝ) ^ ℓ * Real.exp (-(7 * (ℓ : ℝ))) else 0
  have hg_nn : ∀ ℓ : ℕ, 0 ≤ g ℓ := by
    intro ℓ
    by_cases h : m ≤ ℓ
    · simp only [g, if_pos h]
      exact pow_nonneg hr_nn ℓ
    · simp only [g, if_neg h, le_refl]
  have hg_le : ∀ ℓ : ℕ, g ℓ ≤ r ^ ℓ := by
    intro ℓ
    by_cases h : m ≤ ℓ
    · simp only [g, if_pos h, le_refl]
    · simp only [g, if_neg h]
      exact pow_nonneg hr_nn ℓ
  have hg_sum : Summable g := Summable.of_nonneg_of_le hg_nn hg_le hgeom_sum
  have hf_nn : ∀ ℓ : ℕ, 0 ≤ f ℓ := by
    intro ℓ
    by_cases h : m ≤ ℓ
    · simp only [f, if_pos h]
      exact mul_nonneg (pow_nonneg (by norm_num) ℓ) (Real.exp_pos _).le
    · simp only [f, if_neg h, le_refl]
  have hfg : ∀ ℓ : ℕ, f ℓ ≤ g ℓ := by
    intro ℓ
    by_cases h : m ≤ ℓ
    · simp only [f, g, if_pos h]
      exact hterm_le ℓ
    · simp only [f, g, if_neg h, le_refl]
  have hf_sum : Summable f := Summable.of_nonneg_of_le hf_nn hfg hg_sum
  have htsum_le : (∑' ℓ : ℕ, f ℓ) ≤ ∑' ℓ : ℕ, g ℓ :=
    Summable.tsum_le_tsum hfg hf_sum hg_sum
  have hrange_zero : (∑ ℓ ∈ Finset.range m, g ℓ) = 0 := by
    refine Finset.sum_eq_zero (fun ℓ hℓ => ?_)
    have hnot : ¬ (m ≤ ℓ) := Nat.not_le_of_gt (Finset.mem_range.mp hℓ)
    simp only [g, if_neg hnot]
  have hshift : (fun k : ℕ => g (k + m)) = (fun k : ℕ => r ^ k * r ^ m) := by
    funext k
    have hle : m ≤ k + m := Nat.le_add_left m k
    simp only [g, if_pos hle, pow_add]
  have htsum_g : (∑' ℓ : ℕ, g ℓ) = (1 - r)⁻¹ * r ^ m := by
    rw [← Summable.sum_add_tsum_nat_add m hg_sum, hrange_zero, zero_add, hshift,
      tsum_mul_right, tsum_geometric_of_lt_one hr_nn hr_lt]
  have hm_pow : r ^ m = Real.exp 1 * Real.exp (-(d : ℝ)) := by
    have hd_eq : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hd
    have harg : (m : ℝ) * (-1 : ℝ) = 1 + -(d : ℝ) := by
      dsimp only [m]
      linarith
    calc r ^ m
        = Real.exp ((m : ℝ) * (-1)) := (Real.exp_nat_mul (-1) m).symm
      _ = Real.exp (1 + -(d : ℝ)) := by rw [harg]
      _ = Real.exp 1 * Real.exp (-(d : ℝ)) := Real.exp_add 1 (-(d : ℝ))
  exact calc (∑' ℓ : ℕ, f ℓ)
      ≤ ∑' ℓ : ℕ, g ℓ := htsum_le
    _ = (1 - r)⁻¹ * r ^ m := htsum_g
    _ = (1 - r)⁻¹ * (Real.exp 1 * Real.exp (-(d : ℝ))) := by rw [hm_pow]
    _ = ((1 - r)⁻¹ * Real.exp 1) * Real.exp (-(d : ℝ)) := by ring

/-- **Proposition B.6 (`cap:gap`):** combining `C₀ exp(-c₀ d)` and `2 C' exp(-c₅ n)` for
`n ≥ (c₁ / H) d - C₁` with `H ≥ 1`, `0 < c₅ ≤ 1`, `C' ≥ 1` gives `≤ C * C' * exp(-(c * c₅ / H) d)`. -/
theorem prop_B_6_cov_decay {C₀ c₀ c₁ C₁ : ℝ}
    (hC₀ : 0 < C₀) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hC₁ : 0 ≤ C₁) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (H c₅ C' d n : ℝ), 1 ≤ H → 0 < c₅ → c₅ ≤ 1 → 1 ≤ C' → 0 ≤ d →
        (c₁ / H) * d - C₁ ≤ n →
        C₀ * Real.exp (-(c₀ * d)) + 2 * C' * Real.exp (-(c₅ * n)) ≤
          C * C' * Real.exp (-(c * c₅ / H * d)) := by
  refine ⟨C₀ + 2 * Real.exp C₁, min c₀ c₁, ?_, lt_min hc₀ hc₁, ?_⟩
  · exact add_pos hC₀ (mul_pos zero_lt_two (Real.exp_pos C₁))
  · intro H c₅ C' d n hH hc₅_pos hc₅_le hC' hd hn
    have hH_pos : 0 < H := lt_of_lt_of_le zero_lt_one hH
    have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one hC'
    have hrate1 : min c₀ c₁ * c₅ / H ≤ c₀ := by
      rw [div_le_iff₀ hH_pos]
      have h1 : min c₀ c₁ * c₅ ≤ c₀ * 1 :=
        mul_le_mul (min_le_left c₀ c₁) hc₅_le hc₅_pos.le hc₀.le
      have h2 : c₀ * 1 ≤ c₀ * H :=
        mul_le_mul_of_nonneg_left hH hc₀.le
      exact h1.trans h2
    have hexp1 : Real.exp (-(c₀ * d)) ≤ Real.exp (-(min c₀ c₁ * c₅ / H * d)) := by
      apply Real.exp_le_exp.mpr
      exact neg_le_neg (mul_le_mul_of_nonneg_right hrate1 hd)
    have hC₀_le : C₀ ≤ C₀ * C' := by
      calc C₀ = C₀ * 1 := (mul_one C₀).symm
        _ ≤ C₀ * C' := mul_le_mul_of_nonneg_left hC' hC₀.le
    have hterm1 : C₀ * Real.exp (-(c₀ * d)) ≤
        C₀ * C' * Real.exp (-(min c₀ c₁ * c₅ / H * d)) :=
      mul_le_mul hC₀_le hexp1 (Real.exp_pos _).le (mul_nonneg hC₀.le hC'_pos.le)
    have hrate2 : (min c₀ c₁ / H) * d ≤ (c₁ / H) * d := by
      have hdiv : min c₀ c₁ / H ≤ c₁ / H := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (min_le_right c₀ c₁) (inv_nonneg.mpr hH_pos.le)
      exact mul_le_mul_of_nonneg_right hdiv hd
    have hC₁_c₅ : c₅ * C₁ ≤ C₁ := by
      calc c₅ * C₁ ≤ 1 * C₁ := mul_le_mul_of_nonneg_right hc₅_le hC₁
        _ = C₁ := one_mul C₁
    have harg2 : -(c₅ * n) ≤ C₁ + -(min c₀ c₁ * c₅ / H * d) := by
      have hstep1 : min c₀ c₁ * c₅ / H * d = c₅ * ((min c₀ c₁ / H) * d) := by
        simp only [div_eq_mul_inv]
        ring
      have hstep2 : c₅ * ((min c₀ c₁ / H) * d) ≤ c₅ * ((c₁ / H) * d) :=
        mul_le_mul_of_nonneg_left hrate2 hc₅_pos.le
      have hstep4 : c₅ * ((c₁ / H) * d) - c₅ * C₁ = c₅ * ((c₁ / H) * d - C₁) :=
        (mul_sub c₅ ((c₁ / H) * d) C₁).symm
      have hstep5 : c₅ * ((c₁ / H) * d - C₁) ≤ c₅ * n :=
        mul_le_mul_of_nonneg_left hn hc₅_pos.le
      linarith
    have hexp2 : Real.exp (-(c₅ * n)) ≤
        Real.exp C₁ * Real.exp (-(min c₀ c₁ * c₅ / H * d)) := by
      calc Real.exp (-(c₅ * n))
          ≤ Real.exp (C₁ + -(min c₀ c₁ * c₅ / H * d)) := Real.exp_le_exp.mpr harg2
        _ = Real.exp C₁ * Real.exp (-(min c₀ c₁ * c₅ / H * d)) := Real.exp_add _ _
    have hterm2 : 2 * C' * Real.exp (-(c₅ * n)) ≤
        (2 * Real.exp C₁) * C' * Real.exp (-(min c₀ c₁ * c₅ / H * d)) := by
      calc 2 * C' * Real.exp (-(c₅ * n))
          ≤ 2 * C' * (Real.exp C₁ * Real.exp (-(min c₀ c₁ * c₅ / H * d))) :=
            mul_le_mul_of_nonneg_left hexp2 (mul_nonneg zero_le_two hC'_pos.le)
        _ = (2 * Real.exp C₁) * C' * Real.exp (-(min c₀ c₁ * c₅ / H * d)) := by ring
    calc C₀ * Real.exp (-(c₀ * d)) + 2 * C' * Real.exp (-(c₅ * n))
        ≤ C₀ * C' * Real.exp (-(min c₀ c₁ * c₅ / H * d)) +
            (2 * Real.exp C₁) * C' * Real.exp (-(min c₀ c₁ * c₅ / H * d)) :=
          add_le_add hterm1 hterm2
      _ = (C₀ + 2 * Real.exp C₁) * C' * Real.exp (-(min c₀ c₁ * c₅ / H * d)) := by ring

end IsingOrderedGap.AppBCapacityChain
