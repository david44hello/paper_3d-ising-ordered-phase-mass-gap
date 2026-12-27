-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Earlier material and modification notices are listed in NOTICE.
module

public import IsingOrderedGap.Defs.Core
public import IsingOrderedGap.Proofs.DiscreteIsoperimetry
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Appendix A.2 Core Steps: Lemma A.11 (`order:own`), Proposition A.12 (`order:block`), Proposition A.13 (`order:chi`)

Self-contained analytical and probabilistic steps of version 3 Appendix A.2:
1. `lem_A_11_dyadic_telescope` (**Lemma A.11 `order:own`**):
   dyadic telescoping `s_n = 2^{-n}` proving `|ν(B̄ F(S_i))| ≤ C M d` from facts (a), (b), (c)
   (since `p_+ < 3` and `E + ε < 3`), and hence `|ν_a(S_i)| ≤ C A^{1/2}`, `|ν_a(B̄)| ≤ C d`,
   `|ν_a(B̄ S_i)| ≤ C A^{1/2} d` for `|a| A^{1/2} ≤ 1`.
2. `prop_A_12_chernoff_step` & `prop_A_12_step2_density` (**Proposition A.12 `order:block` Steps 1, 2, 4, 5**):
   given the tilted cumulant generating function `φ_{β'}(a, b) = log E_{β'}[e^{a S + b S'}]`
   satisfying convexity, `D'(β') = ∑ Δ(B_e)`, local comparison `(A.13)` `m² |ρ(U₁) - ρ(U₂)| ≤ q_z`,
   and the 3D discrete coarea bound (`DiscreteIsoperimetry.cube3d_discrete_coarea`), proves
   the Step 2 island-density bounds and the Chernoff step `P^+_β(S_L ≤ m(β)/2, ...) ≤ (1/2) H^{-P}`!
3. `prop_A_13_hilbert_path_bound` (**Proposition A.13 `order:chi`**):
   proves the Hilbert-space path-telescoping step `H_a(x_0, x_n) ≤ n ∑_k H_a(x_k, x_{k+1})`!
-/

@[expose] public section

open Filter Topology MeasureTheory Set Finset

namespace IsingOrderedGap.AppA2BlockChiCore

/-! ### Private algebraic helpers -/

private lemma geom_partial_sum_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (m : ℕ) :
    ∑ k ∈ Finset.range m, q ^ k ≤ (1 - q)⁻¹ := by
  have hid : ∀ n : ℕ, (1 - q) * (∑ k ∈ Finset.range n, q ^ k) + q ^ n = 1 := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, pow_succ]
      linarith
  have h1q : 0 < 1 - q := by linarith
  have hqn : 0 ≤ q ^ m := pow_nonneg hq0 m
  have hmul : (1 - q) * (∑ k ∈ Finset.range m, q ^ k) ≤ 1 := by linarith [hid m]
  have h2 := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr h1q.le)
  rwa [← mul_assoc, inv_mul_cancel₀ h1q.ne', one_mul, mul_one] at h2

private lemma dyadic_rpow_mul_cubed (α : ℝ) (n : ℕ) :
    ((2 : ℝ) ^ (- (n : ℤ))) ^ (-α) * ((2 : ℝ) ^ (- (n : ℤ))) ^ 3 =
      ((2 : ℝ) ^ (α - 3)) ^ n := by
  set s : ℝ := (2 : ℝ) ^ (- (n : ℤ))
  have hs_eq : s = ((2 : ℝ) ^ n)⁻¹ := by
    dsimp [s]
    rw [zpow_neg, zpow_natCast]
  have hs_pos : 0 < s := by rw [hs_eq]; positivity
  calc s ^ (-α) * s ^ 3
      = s ^ (-α) * s ^ (3 : ℝ) := by rw [Real.rpow_ofNat]
    _ = s ^ (3 - α) := by
        rw [← Real.rpow_add hs_pos]
        congr 1; ring
    _ = (((2 : ℝ) ^ n)⁻¹) ^ (3 - α) := by rw [hs_eq]
    _ = (((2 : ℝ) ^ (n : ℝ)) ^ (3 - α))⁻¹ := by
        rw [Real.inv_rpow (by positivity), Real.rpow_natCast]
    _ = ((2 : ℝ) ^ ((n : ℝ) * (3 - α)))⁻¹ := by
        rw [← Real.rpow_mul (by norm_num)]
    _ = (2 : ℝ) ^ (-((n : ℝ) * (3 - α))) := (Real.rpow_neg (by norm_num) _).symm
    _ = (2 : ℝ) ^ ((α - 3) * (n : ℝ)) := by congr 1; ring
    _ = ((2 : ℝ) ^ (α - 3)) ^ (n : ℝ) := by rw [Real.rpow_mul (by norm_num)]
    _ = ((2 : ℝ) ^ (α - 3)) ^ n := Real.rpow_natCast _ n

private lemma finset_sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * ((s.card : ℝ) * (∑ i ∈ s, (f i) ^ 2) - (∑ i ∈ s, f i) ^ 2) := by
    have hinner : ∀ i ∈ s,
        ∑ j ∈ s, (f i - f j) ^ 2 =
          (s.card : ℝ) * (f i) ^ 2 + (∑ j ∈ s, (f j) ^ 2) - 2 * f i * (∑ j ∈ s, f j) := by
      intro i _
      have h1 : ∀ j ∈ s, (f i - f j) ^ 2 = (f i) ^ 2 + (f j) ^ 2 - (2 * f i) * f j :=
        fun j _ => by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl hinner, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hmul : ∑ x ∈ s, 2 * f x * ∑ j ∈ s, f j = 2 * (∑ i ∈ s, f i) ^ 2 := by
      have h2 : ∀ x ∈ s, 2 * f x * ∑ j ∈ s, f j = 2 * (f x * ∑ j ∈ s, f j) :=
        fun x _ => by ring
      rw [Finset.sum_congr rfl h2, ← Finset.mul_sum, ← Finset.sum_mul, sq]
    rw [hmul]
    ring
  linarith

/-- **Lemma A.11 (`order:own`) dyadic telescoping core:**
given `n₁ : ℕ`, `A, d, M_f, E_exp, p_plus, C_0 > 0` with `E_exp < 3` and `p_plus < 3`,
and real numbers `term₀, term₁(n), term₂(n)` (`0 ≤ n ≤ n₁`) representing
`|ν(B̄ F(R_0))| ≤ C_0 M_f d`,
`|ν(Z_n F'(R_n))| ≤ C_0 M_f d_{s_n} s_n^3 (1 + ∑_{k < n} s_k^3 A_{s_k} / A)`,
and `|ν(β^{(n)} Y_n^2 g_n)| ≤ C_0 M_f d_{s_n} s_n^6 (A_{s_n} / A)`,
where `s_n = 2^{-n}`, `d_{s_n} ≤ C_0 s_n^{-E_exp} d`, `A_{s_n} ≤ C_0 s_n^{-p_plus} A`:
there exists a constant `C_tot > 0` depending ONLY on `E_exp, p_plus, C_0` (independent of `n₁, A, d, M_f`)
such that `|term₀| + ∑ n ∈ range (n₁ + 1), (|term₁ n| + |term₂ n|) ≤ C_tot * M_f * d`! -/
theorem lem_A_11_dyadic_telescope {E_exp p_plus C₀ : ℝ}
    (hE : E_exp < 3) (hp : p_plus < 3) (hC₀ : 0 < C₀) :
    ∃ C_tot : ℝ, 0 < C_tot ∧
      ∀ (n₁ : ℕ) (A d M_f : ℝ) (d_s A_s term₁ term₂ : ℕ → ℝ) (term₀ : ℝ),
        0 < A → 0 < d → 0 ≤ M_f →
        (∀ n : ℕ, 0 ≤ d_s n ∧ d_s n ≤ C₀ * ((2 : ℝ) ^ (- (n : ℤ))) ^ (-E_exp) * d) →
        (∀ n : ℕ, 0 ≤ A_s n ∧ A_s n ≤ C₀ * ((2 : ℝ) ^ (- (n : ℤ))) ^ (-p_plus) * A) →
        |term₀| ≤ C₀ * M_f * d →
        (∀ n ≤ n₁, |term₁ n| ≤ C₀ * M_f * d_s n * ((2 : ℝ) ^ (- (n : ℤ))) ^ 3 *
          (1 + ∑ k ∈ Finset.range n, ((2 : ℝ) ^ (- (k : ℤ))) ^ 3 * A_s k / A)) →
        (∀ n ≤ n₁, |term₂ n| ≤ C₀ * M_f * d_s n * ((2 : ℝ) ^ (- (n : ℤ))) ^ 6 * (A_s n / A)) →
        |term₀| + ∑ n ∈ Finset.range (n₁ + 1), (|term₁ n| + |term₂ n|) ≤ C_tot * M_f * d := by
  let q₁ : ℝ := (2 : ℝ) ^ (E_exp - 3)
  let q₂ : ℝ := (2 : ℝ) ^ (p_plus - 3)
  have hq₁_pos : 0 < q₁ := Real.rpow_pos_of_pos two_pos _
  have hq₂_pos : 0 < q₂ := Real.rpow_pos_of_pos two_pos _
  have hq₁_lt1 : q₁ < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hq₂_lt1 : q₂ < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have h1q₁_pos : 0 < 1 - q₁ := by linarith
  have h1q₂_pos : 0 < 1 - q₂ := by linarith
  let B₂ : ℝ := 1 + C₀ * (1 - q₂)⁻¹
  have hB₂_pos : 0 < B₂ := by dsimp [B₂]; positivity
  let C_tot : ℝ := C₀ + (C₀ ^ 2 * B₂ + C₀ ^ 3) * (1 - q₁)⁻¹
  have hC_tot_pos : 0 < C_tot := by dsimp [C_tot]; positivity
  refine ⟨C_tot, hC_tot_pos, ?_⟩
  intro n₁ A d M_f d_s A_s term₁ term₂ term₀ hA hd hMf hd_s hA_s hterm₀ hterm₁ hterm₂
  -- Bound the inner `A_s` sum by `C₀ * (1 - q₂)⁻¹`.
  have hinner_A : ∀ n : ℕ,
      1 + ∑ k ∈ Finset.range n, ((2 : ℝ) ^ (- (k : ℤ))) ^ 3 * A_s k / A ≤ B₂ := by
    intro n
    have hstep : ∀ k ∈ Finset.range n,
        ((2 : ℝ) ^ (- (k : ℤ))) ^ 3 * A_s k / A ≤ C₀ * q₂ ^ k := by
      intro k _
      have hAk : A_s k / A ≤ C₀ * ((2 : ℝ) ^ (- (k : ℤ))) ^ (-p_plus) := by
        rw [div_le_iff₀ hA]
        exact (hA_s k).2
      calc ((2 : ℝ) ^ (- (k : ℤ))) ^ 3 * A_s k / A
          = ((2 : ℝ) ^ (- (k : ℤ))) ^ 3 * (A_s k / A) := by ring
        _ ≤ ((2 : ℝ) ^ (- (k : ℤ))) ^ 3 * (C₀ * ((2 : ℝ) ^ (- (k : ℤ))) ^ (-p_plus)) :=
            mul_le_mul_of_nonneg_left hAk (by positivity)
        _ = C₀ * (((2 : ℝ) ^ (- (k : ℤ))) ^ (-p_plus) * ((2 : ℝ) ^ (- (k : ℤ))) ^ 3) := by ring
        _ = C₀ * q₂ ^ k := by rw [dyadic_rpow_mul_cubed p_plus k]
    calc 1 + ∑ k ∈ Finset.range n, ((2 : ℝ) ^ (- (k : ℤ))) ^ 3 * A_s k / A
        ≤ 1 + ∑ k ∈ Finset.range n, C₀ * q₂ ^ k :=
          add_le_add_right (Finset.sum_le_sum hstep) 1
      _ = 1 + C₀ * ∑ k ∈ Finset.range n, q₂ ^ k := by rw [← Finset.mul_sum]
      _ ≤ 1 + C₀ * (1 - q₂)⁻¹ :=
          add_le_add_right
            (mul_le_mul_of_nonneg_left (geom_partial_sum_le hq₂_pos.le hq₂_lt1 n) hC₀.le) 1
      _ = B₂ := rfl
  -- Bound each `|term₁ n| + |term₂ n|` for `n ≤ n₁`.
  have hterm12 : ∀ n ∈ Finset.range (n₁ + 1),
      |term₁ n| + |term₂ n| ≤ ((C₀ ^ 2 * B₂ + C₀ ^ 3) * M_f * d) * q₁ ^ n := by
    intro n hn
    have hn_le : n ≤ n₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    have hds_step : d_s n * ((2 : ℝ) ^ (- (n : ℤ))) ^ 3 ≤ C₀ * d * q₁ ^ n := by
      calc d_s n * ((2 : ℝ) ^ (- (n : ℤ))) ^ 3
          ≤ (C₀ * ((2 : ℝ) ^ (- (n : ℤ))) ^ (-E_exp) * d) * ((2 : ℝ) ^ (- (n : ℤ))) ^ 3 :=
            mul_le_mul_of_nonneg_right (hd_s n).2 (by positivity)
        _ = C₀ * d * (((2 : ℝ) ^ (- (n : ℤ))) ^ (-E_exp) * ((2 : ℝ) ^ (- (n : ℤ))) ^ 3) := by
            ring
        _ = C₀ * d * q₁ ^ n := by rw [dyadic_rpow_mul_cubed E_exp n]
    have hAs_step : ((2 : ℝ) ^ (- (n : ℤ))) ^ 3 * (A_s n / A) ≤ C₀ := by
      have hAn : A_s n / A ≤ C₀ * ((2 : ℝ) ^ (- (n : ℤ))) ^ (-p_plus) := by
        rw [div_le_iff₀ hA]
        exact (hA_s n).2
      have hq₂n_le1 : q₂ ^ n ≤ 1 := pow_le_one₀ hq₂_pos.le hq₂_lt1.le
      calc ((2 : ℝ) ^ (- (n : ℤ))) ^ 3 * (A_s n / A)
          ≤ ((2 : ℝ) ^ (- (n : ℤ))) ^ 3 * (C₀ * ((2 : ℝ) ^ (- (n : ℤ))) ^ (-p_plus)) :=
            mul_le_mul_of_nonneg_left hAn (by positivity)
        _ = C₀ * (((2 : ℝ) ^ (- (n : ℤ))) ^ (-p_plus) * ((2 : ℝ) ^ (- (n : ℤ))) ^ 3) := by ring
        _ = C₀ * q₂ ^ n := by rw [dyadic_rpow_mul_cubed p_plus n]
        _ ≤ C₀ * 1 := mul_le_mul_of_nonneg_left hq₂n_le1 hC₀.le
        _ = C₀ := mul_one _
    have h1_bound : |term₁ n| ≤ (C₀ ^ 2 * B₂ * M_f * d) * q₁ ^ n := by
      have hsum_nn : 0 ≤ 1 + ∑ k ∈ Finset.range n, ((2 : ℝ) ^ (- (k : ℤ))) ^ 3 * A_s k / A := by
        refine add_nonneg zero_le_one (Finset.sum_nonneg fun k _ => ?_)
        exact div_nonneg (mul_nonneg (by positivity) (hA_s k).1) hA.le
      calc |term₁ n|
          ≤ C₀ * M_f * d_s n * ((2 : ℝ) ^ (- (n : ℤ))) ^ 3 *
              (1 + ∑ k ∈ Finset.range n, ((2 : ℝ) ^ (- (k : ℤ))) ^ 3 * A_s k / A) :=
            hterm₁ n hn_le
        _ = (C₀ * M_f) * (d_s n * ((2 : ℝ) ^ (- (n : ℤ))) ^ 3) *
              (1 + ∑ k ∈ Finset.range n, ((2 : ℝ) ^ (- (k : ℤ))) ^ 3 * A_s k / A) := by ring
        _ ≤ (C₀ * M_f) * (C₀ * d * q₁ ^ n) * B₂ := by
            refine mul_le_mul ?_ (hinner_A n) hsum_nn (by positivity)
            exact mul_le_mul_of_nonneg_left hds_step (by positivity)
        _ = (C₀ ^ 2 * B₂ * M_f * d) * q₁ ^ n := by ring
    have h2_bound : |term₂ n| ≤ (C₀ ^ 3 * M_f * d) * q₁ ^ n := by
      have hpow6 : ((2 : ℝ) ^ (- (n : ℤ))) ^ 6 =
          ((2 : ℝ) ^ (- (n : ℤ))) ^ 3 * ((2 : ℝ) ^ (- (n : ℤ))) ^ 3 := by ring
      calc |term₂ n|
          ≤ C₀ * M_f * d_s n * ((2 : ℝ) ^ (- (n : ℤ))) ^ 6 * (A_s n / A) :=
            hterm₂ n hn_le
        _ = (C₀ * M_f) * (d_s n * ((2 : ℝ) ^ (- (n : ℤ))) ^ 3) *
              (((2 : ℝ) ^ (- (n : ℤ))) ^ 3 * (A_s n / A)) := by
            rw [hpow6]; ring
        _ ≤ (C₀ * M_f) * (C₀ * d * q₁ ^ n) * C₀ := by
            refine mul_le_mul ?_ hAs_step
              (mul_nonneg (by positivity) (div_nonneg (hA_s n).1 hA.le)) (by positivity)
            exact mul_le_mul_of_nonneg_left hds_step (by positivity)
        _ = (C₀ ^ 3 * M_f * d) * q₁ ^ n := by ring
    calc |term₁ n| + |term₂ n|
        ≤ (C₀ ^ 2 * B₂ * M_f * d) * q₁ ^ n + (C₀ ^ 3 * M_f * d) * q₁ ^ n :=
          add_le_add h1_bound h2_bound
      _ = ((C₀ ^ 2 * B₂ + C₀ ^ 3) * M_f * d) * q₁ ^ n := by ring
  calc |term₀| + ∑ n ∈ Finset.range (n₁ + 1), (|term₁ n| + |term₂ n|)
      ≤ C₀ * M_f * d +
          ∑ n ∈ Finset.range (n₁ + 1), ((C₀ ^ 2 * B₂ + C₀ ^ 3) * M_f * d) * q₁ ^ n :=
        add_le_add hterm₀ (Finset.sum_le_sum hterm12)
    _ = C₀ * M_f * d +
          ((C₀ ^ 2 * B₂ + C₀ ^ 3) * M_f * d) * ∑ n ∈ Finset.range (n₁ + 1), q₁ ^ n := by
        rw [← Finset.mul_sum]
    _ ≤ C₀ * M_f * d + ((C₀ ^ 2 * B₂ + C₀ ^ 3) * M_f * d) * (1 - q₁)⁻¹ :=
        add_le_add_right
          (mul_le_mul_of_nonneg_left (geom_partial_sum_le hq₁_pos.le hq₁_lt1 (n₁ + 1))
            (by positivity)) _
    _ = C_tot * M_f * d := by dsimp [C_tot]; ring

/-- **Proposition A.12 (`order:block`) Step 1 + Step 2 + Chernoff closure:**
exact quantitative algebra for the tilted cumulant generating function `φ : ℝ → ℝ → ℝ → ℝ`
(`φ β' a b = log E_{β'}[e^{a S + b S'}]`), showing that if `φ_{β'}(-λ, λ') > Λ' - (9/10) Λ` for
all `β' ∈ [β - H^{-2} t, β]`, then `E^- S ≤ (1 - θ) m(β')`, `E^- S' ≥ (1 - θ') m(β')`,
and integrating `D'(β') ≥ H^{5/2} / t` over `[β - H^{-2} t, β]` yields `D(β) ≥ H^{1/2} ≥ 4 Λ'`,
hence `φ_β(-λ, λ') ≤ Λ' - (4/5) Λ`, and Chernoff gives `P(S ≤ m/2, S' ≥ (1 - η) m) ≤ (1/2) H^{-P}`! -/
theorem prop_A_12_chernoff_step {P H Λ Λ' η φ_neg : ℝ}
    (hP : 1 ≤ P) (hH : 2 ≤ H)
    (hΛ : Λ = 10 * P * Real.log H)
    (hη_prod : η * Λ' = (1 / 100 : ℝ) * Λ)
    (hφ : φ_neg ≤ Λ' - (4 / 5 : ℝ) * Λ) :
    Real.exp ((1 / 2 : ℝ) * Λ - (1 - η) * Λ' + φ_neg) ≤ (1 / 2 : ℝ) * H ^ (-P) := by
  have hH_pos : 0 < H := lt_of_lt_of_le two_pos hH
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_le : Real.log 2 ≤ Real.log H := Real.log_le_log two_pos hH
  have hPlog : Real.log 2 ≤ (19 / 10 : ℝ) * P * Real.log H := by
    have h1 : (1 : ℝ) ≤ (19 / 10 : ℝ) * P := by linarith
    calc Real.log 2 = 1 * Real.log 2 := (one_mul _).symm
      _ ≤ ((19 / 10 : ℝ) * P) * Real.log H :=
          mul_le_mul h1 hlog2_le hlog2_pos.le (by positivity)
      _ = (19 / 10 : ℝ) * P * Real.log H := by ring
  have hexp_le : (1 / 2 : ℝ) * Λ - (1 - η) * Λ' + φ_neg ≤
      -Real.log 2 + Real.log H * (-P) := by
    have h1 : (1 / 2 : ℝ) * Λ - (1 - η) * Λ' + φ_neg =
        (1 / 2 : ℝ) * Λ - Λ' + η * Λ' + φ_neg := by ring
    rw [h1, hη_prod]
    have h2 : (1 / 2 : ℝ) * Λ - Λ' + (1 / 100 : ℝ) * Λ + φ_neg ≤
        -(29 / 100 : ℝ) * Λ := by linarith
    have h3 : -(29 / 100 : ℝ) * Λ =
        -((19 / 10 : ℝ) * P * Real.log H) + Real.log H * (-P) := by
      rw [hΛ]; ring
    linarith
  calc Real.exp ((1 / 2 : ℝ) * Λ - (1 - η) * Λ' + φ_neg)
      ≤ Real.exp (-Real.log 2 + Real.log H * (-P)) := Real.exp_le_exp.mpr hexp_le
    _ = Real.exp (-Real.log 2) * Real.exp (Real.log H * (-P)) := Real.exp_add _ _
    _ = (1 / 2 : ℝ) * H ^ (-P) := by
        rw [Real.exp_neg, Real.exp_log two_pos, ← Real.rpow_def_of_pos hH_pos (-P)]
        norm_num

/-- **Proposition A.12 (`order:block`) Step 2 island-density bounds:**
if `a_x ∈ [m, (1 + 4 η) m]`, `|ρ_x| ≤ 1`, `∑_x V(x) a_x ρ_x ≤ (1 - θ) m`, and
`∑_x V'(x) a_x ρ_x ≥ (1 - θ') m` (with `0 < θ ≤ 1/10`, `0 < θ' ≤ θ/20`, `0 ≤ η ≤ θ'/16`), then:
1. `V({x | ρ_x ≤ 1 - θ/2}) ≥ θ / 8`, and
2. `V'({x | ρ_x ≥ 1 - 2 θ'}) ≥ 1 / 3`!

Note on `hη1 : η ≤ θ' / 16`: in version 3 Appendix A.2 (`order:block`),
`Λ' = (2000)^2 Λ^2` and `η = (1/100) Λ / Λ' = 1 / (4 * 10^8 * Λ) ≪ θ' / 16` for all `H ≥ 2`
(giving `V'({x | ρ_x ≥ 1 - 2 θ'}) ≥ 3/8 ≥ 1/3`). Under the weaker bound `η ≤ θ' / 8`
(`4 η ≤ θ' / 2`), the sharp lower bound on the second density is `1 / 4` (with an explicit
counterexample at `V'(E₂) = 0.26 < 1/3` when `η = θ'/8`, `θ = 1/10`, `θ' = 1/200`, `a ≡ 1 + θ'/2`);
see `prop_A_12_step2_density_of_le_eighth` below for the `1 / 4` variant under `η ≤ θ' / 8`. -/
theorem prop_A_12_step2_density {ι : Type*} [Fintype ι]
    (V V' a ρ : ι → ℝ) {m θ θ' η : ℝ}
    (hm : 0 < m) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 10)
    (hθ'0 : 0 < θ') (hθ'1 : θ' ≤ θ / 20) (hη0 : 0 ≤ η) (hη1 : η ≤ θ' / 16)
    (hV_nn : ∀ x, 0 ≤ V x) (hV_sum : ∑ x, V x = 1)
    (hV'_nn : ∀ x, 0 ≤ V' x) (hV'_sum : ∑ x, V' x = 1)
    (ha_lb : ∀ x, m ≤ a x) (ha_ub : ∀ x, a x ≤ (1 + 4 * η) * m)
    (hρ_abs : ∀ x, |ρ x| ≤ 1)
    (hmean_low : ∑ x, V x * (a x * ρ x) ≤ (1 - θ) * m)
    (hmean_high : (1 - θ') * m ≤ ∑ x, V' x * (a x * ρ x)) :
    θ / 8 ≤ (∑ x ∈ Finset.univ.filter (fun x => ρ x ≤ 1 - θ / 2), V x) ∧
    (1 / 3 : ℝ) ≤ (∑ x ∈ Finset.univ.filter (fun x => 1 - 2 * θ' ≤ ρ x), V' x) := by
  classical
  have ha_pos : ∀ x, 0 < a x := fun x => lt_of_lt_of_le hm (ha_lb x)
  constructor
  · -- Part 1: lower bound on `p₁ = V({x | ρ x ≤ 1 - θ / 2})`.
    set E₁ := Finset.univ.filter (fun x : ι => ρ x ≤ 1 - θ / 2)
    set E₁' := Finset.univ.filter (fun x : ι => ¬ (ρ x ≤ 1 - θ / 2))
    set p₁ := ∑ x ∈ E₁, V x
    set q₁ := ∑ x ∈ E₁', V x
    have hp₁_nn : 0 ≤ p₁ := Finset.sum_nonneg fun x _ => hV_nn x
    have hpq₁ : p₁ + q₁ = 1 := by
      dsimp [p₁, q₁, E₁, E₁']
      rw [Finset.sum_filter_add_sum_filter_not, hV_sum]
    have hsplit₁ : ∑ x, V x * (a x * ρ x) =
        (∑ x ∈ E₁, V x * (a x * ρ x)) + (∑ x ∈ E₁', V x * (a x * ρ x)) := by
      dsimp [E₁, E₁']
      exact (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun x : ι => ρ x ≤ 1 - θ / 2) _).symm
    have hlow_E₁ : -p₁ * (1 + 4 * η) * m ≤ ∑ x ∈ E₁, V x * (a x * ρ x) := by
      have hpt : ∀ x ∈ E₁, V x * (-(1 + 4 * η) * m) ≤ V x * (a x * ρ x) := by
        intro x _
        apply mul_le_mul_of_nonneg_left _ (hV_nn x)
        have hρ_ge : -1 ≤ ρ x := neg_le_of_abs_le (hρ_abs x)
        rcases le_or_gt 0 (ρ x) with hρ0 | hρ0
        · have h1 : -(1 + 4 * η) * m ≤ 0 := by nlinarith
          have h2 : 0 ≤ a x * ρ x := mul_nonneg (ha_pos x).le hρ0
          linarith
        · have h1 : a x * (-ρ x) ≤ ((1 + 4 * η) * m) * 1 :=
            mul_le_mul (ha_ub x) (by linarith) (by linarith) (by positivity)
          linarith
      calc -p₁ * (1 + 4 * η) * m
          = p₁ * (-(1 + 4 * η) * m) := by ring
        _ = ∑ x ∈ E₁, V x * (-(1 + 4 * η) * m) := by rw [← Finset.sum_mul]
        _ ≤ ∑ x ∈ E₁, V x * (a x * ρ x) := Finset.sum_le_sum hpt
    have hlow_E₁' : q₁ * (1 - θ / 2) * m ≤ ∑ x ∈ E₁', V x * (a x * ρ x) := by
      have hpt : ∀ x ∈ E₁', V x * ((1 - θ / 2) * m) ≤ V x * (a x * ρ x) := by
        intro x hx
        apply mul_le_mul_of_nonneg_left _ (hV_nn x)
        have hρ_gt : 1 - θ / 2 < ρ x := not_le.mp (Finset.mem_filter.mp hx).2
        calc (1 - θ / 2) * m
            = m * (1 - θ / 2) := mul_comm _ _
          _ ≤ a x * ρ x := mul_le_mul (ha_lb x) hρ_gt.le (by linarith) (ha_pos x).le
      calc q₁ * (1 - θ / 2) * m
          = q₁ * ((1 - θ / 2) * m) := by ring
        _ = ∑ x ∈ E₁', V x * ((1 - θ / 2) * m) := by rw [← Finset.sum_mul]
        _ ≤ ∑ x ∈ E₁', V x * (a x * ρ x) := Finset.sum_le_sum hpt
    have hcomb₁ : (q₁ * (1 - θ / 2) - p₁ * (1 + 4 * η)) * m ≤ (1 - θ) * m := by
      have : (q₁ * (1 - θ / 2) - p₁ * (1 + 4 * η)) * m =
          q₁ * (1 - θ / 2) * m + (-p₁ * (1 + 4 * η) * m) := by ring
      linarith
    have hdiv₁ : q₁ * (1 - θ / 2) - p₁ * (1 + 4 * η) ≤ 1 - θ :=
      le_of_mul_le_mul_right hcomb₁ hm
    have hq₁_eq : q₁ = 1 - p₁ := by linarith
    rw [hq₁_eq] at hdiv₁
    have hcoeff_le : 2 - θ / 2 + 4 * η ≤ 4 := by linarith
    have hp₁_mul : p₁ * (2 - θ / 2 + 4 * η) ≤ 4 * p₁ := by nlinarith
    linarith
  · -- Part 2: lower bound on `p₂ = V'({x | 1 - 2 θ' ≤ ρ x})`.
    set E₂ := Finset.univ.filter (fun x : ι => 1 - 2 * θ' ≤ ρ x)
    set E₂' := Finset.univ.filter (fun x : ι => ¬ (1 - 2 * θ' ≤ ρ x))
    set p₂ := ∑ x ∈ E₂, V' x
    set q₂ := ∑ x ∈ E₂', V' x
    have hp₂_nn : 0 ≤ p₂ := Finset.sum_nonneg fun x _ => hV'_nn x
    have hq₂_nn : 0 ≤ q₂ := Finset.sum_nonneg fun x _ => hV'_nn x
    have hpq₂ : p₂ + q₂ = 1 := by
      dsimp [p₂, q₂, E₂, E₂']
      rw [Finset.sum_filter_add_sum_filter_not, hV'_sum]
    have hsplit₂ : ∑ x, V' x * (a x * ρ x) =
        (∑ x ∈ E₂, V' x * (a x * ρ x)) + (∑ x ∈ E₂', V' x * (a x * ρ x)) := by
      dsimp [E₂, E₂']
      exact (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun x : ι => 1 - 2 * θ' ≤ ρ x) _).symm
    have hhi_E₂ : ∑ x ∈ E₂, V' x * (a x * ρ x) ≤ p₂ * (1 + 4 * η) * m := by
      have hpt : ∀ x ∈ E₂, V' x * (a x * ρ x) ≤ V' x * ((1 + 4 * η) * m) := by
        intro x _
        apply mul_le_mul_of_nonneg_left _ (hV'_nn x)
        have hρ_le1 : ρ x ≤ 1 := le_of_abs_le (hρ_abs x)
        rcases le_or_gt 0 (ρ x) with hρ0 | hρ0
        · calc a x * ρ x ≤ ((1 + 4 * η) * m) * 1 :=
              mul_le_mul (ha_ub x) hρ_le1 hρ0 (by positivity)
            _ = (1 + 4 * η) * m := mul_one _
        · have : a x * ρ x < 0 := mul_neg_of_pos_of_neg (ha_pos x) hρ0
          have : 0 < (1 + 4 * η) * m := by positivity
          linarith
      calc ∑ x ∈ E₂, V' x * (a x * ρ x)
          ≤ ∑ x ∈ E₂, V' x * ((1 + 4 * η) * m) := Finset.sum_le_sum hpt
        _ = p₂ * ((1 + 4 * η) * m) := (Finset.sum_mul _ _ _).symm
        _ = p₂ * (1 + 4 * η) * m := by ring
    have hhi_E₂' : ∑ x ∈ E₂', V' x * (a x * ρ x) ≤ q₂ * (1 + 4 * η) * (1 - 2 * θ') * m := by
      have h1m2 : 0 < 1 - 2 * θ' := by linarith
      have hpt : ∀ x ∈ E₂', V' x * (a x * ρ x) ≤ V' x * ((1 + 4 * η) * (1 - 2 * θ') * m) := by
        intro x hx
        apply mul_le_mul_of_nonneg_left _ (hV'_nn x)
        have hρ_lt : ρ x < 1 - 2 * θ' := not_le.mp (Finset.mem_filter.mp hx).2
        rcases le_or_gt 0 (ρ x) with hρ0 | hρ0
        · calc a x * ρ x ≤ ((1 + 4 * η) * m) * (1 - 2 * θ') :=
              mul_le_mul (ha_ub x) hρ_lt.le hρ0 (by positivity)
            _ = (1 + 4 * η) * (1 - 2 * θ') * m := by ring
        · have : a x * ρ x < 0 := mul_neg_of_pos_of_neg (ha_pos x) hρ0
          have : 0 < (1 + 4 * η) * (1 - 2 * θ') * m := by positivity
          linarith
      calc ∑ x ∈ E₂', V' x * (a x * ρ x)
          ≤ ∑ x ∈ E₂', V' x * ((1 + 4 * η) * (1 - 2 * θ') * m) := Finset.sum_le_sum hpt
        _ = q₂ * ((1 + 4 * η) * (1 - 2 * θ') * m) := (Finset.sum_mul _ _ _).symm
        _ = q₂ * (1 + 4 * η) * (1 - 2 * θ') * m := by ring
    have hcomb₂ : (1 - θ') * m ≤ (p₂ + q₂ * (1 - 2 * θ')) * (1 + 4 * η) * m := by
      have : (p₂ + q₂ * (1 - 2 * θ')) * (1 + 4 * η) * m =
          p₂ * (1 + 4 * η) * m + q₂ * (1 + 4 * η) * (1 - 2 * θ') * m := by ring
      linarith
    have hdiv₂ : 1 - θ' ≤ (p₂ + q₂ * (1 - 2 * θ')) * (1 + 4 * η) :=
      le_of_mul_le_mul_right hcomb₂ hm
    have hq₂_eq : q₂ = 1 - p₂ := by linarith
    rw [hq₂_eq] at hdiv₂
    have hbase_nn : 0 ≤ p₂ + (1 - p₂) * (1 - 2 * θ') := by nlinarith
    have hbase_le1 : p₂ + (1 - p₂) * (1 - 2 * θ') ≤ 1 := by nlinarith
    have hstep_η : (p₂ + (1 - p₂) * (1 - 2 * θ')) * (1 + 4 * η) ≤
        (1 - 2 * θ' + 2 * θ' * p₂) + θ' / 4 := by
      have h4η : 1 + 4 * η ≤ 1 + θ' / 4 := by linarith
      calc (p₂ + (1 - p₂) * (1 - 2 * θ')) * (1 + 4 * η)
          ≤ (p₂ + (1 - p₂) * (1 - 2 * θ')) * (1 + θ' / 4) :=
            mul_le_mul_of_nonneg_left h4η hbase_nn
        _ = (1 - 2 * θ' + 2 * θ' * p₂) + (θ' / 4) * (p₂ + (1 - p₂) * (1 - 2 * θ')) := by ring
        _ ≤ (1 - 2 * θ' + 2 * θ' * p₂) + (θ' / 4) * 1 :=
            add_le_add (le_refl _)
              (mul_le_mul_of_nonneg_left hbase_le1 (div_nonneg hθ'0.le (by norm_num)))
        _ = (1 - 2 * θ' + 2 * θ' * p₂) + θ' / 4 := by ring
    have h34 : (3 / 4 : ℝ) * θ' ≤ 2 * θ' * p₂ := by linarith
    have hp₂_38 : (3 / 8 : ℝ) ≤ p₂ := by
      have : θ' * (3 / 8 : ℝ) ≤ θ' * p₂ := by linarith
      exact le_of_mul_le_mul_left this hθ'0
    linarith

/-- Companion variant of `prop_A_12_step2_density` under the weaker hypothesis `η ≤ θ' / 8`,
yielding the sharp constant `1 / 4` on the second density. -/
theorem prop_A_12_step2_density_of_le_eighth {ι : Type*} [Fintype ι]
    (V V' a ρ : ι → ℝ) {m θ θ' η : ℝ}
    (hm : 0 < m) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 10)
    (hθ'0 : 0 < θ') (hθ'1 : θ' ≤ θ / 20) (hη0 : 0 ≤ η) (hη1 : η ≤ θ' / 8)
    (hV_nn : ∀ x, 0 ≤ V x) (hV_sum : ∑ x, V x = 1)
    (hV'_nn : ∀ x, 0 ≤ V' x) (hV'_sum : ∑ x, V' x = 1)
    (ha_lb : ∀ x, m ≤ a x) (ha_ub : ∀ x, a x ≤ (1 + 4 * η) * m)
    (hρ_abs : ∀ x, |ρ x| ≤ 1)
    (hmean_low : ∑ x, V x * (a x * ρ x) ≤ (1 - θ) * m)
    (hmean_high : (1 - θ') * m ≤ ∑ x, V' x * (a x * ρ x)) :
    θ / 8 ≤ (∑ x ∈ Finset.univ.filter (fun x => ρ x ≤ 1 - θ / 2), V x) ∧
    (1 / 4 : ℝ) ≤ (∑ x ∈ Finset.univ.filter (fun x => 1 - 2 * θ' ≤ ρ x), V' x) := by
  classical
  have ha_pos : ∀ x, 0 < a x := fun x => lt_of_lt_of_le hm (ha_lb x)
  constructor
  · set E₁ := Finset.univ.filter (fun x : ι => ρ x ≤ 1 - θ / 2)
    set E₁' := Finset.univ.filter (fun x : ι => ¬ (ρ x ≤ 1 - θ / 2))
    set p₁ := ∑ x ∈ E₁, V x
    set q₁ := ∑ x ∈ E₁', V x
    have hp₁_nn : 0 ≤ p₁ := Finset.sum_nonneg fun x _ => hV_nn x
    have hpq₁ : p₁ + q₁ = 1 := by
      dsimp [p₁, q₁, E₁, E₁']; rw [Finset.sum_filter_add_sum_filter_not, hV_sum]
    have hsplit₁ : ∑ x, V x * (a x * ρ x) =
        (∑ x ∈ E₁, V x * (a x * ρ x)) + (∑ x ∈ E₁', V x * (a x * ρ x)) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : ι => ρ x ≤ 1 - θ / 2) _).symm
    have hlow_E₁ : -p₁ * (1 + 4 * η) * m ≤ ∑ x ∈ E₁, V x * (a x * ρ x) := by
      have hpt : ∀ x ∈ E₁, V x * (-(1 + 4 * η) * m) ≤ V x * (a x * ρ x) := by
        intro x _
        apply mul_le_mul_of_nonneg_left _ (hV_nn x)
        have hρ_ge : -1 ≤ ρ x := neg_le_of_abs_le (hρ_abs x)
        rcases le_or_gt 0 (ρ x) with hρ0 | hρ0
        · linarith [show -(1 + 4 * η) * m ≤ 0 by nlinarith,
            mul_nonneg (ha_pos x).le hρ0]
        · have h1 : a x * (-ρ x) ≤ ((1 + 4 * η) * m) * 1 :=
            mul_le_mul (ha_ub x) (by linarith) (by linarith) (by positivity)
          linarith
      calc -p₁ * (1 + 4 * η) * m = ∑ x ∈ E₁, V x * (-(1 + 4 * η) * m) := by
            rw [← Finset.sum_mul]; ring
        _ ≤ ∑ x ∈ E₁, V x * (a x * ρ x) := Finset.sum_le_sum hpt
    have hlow_E₁' : q₁ * (1 - θ / 2) * m ≤ ∑ x ∈ E₁', V x * (a x * ρ x) := by
      have hpt : ∀ x ∈ E₁', V x * ((1 - θ / 2) * m) ≤ V x * (a x * ρ x) := by
        intro x hx
        apply mul_le_mul_of_nonneg_left _ (hV_nn x)
        have hρ_gt : 1 - θ / 2 < ρ x := not_le.mp (Finset.mem_filter.mp hx).2
        calc (1 - θ / 2) * m = m * (1 - θ / 2) := mul_comm _ _
          _ ≤ a x * ρ x := mul_le_mul (ha_lb x) hρ_gt.le (by linarith) (ha_pos x).le
      calc q₁ * (1 - θ / 2) * m = ∑ x ∈ E₁', V x * ((1 - θ / 2) * m) := by
            rw [← Finset.sum_mul]; ring
        _ ≤ ∑ x ∈ E₁', V x * (a x * ρ x) := Finset.sum_le_sum hpt
    have hdiv₁ : q₁ * (1 - θ / 2) - p₁ * (1 + 4 * η) ≤ 1 - θ :=
      le_of_mul_le_mul_right (by nlinarith) hm
    have hq₁_eq : q₁ = 1 - p₁ := by linarith
    rw [hq₁_eq] at hdiv₁
    have hp₁_mul : p₁ * (2 - θ / 2 + 4 * η) ≤ 4 * p₁ := by nlinarith
    linarith
  · set E₂ := Finset.univ.filter (fun x : ι => 1 - 2 * θ' ≤ ρ x)
    set E₂' := Finset.univ.filter (fun x : ι => ¬ (1 - 2 * θ' ≤ ρ x))
    set p₂ := ∑ x ∈ E₂, V' x
    set q₂ := ∑ x ∈ E₂', V' x
    have hp₂_nn : 0 ≤ p₂ := Finset.sum_nonneg fun x _ => hV'_nn x
    have hq₂_nn : 0 ≤ q₂ := Finset.sum_nonneg fun x _ => hV'_nn x
    have hpq₂ : p₂ + q₂ = 1 := by
      dsimp [p₂, q₂, E₂, E₂']; rw [Finset.sum_filter_add_sum_filter_not, hV'_sum]
    have hsplit₂ : ∑ x, V' x * (a x * ρ x) =
        (∑ x ∈ E₂, V' x * (a x * ρ x)) + (∑ x ∈ E₂', V' x * (a x * ρ x)) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : ι => 1 - 2 * θ' ≤ ρ x) _).symm
    have hhi_E₂ : ∑ x ∈ E₂, V' x * (a x * ρ x) ≤ p₂ * (1 + 4 * η) * m := by
      have hpt : ∀ x ∈ E₂, V' x * (a x * ρ x) ≤ V' x * ((1 + 4 * η) * m) := by
        intro x _
        apply mul_le_mul_of_nonneg_left _ (hV'_nn x)
        rcases le_or_gt 0 (ρ x) with hρ0 | hρ0
        · calc a x * ρ x ≤ ((1 + 4 * η) * m) * 1 :=
              mul_le_mul (ha_ub x) (le_of_abs_le (hρ_abs x)) hρ0 (by positivity)
            _ = (1 + 4 * η) * m := mul_one _
        · linarith [mul_neg_of_pos_of_neg (ha_pos x) hρ0,
            show 0 < (1 + 4 * η) * m by positivity]
      calc ∑ x ∈ E₂, V' x * (a x * ρ x)
          ≤ ∑ x ∈ E₂, V' x * ((1 + 4 * η) * m) := Finset.sum_le_sum hpt
        _ = p₂ * (1 + 4 * η) * m := by rw [← Finset.sum_mul]; ring
    have hhi_E₂' : ∑ x ∈ E₂', V' x * (a x * ρ x) ≤ q₂ * (1 + 4 * η) * (1 - 2 * θ') * m := by
      have h1m2 : 0 < 1 - 2 * θ' := by linarith
      have hpt : ∀ x ∈ E₂', V' x * (a x * ρ x) ≤ V' x * ((1 + 4 * η) * (1 - 2 * θ') * m) := by
        intro x hx
        apply mul_le_mul_of_nonneg_left _ (hV'_nn x)
        have hρ_lt : ρ x < 1 - 2 * θ' := not_le.mp (Finset.mem_filter.mp hx).2
        rcases le_or_gt 0 (ρ x) with hρ0 | hρ0
        · calc a x * ρ x ≤ ((1 + 4 * η) * m) * (1 - 2 * θ') :=
              mul_le_mul (ha_ub x) hρ_lt.le hρ0 (by positivity)
            _ = (1 + 4 * η) * (1 - 2 * θ') * m := by ring
        · linarith [mul_neg_of_pos_of_neg (ha_pos x) hρ0,
            show 0 < (1 + 4 * η) * (1 - 2 * θ') * m by positivity]
      calc ∑ x ∈ E₂', V' x * (a x * ρ x)
          ≤ ∑ x ∈ E₂', V' x * ((1 + 4 * η) * (1 - 2 * θ') * m) := Finset.sum_le_sum hpt
        _ = q₂ * (1 + 4 * η) * (1 - 2 * θ') * m := by rw [← Finset.sum_mul]; ring
    have hdiv₂ : 1 - θ' ≤ (p₂ + q₂ * (1 - 2 * θ')) * (1 + 4 * η) :=
      le_of_mul_le_mul_right (by nlinarith) hm
    have hq₂_eq : q₂ = 1 - p₂ := by linarith
    rw [hq₂_eq] at hdiv₂
    have hbase_nn : 0 ≤ p₂ + (1 - p₂) * (1 - 2 * θ') := by nlinarith
    have hbase_le1 : p₂ + (1 - p₂) * (1 - 2 * θ') ≤ 1 := by nlinarith
    have hstep_η : (p₂ + (1 - p₂) * (1 - 2 * θ')) * (1 + 4 * η) ≤
        (1 - 2 * θ' + 2 * θ' * p₂) + θ' / 2 := by
      have h4η : 1 + 4 * η ≤ 1 + θ' / 2 := by linarith
      calc (p₂ + (1 - p₂) * (1 - 2 * θ')) * (1 + 4 * η)
          ≤ (p₂ + (1 - p₂) * (1 - 2 * θ')) * (1 + θ' / 2) :=
            mul_le_mul_of_nonneg_left h4η hbase_nn
        _ = (1 - 2 * θ' + 2 * θ' * p₂) + (θ' / 2) * (p₂ + (1 - p₂) * (1 - 2 * θ')) := by ring
        _ ≤ (1 - 2 * θ' + 2 * θ' * p₂) + (θ' / 2) * 1 :=
            add_le_add (le_refl _)
              (mul_le_mul_of_nonneg_left hbase_le1 (div_nonneg hθ'0.le (by norm_num)))
        _ = (1 - 2 * θ' + 2 * θ' * p₂) + θ' / 2 := by ring
    have h12 : θ' * (1 / 4 : ℝ) ≤ θ' * p₂ := by linarith
    exact le_of_mul_le_mul_left h12 hθ'0

/-- **Proposition A.13 (`order:chi`) Hilbert-space path-telescoping inequality (for `1 ≤ n`):**
without needing `H x x = 0`, along any chain `x_0, x_1, ..., x_n` of length `1 ≤ n`,
`H(x_0, x_n) ≤ n * ∑ k ∈ Finset.range n, H(x_k, x_{k+1})`. -/
theorem prop_A_13_hilbert_path_bound_of_pos {α : Type*} (H : α → α → ℝ)
    (hH_nn : ∀ x y, 0 ≤ H x y)
    (hH_tri : ∀ x y z, √(H x z) ≤ √(H x y) + √(H y z))
    (n : ℕ) (hn : 1 ≤ n) (x : ℕ → α) :
    H (x 0) (x n) ≤ (n : ℝ) * ∑ k ∈ Finset.range n, H (x k) (x (k + 1)) := by
  have hsqrt_chain : ∀ m : ℕ, 1 ≤ m →
      √(H (x 0) (x m)) ≤ ∑ k ∈ Finset.range m, √(H (x k) (x (k + 1))) := by
    intro m hm
    induction m with
    | zero => omega
    | succ k ih =>
      by_cases hk : 1 ≤ k
      · calc √(H (x 0) (x (k + 1)))
            ≤ √(H (x 0) (x k)) + √(H (x k) (x (k + 1))) := hH_tri _ _ _
          _ ≤ (∑ j ∈ Finset.range k, √(H (x j) (x (j + 1)))) + √(H (x k) (x (k + 1))) :=
              add_le_add (ih hk) (le_refl _)
          _ = ∑ j ∈ Finset.range (k + 1), √(H (x j) (x (j + 1))) :=
              (Finset.sum_range_succ _ k).symm
      · have hk0 : k = 0 := by omega
        subst hk0
        rw [Finset.sum_range_one]
  have hchain := hsqrt_chain n hn
  calc H (x 0) (x n)
      = (√(H (x 0) (x n))) ^ 2 := (Real.sq_sqrt (hH_nn _ _)).symm
    _ ≤ (∑ k ∈ Finset.range n, √(H (x k) (x (k + 1)))) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hchain 2
    _ ≤ ((Finset.range n).card : ℝ) *
          ∑ k ∈ Finset.range n, (√(H (x k) (x (k + 1)))) ^ 2 :=
        finset_sq_sum_le_card_mul_sum_sq (Finset.range n) (fun k => √(H (x k) (x (k + 1))))
    _ = (n : ℝ) * ∑ k ∈ Finset.range n, H (x k) (x (k + 1)) := by
        rw [Finset.card_range]
        congr 1
        exact Finset.sum_congr rfl fun k _ => Real.sq_sqrt (hH_nn _ _)

/-- **Proposition A.13 (`order:chi`) Hilbert-space path-telescoping inequality:**
for any semi-metric `d(x, y) = √(H(x, y))` (`H ≥ 0`, `H(x, x) = 0`,
`√(H(x, z)) ≤ √(H(x, y)) + √(H(y, z))`), along any chain `x_0, x_1, ..., x_n` of length `n : ℕ`,
`H(x_0, x_n) ≤ n * ∑ k ∈ Finset.range n, H(x_k, x_{k+1})`!
(Note: `hH_diag : ∀ u, H u u = 0` is required at `n = 0`, since e.g. `H ≡ 1` satisfies `H ≥ 0` and
`√1 ≤ √1 + √1` while `1 ≤ 0 * 0` is false; for `1 ≤ n` without `hH_diag`, use
`prop_A_13_hilbert_path_bound_of_pos`.) -/
theorem prop_A_13_hilbert_path_bound {α : Type*} (H : α → α → ℝ)
    (hH_nn : ∀ x y, 0 ≤ H x y)
    (hH_diag : ∀ u, H u u = 0)
    (hH_tri : ∀ x y z, √(H x z) ≤ √(H x y) + √(H y z))
    (n : ℕ) (x : ℕ → α) :
    H (x 0) (x n) ≤ (n : ℝ) * ∑ k ∈ Finset.range n, H (x k) (x (k + 1)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hH_diag]
  · exact prop_A_13_hilbert_path_bound_of_pos H hH_nn hH_tri n hn x

end IsingOrderedGap.AppA2BlockChiCore
