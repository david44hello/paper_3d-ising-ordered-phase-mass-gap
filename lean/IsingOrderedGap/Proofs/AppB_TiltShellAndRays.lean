-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Earlier material and modification notices are listed in NOTICE.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Appendix B.3 Tilt Shell & Ray Summation Core (version 3)

Self-contained analytic and combinatorial proofs for Lemmas B.11 (`tilt:shell`) and
B.12 (`tilt:rays`):
1. `lem_B_11_iterated_defect`: induction on `m` steps of `D(j) ≤ ℓ₀^{-10} D(j+1) + C_1 Z(j)`
   yielding `D(0) ≤ C_1 ∑_{j < m} ℓ₀^{-10 j} Z(j) + ℓ₀^{-10 m} D(m)`.
2. `lem_B_11_shell_combine`: combining the `ϑ^{-2}` pieces with remainder `ϑ^{10}` yields
   `C * C_3 * u_0 * A^{1/2} + C * ϑ^8 * A^{1/2} + C_ϑ * avg_w`.
3. `lem_B_12_excluded_directions`: for `1 ≤ a < 2` and `H ≥ 1`, the dyadic shell sum
   `∑' k : ℕ, ((2 : ℝ) ^ k * H) ^ (a - 2)` is summable and bounded by `C_a * H ^ (a - 2)`.
4. `lem_B_12_step2_error_sum`: summing `D * (max H₀ (2 D))^ε * (max H₀ D)^{-5}` over dyadic
   shells `D = 2^m` (`m ≥ 0`) for `0 < ε ≤ 1/100` is bounded by `C * H₀ ^ (-3 : ℝ)`.
5. `lem_B_12_step3_exponent_bound`: for `1 ≤ a < 2`, `ε₁ > 0`, `ε ≤ (2 - a) / 4`,
   `γ ≤ (2 - a) * ε₁ / 4`, `ε₂ ≤ (2 - a) * ε₁ / 4`, and `R₀ = (1/2) r^{ε₁}` with `r ≥ 1`,
   `r^{ε₂} * (R₀^ε + r^γ) * R₀^{a - 2} ≤ 2 ^ (2 - a) * 2`.
6. `lem_B_12_final_combine`: combining Steps 2 & 3 gives `∑_{i} avg_{S_i} w ≤ A^{1/2} n (C/H₀ + C(H₀) u₀ / δ)`.
-/

@[expose] public section

open Filter Topology Finset BigOperators

namespace IsingOrderedGap.AppBTiltShellAndRays

/-- **Lemma B.11 (`tilt:shell`) iteration:** `m`-step unfolding of
`D j ≤ ℓ₀^{-10} * D (j + 1) + C₁ * Z j` for `ℓ₀ ≥ 2`. -/
theorem lem_B_11_iterated_defect {ℓ₀ C₁ : ℝ} (hℓ₀ : 2 ≤ ℓ₀) (hC₁ : 0 ≤ C₁)
    (D Z : ℕ → ℝ) (hstep : ∀ j : ℕ, D j ≤ ℓ₀ ^ (-(10 : ℝ)) * D (j + 1) + C₁ * Z j) :
    ∀ m : ℕ, D 0 ≤ C₁ * ∑ j ∈ Finset.range m, ℓ₀ ^ (-(10 * (j : ℝ))) * Z j +
      ℓ₀ ^ (-(10 * (m : ℝ))) * D m := by
  have hℓ₀_pos : 0 < ℓ₀ := by linarith
  intro m
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hm_nonneg : 0 ≤ ℓ₀ ^ (-(10 * (m : ℝ))) := Real.rpow_nonneg hℓ₀_pos.le _
    have h1 : ℓ₀ ^ (-(10 * (m : ℝ))) * D m ≤
        ℓ₀ ^ (-(10 * (m : ℝ))) * (ℓ₀ ^ (-(10 : ℝ)) * D (m + 1) + C₁ * Z m) :=
      mul_le_mul_of_nonneg_left (hstep m) hm_nonneg
    have hexp : ℓ₀ ^ (-(10 * ((m + 1 : ℕ) : ℝ))) = ℓ₀ ^ (-(10 * (m : ℝ))) * ℓ₀ ^ (-(10 : ℝ)) := by
      have harg : -(10 * ((m + 1 : ℕ) : ℝ)) = -(10 * (m : ℝ)) + -(10 : ℝ) := by
        push_cast
        ring
      rw [harg, Real.rpow_add hℓ₀_pos]
    calc D 0
      _ ≤ C₁ * ∑ j ∈ Finset.range m, ℓ₀ ^ (-(10 * (j : ℝ))) * Z j +
            ℓ₀ ^ (-(10 * (m : ℝ))) * D m := ih
      _ ≤ C₁ * ∑ j ∈ Finset.range m, ℓ₀ ^ (-(10 * (j : ℝ))) * Z j +
            ℓ₀ ^ (-(10 * (m : ℝ))) * (ℓ₀ ^ (-(10 : ℝ)) * D (m + 1) + C₁ * Z m) := by
          linarith [h1]
      _ = C₁ * ((∑ j ∈ Finset.range m, ℓ₀ ^ (-(10 * (j : ℝ))) * Z j) +
            ℓ₀ ^ (-(10 * (m : ℝ))) * Z m) +
            (ℓ₀ ^ (-(10 * (m : ℝ))) * ℓ₀ ^ (-(10 : ℝ))) * D (m + 1) := by ring
      _ = C₁ * ∑ j ∈ Finset.range (m + 1), ℓ₀ ^ (-(10 * (j : ℝ))) * Z j +
            ℓ₀ ^ (-(10 * ((m + 1 : ℕ) : ℝ))) * D (m + 1) := by
          rw [Finset.sum_range_succ, hexp]

/-- **Lemma B.12 (`tilt:rays`, Step 1 & Step 2):** dyadic shell sum for `a < 2` gives
`∑' k : ℕ, ((2 : ℝ)^k * H)^(a - 2) ≤ (1 - 2^(a - 2))⁻¹ * H^(a - 2)`. -/
theorem lem_B_12_excluded_directions {a : ℝ} (ha : a < 2) {H : ℝ} (hH : 0 < H) :
    Summable (fun k : ℕ => ((2 : ℝ) ^ k * H) ^ (a - 2)) ∧
    ∑' k : ℕ, ((2 : ℝ) ^ k * H) ^ (a - 2) = (1 - (2 : ℝ) ^ (a - 2))⁻¹ * H ^ (a - 2) := by
  have hterm : (fun k : ℕ => ((2 : ℝ) ^ k * H) ^ (a - 2)) =
      fun k : ℕ => ((2 : ℝ) ^ (a - 2)) ^ k * H ^ (a - 2) := by
    ext k
    rw [Real.mul_rpow (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k) hH.le,
      ← Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 2) (a - 2) k]
  have hq0 : 0 ≤ (2 : ℝ) ^ (a - 2) := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (a - 2)
  have hq1 : (2 : ℝ) ^ (a - 2) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by linarith : a - 2 < 0)
  have hsum : HasSum (fun k : ℕ => ((2 : ℝ) ^ (a - 2)) ^ k * H ^ (a - 2))
      ((1 - (2 : ℝ) ^ (a - 2))⁻¹ * H ^ (a - 2)) :=
    (hasSum_geometric_of_lt_one hq0 hq1).mul_right (H ^ (a - 2))
  rw [← hterm] at hsum
  exact ⟨hsum.summable, hsum.tsum_eq⟩

private lemma sq_mul_rpow_neg_five {x : ℝ} (hx : 0 < x) :
    x ^ 2 * x ^ (-(5 : ℝ)) = x ^ (-(3 : ℝ)) := by
  rw [← Real.rpow_two, ← Real.rpow_add hx]
  congr 1
  norm_num

private lemma sum_pow_two_le (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), (2 : ℝ) ^ m ≤ 2 * (2 : ℝ) ^ n := by
  induction n with
  | zero =>
    rw [zero_add, Finset.sum_range_one]
    norm_num
  | succ n ih =>
    calc ∑ m ∈ Finset.range (n + 1 + 1), (2 : ℝ) ^ m
      _ = (∑ m ∈ Finset.range (n + 1), (2 : ℝ) ^ m) + (2 : ℝ) ^ (n + 1) :=
          Finset.sum_range_succ _ (n + 1)
      _ ≤ 2 * (2 : ℝ) ^ n + (2 : ℝ) ^ (n + 1) := by linarith [ih]
      _ = 2 * (2 : ℝ) ^ (n + 1) := by
          rw [pow_succ]
          ring

private lemma exists_dyadic_bracket {H₀ : ℝ} (hH₀ : 1 ≤ H₀) :
    ∃ K : ℕ, (2 : ℝ) ^ K ≤ H₀ ∧ H₀ < (2 : ℝ) ^ (K + 1) := by
  have hnat_pow : ∀ n : ℕ, (n : ℝ) ≤ (2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      calc ((n + 1 : ℕ) : ℝ)
        _ = (n : ℝ) + 1 := by push_cast; ring
        _ ≤ (2 : ℝ) ^ n + (2 : ℝ) ^ n := by
            have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
            linarith
        _ = (2 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring
  have haux : ∀ N : ℕ, H₀ < (2 : ℝ) ^ N →
      ∃ K : ℕ, (2 : ℝ) ^ K ≤ H₀ ∧ H₀ < (2 : ℝ) ^ (K + 1) := by
    intro N
    induction N with
    | zero =>
      intro h0
      norm_num at h0
      linarith
    | succ N ih =>
      intro hN1
      by_cases hN : H₀ < (2 : ℝ) ^ N
      · exact ih hN
      · exact ⟨N, le_of_not_gt hN, hN1⟩
  obtain ⟨N, hN⟩ := exists_nat_gt H₀
  exact haux N (lt_of_lt_of_le hN (hnat_pow N))

/-- **Lemma B.12 (`tilt:rays`, Step 2 error sum):** for `H₀ ≥ 1` and `0 < ε ≤ 1/100`,
the dyadic error sum `∑' m : ℕ, (2 : ℝ)^m * (max H₀ (2 * 2^m))^ε * (max H₀ (2^m))^{-5}`
is summable and bounded by `C * H₀ ^ (-3 : ℝ)` with an explicit universal constant `C`. -/
theorem lem_B_12_step2_error_sum {H₀ ε : ℝ} (hH₀ : 1 ≤ H₀) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 100) :
    Summable (fun m : ℕ =>
      (2 : ℝ) ^ m * (max H₀ (2 * (2 : ℝ) ^ m)) ^ ε * (max H₀ ((2 : ℝ) ^ m)) ^ (-(5 : ℝ))) ∧
    ∑' m : ℕ,
      (2 : ℝ) ^ m * (max H₀ (2 * (2 : ℝ) ^ m)) ^ ε * (max H₀ ((2 : ℝ) ^ m)) ^ (-(5 : ℝ)) ≤
        32 * H₀ ^ (-(3 : ℝ)) := by
  let f : ℕ → ℝ := fun m =>
    (2 : ℝ) ^ m * (max H₀ (2 * (2 : ℝ) ^ m)) ^ ε * (max H₀ ((2 : ℝ) ^ m)) ^ (-(5 : ℝ))
  show Summable f ∧ ∑' m : ℕ, f m ≤ 32 * H₀ ^ (-(3 : ℝ))
  have hH₀_pos : 0 < H₀ := lt_of_lt_of_le zero_lt_one hH₀
  have hε_le1 : ε ≤ 1 := by linarith
  have hf_nonneg : ∀ m : ℕ, 0 ≤ f m := by
    intro m
    have h1 : 0 ≤ (2 : ℝ) ^ m := pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) m
    have h2 : 0 ≤ (max H₀ (2 * (2 : ℝ) ^ m)) ^ ε :=
      Real.rpow_nonneg (le_trans hH₀_pos.le (le_max_left _ _)) ε
    have h3 : 0 ≤ (max H₀ ((2 : ℝ) ^ m)) ^ (-(5 : ℝ)) :=
      Real.rpow_nonneg (le_trans hH₀_pos.le (le_max_left _ _)) (-(5 : ℝ))
    exact mul_nonneg (mul_nonneg h1 h2) h3
  obtain ⟨K, hK_le, hK_lt⟩ := exists_dyadic_bracket hH₀
  have htail_le : ∀ j : ℕ, f (j + (K + 1)) ≤ (2 * H₀ ^ (-(3 : ℝ))) * (2 : ℝ)⁻¹ ^ j := by
    intro j
    let X : ℝ := (2 : ℝ) ^ (j + (K + 1))
    have h2j_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have hX_eq : X = (2 : ℝ) ^ j * (2 : ℝ) ^ (K + 1) := pow_add (2 : ℝ) j (K + 1)
    have h2jH_le_X : (2 : ℝ) ^ j * H₀ ≤ X := by
      rw [hX_eq]
      exact mul_le_mul_of_nonneg_left hK_lt.le (by linarith)
    have hH_le_X : H₀ ≤ X := by
      calc H₀ = 1 * H₀ := (one_mul H₀).symm
        _ ≤ (2 : ℝ) ^ j * H₀ := mul_le_mul_of_nonneg_right h2j_ge1 hH₀_pos.le
        _ ≤ X := h2jH_le_X
    have hX_ge1 : 1 ≤ X := le_trans hH₀ hH_le_X
    have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one hX_ge1
    have hmax1 : max H₀ X = X := max_eq_right hH_le_X
    have hmax2 : max H₀ (2 * X) = 2 * X := max_eq_right (by linarith)
    have hrpow_eps : (2 * X) ^ ε ≤ 2 * X := by
      calc (2 * X) ^ ε ≤ (2 * X) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 2 * X) hε_le1
        _ = 2 * X := Real.rpow_one (2 * X)
    have hf_step1 : f (j + (K + 1)) ≤ 2 * X ^ (-(3 : ℝ)) := by
      change X * (max H₀ (2 * X)) ^ ε * (max H₀ X) ^ (-(5 : ℝ)) ≤ 2 * X ^ (-(3 : ℝ))
      rw [hmax1, hmax2]
      have hmul : X * (2 * X) ^ ε * X ^ (-(5 : ℝ)) ≤ X * (2 * X) * X ^ (-(5 : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow_eps hX_pos.le)
          (Real.rpow_nonneg hX_pos.le _)
      calc X * (2 * X) ^ ε * X ^ (-(5 : ℝ))
        _ ≤ X * (2 * X) * X ^ (-(5 : ℝ)) := hmul
        _ = 2 * (X ^ 2 * X ^ (-(5 : ℝ))) := by ring
        _ = 2 * X ^ (-(3 : ℝ)) := by rw [sq_mul_rpow_neg_five hX_pos]
    have hX_neg3 : X ^ (-(3 : ℝ)) ≤ H₀ ^ (-(3 : ℝ)) * (2 : ℝ)⁻¹ ^ j := by
      have hpos_prod : 0 < (2 : ℝ) ^ j * H₀ := mul_pos (by linarith) hH₀_pos
      have hstepA : X ^ (-(3 : ℝ)) ≤ ((2 : ℝ) ^ j * H₀) ^ (-(3 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hpos_prod h2jH_le_X (by norm_num : -(3 : ℝ) ≤ 0)
      have hstepB : ((2 : ℝ) ^ j * H₀) ^ (-(3 : ℝ)) =
          ((2 : ℝ) ^ j) ^ (-(3 : ℝ)) * H₀ ^ (-(3 : ℝ)) :=
        Real.mul_rpow (by linarith : (0 : ℝ) ≤ (2 : ℝ) ^ j) hH₀_pos.le
      have hstepC : ((2 : ℝ) ^ j) ^ (-(3 : ℝ)) ≤ (2 : ℝ)⁻¹ ^ j := by
        calc ((2 : ℝ) ^ j) ^ (-(3 : ℝ))
          _ ≤ ((2 : ℝ) ^ j) ^ (-1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le h2j_ge1 (by norm_num : -(3 : ℝ) ≤ -1)
          _ = ((2 : ℝ) ^ (-1 : ℝ)) ^ j :=
              (Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 2) (-1 : ℝ) j).symm
          _ = (2 : ℝ)⁻¹ ^ j := by rw [Real.rpow_neg_one]
      calc X ^ (-(3 : ℝ))
        _ ≤ ((2 : ℝ) ^ j * H₀) ^ (-(3 : ℝ)) := hstepA
        _ = ((2 : ℝ) ^ j) ^ (-(3 : ℝ)) * H₀ ^ (-(3 : ℝ)) := hstepB
        _ ≤ (2 : ℝ)⁻¹ ^ j * H₀ ^ (-(3 : ℝ)) :=
            mul_le_mul_of_nonneg_right hstepC (Real.rpow_nonneg hH₀_pos.le _)
        _ = H₀ ^ (-(3 : ℝ)) * (2 : ℝ)⁻¹ ^ j := mul_comm _ _
    calc f (j + (K + 1))
      _ ≤ 2 * X ^ (-(3 : ℝ)) := hf_step1
      _ ≤ 2 * (H₀ ^ (-(3 : ℝ)) * (2 : ℝ)⁻¹ ^ j) :=
          mul_le_mul_of_nonneg_left hX_neg3 (by norm_num : (0 : ℝ) ≤ 2)
      _ = (2 * H₀ ^ (-(3 : ℝ))) * (2 : ℝ)⁻¹ ^ j := by ring
  have hg_base : Summable (fun j : ℕ => (2 : ℝ)⁻¹ ^ j) :=
    summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
      (by norm_num : (2 : ℝ)⁻¹ < 1)
  have hg_sum : Summable (fun j : ℕ => (2 * H₀ ^ (-(3 : ℝ))) * (2 : ℝ)⁻¹ ^ j) :=
    hg_base.mul_left (2 * H₀ ^ (-(3 : ℝ)))
  have htail_sum : Summable (fun j : ℕ => f (j + (K + 1))) :=
    Summable.of_nonneg_of_le (fun j => hf_nonneg (j + (K + 1))) htail_le hg_sum
  have hf_sum : Summable f := (summable_nat_add_iff (K + 1)).mp htail_sum
  have htail_tsum : ∑' j : ℕ, f (j + (K + 1)) ≤ 4 * H₀ ^ (-(3 : ℝ)) := by
    calc ∑' j : ℕ, f (j + (K + 1))
      _ ≤ ∑' j : ℕ, (2 * H₀ ^ (-(3 : ℝ))) * (2 : ℝ)⁻¹ ^ j :=
          htail_sum.tsum_le_tsum htail_le hg_sum
      _ = (2 * H₀ ^ (-(3 : ℝ))) * ∑' j : ℕ, (2 : ℝ)⁻¹ ^ j :=
          hg_base.tsum_mul_left (2 * H₀ ^ (-(3 : ℝ)))
      _ = (2 * H₀ ^ (-(3 : ℝ))) * 2 := by rw [tsum_geometric_inv_two]
      _ = 4 * H₀ ^ (-(3 : ℝ)) := by ring
  have hhead_term : ∀ m ∈ Finset.range (K + 1),
      f m ≤ (2 : ℝ) ^ m * (2 * H₀ * H₀ ^ (-(5 : ℝ))) := by
    intro m hm
    have hmK : m ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have h2m_le_K : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ K :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hmK
    have h2m_le_H : (2 : ℝ) ^ m ≤ H₀ := le_trans h2m_le_K hK_le
    have h2m_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ m := pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) m
    have hmax1 : max H₀ ((2 : ℝ) ^ m) = H₀ := max_eq_left h2m_le_H
    have hmax2 : max H₀ (2 * (2 : ℝ) ^ m) ≤ 2 * H₀ :=
      max_le (by linarith) (by linarith)
    have hrpow_eps : (max H₀ (2 * (2 : ℝ) ^ m)) ^ ε ≤ 2 * H₀ := by
      calc (max H₀ (2 * (2 : ℝ) ^ m)) ^ ε
        _ ≤ (2 * H₀) ^ ε :=
            Real.rpow_le_rpow (le_trans hH₀_pos.le (le_max_left _ _)) hmax2 hε0.le
        _ ≤ (2 * H₀) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 2 * H₀) hε_le1
        _ = 2 * H₀ := Real.rpow_one (2 * H₀)
    change (2 : ℝ) ^ m * (max H₀ (2 * (2 : ℝ) ^ m)) ^ ε * (max H₀ ((2 : ℝ) ^ m)) ^ (-(5 : ℝ)) ≤
      (2 : ℝ) ^ m * (2 * H₀ * H₀ ^ (-(5 : ℝ)))
    rw [hmax1]
    calc (2 : ℝ) ^ m * (max H₀ (2 * (2 : ℝ) ^ m)) ^ ε * H₀ ^ (-(5 : ℝ))
      _ ≤ (2 : ℝ) ^ m * (2 * H₀) * H₀ ^ (-(5 : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow_eps h2m_nonneg)
            (Real.rpow_nonneg hH₀_pos.le _)
      _ = (2 : ℝ) ^ m * (2 * H₀ * H₀ ^ (-(5 : ℝ))) := by ring
  have hhead_sum : ∑ m ∈ Finset.range (K + 1), f m ≤ 4 * H₀ ^ (-(3 : ℝ)) := by
    have hsum_2m : ∑ m ∈ Finset.range (K + 1), (2 : ℝ) ^ m ≤ 2 * H₀ :=
      le_trans (sum_pow_two_le K) (by linarith)
    have hc_nonneg : 0 ≤ 2 * H₀ * H₀ ^ (-(5 : ℝ)) :=
      mul_nonneg (by linarith) (Real.rpow_nonneg hH₀_pos.le _)
    calc ∑ m ∈ Finset.range (K + 1), f m
      _ ≤ ∑ m ∈ Finset.range (K + 1), (2 : ℝ) ^ m * (2 * H₀ * H₀ ^ (-(5 : ℝ))) :=
          Finset.sum_le_sum hhead_term
      _ = (∑ m ∈ Finset.range (K + 1), (2 : ℝ) ^ m) * (2 * H₀ * H₀ ^ (-(5 : ℝ))) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (2 * H₀) * (2 * H₀ * H₀ ^ (-(5 : ℝ))) :=
          mul_le_mul_of_nonneg_right hsum_2m hc_nonneg
      _ = 4 * (H₀ ^ 2 * H₀ ^ (-(5 : ℝ))) := by ring
      _ = 4 * H₀ ^ (-(3 : ℝ)) := by rw [sq_mul_rpow_neg_five hH₀_pos]
  refine ⟨hf_sum, ?_⟩
  have hsplit : (∑ m ∈ Finset.range (K + 1), f m) + ∑' j : ℕ, f (j + (K + 1)) = ∑' m : ℕ, f m :=
    hf_sum.sum_add_tsum_nat_add (K + 1)
  have hH_neg3_nonneg : 0 ≤ H₀ ^ (-(3 : ℝ)) := Real.rpow_nonneg hH₀_pos.le _
  linarith [hsplit, hhead_sum, htail_tsum, hH_neg3_nonneg]

/-- **Lemma B.12 (`tilt:rays`, Step 3 exponent bound):** for `1 ≤ a < 2`, `ε₁ > 0`,
`0 < ε ≤ (2 - a) / 4`, `0 ≤ γ ≤ (2 - a) * ε₁ / 4`, `0 ≤ ε₂ ≤ (2 - a) * ε₁ / 4`,
and `r ≥ 2 ^ (1 / ε₁)` (so `R₀ = (1/2) r^{ε₁} ≥ 1`),
`r^{ε₂} * (R₀^ε + r^γ) * R₀^{a - 2} ≤ 2 ^ (3 - a)`. -/
theorem lem_B_12_step3_exponent_bound {a ε₁ ε γ ε₂ r : ℝ}
    (ha1 : 1 ≤ a) (ha2 : a < 2) (hε₁ : 0 < ε₁)
    (hε0 : 0 < ε) (hε : ε ≤ (2 - a) / 4)
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ (2 - a) * ε₁ / 4)
    (hε₂0 : 0 ≤ ε₂) (hε₂ : ε₂ ≤ (2 - a) * ε₁ / 4)
    (hr : (2 : ℝ) ^ (1 / ε₁) ≤ r) :
    let R₀ := (1 / 2 : ℝ) * r ^ ε₁
    r ^ ε₂ * (R₀ ^ ε + r ^ γ) * R₀ ^ (a - 2) ≤ (2 : ℝ) ^ (3 - a) := by
  let R₀ : ℝ := (1 / 2 : ℝ) * r ^ ε₁
  show r ^ ε₂ * (R₀ ^ ε + r ^ γ) * R₀ ^ (a - 2) ≤ (2 : ℝ) ^ (3 - a)
  have hr1 : 1 ≤ r :=
    le_trans (Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) (div_nonneg zero_le_one hε₁.le)) hr
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr1
  have hR₀_nonneg : 0 ≤ R₀ :=
    mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (Real.rpow_nonneg hr0.le ε₁)
  have hR₀_a : R₀ ^ (a - 2) = (2 : ℝ) ^ (2 - a) * r ^ (ε₁ * (a - 2)) := by
    change ((1 / 2 : ℝ) * r ^ ε₁) ^ (a - 2) = (2 : ℝ) ^ (2 - a) * r ^ (ε₁ * (a - 2))
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) (Real.rpow_nonneg hr0.le ε₁),
      ← Real.rpow_mul hr0.le ε₁ (a - 2), one_div (2 : ℝ),
      Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2) (a - 2),
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) (a - 2)]
    have hneg : -(a - 2) = 2 - a := by ring
    rw [hneg]
  have hR₀_eps : R₀ ^ ε ≤ r ^ (ε₁ * ε) := by
    have h_eq : R₀ ^ ε = (1 / 2 : ℝ) ^ ε * r ^ (ε₁ * ε) := by
      change ((1 / 2 : ℝ) * r ^ ε₁) ^ ε = (1 / 2 : ℝ) ^ ε * r ^ (ε₁ * ε)
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) (Real.rpow_nonneg hr0.le ε₁),
        ← Real.rpow_mul hr0.le ε₁ ε]
    have h_half : (1 / 2 : ℝ) ^ ε ≤ 1 :=
      Real.rpow_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) hε0.le
    calc R₀ ^ ε
      _ = (1 / 2 : ℝ) ^ ε * r ^ (ε₁ * ε) := h_eq
      _ ≤ 1 * r ^ (ε₁ * ε) :=
          mul_le_mul_of_nonneg_right h_half (Real.rpow_nonneg hr0.le (ε₁ * ε))
      _ = r ^ (ε₁ * ε) := one_mul _
  have hprod_pos : 0 < (2 - a) * ε₁ := mul_pos (by linarith) hε₁
  have hexp1 : ε₂ + ε₁ * ε + ε₁ * (a - 2) ≤ 0 := by
    have h1 : ε₁ * ε ≤ (2 - a) * ε₁ / 4 := by
      calc ε₁ * ε ≤ ε₁ * ((2 - a) / 4) := mul_le_mul_of_nonneg_left hε hε₁.le
        _ = (2 - a) * ε₁ / 4 := by ring
    have h2 : ε₁ * (a - 2) = -((2 - a) * ε₁) := by ring
    linarith
  have hexp2 : ε₂ + γ + ε₁ * (a - 2) ≤ 0 := by
    have h2 : ε₁ * (a - 2) = -((2 - a) * ε₁) := by ring
    linarith
  have hterm1 : r ^ ε₂ * R₀ ^ ε * R₀ ^ (a - 2) ≤ (2 : ℝ) ^ (2 - a) := by
    have hmul : r ^ ε₂ * R₀ ^ ε * R₀ ^ (a - 2) ≤ r ^ ε₂ * r ^ (ε₁ * ε) * R₀ ^ (a - 2) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hR₀_eps (Real.rpow_nonneg hr0.le ε₂))
        (Real.rpow_nonneg hR₀_nonneg (a - 2))
    have hpow_combine : r ^ ε₂ * r ^ (ε₁ * ε) * r ^ (ε₁ * (a - 2)) =
        r ^ (ε₂ + ε₁ * ε + ε₁ * (a - 2)) := by
      rw [Real.rpow_add hr0 (ε₂ + ε₁ * ε) (ε₁ * (a - 2)), Real.rpow_add hr0 ε₂ (ε₁ * ε)]
    calc r ^ ε₂ * R₀ ^ ε * R₀ ^ (a - 2)
      _ ≤ r ^ ε₂ * r ^ (ε₁ * ε) * R₀ ^ (a - 2) := hmul
      _ = r ^ ε₂ * r ^ (ε₁ * ε) * ((2 : ℝ) ^ (2 - a) * r ^ (ε₁ * (a - 2))) := by rw [hR₀_a]
      _ = (2 : ℝ) ^ (2 - a) * (r ^ ε₂ * r ^ (ε₁ * ε) * r ^ (ε₁ * (a - 2))) := by ring
      _ = (2 : ℝ) ^ (2 - a) * r ^ (ε₂ + ε₁ * ε + ε₁ * (a - 2)) := by rw [hpow_combine]
      _ ≤ (2 : ℝ) ^ (2 - a) * 1 :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos hr1 hexp1)
            (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (2 - a))
      _ = (2 : ℝ) ^ (2 - a) := mul_one _
  have hterm2 : r ^ ε₂ * r ^ γ * R₀ ^ (a - 2) ≤ (2 : ℝ) ^ (2 - a) := by
    have hpow_combine : r ^ ε₂ * r ^ γ * r ^ (ε₁ * (a - 2)) =
        r ^ (ε₂ + γ + ε₁ * (a - 2)) := by
      rw [Real.rpow_add hr0 (ε₂ + γ) (ε₁ * (a - 2)), Real.rpow_add hr0 ε₂ γ]
    calc r ^ ε₂ * r ^ γ * R₀ ^ (a - 2)
      _ = r ^ ε₂ * r ^ γ * ((2 : ℝ) ^ (2 - a) * r ^ (ε₁ * (a - 2))) := by rw [hR₀_a]
      _ = (2 : ℝ) ^ (2 - a) * (r ^ ε₂ * r ^ γ * r ^ (ε₁ * (a - 2))) := by ring
      _ = (2 : ℝ) ^ (2 - a) * r ^ (ε₂ + γ + ε₁ * (a - 2)) := by rw [hpow_combine]
      _ ≤ (2 : ℝ) ^ (2 - a) * 1 :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos hr1 hexp2)
            (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (2 - a))
      _ = (2 : ℝ) ^ (2 - a) := mul_one _
  have htwo : (2 : ℝ) ^ (2 - a) + (2 : ℝ) ^ (2 - a) = (2 : ℝ) ^ (3 - a) := by
    have h3 : (3 - a : ℝ) = (1 : ℝ) + (2 - a) := by ring
    rw [h3, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
    ring
  calc r ^ ε₂ * (R₀ ^ ε + r ^ γ) * R₀ ^ (a - 2)
    _ = r ^ ε₂ * R₀ ^ ε * R₀ ^ (a - 2) + r ^ ε₂ * r ^ γ * R₀ ^ (a - 2) := by ring
    _ ≤ (2 : ℝ) ^ (2 - a) + (2 : ℝ) ^ (2 - a) := add_le_add hterm1 hterm2
    _ = (2 : ℝ) ^ (3 - a) := htwo

/-- **Lemma B.12 (`tilt:rays`) final combination:** combining `w_x ≤ C₀ A^{1/2} (1 - ρ_x)`,
Step 2 (`≤ C₁ H₀^{-3} n + C₂ H₀^{3 ε} (u₀ / δ) n`), and Step 3 (`≤ C₃ (u₀ / δ) n`) yields
`∑_i avg_w i ≤ A^{1/2} n * (C / H₀ + C(H₀) * (u₀ / δ))` for `H₀ ≥ 1`. -/
theorem lem_B_12_final_combine {A n H₀ ε u₀ δ C₀ C₁ C₂ C₃ : ℝ}
    (hA : 0 ≤ A) (hn : 0 ≤ n) (hH₀ : 1 ≤ H₀) (hε : 0 ≤ ε)
    (hu₀ : 0 ≤ u₀) (hδ : 0 < δ)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    {S_w S_rho : ℝ}
    (hw : S_w ≤ C₀ * √A * S_rho)
    (hrho : S_rho ≤ C₁ * H₀ ^ (-(3 : ℝ)) * n + (C₂ * H₀ ^ (3 * ε) + C₃) * (u₀ / δ) * n) :
    S_w ≤ √A * n * ((C₀ * C₁) / H₀ + (C₀ * (C₂ * H₀ ^ (3 * ε) + C₃)) * (u₀ / δ)) := by
  have hH_pow : H₀ ^ (-(3 : ℝ)) ≤ 1 / H₀ := by
    calc H₀ ^ (-(3 : ℝ))
      _ ≤ H₀ ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hH₀ (by norm_num : -(3 : ℝ) ≤ -1)
      _ = H₀⁻¹ := Real.rpow_neg_one H₀
      _ = 1 / H₀ := (one_div H₀).symm
  have h1 : C₁ * H₀ ^ (-(3 : ℝ)) * n ≤ C₁ * (1 / H₀) * n :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH_pow hC₁) hn
  have hrho' : S_rho ≤ C₁ * (1 / H₀) * n + (C₂ * H₀ ^ (3 * ε) + C₃) * (u₀ / δ) * n := by
    linarith [hrho, h1]
  calc S_w
    _ ≤ C₀ * √A * S_rho := hw
    _ ≤ C₀ * √A * (C₁ * (1 / H₀) * n + (C₂ * H₀ ^ (3 * ε) + C₃) * (u₀ / δ) * n) :=
        mul_le_mul_of_nonneg_left hrho' (mul_nonneg hC₀ (Real.sqrt_nonneg A))
    _ = √A * n * ((C₀ * C₁) / H₀ + (C₀ * (C₂ * H₀ ^ (3 * ε) + C₃)) * (u₀ / δ)) := by ring

end IsingOrderedGap.AppBTiltShellAndRays
