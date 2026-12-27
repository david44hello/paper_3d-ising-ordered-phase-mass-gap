-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Earlier material and modification notices are listed in NOTICE.
module

public import IsingOrderedGap.Defs.Core
public import IsingOrderedGap.Defs.Inputs
public import IsingOrderedGap.Proofs.VitaliOrderODE

/-!
# Theorem A.8 (`order:main`) Assembly from Proposition A.14 (`order:cut`) and Vitali Covering

Proof of version 3 Appendix A.2, Subsection "Proof of Theorem A.8":
Given:
1. `Stage1PublishedInputs Δ E δ`, and
2. `Prop A.14` (`order:cut`): for a fixed `c₁ > 0` and large `H₀`, at almost every regular
   `β ∈ J = [β_c + t, β_c + 2 t]` with `H(β) = A_r / m(β)² ≥ H₀` and `m'(β) ≤ W m(β) H(β)`,
   we have `m(β) * m'(β) ≥ c_cut * W * A_r * H(β)^{-1/4}` (hence `m(β) * m'(β) ≥ c * W * A_r * H(β)^{-1/2}`
   for almost every regular `β`, since when `m'(β) > W m(β) H(β)` we already have `m m' > W A_r`!),
we prove:
- **Step 1 (Most `β ∈ J` are regular):** decomposing `J` into dyadic levels
  `J_k = {β ∈ J | 2^k ≤ log H(β) < 2^{k+1}}` (`k ≥ k₀`) and applying
  `VitaliOrderODE.vitali_jump_set_measure_le` on each level shows the set of non-regular `β ∈ J`
  has Lebesgue measure at most `t / 4` (for large `H₀`).
- **Step 2 (ODE integration):** letting `Θ(β) = m(β)² / A_r = 1 / H(β)`, `Θ` is monotone increasing
  on `J` and `(√Θ)' ≥ c_ode / t` a.e. on the regular set `S ⊆ J` of measure `≥ t / 2`, so
  `VitaliOrderODE.monotone_sqrt_growth_of_ae_deriv` gives `√(Θ(β_c + 2 t)) ≥ c_ode / 2`,
  contradicting `H(β_c + 2 t) ≥ H₀` for sufficiently large `H₀`!
- **Conclusion:** `c * A_{N(β, δ)} ≤ m(β)² ≤ C * A_{N(β, δ)}` for all `β > β_c` close to `β_c`!
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace IsingOrderedGap.OrderMainAssembly

/-- Regularity predicate on `J = [β_c + t, β_c + 2 t]` at scale `r` with constant `c₁ > 0`
(version 3 eq. `(A.8)`): `β - H(β)^{-2} t ∈ J` and
`m(β) ≤ (1 + c₁ / log H(β)) * m(β - H(β)^{-2} t)` where `H(β) = A_r / m(β)²`. -/
noncomputable def IsRegularOn (t c₁ : ℝ) (r : ℕ) (β : ℝ) : Prop :=
  let H := criticalA r / spontMag β ^ 2
  β - H ^ (-(2 : ℝ)) * t ∈ Icc (criticalCoupling + t) (criticalCoupling + 2 * t) ∧
  spontMag β ≤ (1 + c₁ / Real.log H) * spontMag (β - H ^ (-(2 : ℝ)) * t)

/-! ### Private analytic helpers for Vitali dyadic decomposition and scale comparison -/

private lemma rpow_neg_two_eq_inv_sq {x : ℝ} (hx : 0 < x) :
    x ^ (-(2 : ℝ)) = (x ^ 2)⁻¹ := by
  rw [Real.rpow_neg hx.le, Real.rpow_two]

private lemma exp_two_ge_six : (6 : ℝ) ≤ Real.exp 2 := by
  have h1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
    have hq := Real.quadratic_le_exp_of_nonneg (zero_le_one' ℝ)
    linarith
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    have : (2 : ℝ) = 1 + 1 := by norm_num
    rw [this, Real.exp_add]
  rw [h2]
  nlinarith

private lemma two_mul_le_two_pow {k : ℕ} (hk : 2 ≤ k) : 2 * k ≤ 2 ^ k := by
  induction k with
  | zero => omega
  | succ n ih =>
    by_cases hn : 2 ≤ n
    · have h1 := ih hn
      rw [pow_succ']
      omega
    · have hn1 : n = 1 := by omega
      subst hn1
      norm_num

private lemma exp_neg_two_pow_succ_le {k : ℕ} (hk : 2 ≤ k) :
    Real.exp (-(2 : ℝ) ^ (k + 1)) ≤ (36 : ℝ)⁻¹ ^ k := by
  have h4k_nat : 2 * (2 * k) ≤ 2 ^ (k + 1) := by
    have h := two_mul_le_two_pow hk
    rw [pow_succ']
    omega
  have h4k : ((2 * k : ℕ) : ℝ) * 2 ≤ (2 : ℝ) ^ (k + 1) := by
    have hcast : ((2 * (2 * k) : ℕ) : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) :=
      Nat.cast_le.mpr h4k_nat
    push_cast at hcast ⊢
    linarith
  have h36 : (36 : ℝ) ^ k ≤ Real.exp ((2 : ℝ) ^ (k + 1)) := by
    calc (36 : ℝ) ^ k
        = ((6 : ℝ) ^ 2) ^ k := by norm_num
      _ = (6 : ℝ) ^ (2 * k) := (pow_mul (6 : ℝ) 2 k).symm
      _ ≤ (Real.exp 2) ^ (2 * k) := pow_le_pow_left₀ (by norm_num) exp_two_ge_six (2 * k)
      _ = Real.exp (((2 * k : ℕ) : ℝ) * 2) := (Real.exp_nat_mul 2 (2 * k)).symm
      _ ≤ Real.exp ((2 : ℝ) ^ (k + 1)) := Real.exp_le_exp.mpr h4k
  rw [Real.exp_neg, inv_pow]
  exact inv_anti₀ (by positivity) h36

private lemma eight_pow_mul_exp_neg_le {k : ℕ} (hk : 2 ≤ k) :
    (8 : ℝ) ^ k * Real.exp (-(2 : ℝ) ^ (k + 1)) ≤ (2 / 9 : ℝ) ^ k := by
  calc (8 : ℝ) ^ k * Real.exp (-(2 : ℝ) ^ (k + 1))
      ≤ (8 : ℝ) ^ k * (36 : ℝ)⁻¹ ^ k :=
        mul_le_mul_of_nonneg_left (exp_neg_two_pow_succ_le hk) (by positivity)
    _ = (8 * (36 : ℝ)⁻¹) ^ k := (mul_pow (8 : ℝ) (36 : ℝ)⁻¹ k).symm
    _ = (2 / 9 : ℝ) ^ k := by norm_num

private lemma log_one_add_ge_half {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    γ / 2 ≤ Real.log (1 + γ) := by
  have h1 : 0 < 1 + γ := by linarith
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr h1)
  rw [Real.log_inv] at hlog
  have hfrac : γ / 2 ≤ 1 - (1 + γ)⁻¹ := by
    rw [le_sub_comm, inv_eq_one_div, div_le_iff₀ h1]
    nlinarith
  linarith

private lemma exists_dyadic_level {x : ℝ} (hx : 4 ≤ x) :
    ∃ m : ℕ, (2 : ℝ) ^ (m + 2) ≤ x ∧ x < (2 : ℝ) ^ (m + 3) := by
  have hnat_pow : ∀ n : ℕ, (n : ℝ) ≤ (2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      rw [pow_succ']
      push_cast
      linarith
  have haux : ∀ N : ℕ, x < (2 : ℝ) ^ N →
      ∃ K : ℕ, (2 : ℝ) ^ K ≤ x ∧ x < (2 : ℝ) ^ (K + 1) := by
    intro N
    induction N with
    | zero =>
      intro h0
      norm_num at h0
      linarith
    | succ N ih =>
      intro hN1
      by_cases hN : x < (2 : ℝ) ^ N
      · exact ih hN
      · exact ⟨N, le_of_not_gt hN, hN1⟩
  obtain ⟨N, hN⟩ := exists_nat_gt x
  obtain ⟨K, hKle, hKlt⟩ := haux N (lt_of_lt_of_le hN (hnat_pow N))
  have hK2 : 2 ≤ K := by
    by_contra hlt2
    have hK1 : K + 1 ≤ 2 := by omega
    have hpow : (2 : ℝ) ^ (K + 1) ≤ (2 : ℝ) ^ 2 :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hK1
    norm_num at hpow
    linarith
  exact ⟨K - 2, by simpa [Nat.sub_add_cancel hK2] using hKle,
    by simpa [show K - 2 + 3 = K + 1 by omega] using hKlt⟩

/-- **Measure bound for non-regular points on `J = [β_c + t, β_c + 2 t]` (Appendix A.2):**
for any `c₁ > 0`, there exists `H₀ ≥ 4` such that whenever `t > 0`, `r ≥ 1`,
`H(β) = A_r / m(β)² ≥ H₀` on `J = [β_c + t, β_c + 2 t]`, and `m` is positive and monotone on `J`,
the set of non-regular points `B = {β ∈ J | ¬ IsRegularOn t c₁ r β}` satisfies
`volume B ≤ ENNReal.ofReal (t / 4)`. -/
theorem irregular_measure_le_quarter {t c₁ : ℝ} {r : ℕ}
    (ht : 0 < t) (hc₁ : 0 < c₁) (hA : 0 < criticalA r)
    (hm_pos : ∀ β ∈ Icc (criticalCoupling + t) (criticalCoupling + 2 * t), 0 < spontMag β)
    (hm_mono : MonotoneOn spontMag (Icc (criticalCoupling + t) (criticalCoupling + 2 * t)))
    {H₀ : ℝ} (hH₀_big : max 16 (Real.exp (max 4 (16 / c₁))) ≤ H₀)
    (hH_ge : ∀ β ∈ Icc (criticalCoupling + t) (criticalCoupling + 2 * t),
      H₀ ≤ criticalA r / spontMag β ^ 2) :
    volume {β ∈ Icc (criticalCoupling + t) (criticalCoupling + 2 * t) | ¬ IsRegularOn t c₁ r β} ≤
      ENNReal.ofReal (t / 4) := by
  set a := criticalCoupling + t
  set b := criticalCoupling + 2 * t
  have hab : a ≤ b := by dsimp [a, b]; linarith
  set J := Icc a b
  let Hfn : ℝ → ℝ := fun β => criticalA r / spontMag β ^ 2
  let len : ℝ → ℝ := fun β => (Hfn β) ^ (-(2 : ℝ)) * t
  have hH₀_16 : (16 : ℝ) ≤ H₀ := (le_max_left _ _).trans hH₀_big
  have hH₀_exp : Real.exp (max 4 (16 / c₁)) ≤ H₀ := (le_max_right _ _).trans hH₀_big
  have hH₀_pos : 0 < H₀ := by linarith
  have hlogH₀ : max 4 (16 / c₁) ≤ Real.log H₀ := by
    have h1 := Real.log_le_log (Real.exp_pos _) hH₀_exp
    rwa [Real.log_exp] at h1
  have hlogH₀_4 : (4 : ℝ) ≤ Real.log H₀ := (le_max_left _ _).trans hlogH₀
  have hlogH₀_c1 : 16 / c₁ ≤ Real.log H₀ := (le_max_right _ _).trans hlogH₀
  -- Decompose `B = {β ∈ J | ¬ IsRegularOn t c₁ r β}` into boundary-escape `B₁` and jump set `B₂`.
  let B₁ : Set ℝ := {β ∈ J | β - len β ∉ J}
  let B₂ : Set ℝ := {β ∈ J | β - len β ∈ J ∧
    (1 + c₁ / Real.log (Hfn β)) * spontMag (β - len β) < spontMag β}
  have hB_sub : {β ∈ J | ¬ IsRegularOn t c₁ r β} ⊆ B₁ ∪ B₂ := by
    intro β ⟨hβJ, hnot⟩
    unfold IsRegularOn at hnot
    by_cases hmem : β - len β ∈ J
    · right
      refine ⟨hβJ, hmem, ?_⟩
      have hnot2 : ¬ (spontMag β ≤ (1 + c₁ / Real.log (Hfn β)) * spontMag (β - len β)) :=
        fun hle => hnot ⟨hmem, hle⟩
      exact lt_of_not_ge hnot2
    · left
      exact ⟨hβJ, hmem⟩
  -- 1. Measure bound on `B₁`: since `H(β) ≥ 16`, `len β ≤ t / 256`, so `B₁ ⊆ [a, a + t / 256]`.
  have hB₁_vol : volume B₁ ≤ ENNReal.ofReal (t / 256) := by
    have hB₁_sub : B₁ ⊆ Icc a (a + t / 256) := by
      intro β ⟨hβJ, hout⟩
      have hHβ : 16 ≤ Hfn β := hH₀_16.trans (hH_ge β hβJ)
      have hHβ_pos : 0 < Hfn β := by linarith
      have hlen_pos : 0 < len β := mul_pos (Real.rpow_pos_of_pos hHβ_pos _) ht
      have hlen_ub : len β ≤ t / 256 := by
        dsimp [len]
        rw [rpow_neg_two_eq_inv_sq hHβ_pos]
        have hsq : (16 : ℝ) ^ 2 ≤ (Hfn β) ^ 2 := pow_le_pow_left₀ (by norm_num) hHβ 2
        have hinv : ((Hfn β) ^ 2)⁻¹ ≤ ((16 : ℝ) ^ 2)⁻¹ := inv_anti₀ (by norm_num) hsq
        have h256 : ((16 : ℝ) ^ 2)⁻¹ * t = t / 256 := by ring
        calc ((Hfn β) ^ 2)⁻¹ * t ≤ ((16 : ℝ) ^ 2)⁻¹ * t :=
              mul_le_mul_of_nonneg_right hinv ht.le
          _ = t / 256 := h256
      have hlt_a : β - len β < a := by
        by_contra hge_a
        push Not at hge_a
        exact hout ⟨hge_a, by linarith [hβJ.2]⟩
      exact ⟨hβJ.1, by linarith⟩
    calc volume B₁
        ≤ volume (Icc a (a + t / 256)) := measure_mono hB₁_sub
      _ = ENNReal.ofReal ((a + t / 256) - a) := Real.volume_Icc
      _ = ENNReal.ofReal (t / 256) := by ring_nf
  -- 2. Dyadic levels `S k` (`k ≥ 2`) covering `B₂`.
  let S : ℕ → Set ℝ := fun k =>
    {β ∈ B₂ | (2 : ℝ) ^ k ≤ Real.log (Hfn β) ∧ Real.log (Hfn β) < (2 : ℝ) ^ (k + 1)}
  have hB₂_cov : B₂ ⊆ ⋃ m : ℕ, S (m + 2) := by
    intro β hβ
    have hHβ : H₀ ≤ Hfn β := hH_ge β hβ.1
    have hlog4 : (4 : ℝ) ≤ Real.log (Hfn β) :=
      hlogH₀_4.trans (Real.log_le_log hH₀_pos hHβ)
    obtain ⟨m, hm1, hm2⟩ := exists_dyadic_level hlog4
    exact Set.mem_iUnion.mpr ⟨m, hβ, hm1, hm2⟩
  -- Bound each dyadic level `S k` (`k ≥ 2`) by `(9 / 4) * (2 / 9) ^ k * t`.
  have hS_vol : ∀ k : ℕ, 2 ≤ k →
      volume (S k) ≤ ENNReal.ofReal (((9 / 4 : ℝ) * (2 / 9 : ℝ) ^ k) * t) := by
    intro k hk
    by_cases hemp : (S k).Nonempty
    · obtain ⟨β₀, hβ₀⟩ := hemp
      have hHβ₀ : H₀ ≤ Hfn β₀ := hH_ge β₀ hβ₀.1.1
      have hc1_bound : 16 / c₁ < (2 : ℝ) ^ (k + 1) :=
        lt_of_le_of_lt (hlogH₀_c1.trans (Real.log_le_log hH₀_pos hHβ₀)) hβ₀.2.2
      have hc1_prod : 8 ≤ c₁ * (2 : ℝ) ^ k := by
        have h1 : 16 ≤ (2 : ℝ) ^ (k + 1) * c₁ := (div_le_iff₀ hc₁).mp hc1_bound.le
        rw [pow_succ'] at h1
        linarith
      let L_max : ℝ := Real.exp (-(2 : ℝ) ^ (k + 1)) * t
      have hL_pos : 0 < L_max := mul_pos (Real.exp_pos _) ht
      -- Helper: for any `β ∈ S k`, `0 < len β ≤ L_max`.
      have hlen_S : ∀ β ∈ S k, 0 < len β ∧ len β ≤ L_max := by
        intro β hβ
        have hH_pos : 0 < Hfn β := lt_of_lt_of_le hH₀_pos (hH_ge β hβ.1.1)
        refine ⟨mul_pos (Real.rpow_pos_of_pos hH_pos _) ht, ?_⟩
        have hexp_le : Real.exp ((2 : ℝ) ^ k) ≤ Hfn β := by
          calc Real.exp ((2 : ℝ) ^ k)
              ≤ Real.exp (Real.log (Hfn β)) := Real.exp_le_exp.mpr hβ.2.1
            _ = Hfn β := Real.exp_log hH_pos
        have hsq : Real.exp ((2 : ℝ) ^ (k + 1)) ≤ (Hfn β) ^ 2 := by
          have h1 : (Real.exp ((2 : ℝ) ^ k)) ^ 2 ≤ (Hfn β) ^ 2 :=
            pow_le_pow_left₀ (Real.exp_pos _).le hexp_le 2
          have h2 : (Real.exp ((2 : ℝ) ^ k)) ^ 2 = Real.exp ((2 : ℝ) ^ (k + 1)) := by
            rw [sq, ← Real.exp_add, pow_succ']
            ring_nf
          rwa [h2] at h1
        dsimp [len, L_max]
        rw [rpow_neg_two_eq_inv_sq hH_pos, Real.exp_neg]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ (Real.exp_pos _) hsq) ht.le
      -- Split `S k` into `S₁` (`log H(β - len β) ≤ 2^(k+1)`) and `S₂` (`log H(β - len β) > 2^(k+1)`).
      let S₁ : Set ℝ := {β ∈ S k | Real.log (Hfn (β - len β)) ≤ (2 : ℝ) ^ (k + 1)}
      let S₂ : Set ℝ := {β ∈ S k | (2 : ℝ) ^ (k + 1) < Real.log (Hfn (β - len β))}
      have hSk_sub : S k ⊆ S₁ ∪ S₂ := fun β hβ => by
        rcases le_or_gt (Real.log (Hfn (β - len β))) ((2 : ℝ) ^ (k + 1)) with hle | hgt
        · exact Or.inl ⟨hβ, hle⟩
        · exact Or.inr ⟨hβ, hgt⟩
      -- Bound `S₁` via `VitaliOrderODE.vitali_jump_set_measure_le` on clamped `m_clamp`.
      have hS₁_vol : volume S₁ ≤ ENNReal.ofReal (((5 / 4 : ℝ) * (2 / 9 : ℝ) ^ k) * t) := by
        let m_lo : ℝ := √(criticalA r * Real.exp (-(2 : ℝ) ^ (k + 1)))
        let m_hi : ℝ := √(criticalA r * Real.exp (-(2 : ℝ) ^ k))
        let m_clamp : ℝ → ℝ := fun x => max m_lo (min m_hi (spontMag x))
        have hm_lo_pos : 0 < m_lo := Real.sqrt_pos.mpr (mul_pos hA (Real.exp_pos _))
        have hm_lo_le_hi : m_lo ≤ m_hi := by
          apply Real.sqrt_le_sqrt
          apply mul_le_mul_of_nonneg_left _ hA.le
          apply Real.exp_le_exp.mpr
          have : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) :=
            pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)
          linarith
        have hm_hi_pos : 0 < m_hi := lt_of_lt_of_le hm_lo_pos hm_lo_le_hi
        have hm_clamp_pos : ∀ x ∈ J, 0 < m_clamp x := fun x _ =>
          lt_of_lt_of_le hm_lo_pos (le_max_left _ _)
        have hm_clamp_mono : MonotoneOn m_clamp J := fun x hx y hy hxy =>
          max_le_max_left m_lo (min_le_min_left m_hi (hm_mono hx hy hxy))
        have hm_clamp_ub : ∀ x : ℝ, m_clamp x ≤ m_hi := fun x =>
          max_le hm_lo_le_hi (min_le_left _ _)
        have hlog_diff : Real.log m_hi - Real.log m_lo = (2 : ℝ) ^ k / 2 := by
          have hsq_lo : m_lo ^ 2 = criticalA r * Real.exp (-(2 : ℝ) ^ (k + 1)) :=
            Real.sq_sqrt (by positivity)
          have hsq_hi : m_hi ^ 2 = criticalA r * Real.exp (-(2 : ℝ) ^ k) :=
            Real.sq_sqrt (by positivity)
          have hl_lo : 2 * Real.log m_lo = Real.log (criticalA r) - (2 : ℝ) ^ (k + 1) := by
            have h1 : Real.log (m_lo ^ 2) = Real.log (criticalA r * Real.exp (-(2 : ℝ) ^ (k + 1))) :=
              congrArg Real.log hsq_lo
            rw [Real.log_pow, Real.log_mul hA.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
            push_cast at h1
            linarith
          have hl_hi : 2 * Real.log m_hi = Real.log (criticalA r) - (2 : ℝ) ^ k := by
            have h1 : Real.log (m_hi ^ 2) = Real.log (criticalA r * Real.exp (-(2 : ℝ) ^ k)) :=
              congrArg Real.log hsq_hi
            rw [Real.log_pow, Real.log_mul hA.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
            push_cast at h1
            linarith
          have hp : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := pow_succ' (2 : ℝ) k
          linarith
        have hlog_range : Real.log (m_clamp b) - Real.log (m_clamp a) ≤ (2 : ℝ) ^ k / 2 := by
          have h1 : Real.log (m_clamp b) ≤ Real.log m_hi :=
            Real.log_le_log (lt_of_lt_of_le hm_lo_pos (le_max_left _ _)) (hm_clamp_ub b)
          have h2 : Real.log m_lo ≤ Real.log (m_clamp a) :=
            Real.log_le_log hm_lo_pos (le_max_left _ _)
          linarith
        -- `m_clamp x = spontMag x` whenever `x ∈ J` and `2^k ≤ log H(x) ≤ 2^(k+1)`.
        have hm_clamp_eq : ∀ x ∈ J,
            (2 : ℝ) ^ k ≤ Real.log (Hfn x) → Real.log (Hfn x) ≤ (2 : ℝ) ^ (k + 1) →
            m_clamp x = spontMag x := by
          intro x hxJ hlo hhi
          have hmx_pos : 0 < spontMag x := hm_pos x hxJ
          have hHx_pos : 0 < Hfn x := div_pos hA (sq_pos_of_pos hmx_pos)
          have hexp_lo : Real.exp ((2 : ℝ) ^ k) ≤ Hfn x := by
            calc Real.exp ((2 : ℝ) ^ k)
                ≤ Real.exp (Real.log (Hfn x)) := Real.exp_le_exp.mpr hlo
              _ = Hfn x := Real.exp_log hHx_pos
          have hexp_hi : Hfn x ≤ Real.exp ((2 : ℝ) ^ (k + 1)) := by
            calc Hfn x
                = Real.exp (Real.log (Hfn x)) := (Real.exp_log hHx_pos).symm
              _ ≤ Real.exp ((2 : ℝ) ^ (k + 1)) := Real.exp_le_exp.mpr hhi
          have hsq_le : spontMag x ^ 2 ≤ m_hi ^ 2 := by
            rw [Real.sq_sqrt (by positivity), Real.exp_neg]
            have h1 : Real.exp ((2 : ℝ) ^ k) * spontMag x ^ 2 ≤ criticalA r :=
              (le_div_iff₀ (sq_pos_of_pos hmx_pos)).mp hexp_lo
            have h2 := mul_le_mul_of_nonneg_right h1
              (inv_nonneg.mpr (Real.exp_pos ((2 : ℝ) ^ k)).le)
            have h3 : Real.exp ((2 : ℝ) ^ k) * spontMag x ^ 2 * (Real.exp ((2 : ℝ) ^ k))⁻¹ =
                spontMag x ^ 2 := by
              field_simp [(Real.exp_pos ((2 : ℝ) ^ k)).ne']
            rwa [h3] at h2
          have hsq_ge : m_lo ^ 2 ≤ spontMag x ^ 2 := by
            rw [Real.sq_sqrt (by positivity), Real.exp_neg]
            have h1 : criticalA r ≤ Real.exp ((2 : ℝ) ^ (k + 1)) * spontMag x ^ 2 :=
              (div_le_iff₀ (sq_pos_of_pos hmx_pos)).mp hexp_hi
            have h2 := mul_le_mul_of_nonneg_right h1
              (inv_nonneg.mpr (Real.exp_pos ((2 : ℝ) ^ (k + 1))).le)
            have h3 : Real.exp ((2 : ℝ) ^ (k + 1)) * spontMag x ^ 2 *
                (Real.exp ((2 : ℝ) ^ (k + 1)))⁻¹ = spontMag x ^ 2 := by
              field_simp [(Real.exp_pos ((2 : ℝ) ^ (k + 1))).ne']
            rwa [h3] at h2
          have hle_hi : spontMag x ≤ m_hi := by
            rw [← Real.sqrt_sq hmx_pos.le, ← Real.sqrt_sq hm_hi_pos.le]
            exact Real.sqrt_le_sqrt hsq_le
          have hge_lo : m_lo ≤ spontMag x := by
            rw [← Real.sqrt_sq hm_lo_pos.le, ← Real.sqrt_sq hmx_pos.le]
            exact Real.sqrt_le_sqrt hsq_ge
          dsimp [m_clamp]
          rw [min_eq_right hle_hi, max_eq_right hge_lo]
        let γ : ℝ := min 1 (c₁ / (2 : ℝ) ^ (k + 1))
        have hγ_pos : 0 < γ := lt_min zero_lt_one (div_pos hc₁ (by positivity))
        have hγ_le1 : γ ≤ 1 := min_le_left _ _
        have hvitali := VitaliOrderODE.vitali_jump_set_measure_le
          hab hγ_pos (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k / 2) hL_pos
          hm_clamp_pos hm_clamp_mono hlog_range
          (S := S₁) (len := len)
          (fun β hβ => (hlen_S β hβ.1).1)
          (fun β hβ => (hlen_S β hβ.1).2)
          (fun β hβ x hx => ⟨hβ.1.1.2.1.1.trans hx.1, hx.2.trans hβ.1.1.1.2⟩)
          (by
            intro β hβ
            have hβJ : β ∈ J := hβ.1.1.1
            have hshJ : β - len β ∈ J := hβ.1.1.2.1
            have hlen_p : 0 < len β := (hlen_S β hβ.1).1
            have hm_le : spontMag (β - len β) ≤ spontMag β :=
              hm_mono hshJ hβJ (by linarith)
            have hH_ge_sh : Hfn β ≤ Hfn (β - len β) := by
              dsimp [Hfn]
              exact div_le_div_of_nonneg_left hA.le
                (sq_pos_of_pos (hm_pos _ hshJ))
                (pow_le_pow_left₀ (hm_pos _ hshJ).le hm_le 2)
            have hlog_sh_lo : (2 : ℝ) ^ k ≤ Real.log (Hfn (β - len β)) :=
              hβ.1.2.1.trans (Real.log_le_log (div_pos hA (sq_pos_of_pos (hm_pos _ hβJ))) hH_ge_sh)
            rw [hm_clamp_eq β hβJ hβ.1.2.1 hβ.1.2.2.le,
              hm_clamp_eq (β - len β) hshJ hlog_sh_lo hβ.2]
            have hlog_pos : 0 < Real.log (Hfn β) :=
              lt_of_lt_of_le (by positivity) hβ.1.2.1
            have hγ_le_c : γ ≤ c₁ / Real.log (Hfn β) :=
              (min_le_right 1 _).trans
                (div_le_div_of_nonneg_left hc₁.le hlog_pos hβ.1.2.2.le)
            calc (1 + γ) * spontMag (β - len β)
                ≤ (1 + c₁ / Real.log (Hfn β)) * spontMag (β - len β) :=
                  mul_le_mul_of_nonneg_right (by linarith) (hm_pos _ hshJ).le
              _ ≤ spontMag β := hβ.1.1.2.2.le)
        refine hvitali.trans (ENNReal.ofReal_le_ofReal ?_)
        have hlog_lb : γ / 2 ≤ Real.log (1 + γ) := log_one_add_ge_half hγ_pos hγ_le1
        have hdiv1 : ((2 : ℝ) ^ k / 2) / Real.log (1 + γ) ≤ (2 : ℝ) ^ k / γ := by
          calc ((2 : ℝ) ^ k / 2) / Real.log (1 + γ)
              ≤ ((2 : ℝ) ^ k / 2) / (γ / 2) :=
                div_le_div_of_nonneg_left (by positivity) (half_pos hγ_pos) hlog_lb
            _ = (2 : ℝ) ^ k / γ := by field_simp [hγ_pos.ne']
        have hdiv2 : (2 : ℝ) ^ k / γ ≤ (1 / 4 : ℝ) * (8 : ℝ) ^ k := by
          rw [div_le_iff₀ hγ_pos]
          rcases le_total 1 (c₁ / (2 : ℝ) ^ (k + 1)) with hcase | hcase
          · have hγ1 : γ = 1 := min_eq_left hcase
            rw [hγ1, mul_one]
            have h4k : (4 : ℝ) ≤ (4 : ℝ) ^ k := by
              calc (4 : ℝ) = (4 : ℝ) ^ 1 := (pow_one 4).symm
                _ ≤ (4 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
            have h8k : (8 : ℝ) ^ k = (2 : ℝ) ^ k * (4 : ℝ) ^ k := by
              rw [← mul_pow]; norm_num
            rw [h8k]
            have h2k_pos : 0 < (2 : ℝ) ^ k := by positivity
            nlinarith
          · have hγc : γ = c₁ / (2 : ℝ) ^ (k + 1) := min_eq_right hcase
            rw [hγc]
            have h8k : (8 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k * (2 : ℝ) ^ k := by
              rw [← mul_pow, ← mul_pow]; norm_num
            have hp : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := pow_succ' (2 : ℝ) k
            have h2k_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
            calc (2 : ℝ) ^ k
                = (1 / 8 : ℝ) * ((2 : ℝ) ^ k * 8) := by ring
              _ ≤ (1 / 8 : ℝ) * ((2 : ℝ) ^ k * (c₁ * (2 : ℝ) ^ k)) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hc1_prod (by positivity))
                    (by norm_num)
              _ = (1 / 4 : ℝ) * (8 : ℝ) ^ k * (c₁ / (2 : ℝ) ^ (k + 1)) := by
                  rw [h8k, hp]
                  field_simp [h2k_ne]
                  ring
        calc 5 * L_max * (((2 : ℝ) ^ k / 2) / Real.log (1 + γ))
            ≤ 5 * L_max * ((1 / 4 : ℝ) * (8 : ℝ) ^ k) :=
              mul_le_mul_of_nonneg_left (hdiv1.trans hdiv2) (by positivity)
          _ = (5 / 4 : ℝ) * ((8 : ℝ) ^ k * Real.exp (-(2 : ℝ) ^ (k + 1))) * t := by
              dsimp [L_max]; ring
          _ ≤ (5 / 4 : ℝ) * (2 / 9 : ℝ) ^ k * t := by
              nlinarith [eight_pow_mul_exp_neg_le hk]
          _ = ((5 / 4 : ℝ) * (2 / 9 : ℝ) ^ k) * t := by ring
      -- Bound `S₂`: any two points of `S₂` lie within `L_max` of each other!
      have hS₂_vol : volume S₂ ≤ ENNReal.ofReal ((2 / 9 : ℝ) ^ k * t) := by
        have hL_le : L_max ≤ (2 / 9 : ℝ) ^ k * t := by
          dsimp [L_max]
          have h1 : Real.exp (-(2 : ℝ) ^ (k + 1)) ≤ (36 : ℝ)⁻¹ ^ k :=
            exp_neg_two_pow_succ_le hk
          have h2 : (36 : ℝ)⁻¹ ^ k ≤ (2 / 9 : ℝ) ^ k :=
            pow_le_pow_left₀ (by norm_num) (by norm_num) k
          exact mul_le_mul_of_nonneg_right (h1.trans h2) ht.le
        by_cases hS₂_emp : S₂.Nonempty
        · have hS₂_bdd : BddAbove S₂ := ⟨b, fun β hβ => hβ.1.1.1.2⟩
          let s := sSup S₂
          have hS₂_sub : S₂ ⊆ Icc (s - L_max) s := by
            intro β₁ hβ₁
            refine ⟨?_, le_csSup hS₂_bdd hβ₁⟩
            by_contra hlt
            push Not at hlt
            have hlt' : β₁ + L_max < s := by linarith
            obtain ⟨β₂, hβ₂, hgt⟩ := (lt_csSup_iff hS₂_bdd hS₂_emp).mp hlt'
            have hlen₂ : len β₂ ≤ L_max := (hlen_S β₂ hβ₂.1).2
            have hord : β₁ < β₂ - len β₂ := by linarith
            have hm_le : spontMag β₁ ≤ spontMag (β₂ - len β₂) :=
              hm_mono hβ₁.1.1.1 hβ₂.1.1.2.1 hord.le
            have hH_le : Hfn (β₂ - len β₂) ≤ Hfn β₁ :=
              div_le_div_of_nonneg_left hA.le
                (sq_pos_of_pos (hm_pos _ hβ₁.1.1.1))
                (pow_le_pow_left₀ (hm_pos _ hβ₁.1.1.1).le hm_le 2)
            have hlog_le : Real.log (Hfn (β₂ - len β₂)) ≤ Real.log (Hfn β₁) :=
              Real.log_le_log (div_pos hA (sq_pos_of_pos (hm_pos _ hβ₂.1.1.2.1))) hH_le
            linarith [hβ₂.2, hβ₁.1.2.2]
          calc volume S₂
              ≤ volume (Icc (s - L_max) s) := measure_mono hS₂_sub
            _ = ENNReal.ofReal (s - (s - L_max)) := Real.volume_Icc
            _ = ENNReal.ofReal L_max := by ring_nf
            _ ≤ ENNReal.ofReal ((2 / 9 : ℝ) ^ k * t) := ENNReal.ofReal_le_ofReal hL_le
        · rw [Set.not_nonempty_iff_eq_empty.mp hS₂_emp, measure_empty]
          simp
      calc volume (S k)
          ≤ volume (S₁ ∪ S₂) := measure_mono hSk_sub
        _ ≤ volume S₁ + volume S₂ := measure_union_le S₁ S₂
        _ ≤ ENNReal.ofReal (((5 / 4 : ℝ) * (2 / 9 : ℝ) ^ k) * t) +
              ENNReal.ofReal ((2 / 9 : ℝ) ^ k * t) := add_le_add hS₁_vol hS₂_vol
        _ = ENNReal.ofReal (((9 / 4 : ℝ) * (2 / 9 : ℝ) ^ k) * t) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            ring_nf
    · rw [Set.not_nonempty_iff_eq_empty.mp hemp, measure_empty]
      simp
  -- 3. Sum over all dyadic levels `m : ℕ` (`k = m + 2`) and combine with `B₁`.
  have hgeom : HasSum (fun m : ℕ => ((9 / 4 : ℝ) * (2 / 9 : ℝ) ^ (m + 2)) * t) (t / 7) := by
    have hfun : (fun m : ℕ => ((9 / 4 : ℝ) * (2 / 9 : ℝ) ^ (m + 2)) * t) =
        fun m : ℕ => ((1 / 9 : ℝ) * t) * (2 / 9 : ℝ) ^ m := by
      funext m
      rw [pow_add]
      ring
    rw [hfun]
    have hg := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 9)
      (by norm_num : (2 / 9 : ℝ) < 1)).mul_left ((1 / 9 : ℝ) * t)
    have hval : ((1 / 9 : ℝ) * t) * (1 - (2 / 9 : ℝ))⁻¹ = t / 7 := by ring
    rwa [hval] at hg
  have hB₂_vol : volume B₂ ≤ ENNReal.ofReal (t / 7) := by
    calc volume B₂
        ≤ volume (⋃ m : ℕ, S (m + 2)) := measure_mono hB₂_cov
      _ ≤ ∑' m : ℕ, volume (S (m + 2)) := measure_iUnion_le _
      _ ≤ ∑' m : ℕ, ENNReal.ofReal (((9 / 4 : ℝ) * (2 / 9 : ℝ) ^ (m + 2)) * t) :=
          ENNReal.tsum_le_tsum fun m => hS_vol (m + 2) (by omega)
      _ = ENNReal.ofReal (∑' m : ℕ, ((9 / 4 : ℝ) * (2 / 9 : ℝ) ^ (m + 2)) * t) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) hgeom.summable).symm
      _ = ENNReal.ofReal (t / 7) := by rw [hgeom.tsum_eq]
  calc volume {β ∈ J | ¬ IsRegularOn t c₁ r β}
      ≤ volume (B₁ ∪ B₂) := measure_mono hB_sub
    _ ≤ volume B₁ + volume B₂ := measure_union_le B₁ B₂
    _ ≤ ENNReal.ofReal (t / 256) + ENNReal.ofReal (t / 7) := add_le_add hB₁_vol hB₂_vol
    _ = ENNReal.ofReal (t / 256 + t / 7) :=
        (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    _ ≤ ENNReal.ofReal (t / 4) := ENNReal.ofReal_le_ofReal (by linarith)

/-- Scale comparison between `criticalA (firstExcessScale β δ)` and
`criticalA ⌊c₀ * (firstExcessScale β δ : ℝ)⌋₊` for `c₀ > 0`. -/
private lemma criticalA_floor_compare {Δ E δ c₀ : ℝ}
    (h : Stage1PublishedInputs Δ E δ) (hc₀ : 0 < c₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
      criticalA (firstExcessScale β δ) ≤
        K * criticalA ⌊c₀ * (firstExcessScale β δ : ℝ)⌋₊ := by
  have hΔ1 := h.critical.delta_gt
  have hΔ2 := h.critical.delta_lt
  obtain ⟨c_A, C_A, hc_A, hC_A, -, hR⟩ := h.critical.critical_pair_bounds
    ((1 + 2 * Δ) / 2) ((2 * Δ + 3 / 2) / 2)
    (by linarith) (by linarith) (by linarith) (by linarith)
  let p : ℝ := (2 * Δ + 3 / 2) / 2
  have hp0 : 0 ≤ p := by dsimp [p]; linarith
  let L : ℝ := max (2 / c₀) c₀
  have hL0 : 0 < L := lt_of_lt_of_le hc₀ (le_max_right _ _)
  let K : ℝ := 1 / c_A + C_A * L ^ p
  have hK_pos : 0 < K := by dsimp [K]; positivity
  refine ⟨K, hK_pos, ?_⟩
  filter_upwards [h.upstream.firstExcess_atTop.eventually_ge_atTop (max 1 (2 / c₀))] with β hβ
  set N := firstExcessScale β δ
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := (le_max_left _ _).trans hβ
  have hN2 : 2 / c₀ ≤ (N : ℝ) := (le_max_right _ _).trans hβ
  have hNn : 1 ≤ N := by exact_mod_cast hN1
  have hcN2 : 2 ≤ c₀ * (N : ℝ) := by
    have := (div_le_iff₀ hc₀).mp hN2
    linarith
  set r := ⌊c₀ * (N : ℝ)⌋₊
  have hr1 : 1 ≤ r := Nat.le_floor (by norm_num; linarith)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_le : (r : ℝ) ≤ c₀ * (N : ℝ) := Nat.floor_le (by positivity)
  have hr_lt : c₀ * (N : ℝ) < (r : ℝ) + 1 := Nat.lt_floor_add_one _
  have hr_half : (c₀ / 2) * (N : ℝ) ≤ (r : ℝ) := by linarith
  have hAr_pos : 0 < criticalA r := h.critical.criticalA_pos r
  rcases le_total r N with hrN | hNr
  · have hrat_le : (N : ℝ) / (r : ℝ) ≤ L := by
      have h1 : (N : ℝ) / (r : ℝ) ≤ 2 / c₀ := by
        rw [div_le_iff₀ hr_pos]
        have : (N : ℝ) * c₀ ≤ (2 : ℝ) * (r : ℝ) := by linarith
        calc (N : ℝ) = (2 / c₀) * ((c₀ / 2) * (N : ℝ)) := by field_simp [hc₀.ne']
          _ ≤ (2 / c₀) * (r : ℝ) := mul_le_mul_of_nonneg_left hr_half (by positivity)
      exact h1.trans (le_max_left _ _)
    have hge1 : (1 : ℝ) ≤ (N : ℝ) / (r : ℝ) := (one_le_div hr_pos).mpr (Nat.cast_le.mpr hrN)
    have hpow : ((N : ℝ) / (r : ℝ)) ^ p ≤ L ^ p :=
      Real.rpow_le_rpow (by positivity) hrat_le hp0
    have hA_ub : criticalA r / criticalA N ≤ C_A * L ^ p :=
      (hR r N hr1 hrN).2.trans (mul_le_mul_of_nonneg_left hpow hC_A.le)
    -- Also `c_A ≤ criticalA r / criticalA N`, so `criticalA N ≤ (1 / c_A) * criticalA r ≤ K * criticalA r`.
    have hpow_lo : (1 : ℝ) ≤ ((N : ℝ) / (r : ℝ)) ^ ((1 + 2 * Δ) / 2) :=
      Real.one_le_rpow hge1 (by linarith)
    have hc_le : c_A ≤ criticalA r / criticalA N :=
      (le_mul_of_one_le_right hc_A.le hpow_lo).trans (hR r N hr1 hrN).1
    have hAN_pos : 0 < criticalA N := h.critical.criticalA_pos N
    have hmul : c_A * criticalA N ≤ criticalA r := (le_div_iff₀ hAN_pos).mp hc_le
    have hdiv : criticalA N ≤ (1 / c_A) * criticalA r := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hc_A]
      linarith
    have hK_ge : 1 / c_A ≤ K := by
      dsimp [K]
      have : 0 ≤ C_A * L ^ p := by positivity
      linarith
    exact hdiv.trans (mul_le_mul_of_nonneg_right hK_ge hAr_pos.le)
  · have hrat_le : (r : ℝ) / (N : ℝ) ≤ L := by
      have h1 : (r : ℝ) / (N : ℝ) ≤ c₀ := (div_le_iff₀ hN_pos).mpr hr_le
      exact h1.trans (le_max_right _ _)
    have hpow : ((r : ℝ) / (N : ℝ)) ^ p ≤ L ^ p :=
      Real.rpow_le_rpow (by positivity) hrat_le hp0
    have hA_ub : criticalA N / criticalA r ≤ C_A * L ^ p :=
      (hR N r hNn hNr).2.trans (mul_le_mul_of_nonneg_left hpow hC_A.le)
    have hmul : criticalA N ≤ (C_A * L ^ p) * criticalA r := (div_le_iff₀ hAr_pos).mp hA_ub
    have hK_ge : C_A * L ^ p ≤ K := by
      dsimp [K]
      have : 0 ≤ 1 / c_A := by positivity
      linarith
    exact hmul.trans (mul_le_mul_of_nonneg_right hK_ge hAr_pos.le)

/-- Measurability of the regular subset `S = {β ∈ [a, b] | IsRegularOn t c₁ r β}` when
`spontMag` is monotone on `[a, b]`. -/
private lemma measurableSet_regularOn {t c₁ : ℝ} (r : ℕ) (ht : 0 < t)
    (hm_mono : MonotoneOn spontMag (Icc (criticalCoupling + t) (criticalCoupling + 2 * t))) :
    MeasurableSet {β ∈ Icc (criticalCoupling + t) (criticalCoupling + 2 * t) |
      IsRegularOn t c₁ r β} := by
  set a := criticalCoupling + t
  set b := criticalCoupling + 2 * t
  have hab : a ≤ b := by dsimp [a, b]; linarith
  -- Extend `spontMag` outside `[a, b]` by clamping its input to `[a, b]` so it is globally `Monotone`.
  let m_ext : ℝ → ℝ := fun x => spontMag (max a (min b x))
  have hm_ext_eq : ∀ x ∈ Icc a b, m_ext x = spontMag x := by
    intro x ⟨hxa, hxb⟩
    dsimp [m_ext]
    rw [min_eq_right hxb, max_eq_right hxa]
  have hm_ext_mono : Monotone m_ext := by
    intro x y hxy
    refine hm_mono ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
      ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
      (max_le_max_left a (min_le_min_left b hxy))
  have hm_meas : Measurable m_ext := hm_ext_mono.measurable
  let H_ext : ℝ → ℝ := fun x => criticalA r / (m_ext x) ^ 2
  have hH_meas : Measurable H_ext := measurable_const.div (hm_meas.pow_const 2)
  let φ : ℝ → ℝ := fun x => x - (H_ext x) ^ (-(2 : ℝ)) * t
  have hφ_meas : Measurable φ :=
    measurable_id.sub ((hH_meas.pow_const (-(2 : ℝ))).mul measurable_const)
  let S_ext : Set ℝ :=
    (Icc a b) ∩ (φ ⁻¹' Icc a b) ∩
      {x : ℝ | m_ext x ≤ (1 + c₁ / Real.log (H_ext x)) * m_ext (φ x)}
  have hS_eq : {β ∈ Icc a b | IsRegularOn t c₁ r β} = S_ext := by
    ext β
    simp only [S_ext, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hβJ, hφJ, hle⟩
      have hH_eq : H_ext β = criticalA r / spontMag β ^ 2 := by
        dsimp [H_ext]; rw [hm_ext_eq β hβJ]
      have hφ_eq : φ β = β - (criticalA r / spontMag β ^ 2) ^ (-(2 : ℝ)) * t := by
        dsimp [φ]; rw [hH_eq]
      refine ⟨⟨hβJ, ?_⟩, ?_⟩
      · rwa [hφ_eq]
      · rw [hm_ext_eq β hβJ, hH_eq, hφ_eq, hm_ext_eq _ hφJ]
        exact hle
    · rintro ⟨⟨hβJ, hφJ⟩, hle⟩
      have hH_eq : H_ext β = criticalA r / spontMag β ^ 2 := by
        dsimp [H_ext]; rw [hm_ext_eq β hβJ]
      have hφ_eq : φ β = β - (criticalA r / spontMag β ^ 2) ^ (-(2 : ℝ)) * t := by
        dsimp [φ]; rw [hH_eq]
      rw [hφ_eq] at hφJ
      refine ⟨hβJ, hφJ, ?_⟩
      rw [hm_ext_eq β hβJ, hH_eq, hφ_eq, hm_ext_eq _ hφJ] at hle
      exact hle
  rw [hS_eq]
  refine (measurableSet_Icc.inter (hφ_meas measurableSet_Icc)).inter ?_
  exact measurableSet_le hm_meas
    ((measurable_const.add (measurable_const.div (Real.measurable_log.comp hH_meas))).mul
      (hm_meas.comp hφ_meas))

/-- **Theorem A.8 (`order:main`, public v3) proved from Proposition A.14 (`order:cut`):**
assuming Proposition A.14 holds (for some `c₁, c_cut > 0` and large `H₀`, at a.e. regular
`β ∈ [β_c + t, β_c + 2 t]` with `H(β) ≥ H₀` and `m'(β) ≤ W m(β) H(β)`,
`m(β) * m'(β) ≥ c_cut * W * A_r * H(β)^{-1/4}`), deduce
`∃ c C > 0, ∀ᶠ β in 𝓝[>] β_c, c * A_{N(β, δ)} ≤ m(β)² ≤ C * A_{N(β, δ)}`. -/
theorem order_main_of_prop_A_14 {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ)
    (hPropA14 : ∃ c₁ c_cut c₀ H₀_min : ℝ,
      0 < c₁ ∧ 0 < c_cut ∧ 0 < c₀ ∧ 1 ≤ H₀_min ∧
      ∀ᶠ (t : ℝ) in 𝓝[>] (0 : ℝ),
        let r : ℕ := ⌊c₀ * (firstExcessScale (criticalCoupling + 2 * t) δ : ℝ)⌋₊
        1 ≤ r ∧
        (c_cut ≤ t * energyResponse r) ∧
        ∀ᵐ β ∂(volume.restrict (Icc (criticalCoupling + t) (criticalCoupling + 2 * t))),
          let H := criticalA r / spontMag β ^ 2
          IsRegularOn t c₁ r β → H₀_min ≤ H →
          deriv spontMag β ≤ energyResponse r * spontMag β * H →
          c_cut * energyResponse r * criticalA r * H ^ (-(1 / 4 : ℝ)) ≤
            spontMag β * deriv spontMag β) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        c * criticalA (firstExcessScale β δ) ≤ spontMag β ^ 2 ∧
        spontMag β ^ 2 ≤ C * criticalA (firstExcessScale β δ) := by
  obtain ⟨C_up, hC_up, hm_up⟩ := h.upstream.mag_upper
  obtain ⟨c₁, c_cut, c₀, H₀_min, hc₁, hc_cut, hc₀, hH₀_min, hA14_ev⟩ := hPropA14
  obtain ⟨K_A, hK_A, hA_cmp⟩ := criticalA_floor_compare h hc₀
  -- Define ODE constant `c_ode > 0` and large threshold `H₀`.
  let c_ode : ℝ := min c_cut (c_cut ^ 2)
  have hc_ode : 0 < c_ode := lt_min hc_cut (sq_pos_of_pos hc_cut)
  let H₀ : ℝ := max (max H₀_min (max 16 (Real.exp (max 4 (16 / c₁))))) ((4 / c_ode) ^ 2)
  have hH₀_ge_min : H₀_min ≤ H₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hH₀_ge_big : max 16 (Real.exp (max 4 (16 / c₁))) ≤ H₀ :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hH₀_ge_ode : (4 / c_ode) ^ 2 ≤ H₀ := le_max_right _ _
  have hH₀_ge1 : 1 ≤ H₀ := hH₀_min.trans hH₀_ge_min
  have hH₀_pos : 0 < H₀ := lt_of_lt_of_le zero_lt_one hH₀_ge1
  -- Show `spontMag (β_c + u) > 0` eventually for small `u > 0` from `mag_subpower_lower`.
  have hm_pos_nhds : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, 0 < spontMag β := by
    filter_upwards [self_mem_nhdsWithin, h.upstream.mag_subpower_lower 1 zero_lt_one,
      h.upstream.firstExcess_atTop.eventually_ge_atTop (1 : ℝ)] with β hβ hsub hN1
    have hA_pos : 0 < criticalA (firstExcessScale β δ) := h.critical.criticalA_pos _
    have hN_pos : 0 < (firstExcessScale β δ : ℝ) := lt_of_lt_of_le zero_lt_one hN1
    have hsq_pos : 0 < spontMag β ^ 2 :=
      lt_of_lt_of_le (mul_pos hA_pos (Real.rpow_pos_of_pos hN_pos _)) hsub
    have hnn : 0 ≤ spontMag β := h.upstream.mag_nonneg β hβ
    rcases eq_or_lt_of_le hnn with heq | hlt
    · exfalso; rw [← heq] at hsq_pos; norm_num at hsq_pos
    · exact hlt
  have hmap_t : Tendsto (fun t : ℝ => criticalCoupling + t)
      (𝓝[>] (0 : ℝ)) (𝓝[>] criticalCoupling) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h0 : Tendsto (fun t : ℝ => criticalCoupling + t)
          (𝓝 (0 : ℝ)) (𝓝 (criticalCoupling + 0)) :=
        (continuous_const.add continuous_id).continuousAt
      rw [add_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      change criticalCoupling < criticalCoupling + t
      linarith [show (0 : ℝ) < t from ht]
  -- Prove that eventually as `t ↓ 0`, `H(β_c + 2 t) ≤ H₀` at `r = ⌊c₀ N(β_c + 2 t)⌋₊`.
  have hH_le_ev : ∀ᶠ (t : ℝ) in 𝓝[>] (0 : ℝ),
      let r : ℕ := ⌊c₀ * (firstExcessScale (criticalCoupling + 2 * t) δ : ℝ)⌋₊
      H₀⁻¹ * criticalA r ≤ spontMag (criticalCoupling + 2 * t) ^ 2 := by
    filter_upwards [self_mem_nhdsWithin, hA14_ev, hmap_t.eventually hm_pos_nhds] with
      t ht hA14 hm_t_pos
    have ht_pos : 0 < t := ht
    intro r
    have hr1 : 1 ≤ r := hA14.1
    have hW_lb : c_cut ≤ t * energyResponse r := hA14.2.1
    have hae_cut := hA14.2.2
    have hAr_pos : 0 < criticalA r := h.critical.criticalA_pos r
    set a := criticalCoupling + t
    set b := criticalCoupling + 2 * t
    have hab : a ≤ b := by dsimp [a, b]; linarith
    have hm_mono_J : MonotoneOn spontMag (Icc a b) := fun x hx y hy hxy =>
      h.upstream.mag_monotone
        (show criticalCoupling < x by dsimp [a] at hx; linarith [hx.1])
        (show criticalCoupling < y by dsimp [a] at hy; linarith [hy.1]) hxy
    have hm_pos_J : ∀ β ∈ Icc a b, 0 < spontMag β := fun β hβ =>
      lt_of_lt_of_le hm_t_pos (hm_mono_J ⟨le_rfl, hab⟩ hβ hβ.1)
    -- Suppose for contradiction that `H₀⁻¹ * criticalA r > spontMag b ^ 2`, i.e. `H₀ < A_r / m(b)²`.
    by_contra hlt_mag
    push Not at hlt_mag
    have hmb_pos : 0 < spontMag b := hm_pos_J b ⟨hab, le_rfl⟩
    have hHb_ge : H₀ ≤ criticalA r / spontMag b ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hmb_pos)]
      have h1 : spontMag b ^ 2 < H₀⁻¹ * criticalA r := hlt_mag
      have h2 := mul_lt_mul_of_pos_left h1 hH₀_pos
      rw [← mul_assoc, mul_inv_cancel₀ hH₀_pos.ne', one_mul] at h2
      exact h2.le
    have hH_ge_J : ∀ β ∈ Icc a b, H₀ ≤ criticalA r / spontMag β ^ 2 := by
      intro β hβ
      have hm_le : spontMag β ≤ spontMag b := hm_mono_J hβ ⟨hab, le_rfl⟩ hβ.2
      exact hHb_ge.trans (div_le_div_of_nonneg_left hAr_pos.le
        (sq_pos_of_pos (hm_pos_J β hβ))
        (pow_le_pow_left₀ (hm_pos_J β hβ).le hm_le 2))
    -- Step 1: regular set `S = {β ∈ [a, b] | IsRegularOn t c₁ r β}` has `volume.real S ≥ t / 2`.
    let S : Set ℝ := {β ∈ Icc a b | IsRegularOn t c₁ r β}
    let B : Set ℝ := {β ∈ Icc a b | ¬ IsRegularOn t c₁ r β}
    have hS_meas : MeasurableSet S := measurableSet_regularOn r ht_pos hm_mono_J
    have hS_sub : S ⊆ Icc a b := fun _ hβ => hβ.1
    have hB_vol : volume B ≤ ENNReal.ofReal (t / 4) :=
      irregular_measure_le_quarter ht_pos hc₁ hAr_pos hm_pos_J hm_mono_J hH₀_ge_big hH_ge_J
    have hS_fin : volume S ≠ ⊤ :=
      ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono hS_sub)
    have hS_real_ge : t / 2 ≤ volume.real S := by
      have hJB : Icc a b ⊆ S ∪ B := fun β hβ => by
        by_cases hreg : IsRegularOn t c₁ r β
        · exact Or.inl ⟨hβ, hreg⟩
        · exact Or.inr ⟨hβ, hreg⟩
      have hvol_le : ENNReal.ofReal t ≤ volume S + ENNReal.ofReal (t / 4) := by
        calc ENNReal.ofReal t
            = ENNReal.ofReal (b - a) := by dsimp [a, b]; ring_nf
          _ = volume (Icc a b) := Real.volume_Icc.symm
          _ ≤ volume (S ∪ B) := measure_mono hJB
          _ ≤ volume S + volume B := measure_union_le S B
          _ ≤ volume S + ENNReal.ofReal (t / 4) := add_le_add (le_refl _) hB_vol
      have hvol_eq : volume S = ENNReal.ofReal (volume.real S) :=
        (ENNReal.ofReal_toReal hS_fin).symm
      rw [hvol_eq, ← ENNReal.ofReal_add MeasureTheory.measureReal_nonneg (by positivity)] at hvol_le
      have hreal := (ENNReal.ofReal_le_ofReal_iff
        (add_nonneg MeasureTheory.measureReal_nonneg (by positivity))).mp hvol_le
      linarith
    -- Step 2: integrate `deriv (fun y => √(Θ y)) ≥ c_ode / t` a.e. on `S`.
    let Θ : ℝ → ℝ := fun y => spontMag y ^ 2 / criticalA r
    have hΘ_nn : ∀ x ∈ Icc a b, 0 ≤ Θ x := fun x _ => div_nonneg (sq_nonneg _) hAr_pos.le
    have hΘ_mono : MonotoneOn Θ (Icc a b) := fun x hx y hy hxy =>
      div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (hm_pos_J x hx).le (hm_mono_J hx hy hxy) 2)
        hAr_pos.le
    have hdiff_ae : ∀ᵐ β ∂(volume.restrict (Icc a b)),
        DifferentiableWithinAt ℝ spontMag (Icc a b) β :=
      hm_mono_J.ae_differentiableWithinAt measurableSet_Icc
    have hIoo_ae : ∀ᵐ β ∂(volume.restrict (Icc a b)), β ∈ Ioo a b := by
      rw [ae_restrict_iff' measurableSet_Icc]
      have hne : volume ({a, b} : Set ℝ) = 0 := by
        simp [Set.Finite.measure_zero (Set.toFinite ({a, b} : Set ℝ))]
      filter_upwards [compl_mem_ae_iff.mpr hne] with x hx hmem
      have hxa : x ≠ a := fun h => hx (by simp [h])
      have hxb : x ≠ b := fun h => hx (by simp [h])
      exact ⟨lt_of_le_of_ne hmem.1 hxa.symm, lt_of_le_of_ne hmem.2 hxb⟩
    have hd_S : ∀ᵐ β ∂(volume.restrict S),
        (c_ode / t) ≤ deriv (fun y => √(Θ y)) β := by
      have hcut_all := (ae_restrict_iff' measurableSet_Icc).mp hae_cut
      have hdiff_all := (ae_restrict_iff' measurableSet_Icc).mp hdiff_ae
      have hIoo_all := (ae_restrict_iff' measurableSet_Icc).mp hIoo_ae
      rw [ae_restrict_iff' hS_meas]
      filter_upwards [hcut_all, hdiff_all, hIoo_all] with β hcut hdiff hIoo hβS
      have hβJ : β ∈ Icc a b := hβS.1
      have hreg : IsRegularOn t c₁ r β := hβS.2
      have hβoo : β ∈ Ioo a b := hIoo hβJ
      have hdf : DifferentiableAt ℝ spontMag β :=
        (hdiff hβJ).differentiableAt (Icc_mem_nhds hβoo.1 hβoo.2)
      -- On `Ioo a b ∈ 𝓝 β`, `√(Θ y) = (√(criticalA r))⁻¹ * spontMag y`.
      have hev_eq : (fun y => √(Θ y)) =ᶠ[𝓝 β]
          (fun y => (√(criticalA r))⁻¹ * spontMag y) := by
        filter_upwards [Ioo_mem_nhds hβoo.1 hβoo.2] with y hy
        have hyJ : y ∈ Icc a b := ⟨hy.1.le, hy.2.le⟩
        dsimp [Θ]
        rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (hm_pos_J y hyJ).le, div_eq_inv_mul]
      have hderiv_eq : deriv (fun y => √(Θ y)) β =
          (√(criticalA r))⁻¹ * deriv spontMag β := by
        rw [hev_eq.deriv_eq]
        exact (hdf.hasDerivAt.const_mul (√(criticalA r))⁻¹).deriv
      rw [hderiv_eq]
      set H := criticalA r / spontMag β ^ 2
      have hH_ge0 : H₀ ≤ H := hH_ge_J β hβJ
      have hH_ge1 : 1 ≤ H := hH₀_ge1.trans hH_ge0
      have hH_pos : 0 < H := lt_of_lt_of_le zero_lt_one hH_ge1
      have hmβ_pos : 0 < spontMag β := hm_pos_J β hβJ
      have hsqrtA_pos : 0 < √(criticalA r) := Real.sqrt_pos.mpr hAr_pos
      have hW_ge : c_cut / t ≤ energyResponse r := (div_le_iff₀ ht_pos).mpr (by linarith)
      have hW_pos : 0 < energyResponse r := lt_of_lt_of_le (div_pos hc_cut ht_pos) hW_ge
      have hm_le_sqrtA : spontMag β ≤ √(criticalA r) := by
        have hsq : spontMag β ^ 2 ≤ criticalA r := by
          have := (le_div_iff₀ (sq_pos_of_pos hmβ_pos)).mp hH_ge1
          linarith
        rw [← Real.sqrt_sq hmβ_pos.le]
        exact Real.sqrt_le_sqrt hsq
      rcases le_or_gt (deriv spontMag β) (energyResponse r * spontMag β * H) with hle_d | hgt_d
      · -- Case 1: `m' ≤ W m H`, apply Prop A.14 (`order:cut`).
        have hprop := hcut hβJ hreg (hH₀_ge_min.trans hH_ge0) hle_d
        have hrpow_cmp : H ^ (-(1 / 2 : ℝ)) ≤ H ^ (-(1 / 4 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hH_ge1 (by norm_num)
        have hH_neg_half : H ^ (-(1 / 2 : ℝ)) = spontMag β / √(criticalA r) := by
          rw [Real.rpow_neg hH_pos.le, ← Real.sqrt_eq_rpow]
          dsimp [H]
          rw [Real.sqrt_div hAr_pos.le, Real.sqrt_sq hmβ_pos.le, inv_div]
        rw [hH_neg_half] at hrpow_cmp
        have hprod_lb : c_cut * energyResponse r * √(criticalA r) * spontMag β ≤
            spontMag β * deriv spontMag β := by
          have h1 : c_cut * energyResponse r * criticalA r * (spontMag β / √(criticalA r)) ≤
              c_cut * energyResponse r * criticalA r * H ^ (-(1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left hrpow_cmp (by positivity)
          have h2 : c_cut * energyResponse r * criticalA r * (spontMag β / √(criticalA r)) =
              c_cut * energyResponse r * √(criticalA r) * spontMag β := by
            have hAsq : criticalA r = √(criticalA r) * √(criticalA r) :=
              (Real.mul_self_sqrt hAr_pos.le).symm
            have hcancel : criticalA r * (spontMag β / √(criticalA r)) =
                √(criticalA r) * spontMag β := by
              calc criticalA r * (spontMag β / √(criticalA r))
                  = (√(criticalA r) * √(criticalA r)) * (spontMag β / √(criticalA r)) :=
                    congrArg (· * (spontMag β / √(criticalA r))) hAsq
                _ = √(criticalA r) * spontMag β := by field_simp [hsqrtA_pos.ne']
            calc c_cut * energyResponse r * criticalA r * (spontMag β / √(criticalA r))
                = c_cut * energyResponse r * (criticalA r * (spontMag β / √(criticalA r))) := by
                  ring
              _ = c_cut * energyResponse r * (√(criticalA r) * spontMag β) := by rw [hcancel]
              _ = c_cut * energyResponse r * √(criticalA r) * spontMag β := by ring
          rw [← h2]
          exact h1.trans hprop
        have hd_lb : c_cut * energyResponse r * √(criticalA r) ≤ deriv spontMag β :=
          le_of_mul_le_mul_left (by linarith) hmβ_pos
        have hdiv_lb : c_cut * energyResponse r ≤ (√(criticalA r))⁻¹ * deriv spontMag β := by
          have := mul_le_mul_of_nonneg_left hd_lb (inv_nonneg.mpr hsqrtA_pos.le)
          have hcancel : (√(criticalA r))⁻¹ * (c_cut * energyResponse r * √(criticalA r)) =
              c_cut * energyResponse r := by
            field_simp [hsqrtA_pos.ne']
          rwa [hcancel] at this
        calc c_ode / t
            ≤ c_cut ^ 2 / t :=
              div_le_div_of_nonneg_right (min_le_right _ _) ht_pos.le
          _ = c_cut * (c_cut / t) := by ring
          _ ≤ c_cut * energyResponse r := mul_le_mul_of_nonneg_left hW_ge hc_cut.le
          _ ≤ (√(criticalA r))⁻¹ * deriv spontMag β := hdiv_lb
      · -- Case 2: `m' > W m H = W A_r / m ≥ W √A_r`.
        have hmH_eq : spontMag β * H = criticalA r / spontMag β := by
          dsimp [H]
          field_simp [hmβ_pos.ne']
        have hmH_ge : √(criticalA r) ≤ spontMag β * H := by
          rw [hmH_eq, le_div_iff₀ hmβ_pos]
          calc √(criticalA r) * spontMag β
              ≤ √(criticalA r) * √(criticalA r) :=
                mul_le_mul_of_nonneg_left hm_le_sqrtA hsqrtA_pos.le
            _ = criticalA r := Real.mul_self_sqrt hAr_pos.le
        have hd_lb : energyResponse r * √(criticalA r) ≤ deriv spontMag β := by
          calc energyResponse r * √(criticalA r)
              ≤ energyResponse r * (spontMag β * H) :=
                mul_le_mul_of_nonneg_left hmH_ge hW_pos.le
            _ = energyResponse r * spontMag β * H := by ring
            _ ≤ deriv spontMag β := hgt_d.le
        have hdiv_lb : energyResponse r ≤ (√(criticalA r))⁻¹ * deriv spontMag β := by
          have := mul_le_mul_of_nonneg_left hd_lb (inv_nonneg.mpr hsqrtA_pos.le)
          have hcancel : (√(criticalA r))⁻¹ * (energyResponse r * √(criticalA r)) =
              energyResponse r := by
            field_simp [hsqrtA_pos.ne']
          rwa [hcancel] at this
        calc c_ode / t
            ≤ c_cut / t := div_le_div_of_nonneg_right (min_le_left _ _) ht_pos.le
          _ ≤ energyResponse r := hW_ge
          _ ≤ (√(criticalA r))⁻¹ * deriv spontMag β := hdiv_lb
    -- Apply `VitaliOrderODE.monotone_sqrt_growth_of_ae_deriv` on `[a, b]`.
    have hode := VitaliOrderODE.monotone_sqrt_growth_of_ae_deriv
      hab (div_nonneg hc_ode.le ht_pos.le) hΘ_nn hΘ_mono hS_meas hS_sub hd_S
    have hlhs_ge : c_ode / 2 ≤ (c_ode / t) * volume.real S := by
      calc c_ode / 2
          = (c_ode / t) * (t / 2) := by field_simp [ht_pos.ne']
        _ ≤ (c_ode / t) * volume.real S :=
            mul_le_mul_of_nonneg_left hS_real_ge (div_nonneg hc_ode.le ht_pos.le)
    have hrhs_le : √(Θ b) ≤ c_ode / 4 := by
      have hΘb_le : Θ b ≤ ((4 / c_ode) ^ 2)⁻¹ := by
        dsimp [Θ]
        have h1 : spontMag b ^ 2 / criticalA r = (criticalA r / spontMag b ^ 2)⁻¹ :=
          (inv_div _ _).symm
        rw [h1]
        exact inv_anti₀ (by positivity) (hH₀_ge_ode.trans hHb_ge)
      calc √(Θ b)
          ≤ √(((4 / c_ode) ^ 2)⁻¹) := Real.sqrt_le_sqrt hΘb_le
        _ = (√((4 / c_ode) ^ 2))⁻¹ := Real.sqrt_inv _
        _ = (4 / c_ode)⁻¹ := by rw [Real.sqrt_sq (by positivity)]
        _ = c_ode / 4 := inv_div _ _
    linarith
  -- Pull back `t = (β - β_c) / 2` and combine with `criticalA_floor_compare` and `mag_upper`.
  have hhalf_map : Tendsto (fun β : ℝ => (β - criticalCoupling) / 2)
      (𝓝[>] criticalCoupling) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h0 : Tendsto (fun β : ℝ => (β - criticalCoupling) / 2)
          (𝓝 criticalCoupling) (𝓝 ((criticalCoupling - criticalCoupling) / 2)) :=
        ((continuous_id.sub continuous_const).div_const 2).continuousAt
      simp only [sub_self, zero_div] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with β hβ
      change (0 : ℝ) < (β - criticalCoupling) / 2
      linarith [show criticalCoupling < β from hβ]
  refine ⟨H₀⁻¹ / K_A, C_up, div_pos (inv_pos.mpr hH₀_pos) hK_A, hC_up, ?_⟩
  filter_upwards [hhalf_map.eventually hH_le_ev, hA_cmp, hm_up] with β hlow hcmp hup
  have hβ_eq : criticalCoupling + 2 * ((β - criticalCoupling) / 2) = β := by ring
  dsimp only [Function.comp_apply] at hlow
  rw [hβ_eq] at hlow
  refine ⟨?_, hup⟩
  have hAr_ge : criticalA (firstExcessScale β δ) / K_A ≤
      criticalA ⌊c₀ * (firstExcessScale β δ : ℝ)⌋₊ :=
    (div_le_iff₀ hK_A).mpr (by linarith)
  calc (H₀⁻¹ / K_A) * criticalA (firstExcessScale β δ)
      = H₀⁻¹ * (criticalA (firstExcessScale β δ) / K_A) := by ring
    _ ≤ H₀⁻¹ * criticalA ⌊c₀ * (firstExcessScale β δ : ℝ)⌋₊ :=
        mul_le_mul_of_nonneg_left hAr_ge (inv_nonneg.mpr hH₀_pos.le)
    _ ≤ spontMag β ^ 2 := hlow

end IsingOrderedGap.OrderMainAssembly
