-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Earlier material and modification notices are listed in NOTICE.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators

/-!
# Appendix A.2 Order Block, Susceptibility & Boundary Cut Quantitative Core (version 3)

Self-contained algebraic and analytic lemmas closing the quantitative steps of
Proposition A.12 (`order:block`), Proposition A.13 (`order:chi`), and Proposition A.14 (`order:cut`):
1. `prop_A_12_gain_implies_phi`: if `D'(β') ≥ H^{5/2} / t` on `[β - H^{-2} t, β]`, then
   `D(β) ≥ H^{1/2}` and `φ_β(-λ, λ') ≤ Λ' - (4/5) Λ` for large `H`.
2. `prop_A_12_surface_to_gain`: combining the coarea lower bound
   `(C A / ((ϱ r)^3 d)) ∑ Δ(B_e) ≥ c m^2 ϱ^{-2} L^2 - H A` with `m^2 = A / H`, `L = H^2`,
   `ϱ = H^{-1/200}`, `r^3 d = W ≥ c_W / t` yields `∑ Δ(B_e) ≥ H^{5/2} / t` for large `H`.
3. `prop_A_13_chi_combine`: combining the `Q_{10}(0)` contribution `≤ C₁ r^3 A m`, the error sum
   `≤ C₂ H^{-10} r^3 A m`, the main term `≤ C₃ L^2 ϱ^{-2} H r^3 A m`, and the tail `≤ r^3 A m`
   with `L = H^2`, `ϱ = H^{-1/200}` yields `(2 / m) * (total) ≤ H^7 r^3 A` for large `H`.
4. `prop_A_14_cut_algebra`: Steps 2–4 of Proposition A.14 — boundary contribution `≤ m/8`,
   loss-tail contribution `≤ m/8`, near-origin `|w| ≤ 12` contribution `≤ m/8`, and final
   division giving `m * m' ≥ c * W * A * H ^ (-1/4)`.
-/

@[expose] public section

open Filter Topology Finset BigOperators

namespace IsingOrderedGap.AppA2OrderCutAndBlock

private lemma two_le_exp_one : (2 : ℝ) ≤ Real.exp 1 := by
  have h := Real.add_one_le_exp (1 : ℝ)
  linarith

private lemma log_le_rpow_div {H ε : ℝ} (hH : 0 < H) (hε : 0 < ε) :
    Real.log H ≤ H ^ ε / ε := by
  rw [le_div_iff₀ hε, mul_comm]
  have h1 : Real.log (H ^ ε) = ε * Real.log H := Real.log_rpow hH ε
  have h2 : Real.log (H ^ ε) ≤ H ^ ε - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hH ε)
  linarith

private lemma le_rpow_of_rpow_inv_le {M H ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε)
    (hH : M ^ (1 / ε) ≤ H) : M ≤ H ^ ε := by
  have h1 : (M ^ (1 / ε)) ^ ε ≤ H ^ ε :=
    Real.rpow_le_rpow (Real.rpow_nonneg hM (1 / ε)) hH (le_of_lt hε)
  have h2 : (M ^ (1 / ε)) ^ ε = M := by
    rw [← Real.rpow_mul hM, one_div_mul_cancel (ne_of_gt hε), Real.rpow_one]
  rwa [h2] at h1

/-- **Proposition A.12 (`order:block`) Step 5 -> gain `(A.25)`:**
from `(C_1 A / ((ϱ r)^3 d)) D' ≥ c_2 m^2 ϱ^{-2} L^2 - H A` with `m^2 = A / H`, `L = H^2`,
`ϱ = H^{-1/200}`, and `r^3 d = W ≥ c_W / t`, we deduce `D' ≥ H^{5/2} / t` for large `H`. -/
theorem prop_A_12_surface_to_gain {C₁ c₂ c_W : ℝ}
    (hC₁ : 0 < C₁) (hc₂ : 0 < c₂) (hcW : 0 < c_W) :
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ (H A m r d t D' : ℝ),
      H₀ ≤ H → 0 < A → 0 < m → 0 < r → 0 < d → 0 < t →
      m ^ 2 = A / H → c_W / t ≤ r ^ 3 * d →
      let ϱ := H ^ (-(1 : ℝ) / 200)
      let L := H ^ 2
      c₂ * m ^ 2 * ϱ ^ (-(2 : ℝ)) * L ^ 2 - H * A ≤
        (C₁ * A / ((ϱ * r) ^ 3 * d)) * D' →
      H ^ ((5 : ℝ) / 2) / t ≤ D' := by
  let M : ℝ := 2 * C₁ / (c₂ * c_W)
  let ε : ℝ := (1 : ℝ) / 4
  let H₀ : ℝ := max 1 (max (2 / c₂) (M ^ (1 / ε)))
  refine ⟨H₀, le_max_left 1 _, ?_⟩
  intro H A m r d t D' hH hA _hm hr hd ht hm2 hcWt ϱ L hsurf
  have hH1 : 1 ≤ H := (le_max_left 1 _).trans hH
  have hHpos : 0 < H := lt_of_lt_of_le zero_lt_one hH1
  have hH_rest : max (2 / c₂) (M ^ (1 / ε)) ≤ H := (le_max_right 1 _).trans hH
  have hHc2 : 2 / c₂ ≤ H := (le_max_left _ _).trans hH_rest
  have hHM : M ^ (1 / ε) ≤ H := (le_max_right _ _).trans hH_rest
  have hϱ_pos : 0 < ϱ := Real.rpow_pos_of_pos hHpos _
  have hϱ_neg2 : ϱ ^ (-(2 : ℝ)) = H ^ ((1 : ℝ) / 100) := by
    change (H ^ (-(1 : ℝ) / 200)) ^ (-(2 : ℝ)) = H ^ ((1 : ℝ) / 100)
    rw [← Real.rpow_mul (le_of_lt hHpos)]
    have heq : -(1 : ℝ) / 200 * -(2 : ℝ) = (1 : ℝ) / 100 := by norm_num
    rw [heq]
  have hϱ3 : ϱ ^ 3 = H ^ (-(3 : ℝ) / 200) := by
    change (H ^ (-(1 : ℝ) / 200)) ^ (3 : ℕ) = H ^ (-(3 : ℝ) / 200)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hHpos)]
    have heq : -(1 : ℝ) / 200 * ((3 : ℕ) : ℝ) = -(3 : ℝ) / 200 := by norm_num
    rw [heq]
  have hH301_split : H ^ ((301 : ℝ) / 100) = H ^ 3 * H ^ ((1 : ℝ) / 100) := by
    have heq : ((301 : ℝ) / 100) = ((3 : ℕ) : ℝ) + (1 : ℝ) / 100 := by norm_num
    rw [heq, Real.rpow_add hHpos, Real.rpow_natCast]
  have hm2H : m ^ 2 * H = A := by
    rw [hm2, div_mul_cancel₀ A (ne_of_gt hHpos)]
  have hLHS_eq : c₂ * m ^ 2 * ϱ ^ (-(2 : ℝ)) * L ^ 2 - H * A =
      A * (c₂ * H ^ ((301 : ℝ) / 100) - H) := by
    have h1 : c₂ * m ^ 2 * ϱ ^ (-(2 : ℝ)) * L ^ 2 =
        c₂ * (m ^ 2 * H) * (H ^ 3 * ϱ ^ (-(2 : ℝ))) := by
      change c₂ * m ^ 2 * ϱ ^ (-(2 : ℝ)) * (H ^ 2) ^ 2 = _
      ring
    rw [h1, hm2H, hϱ_neg2, ← hH301_split]
    ring
  have h2H_le : 2 * H ≤ c₂ * H ^ ((301 : ℝ) / 100) := by
    have h1 : 2 ≤ H * c₂ := (div_le_iff₀ hc₂).mp hHc2
    have h2 : H ≤ H ^ ((201 : ℝ) / 100) := by
      calc H = H ^ (1 : ℝ) := (Real.rpow_one H).symm
        _ ≤ H ^ ((201 : ℝ) / 100) := Real.rpow_le_rpow_of_exponent_le hH1 (by norm_num)
    have h3 : 2 ≤ H ^ ((201 : ℝ) / 100) * c₂ :=
      h1.trans (mul_le_mul_of_nonneg_right h2 (le_of_lt hc₂))
    have h4 : 2 * H ≤ (H ^ ((201 : ℝ) / 100) * c₂) * H :=
      mul_le_mul_of_nonneg_right h3 (le_of_lt hHpos)
    have h5 : H ^ ((301 : ℝ) / 100) = H ^ ((201 : ℝ) / 100) * H := by
      have heq : ((301 : ℝ) / 100) = (201 : ℝ) / 100 + 1 := by norm_num
      rw [heq, Real.rpow_add hHpos, Real.rpow_one]
    have h6 : (H ^ ((201 : ℝ) / 100) * c₂) * H = c₂ * H ^ ((301 : ℝ) / 100) := by
      rw [h5]
      ring
    rwa [h6] at h4
  have hLHS_lb : A * (c₂ * H ^ ((301 : ℝ) / 100)) ≤
      2 * (c₂ * m ^ 2 * ϱ ^ (-(2 : ℝ)) * L ^ 2 - H * A) := by
    rw [hLHS_eq]
    have h1 : c₂ * H ^ ((301 : ℝ) / 100) ≤ 2 * (c₂ * H ^ ((301 : ℝ) / 100) - H) := by linarith
    calc A * (c₂ * H ^ ((301 : ℝ) / 100))
        ≤ A * (2 * (c₂ * H ^ ((301 : ℝ) / 100) - H)) :=
          mul_le_mul_of_nonneg_left h1 (le_of_lt hA)
      _ = 2 * (A * (c₂ * H ^ ((301 : ℝ) / 100) - H)) := by ring
  have hXpos : 0 < (ϱ * r) ^ 3 * d := mul_pos (pow_pos (mul_pos hϱ_pos hr) 3) hd
  have hsurf_cleared :
      2 * (c₂ * m ^ 2 * ϱ ^ (-(2 : ℝ)) * L ^ 2 - H * A) * ((ϱ * r) ^ 3 * d * t) ≤
        2 * C₁ * A * (D' * t) := by
    have hXt_pos : 0 < (ϱ * r) ^ 3 * d * t := mul_pos hXpos ht
    have h1 := mul_le_mul_of_nonneg_right hsurf (le_of_lt hXt_pos)
    have h2 : (C₁ * A / ((ϱ * r) ^ 3 * d)) * D' * ((ϱ * r) ^ 3 * d * t) =
        C₁ * A * (D' * t) := by
      calc (C₁ * A / ((ϱ * r) ^ 3 * d)) * D' * ((ϱ * r) ^ 3 * d * t)
          = (C₁ * A / ((ϱ * r) ^ 3 * d) * ((ϱ * r) ^ 3 * d)) * (D' * t) := by ring
        _ = C₁ * A * (D' * t) := by rw [div_mul_cancel₀ _ (ne_of_gt hXpos)]
    rw [h2] at h1
    have h4 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2)
    have h5 : 2 * ((c₂ * m ^ 2 * ϱ ^ (-(2 : ℝ)) * L ^ 2 - H * A) * ((ϱ * r) ^ 3 * d * t)) =
        2 * (c₂ * m ^ 2 * ϱ ^ (-(2 : ℝ)) * L ^ 2 - H * A) * ((ϱ * r) ^ 3 * d * t) := by ring
    have h6 : 2 * (C₁ * A * (D' * t)) = 2 * C₁ * A * (D' * t) := by ring
    rwa [h5, h6] at h4
  have hcWt' : c_W ≤ r ^ 3 * d * t := (div_le_iff₀ ht).mp hcWt
  have hWX : ϱ ^ 3 * c_W ≤ (ϱ * r) ^ 3 * d * t := by
    calc ϱ ^ 3 * c_W ≤ ϱ ^ 3 * (r ^ 3 * d * t) :=
          mul_le_mul_of_nonneg_left hcWt' (le_of_lt (pow_pos hϱ_pos 3))
      _ = (ϱ * r) ^ 3 * d * t := by ring
  have hLHS_pos : 0 < A * (c₂ * H ^ ((301 : ℝ) / 100)) :=
    mul_pos hA (mul_pos hc₂ (Real.rpow_pos_of_pos hHpos _))
  have hcomb : A * (c₂ * c_W * H ^ ((599 : ℝ) / 200)) ≤ 2 * C₁ * A * (D' * t) := by
    have h1 : (A * (c₂ * H ^ ((301 : ℝ) / 100))) * (ϱ ^ 3 * c_W) ≤
        2 * (c₂ * m ^ 2 * ϱ ^ (-(2 : ℝ)) * L ^ 2 - H * A) * ((ϱ * r) ^ 3 * d * t) :=
      mul_le_mul hLHS_lb hWX (le_of_lt (mul_pos (pow_pos hϱ_pos 3) hcW))
        (le_of_lt (hLHS_pos.trans_le hLHS_lb))
    have hH599 : H ^ ((301 : ℝ) / 100) * ϱ ^ 3 = H ^ ((599 : ℝ) / 200) := by
      rw [hϱ3, ← Real.rpow_add hHpos]
      have heq : (301 : ℝ) / 100 + -(3 : ℝ) / 200 = (599 : ℝ) / 200 := by norm_num
      rw [heq]
    have h2 : (A * (c₂ * H ^ ((301 : ℝ) / 100))) * (ϱ ^ 3 * c_W) =
        A * (c₂ * c_W * H ^ ((599 : ℝ) / 200)) := by
      calc (A * (c₂ * H ^ ((301 : ℝ) / 100))) * (ϱ ^ 3 * c_W)
          = A * (c₂ * c_W * (H ^ ((301 : ℝ) / 100) * ϱ ^ 3)) := by ring
        _ = A * (c₂ * c_W * H ^ ((599 : ℝ) / 200)) := by rw [hH599]
    rw [← h2]
    exact h1.trans hsurf_cleared
  have h2C₁_pos : 0 < 2 * C₁ := by linarith
  have hgain : 2 * C₁ * H ^ ((5 : ℝ) / 2) ≤ c₂ * c_W * H ^ ((599 : ℝ) / 200) := by
    have hM_nonneg : 0 ≤ M := le_of_lt (div_pos h2C₁_pos (mul_pos hc₂ hcW))
    have hε_pos : 0 < ε := by change (0 : ℝ) < (1 : ℝ) / 4; norm_num
    have hM_le1 : M ≤ H ^ ε := le_rpow_of_rpow_inv_le hM_nonneg hε_pos hHM
    have hM_le2 : H ^ ε ≤ H ^ ((99 : ℝ) / 200) :=
      Real.rpow_le_rpow_of_exponent_le hH1 (by change (1 : ℝ) / 4 ≤ (99 : ℝ) / 200; norm_num)
    have h2C1 : 2 * C₁ ≤ H ^ ((99 : ℝ) / 200) * (c₂ * c_W) :=
      (div_le_iff₀ (mul_pos hc₂ hcW)).mp (hM_le1.trans hM_le2)
    calc 2 * C₁ * H ^ ((5 : ℝ) / 2)
        ≤ (H ^ ((99 : ℝ) / 200) * (c₂ * c_W)) * H ^ ((5 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right h2C1 (Real.rpow_nonneg (le_of_lt hHpos) _)
      _ = c₂ * c_W * (H ^ ((99 : ℝ) / 200) * H ^ ((5 : ℝ) / 2)) := by ring
      _ = c₂ * c_W * H ^ ((599 : ℝ) / 200) := by
          rw [← Real.rpow_add hHpos]
          have heq : (99 : ℝ) / 200 + (5 : ℝ) / 2 = (599 : ℝ) / 200 := by norm_num
          rw [heq]
  rw [div_le_iff₀ ht]
  have hfinal : (2 * C₁ * A) * H ^ ((5 : ℝ) / 2) ≤ (2 * C₁ * A) * (D' * t) := by
    calc (2 * C₁ * A) * H ^ ((5 : ℝ) / 2)
        = A * (2 * C₁ * H ^ ((5 : ℝ) / 2)) := by ring
      _ ≤ A * (c₂ * c_W * H ^ ((599 : ℝ) / 200)) :=
          mul_le_mul_of_nonneg_left hgain (le_of_lt hA)
      _ ≤ (2 * C₁ * A) * (D' * t) := hcomb
  exact le_of_mul_le_mul_left hfinal (mul_pos h2C₁_pos hA)

/-- **Proposition A.12 (`order:block`) contradiction from `(A.25)`:**
if `D ≥ H^{1/2}` (from integrating `D' ≥ H^{5/2} / t` over `[β - H^{-2} t, β]`), and
`φ_plus ≤ (1 + 2 η) (Λ + Λ')` with `Λ = 10 P log H`, `Λ' = (2000)^2 Λ^2`, `η = (1/100) Λ / Λ'`,
then `φ_plus - D ≤ Λ' - (4/5) Λ` for large `H`. -/
theorem prop_A_12_gain_implies_phi {P : ℝ} (hP : 1 ≤ P) :
    ∃ H₀ : ℝ, 2 ≤ H₀ ∧ ∀ (H φ_plus D : ℝ),
      H₀ ≤ H →
      let Λ := 10 * P * Real.log H
      let Λ' := (2000 : ℝ) ^ 2 * Λ ^ 2
      let η := (1 / 100 : ℝ) * Λ / Λ'
      φ_plus ≤ (1 + 2 * η) * (Λ + Λ') →
      H ^ ((1 : ℝ) / 2) ≤ D →
      φ_plus - D ≤ Λ' - (4 / 5 : ℝ) * Λ := by
  let ε : ℝ := (1 : ℝ) / 4
  let M : ℝ := 120 * P
  let H₀ : ℝ := max (Real.exp 1) (M ^ (1 / ε))
  refine ⟨H₀, two_le_exp_one.trans (le_max_left _ _), ?_⟩
  intro H φ_plus D hH Λ Λ' η hφ hD
  have hexp : Real.exp 1 ≤ H := (le_max_left _ _).trans hH
  have hHM : M ^ (1 / ε) ≤ H := (le_max_right _ _).trans hH
  have hHpos : 0 < H := lt_of_lt_of_le (Real.exp_pos 1) hexp
  have hlog1 : 1 ≤ Real.log H := by
    have h1 := Real.log_le_log (Real.exp_pos 1) hexp
    rwa [Real.log_exp] at h1
  have hΛ10 : 10 ≤ Λ := by
    have hPlog : 1 ≤ P * Real.log H := by
      simpa using mul_le_mul hP hlog1 zero_le_one (by linarith)
    have hassoc : Λ = 10 * (P * Real.log H) := by
      change 10 * P * Real.log H = 10 * (P * Real.log H)
      ring
    linarith
  have hΛpos : 0 < Λ := by linarith
  have hΛ_le_Λ' : Λ ≤ Λ' := by
    have h1 : Λ ≤ Λ ^ 2 := by
      calc Λ = Λ * 1 := (mul_one Λ).symm
        _ ≤ Λ * Λ := mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hΛpos)
        _ = Λ ^ 2 := by ring
    change Λ ≤ (2000 : ℝ) ^ 2 * Λ ^ 2
    have h2000 : (2000 : ℝ) ^ 2 = 4000000 := by norm_num
    rw [h2000]
    linarith
  have hΛ'pos : 0 < Λ' := lt_of_lt_of_le hΛpos hΛ_le_Λ'
  have hηΛ' : η * Λ' = (1 / 100 : ℝ) * Λ := by
    change ((1 / 100 : ℝ) * Λ / Λ') * Λ' = (1 / 100 : ℝ) * Λ
    exact div_mul_cancel₀ _ (ne_of_gt hΛ'pos)
  have hη_le : η ≤ 1 / 100 := by
    change (1 / 100 : ℝ) * Λ / Λ' ≤ 1 / 100
    rw [div_le_iff₀ hΛ'pos]
    linarith
  have hηΛ : η * Λ ≤ (1 / 100 : ℝ) * Λ :=
    mul_le_mul_of_nonneg_right hη_le (le_of_lt hΛpos)
  have hφ_ub : φ_plus ≤ Λ' + 2 * Λ := by
    have hexpand : (1 + 2 * η) * (Λ + Λ') = Λ + Λ' + 2 * (η * Λ) + 2 * (η * Λ') := by ring
    linarith
  have hε_pos : 0 < ε := by change (0 : ℝ) < (1 : ℝ) / 4; norm_num
  have hlog_ub4 : Real.log H ≤ 4 * H ^ ε := by
    have h1 : Real.log H * ε ≤ H ^ ε := (le_div_iff₀ hε_pos).mp (log_le_rpow_div hHpos hε_pos)
    rw [mul_comm] at h1
    change ((1 : ℝ) / 4) * Real.log H ≤ H ^ ε at h1
    linarith
  have h3Λ : 3 * Λ ≤ M * H ^ ε := by
    calc 3 * Λ = (30 * P) * Real.log H := by
          change 3 * (10 * P * Real.log H) = (30 * P) * Real.log H
          ring
      _ ≤ (30 * P) * (4 * H ^ ε) :=
          mul_le_mul_of_nonneg_left hlog_ub4 (by linarith)
      _ = M * H ^ ε := by
          change (30 * P) * (4 * H ^ ε) = (120 * P) * H ^ ε
          ring
  have hM_nonneg : 0 ≤ M := by change 0 ≤ 120 * P; linarith
  have hM_le : M ≤ H ^ ε := le_rpow_of_rpow_inv_le hM_nonneg hε_pos hHM
  have hMH : M * H ^ ε ≤ H ^ ((1 : ℝ) / 2) := by
    calc M * H ^ ε ≤ H ^ ε * H ^ ε :=
          mul_le_mul_of_nonneg_right hM_le (Real.rpow_nonneg (le_of_lt hHpos) ε)
      _ = H ^ (ε + ε) := (Real.rpow_add hHpos ε ε).symm
      _ = H ^ ((1 : ℝ) / 2) := by
          have heq : ε + ε = (1 : ℝ) / 2 := by
            change (1 : ℝ) / 4 + (1 : ℝ) / 4 = (1 : ℝ) / 2
            norm_num
          rw [heq]
  linarith

/-- **Proposition A.13 (`order:chi`) final combination:**
for `L = H^2`, `ϱ = H^{-1/200}`, combining the four terms
`C₁ r^3 A m + C₂ H^{-10} r^3 A m + C₃ L^2 ϱ^{-2} H r^3 A m + r^3 A m`
and dividing by `m / 2` gives `≤ H^7 r^3 A` for large `H`. -/
theorem prop_A_13_chi_combine {C₁ C₂ C₃ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) :
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ (H r A m T_sum : ℝ),
      H₀ ≤ H → 0 < r → 0 < A → 0 < m →
      let ϱ := H ^ (-(1 : ℝ) / 200)
      let L := H ^ 2
      (m / 2) * T_sum ≤
        C₁ * r ^ 3 * A * m +
        C₂ * H ^ (-(10 : ℝ)) * r ^ 3 * A * m +
        C₃ * L ^ 2 * ϱ ^ (-(2 : ℝ)) * H * r ^ 3 * A * m +
        r ^ 3 * A * m →
      T_sum ≤ H ^ 7 * r ^ 3 * A := by
  let H₀ : ℝ := 2 * (C₁ + C₂ + C₃ + 1)
  have h1_le_H₀ : 1 ≤ H₀ := by
    change 1 ≤ 2 * (C₁ + C₂ + C₃ + 1)
    linarith
  refine ⟨H₀, h1_le_H₀, ?_⟩
  intro H r A m T_sum hH hr hA hm ϱ L hsum
  have hH1 : 1 ≤ H := h1_le_H₀.trans hH
  have hHpos : 0 < H := lt_of_lt_of_le zero_lt_one hH1
  have hH6_ge1 : (1 : ℝ) ≤ H ^ 6 := one_le_pow₀ hH1
  have hH6_nonneg : (0 : ℝ) ≤ H ^ 6 := le_of_lt (pow_pos hHpos 6)
  have hH_neg10 : H ^ (-(10 : ℝ)) ≤ 1 := by
    calc H ^ (-(10 : ℝ)) ≤ H ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hH1 (by norm_num)
      _ = 1 := Real.rpow_zero H
  have hϱ_neg2 : ϱ ^ (-(2 : ℝ)) ≤ H := by
    calc ϱ ^ (-(2 : ℝ)) = (H ^ (-(1 : ℝ) / 200)) ^ (-(2 : ℝ)) := rfl
      _ = H ^ (-(1 : ℝ) / 200 * -(2 : ℝ)) := (Real.rpow_mul (le_of_lt hHpos) _ _).symm
      _ ≤ H ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hH1 (by norm_num)
      _ = H := Real.rpow_one H
  have hLϱH : L ^ 2 * ϱ ^ (-(2 : ℝ)) * H ≤ H ^ 6 := by
    calc L ^ 2 * ϱ ^ (-(2 : ℝ)) * H
        = ((H ^ 2) ^ 2 * H) * ϱ ^ (-(2 : ℝ)) := by
          change (H ^ 2) ^ 2 * ϱ ^ (-(2 : ℝ)) * H = _
          ring
      _ ≤ ((H ^ 2) ^ 2 * H) * H :=
          mul_le_mul_of_nonneg_left hϱ_neg2 (le_of_lt (mul_pos (pow_pos (pow_pos hHpos 2) 2) hHpos))
      _ = H ^ 6 := by ring
  have hc1 : C₁ ≤ C₁ * H ^ 6 := by
    calc C₁ = C₁ * 1 := (mul_one C₁).symm
      _ ≤ C₁ * H ^ 6 := mul_le_mul_of_nonneg_left hH6_ge1 hC₁
  have hc2 : C₂ * H ^ (-(10 : ℝ)) ≤ C₂ * H ^ 6 :=
    mul_le_mul_of_nonneg_left (hH_neg10.trans hH6_ge1) hC₂
  have hc3 : C₃ * (L ^ 2 * ϱ ^ (-(2 : ℝ)) * H) ≤ C₃ * H ^ 6 :=
    mul_le_mul_of_nonneg_left hLϱH hC₃
  have hcoeff :
      2 * (C₁ + C₂ * H ^ (-(10 : ℝ)) + C₃ * (L ^ 2 * ϱ ^ (-(2 : ℝ)) * H) + 1) ≤ H ^ 7 := by
    have hsum_c :
        2 * (C₁ + C₂ * H ^ (-(10 : ℝ)) + C₃ * (L ^ 2 * ϱ ^ (-(2 : ℝ)) * H) + 1) ≤
          H₀ * H ^ 6 := by
      have hexp : H₀ * H ^ 6 =
          2 * (C₁ * H ^ 6 + C₂ * H ^ 6 + C₃ * H ^ 6 + H ^ 6) := by
        change 2 * (C₁ + C₂ + C₃ + 1) * H ^ 6 = _
        ring
      linarith
    calc 2 * (C₁ + C₂ * H ^ (-(10 : ℝ)) + C₃ * (L ^ 2 * ϱ ^ (-(2 : ℝ)) * H) + 1)
        ≤ H₀ * H ^ 6 := hsum_c
      _ ≤ H * H ^ 6 := mul_le_mul_of_nonneg_right hH hH6_nonneg
      _ = H ^ 7 := by ring
  have h2sum : m * T_sum ≤
      2 * (C₁ + C₂ * H ^ (-(10 : ℝ)) + C₃ * (L ^ 2 * ϱ ^ (-(2 : ℝ)) * H) + 1) *
        (r ^ 3 * A * m) := by
    have h1 := mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 2)
    have hlhs : 2 * ((m / 2) * T_sum) = m * T_sum := by ring
    have hrhs : 2 * (C₁ * r ^ 3 * A * m +
        C₂ * H ^ (-(10 : ℝ)) * r ^ 3 * A * m +
        C₃ * L ^ 2 * ϱ ^ (-(2 : ℝ)) * H * r ^ 3 * A * m +
        r ^ 3 * A * m) =
      2 * (C₁ + C₂ * H ^ (-(10 : ℝ)) + C₃ * (L ^ 2 * ϱ ^ (-(2 : ℝ)) * H) + 1) *
        (r ^ 3 * A * m) := by ring
    rwa [hlhs, hrhs] at h1
  have hmT : m * T_sum ≤ m * (H ^ 7 * r ^ 3 * A) := by
    calc m * T_sum
        ≤ 2 * (C₁ + C₂ * H ^ (-(10 : ℝ)) + C₃ * (L ^ 2 * ϱ ^ (-(2 : ℝ)) * H) + 1) *
            (r ^ 3 * A * m) := h2sum
      _ ≤ H ^ 7 * (r ^ 3 * A * m) :=
          mul_le_mul_of_nonneg_right hcoeff (le_of_lt (mul_pos (mul_pos (pow_pos hr 3) hA) hm))
      _ = m * (H ^ 7 * r ^ 3 * A) := by ring
  exact le_of_mul_le_mul_left hmT hm

/-- **Proposition A.14 (`order:cut`) Steps 2–4 algebra:**
with `m^2 = A / H`, `ϱ = H^{-1/200}`, `A ≤ C_A A_ϱ`, and
`m' ≥ c_0 (d / A) * ((ϱ r)^3 A_ϱ^2) / (m * (Real.log H)^K)` with `W = r^3 d`,
we obtain `m * m' ≥ c * W * A * H ^ (-(1 : ℝ) / 4)` for large `H`. -/
theorem prop_A_14_cut_final {c₀ C_A K : ℝ} (hc₀ : 0 < c₀) (hCA : 0 < C_A) (hK : 0 ≤ K) :
    ∃ c H₀ : ℝ, 0 < c ∧ 2 ≤ H₀ ∧ ∀ (H r d W A A_ϱ m m' : ℝ),
      H₀ ≤ H → 0 < r → 0 < d → 0 < A → 0 < A_ϱ → 0 < m →
      W = r ^ 3 * d → A ≤ C_A * A_ϱ →
      let ϱ := H ^ (-(1 : ℝ) / 200)
      c₀ * (d / A) * ((ϱ * r) ^ 3 * A_ϱ ^ 2 / (m * (Real.log H) ^ K)) ≤ m' →
      c * W * A * H ^ (-(1 : ℝ) / 4) ≤ m * m' := by
  let c : ℝ := c₀ / C_A ^ 2
  let N : ℝ := K + 1
  let ε : ℝ := (47 : ℝ) / (400 * N)
  let H₀ : ℝ := max (Real.exp 1) ((1 / ε) ^ (1 / ε))
  have hc_pos : 0 < c := div_pos hc₀ (pow_pos hCA 2)
  have hN_pos : 0 < N := by change 0 < K + 1; linarith
  have hε_pos : 0 < ε := div_pos (by norm_num) (by linarith)
  refine ⟨c, H₀, hc_pos, two_le_exp_one.trans (le_max_left _ _), ?_⟩
  intro H r d W A A_ϱ m m' hH hr hd hA _hAϱ hm hW hACA ϱ hm'
  have hexp : Real.exp 1 ≤ H := (le_max_left _ _).trans hH
  have hHε : (1 / ε) ^ (1 / ε) ≤ H := (le_max_right _ _).trans hH
  have hHpos : 0 < H := lt_of_lt_of_le (Real.exp_pos 1) hexp
  have hlog1 : 1 ≤ Real.log H := by
    have h1 := Real.log_le_log (Real.exp_pos 1) hexp
    rwa [Real.log_exp] at h1
  have hlog_pos : 0 < Real.log H := lt_of_lt_of_le zero_lt_one hlog1
  have hlogK_pos : 0 < (Real.log H) ^ K := Real.rpow_pos_of_pos hlog_pos K
  have h_inv_ε : 1 / ε ≤ H ^ ε :=
    le_rpow_of_rpow_inv_le (le_of_lt (div_pos zero_lt_one hε_pos)) hε_pos hHε
  have hlog_le_2ε : Real.log H ≤ H ^ (ε + ε) := by
    calc Real.log H ≤ H ^ ε / ε := log_le_rpow_div hHpos hε_pos
      _ = (1 / ε) * H ^ ε := by rw [div_eq_mul_inv, one_div, mul_comm]
      _ ≤ H ^ ε * H ^ ε :=
          mul_le_mul_of_nonneg_right h_inv_ε (Real.rpow_nonneg (le_of_lt hHpos) ε)
      _ = H ^ (ε + ε) := (Real.rpow_add hHpos ε ε).symm
  have h2εN : (ε + ε) * N = (47 : ℝ) / 200 := by
    have h1 : ε * (400 * N) = 47 := div_mul_cancel₀ (47 : ℝ) (ne_of_gt (by linarith))
    have h2 : ε * (400 * N) = 200 * ((ε + ε) * N) := by ring
    linarith
  have hlogK_ub : (Real.log H) ^ K ≤ H ^ ((47 : ℝ) / 200) := by
    calc (Real.log H) ^ K
        ≤ (Real.log H) ^ N :=
          Real.rpow_le_rpow_of_exponent_le hlog1 (by change K ≤ K + 1; linarith)
      _ ≤ (H ^ (ε + ε)) ^ N :=
          Real.rpow_le_rpow (le_of_lt hlog_pos) hlog_le_2ε (le_of_lt hN_pos)
      _ = H ^ ((ε + ε) * N) := (Real.rpow_mul (le_of_lt hHpos) (ε + ε) N).symm
      _ = H ^ ((47 : ℝ) / 200) := by rw [h2εN]
  have hm'_cleared : c₀ * d * ((ϱ * r) ^ 3 * A_ϱ ^ 2) ≤
      (m * m') * (A * (Real.log H) ^ K) := by
    have hpos : 0 < A * (m * (Real.log H) ^ K) := mul_pos hA (mul_pos hm hlogK_pos)
    have h1 := mul_le_mul_of_nonneg_right hm' (le_of_lt hpos)
    have hlhs : c₀ * (d / A) * ((ϱ * r) ^ 3 * A_ϱ ^ 2 / (m * (Real.log H) ^ K)) *
        (A * (m * (Real.log H) ^ K)) = c₀ * d * ((ϱ * r) ^ 3 * A_ϱ ^ 2) := by
      calc c₀ * (d / A) * ((ϱ * r) ^ 3 * A_ϱ ^ 2 / (m * (Real.log H) ^ K)) *
            (A * (m * (Real.log H) ^ K))
          = c₀ * (d / A * A) *
              ((ϱ * r) ^ 3 * A_ϱ ^ 2 / (m * (Real.log H) ^ K) * (m * (Real.log H) ^ K)) := by
            ring
        _ = c₀ * d * ((ϱ * r) ^ 3 * A_ϱ ^ 2) := by
            rw [div_mul_cancel₀ d (ne_of_gt hA),
                div_mul_cancel₀ _ (ne_of_gt (mul_pos hm hlogK_pos))]
    have hrhs : m' * (A * (m * (Real.log H) ^ K)) = (m * m') * (A * (Real.log H) ^ K) := by
      ring
    rwa [hlhs, hrhs] at h1
  have hAsq : A ^ 2 ≤ C_A ^ 2 * A_ϱ ^ 2 := by
    calc A ^ 2 = A * A := by ring
      _ ≤ (C_A * A_ϱ) * (C_A * A_ϱ) :=
          mul_le_mul hACA hACA (le_of_lt hA) (le_of_lt (hA.trans_le hACA))
      _ = C_A ^ 2 * A_ϱ ^ 2 := by ring
  have hϱ3 : ϱ ^ 3 = H ^ (-(3 : ℝ) / 200) := by
    change (H ^ (-(1 : ℝ) / 200)) ^ (3 : ℕ) = H ^ (-(3 : ℝ) / 200)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hHpos)]
    have heq : -(1 : ℝ) / 200 * ((3 : ℕ) : ℝ) = -(3 : ℝ) / 200 := by norm_num
    rw [heq]
  have hH_ϱ3 : H ^ (-(1 : ℝ) / 4) * (Real.log H) ^ K ≤ ϱ ^ 3 := by
    calc H ^ (-(1 : ℝ) / 4) * (Real.log H) ^ K
        ≤ H ^ (-(1 : ℝ) / 4) * H ^ ((47 : ℝ) / 200) :=
          mul_le_mul_of_nonneg_left hlogK_ub (Real.rpow_nonneg (le_of_lt hHpos) _)
      _ = H ^ (-(1 : ℝ) / 4 + (47 : ℝ) / 200) := (Real.rpow_add hHpos _ _).symm
      _ = ϱ ^ 3 := by
          have heq : -(1 : ℝ) / 4 + (47 : ℝ) / 200 = -(3 : ℝ) / 200 := by norm_num
          rw [heq, hϱ3]
  have hW_pos : 0 < W := by
    rw [hW]
    exact mul_pos (pow_pos hr 3) hd
  have hprod : (A * (Real.log H) ^ K) * (c₀ * W * A * H ^ (-(1 : ℝ) / 4)) ≤
      (A * (Real.log H) ^ K) * (C_A ^ 2 * (m * m')) := by
    have h1 : A ^ 2 * (H ^ (-(1 : ℝ) / 4) * (Real.log H) ^ K) ≤
        (C_A ^ 2 * A_ϱ ^ 2) * ϱ ^ 3 :=
      mul_le_mul hAsq hH_ϱ3
        (le_of_lt (mul_pos (Real.rpow_pos_of_pos hHpos _) hlogK_pos))
        (le_of_lt ((pow_pos hA 2).trans_le hAsq))
    calc (A * (Real.log H) ^ K) * (c₀ * W * A * H ^ (-(1 : ℝ) / 4))
        = (c₀ * W) * (A ^ 2 * (H ^ (-(1 : ℝ) / 4) * (Real.log H) ^ K)) := by ring
      _ ≤ (c₀ * W) * ((C_A ^ 2 * A_ϱ ^ 2) * ϱ ^ 3) :=
          mul_le_mul_of_nonneg_left h1 (le_of_lt (mul_pos hc₀ hW_pos))
      _ = C_A ^ 2 * (c₀ * d * ((ϱ * r) ^ 3 * A_ϱ ^ 2)) := by
          rw [hW]
          ring
      _ ≤ C_A ^ 2 * ((m * m') * (A * (Real.log H) ^ K)) :=
          mul_le_mul_of_nonneg_left hm'_cleared (le_of_lt (pow_pos hCA 2))
      _ = (A * (Real.log H) ^ K) * (C_A ^ 2 * (m * m')) := by ring
  have hcancel1 : c₀ * W * A * H ^ (-(1 : ℝ) / 4) ≤ C_A ^ 2 * (m * m') :=
    le_of_mul_le_mul_left hprod (mul_pos hA hlogK_pos)
  have hcancel2 : C_A ^ 2 * (c * W * A * H ^ (-(1 : ℝ) / 4)) ≤ C_A ^ 2 * (m * m') := by
    have hc_eq : C_A ^ 2 * (c * W * A * H ^ (-(1 : ℝ) / 4)) =
        c₀ * W * A * H ^ (-(1 : ℝ) / 4) := by
      calc C_A ^ 2 * (c * W * A * H ^ (-(1 : ℝ) / 4))
          = (c * C_A ^ 2) * (W * A * H ^ (-(1 : ℝ) / 4)) := by ring
        _ = c₀ * (W * A * H ^ (-(1 : ℝ) / 4)) := by
            change (c₀ / C_A ^ 2 * C_A ^ 2) * _ = _
            rw [div_mul_cancel₀ c₀ (ne_of_gt (pow_pos hCA 2))]
        _ = c₀ * W * A * H ^ (-(1 : ℝ) / 4) := by ring
    rwa [hc_eq]
  exact le_of_mul_le_mul_left hcancel2 (pow_pos hCA 2)

end IsingOrderedGap.AppA2OrderCutAndBlock
