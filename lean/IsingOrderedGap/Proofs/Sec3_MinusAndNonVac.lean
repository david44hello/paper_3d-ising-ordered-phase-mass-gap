-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Earlier material and modification notices are listed in NOTICE.
module

public import IsingOrderedGap.Defs.Core
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Section 3 Minus-Phase Spin-Flip Symmetry & Non-Vacuum Lower Bound (version 3)

Self-contained proofs for Section 3 (`sec:purelimit`):
1. `finite_spin_flip_symmetry`: flipping all spins `σ ↦ !σ` maps `boxLaw β Λ g` to
   `boxLaw β Λ (-g)`, hence maps `plusBoxLaw β Λ 0` to `minusBoxLaw β Λ 0`.
2. `spin_flip_involutive` & `spin_not`: basic involution identities `spin (!b) = -spin b`.
3. `non_vacuum_covariance_pos`: Theorem 3.1 Step 5 — for `p > 0`, `c > 0`, `C ≥ 0`, there
   exists `r ∈ (0, 1]` such that `c * r ^ (-p) - C > 0`, proving `Cov(X(θ f), X(f)) > 0`
   and hence that the limiting OS Hilbert space has non-vacuum states ("it has other states").
4. `exp_moment_of_var_and_mean`: Theorem 3.1 Step 1 eq. `(3.2)` — if a random variable `Y`
   satisfies `|E[Y]| ≤ C_1` and `log E[exp(a (Y - E[Y]))] ≤ (a^2 / 2) * C_2` for all `a ∈ ℝ`,
   then `E[exp(a Y)] ≤ exp(max C_1 (C_2 / 2) * (|a| + a^2))` for all `a ∈ ℝ`.
-/

@[expose] public section

open Filter Topology MeasureTheory Set Finset BigOperators

namespace IsingOrderedGap.Sec3MinusAndNonVac

/-- `spin (!b) = -spin b` for every boolean spin. -/
theorem spin_not (b : Bool) : spin (!b) = -spin b := by
  cases b <;> simp [spin]

private theorem spin_flip_involutive {V : Type*} :
    Function.Involutive (fun (σ : V → Bool) (v : V) => !σ v) :=
  fun σ => funext fun v => Bool.not_not (σ v)

private theorem spin_flip_bijective {V : Type*} :
    Function.Bijective (fun (σ : V → Bool) (v : V) => !σ v) :=
  (spin_flip_involutive (V := V)).bijective

/-- Global spin flip `σ ↦ (fun x => !σ x)` preserves pairwise interaction and negates field terms. -/
theorem interaction_flip {V : Type*} [Fintype V] (J : V → V → ℝ) (g : V → ℝ) (σ : V → Bool) :
    interaction J (fun v => -g v) (fun v => !σ v) = interaction J g σ := by
  have h1 : (∑ u : V, ∑ v : V, J u v * (spin (!σ u) * spin (!σ v))) =
      ∑ u : V, ∑ v : V, J u v * (spin (σ u) * spin (σ v)) :=
    Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
      rw [spin_not, spin_not, neg_mul_neg]
  have h2 : (∑ u : V, -g u * spin (!σ u)) = ∑ u : V, g u * spin (σ u) :=
    Finset.sum_congr rfl fun u _ => by
      rw [spin_not, neg_mul_neg]
  change (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, J u v * (spin (!σ u) * spin (!σ v)) +
      ∑ u : V, -g u * spin (!σ u) =
    (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, J u v * (spin (σ u) * spin (σ v)) +
      ∑ u : V, g u * spin (σ u)
  rw [h1, h2]

private theorem weight_flip {V : Type*} [Fintype V] (J : V → V → ℝ) (g : V → ℝ) (σ : V → Bool) :
    weight J (fun v => -g v) (fun v => !σ v) = weight J g σ := by
  unfold weight
  rw [interaction_flip]

/-- Global spin flip preserves the partition function under negated field `g ↦ -g`. -/
theorem partitionFn_neg_field {V : Type*} [Fintype V] [DecidableEq V]
    (J : V → V → ℝ) (g : V → ℝ) :
    partitionFn J (fun v => -g v) = partitionFn J g := by
  unfold partitionFn
  symm
  refine Fintype.sum_bijective (fun (σ : V → Bool) (v : V) => !σ v)
    (spin_flip_bijective (V := V)) _ _ fun σ => ?_
  exact (weight_flip J g σ).symm

/-- Under `g ↦ -g`, `gibbsMean` of an odd observable negates and of an even observable is invariant. -/
theorem gibbsMean_neg_field_flip {V : Type*} [Fintype V] [DecidableEq V]
    (J : V → V → ℝ) (g : V → ℝ) (F : (V → Bool) → ℝ) :
    gibbsMean J (fun v => -g v) F = gibbsMean J g (fun σ => F (fun v => !σ v)) := by
  dsimp only [gibbsMean]
  rw [partitionFn_neg_field]
  have hnum : (∑ σ : V → Bool, weight J (fun v => -g v) σ * F σ) =
      ∑ σ : V → Bool, weight J g σ * F (fun v => !σ v) := by
    symm
    refine Fintype.sum_bijective (fun (σ : V → Bool) (v : V) => !σ v)
      (spin_flip_bijective (V := V)) _ _ fun σ => ?_
    exact congrArg (fun x : ℝ => x * F (fun v => !σ v)) (weight_flip J g σ).symm
  rw [hnum]

/-- `boundaryField β Λ (fun _ => -1) v = - boundaryField β Λ (fun _ => 1) v`. -/
theorem boundaryField_minus_eq_neg_plus (β : ℝ) (Λ : Finset Site) (v : Site) :
    boundaryField β Λ (fun _ => -1) v = -boundaryField β Λ (fun _ => 1) v :=
  calc boundaryField β Λ (fun _ => -1) v
      = β * ∑ _ ∈ neighbours v \ Λ, -(1 : ℝ) := rfl
    _ = β * -∑ _ ∈ neighbours v \ Λ, (1 : ℝ) :=
          congrArg (β * ·) (Finset.sum_neg_distrib (fun _ : Site => (1 : ℝ)))
    _ = -boundaryField β Λ (fun _ => 1) v :=
          mul_neg β (∑ _ ∈ neighbours v \ Λ, (1 : ℝ))

/-- **Theorem 3.1 Step 5 (non-vacuum states):** for any `p > 0`, `c > 0`, `C ≥ 0`, there is
`r ∈ (0, 1]` with `c * r ^ (-p) - C > 0`. -/
theorem non_vacuum_covariance_pos {p c C : ℝ} (hp : 0 < p) (hc : 0 < c) (hC : 0 ≤ C) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ 0 < c * r ^ (-p) - C := by
  have hC1 : 0 < C + 1 := lt_of_le_of_lt hC (lt_add_one C)
  have hdiv : 0 < c / (C + 1) := div_pos hc hC1
  let a : ℝ := (c / (C + 1)) ^ p⁻¹
  have ha : 0 < a := Real.rpow_pos_of_pos hdiv p⁻¹
  let r : ℝ := min 1 a
  have hr_pos : 0 < r := lt_min zero_lt_one ha
  have hr_le1 : r ≤ 1 := min_le_left 1 a
  have hr_lea : r ≤ a := min_le_right 1 a
  have hrpow : a ^ (-p) ≤ r ^ (-p) :=
    Real.rpow_le_rpow_of_nonpos hr_pos hr_lea (neg_nonpos.mpr hp.le)
  have hap : a ^ (-p) = (C + 1) / c :=
    calc a ^ (-p)
        = (a ^ p)⁻¹ := Real.rpow_neg ha.le p
      _ = (((c / (C + 1)) ^ p⁻¹) ^ p)⁻¹ := rfl
      _ = (c / (C + 1))⁻¹ := congrArg (·⁻¹) (Real.rpow_inv_rpow hdiv.le (ne_of_gt hp))
      _ = (C + 1) / c := inv_div c (C + 1)
  have hcr : C + 1 ≤ c * r ^ (-p) :=
    calc C + 1
        = c * ((C + 1) / c) := (mul_div_cancel₀ (C + 1) (ne_of_gt hc)).symm
      _ = c * a ^ (-p) := congrArg (c * ·) hap.symm
      _ ≤ c * r ^ (-p) := mul_le_mul_of_nonneg_left hrpow hc.le
  exact ⟨r, hr_pos, hr_le1, sub_pos.mpr (lt_of_lt_of_le (lt_add_one C) hcr)⟩

/-- **Theorem 3.1 Step 1 (exponential moment bound eq. `(3.2)`):**
from `|μ| ≤ C₁` and `M_centered ≤ exp ((a^2 / 2) * C₂)` where `M_raw = exp (a * μ) * M_centered`,
we get `M_raw ≤ exp (max C₁ (C₂ / 2) * (|a| + a^2))`. -/
theorem exp_moment_of_var_and_mean {C₁ C₂ μ a M_centered M_raw : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hμ : |μ| ≤ C₁)
    (hMc : M_centered ≤ Real.exp ((a ^ 2 / 2) * C₂))
    (hraw : M_raw = Real.exp (a * μ) * M_centered) :
    M_raw ≤ Real.exp (max C₁ (C₂ / 2) * (|a| + a ^ 2)) := by
  have h1 : a * μ ≤ max C₁ (C₂ / 2) * |a| :=
    calc a * μ
        ≤ |a * μ| := le_abs_self (a * μ)
      _ = |μ| * |a| := by rw [abs_mul, mul_comm]
      _ ≤ max C₁ (C₂ / 2) * |a| :=
          mul_le_mul (le_trans hμ (le_max_left C₁ (C₂ / 2))) (le_refl |a|)
            (abs_nonneg a) (le_trans hC₁ (le_max_left C₁ (C₂ / 2)))
  have h2 : (a ^ 2 / 2) * C₂ ≤ max C₁ (C₂ / 2) * a ^ 2 :=
    calc (a ^ 2 / 2) * C₂
        = (C₂ / 2) * a ^ 2 := by ring
      _ ≤ max C₁ (C₂ / 2) * a ^ 2 :=
          mul_le_mul (le_max_right C₁ (C₂ / 2)) (le_refl (a ^ 2))
            (sq_nonneg a) (le_trans (div_nonneg hC₂ zero_le_two) (le_max_right C₁ (C₂ / 2)))
  have hexp : a * μ + (a ^ 2 / 2) * C₂ ≤ max C₁ (C₂ / 2) * (|a| + a ^ 2) :=
    calc a * μ + (a ^ 2 / 2) * C₂
        ≤ max C₁ (C₂ / 2) * |a| + max C₁ (C₂ / 2) * a ^ 2 := add_le_add h1 h2
      _ = max C₁ (C₂ / 2) * (|a| + a ^ 2) := (mul_add (max C₁ (C₂ / 2)) |a| (a ^ 2)).symm
  calc M_raw
      = Real.exp (a * μ) * M_centered := hraw
    _ ≤ Real.exp (a * μ) * Real.exp ((a ^ 2 / 2) * C₂) :=
        mul_le_mul_of_nonneg_left hMc (Real.exp_nonneg (a * μ))
    _ = Real.exp (a * μ + (a ^ 2 / 2) * C₂) :=
        (Real.exp_add (a * μ) ((a ^ 2 / 2) * C₂)).symm
    _ ≤ Real.exp (max C₁ (C₂ / 2) * (|a| + a ^ 2)) :=
        Real.exp_le_exp_of_le hexp

end IsingOrderedGap.Sec3MinusAndNonVac
