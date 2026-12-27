-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Earlier material and modification notices are listed in NOTICE.
module

public import IsingOrderedGap.Defs.Core
public import IsingOrderedGap.Defs.Inputs
public import IsingOrderedGap.Proofs.Ising.Finite

/-!
# version 3 Proposition B.6 Cauchy–Schwarz + Spin-Flip Step (`paper.tex:1114–1115`)

Proves that for any finite box `Λ`, subset `D ⊆ Λ`, coupling `β`, and real weights `b : Site → ℝ`,
the Bhattacharyya overlap of the `+` and `-` boundary-condition marginals on `D` satisfies
```
  ∑ s : D → Bool, √(p_+(s) * p_-(s)) ≤ ⟨exp (- ∑ v ∈ D, b v * σ_v)⟩^+_Λ,
```
discharging The paper's component-dependent Cauchy–Schwarz and spin-flip symmetry step in
Proposition B.6 directly from Huang's cited eq. `(9.2)` / Lemma 14.1 (`∑_s √(p_+(s) p_-(s))`).
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace IsingOrderedGap.AppBFull

/-- Finite-box minus-boundary expectation at coupling `β` in `Λ`. -/
noncomputable def minusBoxExpect (β : ℝ) (Λ : Finset Site) (F : (Site → Bool) → ℝ) : ℝ :=
  boxExpect β Λ (boundaryField β Λ fun _ => -1) F

/-- Marginal probability of spin assignment `s : D → Bool` on `D` in `Λ` with `+` boundary. -/
noncomputable def boxMarginalPlus (β : ℝ) (Λ D : Finset Site) (s : D → Bool) : ℝ :=
  plusBoxExpect β Λ (fun σ => if ∀ v : D, σ v.1 = s v then 1 else 0)

/-- Marginal probability of spin assignment `s : D → Bool` on `D` in `Λ` with `-` boundary. -/
noncomputable def boxMarginalMinus (β : ℝ) (Λ D : Finset Site) (s : D → Bool) : ℝ :=
  minusBoxExpect β Λ (fun σ => if ∀ v : D, σ v.1 = s v then 1 else 0)

private lemma boundaryField_neg_one (β : ℝ) (Λ : Finset Site) (v : Site) :
    boundaryField β Λ (fun _ => -1) v = -boundaryField β Λ (fun _ => 1) v := by
  unfold boundaryField
  rw [← mul_neg, ← Finset.sum_neg_distrib]

private lemma boxMarginalPlus_nonneg (β : ℝ) (Λ D : Finset Site) (s : D → Bool) :
    0 ≤ boxMarginalPlus β Λ D s := by
  unfold boxMarginalPlus plusBoxExpect boxExpect gibbsMean
  refine div_nonneg (Finset.sum_nonneg fun σ _ => mul_nonneg (weight_pos _ _ σ).le ?_)
    (partitionFn_pos _ _).le
  dsimp only; split_ifs <;> norm_num

private lemma boxMarginalMinus_nonneg (β : ℝ) (Λ D : Finset Site) (s : D → Bool) :
    0 ≤ boxMarginalMinus β Λ D s := by
  unfold boxMarginalMinus minusBoxExpect boxExpect gibbsMean
  refine div_nonneg (Finset.sum_nonneg fun σ _ => mul_nonneg (weight_pos _ _ σ).le ?_)
    (partitionFn_pos _ _).le
  dsimp only; split_ifs <;> norm_num

private lemma boxMarginalMinus_flip (β : ℝ) (Λ D : Finset Site) (hD : D ⊆ Λ) (s : D → Bool) :
    boxMarginalMinus β Λ D (fun v => !s v) = boxMarginalPlus β Λ D s := by
  unfold boxMarginalMinus boxMarginalPlus minusBoxExpect plusBoxExpect boxExpect gibbsMean
  let J : Λ → Λ → ℝ := fun u v => coupling β u.1 v.1
  let g : Λ → ℝ := fun u => boundaryField β Λ (fun _ => 1) u.1
  have hg_neg : (fun u : Λ => boundaryField β Λ (fun _ => -1) u.1) = fun u => -g u := by
    funext u; exact boundaryField_neg_one β Λ u.1
  change (∑ σ : Λ → Bool, weight J (fun u => boundaryField β Λ (fun _ => -1) u.1) σ *
      (if ∀ v : D, extend Λ σ v.1 = !s v then 1 else 0)) /
    partitionFn J (fun u => boundaryField β Λ (fun _ => -1) u.1) =
    (∑ σ : Λ → Bool, weight J g σ * (if ∀ v : D, extend Λ σ v.1 = s v then 1 else 0)) /
    partitionFn J g
  let flip : (Λ → Bool) ≃ (Λ → Bool) :=
    { toFun := fun σ u => !σ u
      invFun := fun σ u => !σ u
      left_inv := fun σ => by funext u; simp
      right_inv := fun σ => by funext u; simp }
  have hZ_neg : partitionFn J (fun u => -g u) = partitionFn J g := by
    unfold partitionFn
    rw [← Equiv.sum_comp flip]
    exact Finset.sum_congr rfl fun σ _ => weight_flip J g σ
  rw [hg_neg, hZ_neg]
  congr 1
  rw [← Equiv.sum_comp flip]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hw : weight J (fun u => -g u) (flip σ) = weight J g σ := weight_flip J g σ
  rw [hw]
  congr 1
  have hiff : (∀ v : D, extend Λ (flip σ) v.1 = !s v) ↔ (∀ v : D, extend Λ σ v.1 = s v) := by
    constructor
    · intro h v
      have hv := h v
      have hmem : v.1 ∈ Λ := hD v.2
      simp only [extend, dif_pos hmem, flip, Equiv.coe_fn_mk] at hv ⊢
      simpa using congrArg (!·) hv
    · intro h v
      have hv := h v
      have hmem : v.1 ∈ Λ := hD v.2
      simp only [extend, dif_pos hmem, flip, Equiv.coe_fn_mk] at hv ⊢
      exact congrArg (!·) hv
  by_cases hc : ∀ v : D, extend Λ σ v.1 = s v
  · rw [if_pos (hiff.mpr hc), if_pos hc]
  · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc]

private lemma sum_boxMarginalPlus_mul (β : ℝ) (Λ D : Finset Site) (hD : D ⊆ Λ)
    (F : (D → Bool) → ℝ) :
    (∑ s : D → Bool, boxMarginalPlus β Λ D s * F s) =
      plusBoxExpect β Λ (fun σ => F (fun v : D => σ v.1)) := by
  unfold boxMarginalPlus plusBoxExpect boxExpect gibbsMean
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
  congr 1
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  let s₀ : D → Bool := fun v => extend Λ σ v.1
  rw [Finset.sum_eq_single s₀]
  · have hcond : ∀ v : D, extend Λ σ v.1 = s₀ v := fun _ => rfl
    rw [if_pos hcond, mul_one]
  · intro s _ hs
    have hnot : ¬ (∀ v : D, extend Λ σ v.1 = s v) := fun hall => hs (funext fun v => (hall v).symm)
    rw [if_neg hnot, mul_zero, zero_mul]
  · intro hmem; exact absurd (Finset.mem_univ s₀) hmem

/-- **version 3 Proposition B.6 Cauchy–Schwarz + Spin-Flip Inequality (`paper.tex:1114–1115`):**
For every finite box `Λ`, subset `D ⊆ Λ`, coupling `β`, and weight function `b : Site → ℝ`,
```
  ∑ s : D → Bool, √(p_+(s) * p_-(s)) ≤ plusBoxExpect β Λ (fun σ => exp (-(∑ v ∈ D, b v * σ_v))).
```
-/
theorem bhattacharyya_le_plusBoxExpect_exp (β : ℝ) (Λ D : Finset Site) (hD : D ⊆ Λ)
    (b : Site → ℝ) :
    (∑ s : D → Bool, √(boxMarginalPlus β Λ D s * boxMarginalMinus β Λ D s)) ≤
      plusBoxExpect β Λ (fun σ => Real.exp (-(∑ v ∈ D, b v * spin (σ v)))) := by
  let E : (D → Bool) → ℝ := fun s => Real.exp (-(∑ v : D, b v.1 * spin (s v)))
  let Einv : (D → Bool) → ℝ := fun s => Real.exp (∑ v : D, b v.1 * spin (s v))
  have hE_pos : ∀ s, 0 < E s := fun _ => Real.exp_pos _
  have hEinv_pos : ∀ s, 0 < Einv s := fun _ => Real.exp_pos _
  have hprod : ∀ s : D → Bool,
      √(boxMarginalPlus β Λ D s * boxMarginalMinus β Λ D s) =
        √(boxMarginalPlus β Λ D s * E s) * √(boxMarginalMinus β Λ D s * Einv s) := by
    intro s
    rw [← Real.sqrt_mul (mul_nonneg (boxMarginalPlus_nonneg β Λ D s) (hE_pos s).le)]
    congr 1
    have hEE : E s * Einv s = 1 := by
      dsimp [E, Einv]
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc boxMarginalPlus β Λ D s * boxMarginalMinus β Λ D s
        = (boxMarginalPlus β Λ D s * boxMarginalMinus β Λ D s) * (E s * Einv s) := by rw [hEE, mul_one]
      _ = boxMarginalPlus β Λ D s * E s * (boxMarginalMinus β Λ D s * Einv s) := by ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (D → Bool))
    (fun s => √(boxMarginalPlus β Λ D s * E s))
    (fun s => √(boxMarginalMinus β Λ D s * Einv s))
  have hsq1 : (∑ s : D → Bool, √(boxMarginalPlus β Λ D s * E s) ^ 2) =
      ∑ s : D → Bool, boxMarginalPlus β Λ D s * E s :=
    Finset.sum_congr rfl fun s _ =>
      Real.sq_sqrt (mul_nonneg (boxMarginalPlus_nonneg β Λ D s) (hE_pos s).le)
  have hsq2 : (∑ s : D → Bool, √(boxMarginalMinus β Λ D s * Einv s) ^ 2) =
      ∑ s : D → Bool, boxMarginalMinus β Λ D s * Einv s :=
    Finset.sum_congr rfl fun s _ =>
      Real.sq_sqrt (mul_nonneg (boxMarginalMinus_nonneg β Λ D s) (hEinv_pos s).le)
  have hsymm : (∑ s : D → Bool, boxMarginalMinus β Λ D s * Einv s) =
      ∑ s : D → Bool, boxMarginalPlus β Λ D s * E s := by
    let flipD : (D → Bool) ≃ (D → Bool) :=
      { toFun := fun s v => !s v
        invFun := fun s v => !s v
        left_inv := fun s => by funext v; simp
        right_inv := fun s => by funext v; simp }
    rw [← Equiv.sum_comp flipD]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [show flipD s = fun v => !s v from rfl, boxMarginalMinus_flip β Λ D hD s]
    congr 1
    dsimp [E, Einv]
    congr 1
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun v _ => by rw [spin_not]; ring
  rw [hsq1, hsq2, hsymm] at hcs
  have hsum_eq : (∑ s : D → Bool, boxMarginalPlus β Λ D s * E s) =
      plusBoxExpect β Λ (fun σ => Real.exp (-(∑ v ∈ D, b v * spin (σ v)))) := by
    rw [sum_boxMarginalPlus_mul β Λ D hD E]
    congr 1; funext σ
    dsimp [E]
    congr 2
    exact (Finset.sum_attach D (fun v => b v * spin (σ v)))
  rw [hsum_eq] at hcs
  have hRHS_nn : 0 ≤ plusBoxExpect β Λ (fun σ => Real.exp (-(∑ v ∈ D, b v * spin (σ v)))) := by
    unfold plusBoxExpect boxExpect gibbsMean
    exact div_nonneg
      (Finset.sum_nonneg fun σ _ => mul_nonneg (weight_pos _ _ σ).le (Real.exp_pos _).le)
      (partitionFn_pos _ _).le
  have hLHS_eq : (∑ s : D → Bool, √(boxMarginalPlus β Λ D s * boxMarginalMinus β Λ D s)) =
      ∑ s : D → Bool, √(boxMarginalPlus β Λ D s * E s) * √(boxMarginalMinus β Λ D s * Einv s) :=
    Finset.sum_congr rfl fun s _ => hprod s
  rw [hLHS_eq]
  have hsq : (∑ s : D → Bool, √(boxMarginalPlus β Λ D s * E s) *
      √(boxMarginalMinus β Λ D s * Einv s)) ^ 2 ≤
      plusBoxExpect β Λ (fun σ => Real.exp (-(∑ v ∈ D, b v * spin (σ v)))) ^ 2 := by
    simpa [pow_two] using hcs
  have hLHS_nn : 0 ≤ ∑ s : D → Bool, √(boxMarginalPlus β Λ D s * E s) *
      √(boxMarginalMinus β Λ D s * Einv s) :=
    Finset.sum_nonneg fun s _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  nlinarith [sq_nonneg ((∑ s : D → Bool, √(boxMarginalPlus β Λ D s * E s) *
      √(boxMarginalMinus β Λ D s * Einv s)) -
      plusBoxExpect β Λ (fun σ => Real.exp (-(∑ v ∈ D, b v * spin (σ v)))))]

end IsingOrderedGap.AppBFull
