-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppB_TiltBox

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped BigOperators ENNReal

namespace IsingOrderedGap.AppBTiltPropB7

/-- Integrate the conditional spin comparison along the affine field from -1 to 1. -/
theorem integrated_shell {V : Type} [Fintype V] [DecidableEq V]
    (F : FiniteGraph V) (g h : V → ℝ) (S T : Finset V) (Z : (V → Bool) → ℝ) (a C : ℝ)
    (hstep : ∀ t : ℝ, -1 ≤ t → t ≤ 1 →
      let gt := fun v => g v + t * h v
      let D := fun U : Finset V => F.condMeanFieldOnConst gt U true (linearSpin h) -
        F.condMeanFieldOnConst gt U false (linearSpin h)
      D S ≤ a * D T + C * gibbsCov F.J gt (linearSpin h) Z) :
    let gt := fun (t : ℝ) v => g v + t * h v
    let p := fun (U : Finset V) (b : Bool) (t : ℝ) => gibbsMean F.J (gt t)
      (fun σ => if ∀ v ∈ U, σ v = b then (1 : ℝ) else 0)
    let L := fun U b => Real.log (p U b 1) - Real.log (p U b (-1))
    L S true - L S false ≤ a * (L T true - L T false) +
      C * (gibbsMean F.J (gt 1) Z - gibbsMean F.J (gt (-1)) Z) := by
  intro gt p L
  -- The log derivative is the pinned mean minus the unconditioned mean.
  have hlog (U : Finset V) (b : Bool) (t : ℝ) :
      HasDerivAt (fun x => Real.log (p U b x))
        (F.condMeanFieldOnConst (gt t) U b (linearSpin h) -
          gibbsMean F.J (gt t) (linearSpin h)) t := by
    let pin : (V → Bool) → ℝ := fun σ => if ∀ v ∈ U, σ v = b then 1 else 0
    have hp : 0 < gibbsMean F.J (gt t) pin :=
      div_pos (Finset.sum_pos'
        (fun σ _ => by
          dsimp only [pin]
          split_ifs <;> simp [(weight_pos F.J (gt t) σ).le])
        ⟨fun _ => b, Finset.mem_univ _, by simp [pin, weight_pos]⟩)
        (partitionFn_pos F.J (gt t))
    have hd : HasDerivAt (p U b) (gibbsCov F.J (gt t) pin (linearSpin h)) t :=
      hasDerivAt_gibbsMean_field F.J g h pin t
    refine (hd.log hp.ne').congr_deriv ?_
    change gibbsCov F.J (gt t) pin (linearSpin h) / gibbsMean F.J (gt t) pin = _
    rw [gibbsCov, sub_div, mul_div_cancel_left₀ _ hp.ne']
    congr 1
    unfold gibbsMean FiniteGraph.condMeanFieldOnConst
    rw [div_div_div_cancel_right₀ (partitionFn_pos F.J (gt t)).ne']
    simp only [pin, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero]
  let R := fun (U : Finset V) (t : ℝ) => Real.log (p U true t) - Real.log (p U false t)
  let D := fun (U : Finset V) (t : ℝ) => F.condMeanFieldOnConst (gt t) U true (linearSpin h) -
    F.condMeanFieldOnConst (gt t) U false (linearSpin h)
  have hR (U : Finset V) (t : ℝ) : HasDerivAt (R U) (D U t) t := by
    refine ((hlog U true t).sub (hlog U false t)).congr_deriv ?_
    dsimp only [D]
    ring
  have hZ (t : ℝ) : HasDerivAt (fun x => gibbsMean F.J (gt x) Z)
      (gibbsCov F.J (gt t) (linearSpin h) Z) t := by
    refine (hasDerivAt_gibbsMean_field F.J g h Z t).congr_deriv ?_
    simp only [gt, gibbsCov, mul_comm]
  -- Taking the difference first leaves the coefficients unrestricted.
  let f := fun t => a * R T t + C * gibbsMean F.J (gt t) Z - R S t
  have hf (t : ℝ) : HasDerivAt f
      (a * D T t + C * gibbsCov F.J (gt t) (linearSpin h) Z - D S t) t :=
    (((hR T t).const_mul a).add ((hZ t).const_mul C)).sub (hR S t)
  have hmono : MonotoneOn f (Set.Icc (-1) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc (-1) 1)
      (fun t _ => (hf t).continuousAt.continuousWithinAt)
      (fun t _ => (hf t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    have ht' : t ∈ Set.Icc (-1 : ℝ) 1 := interior_subset ht
    rw [(hf t).deriv]
    exact sub_nonneg.mpr (hstep t ht'.1 ht'.2)
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  have hend : f (-1) ≤ f 1 := hmono ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
  dsimp only [f, R] at hend
  dsimp only [L]
  linear_combination hend

/-- Bound the oscillation of the terminal mean by the change in the log ratio. -/
theorem terminal_osc_le {q C x y u v : ℝ} (hq : 0 < q) (h1 : q < 1) (hC : 0 ≤ C)
    (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (hv : 0 < v)
    (hxy : |Real.log x - Real.log y| ≤ 2 * C)
    (huv : |Real.log u - Real.log v| ≤ 2 * C)
    (hd : 0 ≤ (q*x - (1-q)*y)/(q*x + (1-q)*y) - (q*u - (1-q)*v)/(q*u + (1-q)*v)) :
    (q*x - (1-q)*y)/(q*x + (1-q)*y) - (q*u - (1-q)*v)/(q*u + (1-q)*v) ≤
    (1/2:ℝ) * (4*q*(1-q)) * Real.exp (6*C) * ((Real.log x - Real.log y) - (Real.log u - Real.log v)) := by
  let a := Real.log x - Real.log y
  let b := Real.log u - Real.log v
  let Z (t : ℝ) := q * Real.exp t + (1 - q)
  have hq' : 0 < 1 - q := sub_pos.mpr h1
  have hZ (t : ℝ) : 0 < Z t := by unfold Z; positivity
  have hZZ := mul_pos (hZ a) (hZ b)
  have hk : 0 < 2 * q * (1 - q) := by positivity
  -- Divide out the second weight in each mean before subtracting.
  have hnorm (w z : ℝ) (hw : 0 < w) (hz : 0 < z) :
      (q*w - (1-q)*z)/(q*w + (1-q)*z) =
        (q * Real.exp (Real.log w - Real.log z) - (1 - q)) / Z (Real.log w - Real.log z) := by
    unfold Z
    rw [Real.exp_sub, Real.exp_log hw, Real.exp_log hz,
      ← mul_div_mul_right (q * (w / z) - (1 - q)) (q * (w / z) + (1 - q)) hz.ne',
      sub_mul (q * (w / z)), add_mul, mul_assoc q, div_mul_cancel₀ _ hz.ne']
  have hdiff :
      (q*x - (1-q)*y)/(q*x + (1-q)*y) - (q*u - (1-q)*v)/(q*u + (1-q)*v) =
        2 * q * (1 - q) * (Real.exp a - Real.exp b) / (Z a * Z b) := by
    rw [hnorm x y hx hy, hnorm u v hu hv, div_sub_div _ _ (hZ a).ne' (hZ b).ne']
    congr 1
    dsimp [Z, a, b]
    ring
  rw [hdiff] at hd ⊢
  have hab : b ≤ a := by
    by_contra! hlt
    exact (not_lt_of_ge hd) (div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg hk (sub_neg.mpr (Real.exp_lt_exp.mpr hlt))) hZZ)
  have hexp : Real.exp a - Real.exp b ≤ Real.exp (2 * C) * (a - b) := by
    calc
      _ = Real.exp a * (1 - Real.exp (b - a)) := by
        rw [mul_sub, mul_one, ← Real.exp_add, show a + (b - a) = b by ring]
      _ ≤ Real.exp a * (a - b) := mul_le_mul_of_nonneg_left
        (by linarith only [Real.add_one_le_exp (b - a)]) (Real.exp_pos _).le
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (abs_le.mp hxy).2)
        (sub_nonneg.mpr hab)
  -- Each denominator is a convex combination of exp t and 1.
  have hlow (t : ℝ) (ht : |t| ≤ 2 * C) : Real.exp (-(2 * C)) ≤ Z t := by
    have hone : Real.exp (-(2 * C)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hC])
    calc
      _ = q * Real.exp (-(2 * C)) + (1 - q) * Real.exp (-(2 * C)) := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (abs_le.mp ht).1) hq.le)
        (mul_le_of_le_one_right hq'.le hone)
  have hden := mul_le_mul (hlow a hxy) (hlow b huv) (Real.exp_pos _).le (hZ a).le
  apply (div_le_iff₀ hZZ).mpr
  calc
    _ ≤ 2 * q * (1 - q) * (Real.exp (2 * C) * (a - b)) :=
      mul_le_mul_of_nonneg_left hexp hk.le
    _ = (1/2:ℝ) * (4*q*(1-q)) * Real.exp (6*C) * (a - b) *
        (Real.exp (-(2 * C)) * Real.exp (-(2 * C))) := by
      have he : Real.exp (6*C) * (Real.exp (-(2 * C)) * Real.exp (-(2 * C))) =
          Real.exp (2 * C) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      rw [← he]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hden
      (mul_nonneg (by positivity) (sub_nonneg.mpr hab))

/-- Log change of the ratio between the two pin probabilities, scaled to
bound the oscillation of the conditional mean at the auxiliary terminal.
The scale factor is independent of the pinned set. -/
noncomputable def terminalDefect {V : Type*} [Fintype V] [DecidableEq V]
    (F : FiniteGraph V) (g : V → ℝ) (s : V) (K : ℝ) (S : Finset V) : ℝ :=
  let p := fun b c : Bool => F.condMeanFieldOnConst g {s} c
    (fun σ => if ∀ v ∈ S, σ v = b then (1 : ℝ) else 0)
  let L := fun b : Bool => Real.log (p b true) - Real.log (p b false)
  let q := gibbsMean F.J g (fun σ => if σ s = true then 1 else 0)
  (1 / 2 : ℝ) * (4 * q * (1 - q)) * Real.exp (6 * K) * (L true - L false)

end IsingOrderedGap.AppBTiltPropB7
