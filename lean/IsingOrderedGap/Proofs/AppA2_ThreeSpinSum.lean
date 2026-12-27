-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Earlier material and modification notices are listed in NOTICE.
module

public import IsingOrderedGap.Proofs.AppA2_OrderPropA14

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators ENNReal

namespace IsingOrderedGap

namespace AppA2OrderPropA14

/-- Three-site average in the comparison of the two island fields in A.12.
The pointwise upper bound is the only input about the three-spin observable. -/
theorem island_triple_average (S₁ S₂ S₃ : Finset Site) (U₁ U₂ w_m₁ : Site → ℝ)
    (β' A ϱ C_tp : ℝ) (F : Site → Site → Site → ℝ)
    (hA_pos : 0 < A) (hC_tp : 1 ≤ C_tp)
    (hϱ_inv3_ge1 : (1 : ℝ) ≤ ϱ ^ (-(3 : ℝ)))
    (hU₁_nn : ∀ x, 0 ≤ U₁ x) (hU₂_nn : ∀ y, 0 ≤ U₂ y) (hwm₁_nn : ∀ z, 0 ≤ w_m₁ z)
    (hU₁_sum : ∑ x ∈ S₁, U₁ x = 1) (hU₂_sum : ∑ y ∈ S₂, U₂ y = 1)
    (hwm₁_sum : ∑ z ∈ S₃, w_m₁ z = 1)
    (hU₂_tp : ∀ x : Site, ∑ y ∈ S₂, U₂ y * truncPair β' x y ≤
      C_tp * 204801 * ϱ ^ (-(3 : ℝ)) * A)
    (hwm₁_tp : ∀ q : Site, ∑ z ∈ S₃, w_m₁ z * truncPair β' q z ≤
      C_tp * 204801 * ϱ ^ (-(3 : ℝ)) * A)
    (hpt_3 : ∀ x ∈ S₁, ∀ y ∈ S₂, ∀ z ∈ S₃,
        |F x y z| ≤ (2 * √A) * (2 * (truncPair β' x y + 4 * A) +
          (truncPair β' x z + 4 * A) + (truncPair β' y z + 4 * A))) :
    let C_3spin : ℝ := 4 * (6 * (C_tp * 204801 + 4) + (C_tp * 204801 + 4))
    |∑ x ∈ S₁, ∑ y ∈ S₂, ∑ z ∈ S₃, U₁ x * U₂ y * w_m₁ z * F x y z| ≤
      (C_3spin / 2) * ϱ ^ (-(3 : ℝ)) * √A * A := by
  intro C_3spin
  have hsum :
      |∑ x ∈ S₁, ∑ y ∈ S₂, ∑ z ∈ S₃, U₁ x * U₂ y * w_m₁ z * F x y z| ≤
      ∑ x ∈ S₁, ∑ y ∈ S₂, ∑ z ∈ S₃, U₁ x * U₂ y * w_m₁ z *
        ((2 * √A) * (2 * (truncPair β' x y + 4 * A) +
          (truncPair β' x z + 4 * A) + (truncPair β' y z + 4 * A))) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum fun x hx => ?_
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum fun y hy => ?_
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum fun z hz => ?_
    have hw := mul_nonneg (mul_nonneg (hU₁_nn x) (hU₂_nn y)) (hwm₁_nn z)
    rw [abs_mul, abs_of_nonneg hw]
    exact mul_le_mul_of_nonneg_left (hpt_3 x hx y hy z hz) hw
  refine hsum.trans ?_
  let B_tp : ℝ := (C_tp * 204801 + 4) * ϱ ^ (-(3 : ℝ)) * A
  have hinner_z : ∀ x ∈ S₁, ∀ y ∈ S₂,
      (∑ z ∈ S₃,
        U₁ x * U₂ y * w_m₁ z *
          ((2 * √A) * (2 * (truncPair β' x y + 4 * A) +
            (truncPair β' x z + 4 * A) + (truncPair β' y z + 4 * A)))) ≤
      U₁ x * U₂ y * (2 * √A) * (2 * (truncPair β' x y + 4 * A) + 2 * B_tp) := by
    intro x _ y _
    have hrew :
        (∑ z ∈ S₃,
          U₁ x * U₂ y * w_m₁ z *
            ((2 * √A) * (2 * (truncPair β' x y + 4 * A) +
              (truncPair β' x z + 4 * A) + (truncPair β' y z + 4 * A)))) =
        U₁ x * U₂ y * (2 * √A) *
          ((∑ z ∈ S₃, w_m₁ z) * (2 * (truncPair β' x y + 4 * A) + 8 * A) +
           (∑ z ∈ S₃, w_m₁ z * truncPair β' x z) +
           (∑ z ∈ S₃, w_m₁ z * truncPair β' y z)) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hrew, hwm₁_sum, one_mul]
    refine mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (mul_nonneg (hU₁_nn x) (hU₂_nn y)) (by positivity))
    have h4A : 4 * A ≤ 4 * ϱ ^ (-(3 : ℝ)) * A := by
      linarith only [mul_le_mul_of_nonneg_right hϱ_inv3_ge1 hA_pos.le]
    have hx_z := hwm₁_tp x
    have hy_z := hwm₁_tp y
    dsimp [B_tp]; linarith only [hx_z, hy_z, h4A]
  have hinner_y : ∀ x ∈ S₁,
      (∑ y ∈ S₂, U₁ x * U₂ y * (2 * √A) *
        (2 * (truncPair β' x y + 4 * A) + 2 * B_tp)) ≤
      U₁ x * (2 * √A) * (4 * B_tp) := by
    intro x _
    have hrew :
        (∑ y ∈ S₂, U₁ x * U₂ y * (2 * √A) *
          (2 * (truncPair β' x y + 4 * A) + 2 * B_tp)) =
        U₁ x * (2 * √A) *
          (2 * (∑ y ∈ S₂, U₂ y * truncPair β' x y) +
           (∑ y ∈ S₂, U₂ y) * (8 * A + 2 * B_tp)) := by
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hrew, hU₂_sum, one_mul]
    refine mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (hU₁_nn x) (by positivity))
    have h4A : 4 * A ≤ 4 * ϱ ^ (-(3 : ℝ)) * A := by
      linarith only [mul_le_mul_of_nonneg_right hϱ_inv3_ge1 hA_pos.le]
    have hx_y := hU₂_tp x
    dsimp [B_tp]; linarith only [hx_y, h4A]
  calc ∑ x ∈ S₁, ∑ y ∈ S₂, ∑ z ∈ S₃,
        U₁ x * U₂ y * w_m₁ z *
          ((2 * √A) * (2 * (truncPair β' x y + 4 * A) +
            (truncPair β' x z + 4 * A) + (truncPair β' y z + 4 * A)))
      ≤ ∑ x ∈ S₁, ∑ y ∈ S₂,
          U₁ x * U₂ y * (2 * √A) * (2 * (truncPair β' x y + 4 * A) + 2 * B_tp) :=
        Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => hinner_z x hx y hy
    _ ≤ ∑ x ∈ S₁, U₁ x * (2 * √A) * (4 * B_tp) :=
        Finset.sum_le_sum fun x hx => hinner_y x hx
    _ = (∑ x ∈ S₁, U₁ x) * ((2 * √A) * (4 * B_tp)) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = 8 * (C_tp * 204801 + 4) * ϱ ^ (-(3 : ℝ)) * √A * A := by
        rw [hU₁_sum, one_mul]; dsimp [B_tp]; ring
    _ ≤ (C_3spin / 2) * ϱ ^ (-(3 : ℝ)) * √A * A := by
        have hC_ge : 8 * (C_tp * 204801 + 4) ≤ C_3spin / 2 := by
          dsimp [C_3spin]; linarith only [hC_tp]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC_ge (by positivity))
            (Real.sqrt_nonneg A))
          hA_pos.le

/-- Apply the average estimate to the expanded Gibbs covariance. -/
theorem island_triple_covariance (Λ_box : Finset Site) (J : Λ_box → Λ_box → ℝ)
    (g_s : Λ_box → ℝ) (S₁ S₂ S₃ : Finset Site) (U₁ U₂ w_m₁ : Site → ℝ)
    (β' A ϱ C_tp : ℝ)
    (hA_pos : 0 < A) (hC_tp : 1 ≤ C_tp)
    (hϱ_inv3_ge1 : (1 : ℝ) ≤ ϱ ^ (-(3 : ℝ)))
    (hU₁_nn : ∀ x, 0 ≤ U₁ x) (hU₂_nn : ∀ y, 0 ≤ U₂ y) (hwm₁_nn : ∀ z, 0 ≤ w_m₁ z)
    (hU₁_sum : ∑ x ∈ S₁, U₁ x = 1) (hU₂_sum : ∑ y ∈ S₂, U₂ y = 1)
    (hwm₁_sum : ∑ z ∈ S₃, w_m₁ z = 1)
    (hU₂_tp : ∀ x : Site, ∑ y ∈ S₂, U₂ y * truncPair β' x y ≤
      C_tp * 204801 * ϱ ^ (-(3 : ℝ)) * A)
    (hwm₁_tp : ∀ q : Site, ∑ z ∈ S₃, w_m₁ z * truncPair β' q z ≤
      C_tp * 204801 * ϱ ^ (-(3 : ℝ)) * A)
    (hbilin_c :
        gibbsCov J g_s
          (fun ξ => ∑ x ∈ S₁, ∑ y ∈ S₂, U₁ x * U₂ y *
            (spin (extend Λ_box ξ x) * spin (extend Λ_box ξ y)))
          (linearSpin (fun u : Λ_box => w_m₁ u.1)) =
        ∑ x ∈ S₁, ∑ y ∈ S₂, ∑ z ∈ S₃,
          U₁ x * U₂ y * w_m₁ z *
            gibbsCov J g_s
              (fun ξ => spin (extend Λ_box ξ x) * spin (extend Λ_box ξ y))
              (fun ξ => spin (extend Λ_box ξ z)))
    (hpt_3 : ∀ x ∈ S₁, ∀ y ∈ S₂, ∀ z ∈ S₃,
        |gibbsCov J g_s
          (fun ξ => spin (extend Λ_box ξ x) * spin (extend Λ_box ξ y))
          (fun ξ => spin (extend Λ_box ξ z))| ≤
        (2 * √A) * (2 * (truncPair β' x y + 4 * A) +
          (truncPair β' x z + 4 * A) + (truncPair β' y z + 4 * A))) :
    let C_3spin : ℝ := 4 * (6 * (C_tp * 204801 + 4) + (C_tp * 204801 + 4))
    |gibbsCov J g_s
      (fun ξ => ∑ x ∈ S₁, ∑ y ∈ S₂, U₁ x * U₂ y *
        (spin (extend Λ_box ξ x) * spin (extend Λ_box ξ y)))
      (linearSpin (fun u : Λ_box => w_m₁ u.1))| ≤
    (C_3spin / 2) * ϱ ^ (-(3 : ℝ)) * √A * A := by
  intro C_3spin
  rw [hbilin_c]
  exact island_triple_average S₁ S₂ S₃ U₁ U₂ w_m₁ β' A ϱ C_tp
    (fun x y z => gibbsCov J g_s
      (fun ξ => spin (extend Λ_box ξ x) * spin (extend Λ_box ξ y))
      (fun ξ => spin (extend Λ_box ξ z)))
    hA_pos hC_tp hϱ_inv3_ge1 hU₁_nn hU₂_nn hwm₁_nn hU₁_sum hU₂_sum hwm₁_sum
    hU₂_tp hwm₁_tp hpt_3

end AppA2OrderPropA14

end IsingOrderedGap
