-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Earlier material and modification notices are listed in NOTICE.
module

public import IsingOrderedGap.Proofs.AppA_Identities
import all IsingOrderedGap.Proofs.AppA_Identities

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators ENNReal

namespace IsingOrderedGap.AppAFull

/-! #### 4.1 Unconditional Finite-Graph Jensen, `bandLoss` Quadratic Form, and Two-Copy Identities -/

/-- Finite-sum exponential Jensen inequality: for `w ≥ 0` with `∑ i, w i = 1`,
`Real.exp (∑ i, w i * f i) ≤ ∑ i, w i * Real.exp (f i)`. -/
theorem jensen_exp_finset {α : Type*} [Fintype α]
    (w f : α → ℝ) (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) :
    Real.exp (∑ i, w i * f i) ≤ ∑ i, w i * Real.exp (f i) := by
  let μ : ℝ := ∑ i, w i * f i
  have hpt : ∀ i : α, w i * (Real.exp μ * (1 + (f i - μ))) ≤ w i * Real.exp (f i) := by
    intro i
    refine mul_le_mul_of_nonneg_left ?_ (hw_nn i)
    have h1 : 1 + (f i - μ) ≤ Real.exp (f i - μ) := by
      have := Real.add_one_le_exp (f i - μ)
      linarith
    calc Real.exp μ * (1 + (f i - μ))
        ≤ Real.exp μ * Real.exp (f i - μ) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos μ).le
      _ = Real.exp (f i) := by rw [← Real.exp_add]; congr 1; ring
  calc Real.exp μ
      = Real.exp μ * ((∑ i, w i) * (1 - μ) + ∑ i, w i * f i) := by
        rw [hw_sum]; dsimp [μ]; ring
    _ = ∑ i, w i * (Real.exp μ * (1 + (f i - μ))) := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ ∑ i, w i * Real.exp (f i) := Finset.sum_le_sum fun i _ => hpt i

/-- Zero-extended two-copy sum variable `X^s_D = (1/2) (X_D + X'_D)` on `F - D` (zero on `D`). -/
noncomputable def pqPDeleted {V : Type*} [DecidableEq V]
    (D : Finset V) (σ τ : V → Bool) (u : V) : ℝ :=
  if u ∈ D then 0 else pqP σ τ u

/-- LowTemp (A.5) in the notation of the two-copy estimates below. -/
private theorem component_two_copy {V : Type*} [Fintype V] [DecidableEq V]
    (F : FiniteGraph V) (rc : RandomCurrentModel F)
    (i j : V) (f : (V → ℝ) → ℝ) (hnn : ∀ s, 0 ≤ f s) (hev : ∀ s, f (-s) = f s) :
    2 * twoCopyMean F.J (fun _ => 0) (fun p =>
        pqQ p.1 p.2 i * pqQ p.1 p.2 j * f (pqP p.1 p.2)) =
      ∑ D : Finset V, rc.compWeight i j D *
        twoCopyMean (F.deleteVertices D).J (fun _ => 0) (fun p => f (pqPDeleted D p.1 p.2)) :=
  rc.switching_two_copy i j f hnn hev

/-- Exact two-copy expectation identity on `F - D`:
`E_{(F - D) ⊗ (F - D)}[2 * X^s_D(u) * X^s_D(w)] = F.pairDeleted D u w` for ALL `u, w : V`
(including diagonal `u = w ∈ D`). -/
theorem twoCopyMean_deleted_quad_eq {V : Type*} [Fintype V] [DecidableEq V]
    (F : FiniteGraph V) (D : Finset V) (u w : V) :
    twoCopyMean (F.deleteVertices D).J (fun _ => 0)
      (fun p => 2 * pqPDeleted D p.1 p.2 u * pqPDeleted D p.1 p.2 w) =
    F.pairDeleted D u w := by
  unfold FiniteGraph.pairDeleted pqPDeleted
  by_cases hD : u ∈ D ∨ w ∈ D
  · simp only [hD, ↓reduceIte]
    unfold twoCopyMean
    refine div_eq_zero_iff.mpr (Or.inl (Finset.sum_eq_zero fun p _ => ?_))
    rcases hD with hu | hw
    · simp [hu]
    · simp [hw]
  · simp only [hD, ↓reduceIte]
    have hu : u ∉ D := fun h => hD (Or.inl h)
    have hw : w ∉ D := fun h => hD (Or.inr h)
    simp only [hu, hw, ↓reduceIte]
    let J' := F.deleteVertices D
    change twoCopyMean J'.J (fun _ => 0) (fun p => 2 * pqP p.1 p.2 u * pqP p.1 p.2 w) = J'.pair u w
    have hZ1 : partitionFn J'.J (fun _ => 0) ≠ 0 := (partitionFn_pos J'.J (fun _ => 0)).ne'
    have hmu0 : ∑ σ : V → Bool, weight J'.J (fun _ => 0) σ * spin (σ u) = 0 := by
      have h0 := spinMean_zero_field J'.J u
      unfold spinMean gibbsMean at h0
      exact (div_eq_zero_iff.mp h0).resolve_right hZ1
    unfold twoCopyMean
    rw [Fintype.sum_prod_type]
    have hpt : ∀ σ τ : V → Bool,
        weight J'.J (fun _ => 0) σ * weight J'.J (fun _ => 0) τ * (2 * pqP σ τ u * pqP σ τ w) =
        (1 / 2 : ℝ) *
          ((weight J'.J (fun _ => 0) σ * (spin (σ u) * spin (σ w))) * weight J'.J (fun _ => 0) τ +
           weight J'.J (fun _ => 0) σ * (weight J'.J (fun _ => 0) τ * (spin (τ u) * spin (τ w))) +
           (weight J'.J (fun _ => 0) σ * spin (σ u)) * (weight J'.J (fun _ => 0) τ * spin (τ w)) +
           (weight J'.J (fun _ => 0) σ * spin (σ w)) * (weight J'.J (fun _ => 0) τ * spin (τ u))) := by
      intro σ τ; dsimp [pqP]; ring
    simp_rw [hpt, ← Finset.mul_sum, Finset.sum_add_distrib]
    have hfac : ∀ (A B : (V → Bool) → ℝ),
        ∑ σ : V → Bool, ∑ τ : V → Bool, A σ * B τ =
        (∑ σ : V → Bool, A σ) * (∑ τ : V → Bool, B τ) := fun A B => by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
    simp_rw [hfac, hmu0, zero_mul, mul_zero, add_zero]
    have hZ_sum : ∑ σ : V → Bool, weight J'.J (fun _ => 0) σ = partitionFn J'.J (fun _ => 0) := rfl
    unfold FiniteGraph.pair FiniteGraph.expect gibbsMean
    rw [hZ_sum]
    field_simp [hZ1]
    ring

/-- Explicit symmetric nonnegative band-loss matrix `B_{u, w}` such that
`∑_{m ∈ I_bands} (K_m(J) - 1) = ∑_{u, w} B_{u, w} * (F.pair u w - J.pair u w)`. -/
noncomputable def bandLossMat {V : Type*} [Fintype V] [DecidableEq V]
    (ι : Site → Option V) (z : Site) (ν₀ : ℝ) (I_bands : Finset ℕ) : V → V → ℝ :=
  fun u w =>
    ∑ m ∈ I_bands, ∑ j ∈ Finset.range (Nat.log 2 m + 1),
      let s : ℕ := 2 ^ j
      (((s : ℝ) / (m : ℝ)) ^ (3 + ν₀) / criticalA m) *
        ∑ x ∈ bandGridCorners z m s,
          let B := bandCell x s
          let α : V → ℝ := fun v =>
            ∑ y ∈ B, if ι y = some v then uniformWeight B y else 0
          α u * α w

theorem bandLossMat_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (ι : Site → Option V) (z : Site) (ν₀ : ℝ) (I_bands : Finset ℕ)
    (hA_pos : ∀ m ∈ I_bands, 0 < criticalA m) (u w : V) :
    0 ≤ bandLossMat ι z ν₀ I_bands u w := by
  unfold bandLossMat
  refine Finset.sum_nonneg fun m hm => Finset.sum_nonneg fun j _ => ?_
  have hAm := hA_pos m hm
  refine mul_nonneg (div_nonneg (Real.rpow_nonneg (by positivity) _) hAm.le)
    (Finset.sum_nonneg fun x _ => ?_)
  have hα_nn : ∀ v : V, 0 ≤ ∑ y ∈ bandCell x (2 ^ j),
      if ι y = some v then uniformWeight (bandCell x (2 ^ j)) y else 0 :=
    fun v => Finset.sum_nonneg fun y _ => by
      unfold uniformWeight; split_ifs <;> positivity
  exact mul_nonneg (hα_nn u) (hα_nn w)

/-- **Unconditional Jensen lower bound on `F - D` (used in Lemmas A.5 and A.6):**
For `v > 0` and `B_mat = bandLossMat ι z ν₀ I_bands`,
`Real.exp (v * ∑_{m ∈ I_bands} (bandLoss F (F.deleteVertices D) ι z m ν₀ - 1)) ≤`
`twoCopyMean (F.deleteVertices D).J 0 (fun p => Real.exp (v * ∑_{u, w} B_mat u w * (F.pair u w - 2 * pqPDeleted D p.1 p.2 u * pqPDeleted D p.1 p.2 w)))`. -/
theorem exp_bandLoss_le_twoCopyMean_deleted {V : Type*} [Fintype V] [DecidableEq V]
    (F : FiniteGraph V) (D : Finset V) (ι : Site → Option V) (z : Site) (ν₀ v : ℝ)
    (I_bands : Finset ℕ) (hv : 0 ≤ v) (hA_pos : ∀ m ∈ I_bands, 0 < criticalA m) :
    let B_mat := bandLossMat ι z ν₀ I_bands
    Real.exp (v * ∑ m ∈ I_bands, (bandLoss F (F.deleteVertices D) ι z m ν₀ - 1)) ≤
      twoCopyMean (F.deleteVertices D).J (fun _ => 0)
        (fun p => Real.exp (v * ∑ u : V, ∑ w : V,
          B_mat u w * (F.pair u w - 2 * pqPDeleted D p.1 p.2 u * pqPDeleted D p.1 p.2 w))) := by
  intro B_mat
  let J' := F.deleteVertices D
  -- 1. `∑_{m ∈ I_bands} (bandLoss F J' - 1) = ∑_{u, w} B_mat u w * (F.pair u w - J'.pair u w)`
  have hloss_eq :
      ∑ m ∈ I_bands, (bandLoss F J' ι z m ν₀ - 1) =
      ∑ u : V, ∑ w : V, B_mat u w * (F.pair u w - J'.pair u w) := by
    have hone_m : ∀ m : ℕ,
        bandLoss F J' ι z m ν₀ - 1 =
        ∑ u : V, ∑ w : V,
          (∑ j ∈ Finset.range (Nat.log 2 m + 1),
            (((2 ^ j : ℕ) : ℝ) / (m : ℝ)) ^ (3 + ν₀) / criticalA m *
              ∑ x ∈ bandGridCorners z m (2 ^ j),
                (∑ y ∈ bandCell x (2 ^ j), if ι y = some u then uniformWeight (bandCell x (2 ^ j)) y else 0) *
                (∑ y ∈ bandCell x (2 ^ j), if ι y = some w then uniformWeight (bandCell x (2 ^ j)) y else 0)) *
          (F.pair u w - J'.pair u w) := by
      intro m
      unfold bandLoss FiniteGraph.pairMeasure
      rw [add_sub_cancel_left]
      have hj_step : ∀ j : ℕ,
          (((2 ^ j : ℕ) : ℝ) / (m : ℝ)) ^ (3 + ν₀) *
            (∑ x ∈ bandGridCorners z m (2 ^ j),
              ((∑ u : V, ∑ w : V,
                  (∑ y ∈ bandCell x (2 ^ j), if ι y = some u then uniformWeight (bandCell x (2 ^ j)) y else 0) *
                  (∑ y ∈ bandCell x (2 ^ j), if ι y = some w then uniformWeight (bandCell x (2 ^ j)) y else 0) *
                  F.pair u w) -
               (∑ u : V, ∑ w : V,
                  (∑ y ∈ bandCell x (2 ^ j), if ι y = some u then uniformWeight (bandCell x (2 ^ j)) y else 0) *
                  (∑ y ∈ bandCell x (2 ^ j), if ι y = some w then uniformWeight (bandCell x (2 ^ j)) y else 0) *
                  J'.pair u w)) / criticalA m) =
          ∑ u : V, ∑ w : V,
            ((((2 ^ j : ℕ) : ℝ) / (m : ℝ)) ^ (3 + ν₀) / criticalA m *
              ∑ x ∈ bandGridCorners z m (2 ^ j),
                (∑ y ∈ bandCell x (2 ^ j), if ι y = some u then uniformWeight (bandCell x (2 ^ j)) y else 0) *
                (∑ y ∈ bandCell x (2 ^ j), if ι y = some w then uniformWeight (bandCell x (2 ^ j)) y else 0)) *
            (F.pair u w - J'.pair u w) := by
        intro j
        have hx_step : ∀ x : Site,
            (((2 ^ j : ℕ) : ℝ) / (m : ℝ)) ^ (3 + ν₀) *
              (((∑ u : V, ∑ w : V,
                  (∑ y ∈ bandCell x (2 ^ j), if ι y = some u then uniformWeight (bandCell x (2 ^ j)) y else 0) *
                  (∑ y ∈ bandCell x (2 ^ j), if ι y = some w then uniformWeight (bandCell x (2 ^ j)) y else 0) *
                  F.pair u w) -
                (∑ u : V, ∑ w : V,
                  (∑ y ∈ bandCell x (2 ^ j), if ι y = some u then uniformWeight (bandCell x (2 ^ j)) y else 0) *
                  (∑ y ∈ bandCell x (2 ^ j), if ι y = some w then uniformWeight (bandCell x (2 ^ j)) y else 0) *
                  J'.pair u w)) / criticalA m) =
            ∑ u : V, ∑ w : V,
              (((2 ^ j : ℕ) : ℝ) / (m : ℝ)) ^ (3 + ν₀) / criticalA m *
                ((∑ y ∈ bandCell x (2 ^ j), if ι y = some u then uniformWeight (bandCell x (2 ^ j)) y else 0) *
                 (∑ y ∈ bandCell x (2 ^ j), if ι y = some w then uniformWeight (bandCell x (2 ^ j)) y else 0)) *
                (F.pair u w - J'.pair u w) := by
          intro x
          rw [← Finset.sum_sub_distrib, Finset.sum_div, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.sum_sub_distrib, Finset.sum_div, Finset.mul_sum]
          exact Finset.sum_congr rfl fun w _ => by ring
        rw [Finset.mul_sum]
        simp_rw [hx_step]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => ?_
        simp_rw [Finset.mul_sum, Finset.sum_mul]
      simp_rw [hj_step]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      exact (Finset.sum_mul _ _ _).symm
    dsimp [B_mat, bandLossMat]
    simp_rw [hone_m]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    exact (Finset.sum_mul _ _ _).symm
  -- 2. Since `F.pairDeleted D u w ≤ J'.pair u w` (by Griffiths I `0 ≤ J'.pair u w`),
  --    `F.pair u w - J'.pair u w ≤ F.pair u w - F.pairDeleted D u w`.
  have hdel_le_pair : ∀ u w : V, F.pairDeleted D u w ≤ J'.pair u w := by
    intro u w
    unfold FiniteGraph.pairDeleted
    by_cases hD : u ∈ D ∨ w ∈ D
    · simp only [hD, ↓reduceIte]
      have hsp : (spinProd (Pi.single u 1 + Pi.single w 1) : (V → Bool) → ℝ) =
          (fun σ => spin (σ u) * spin (σ w)) := by
        funext σ; rw [spinProd_add, spinProd_single, spinProd_single]
      unfold FiniteGraph.pair FiniteGraph.expect
      rw [← hsp]
      exact gibbsMean_spinProd_nonneg J'.J J'.nonneg (fun _ => 0) (fun _ => le_rfl) _
    · simp [hD, J']
  have hloss_le :
      ∑ m ∈ I_bands, (bandLoss F J' ι z m ν₀ - 1) ≤
      ∑ u : V, ∑ w : V, B_mat u w * (F.pair u w - F.pairDeleted D u w) := by
    rw [hloss_eq]
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun w _ => ?_
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (hdel_le_pair u w) _)
      (bandLossMat_nonneg ι z ν₀ I_bands hA_pos u w)
  -- 3. Express RHS via `twoCopyMean_deleted_quad_eq` and apply `jensen_exp_finset`
  let Z' := partitionFn J'.J (fun _ => 0)
  have hZ'_pos : 0 < Z' * Z' := mul_pos (partitionFn_pos J'.J (fun _ => 0))
    (partitionFn_pos J'.J (fun _ => 0))
  let w_prob : (V → Bool) × (V → Bool) → ℝ :=
    fun p => (weight J'.J (fun _ => 0) p.1 * weight J'.J (fun _ => 0) p.2) / (Z' * Z')
  have hw_nn : ∀ p, 0 ≤ w_prob p := fun p =>
    div_nonneg (mul_nonneg (weight_pos _ _ p.1).le (weight_pos _ _ p.2).le) hZ'_pos.le
  have hw_sum : ∑ p : (V → Bool) × (V → Bool), w_prob p = 1 := by
    dsimp [w_prob]
    rw [← Finset.sum_div, Fintype.sum_prod_type]
    have hfac : (∑ σ : V → Bool, ∑ τ : V → Bool,
        weight J'.J (fun _ => 0) σ * weight J'.J (fun _ => 0) τ) = Z' * Z' := by
      dsimp [Z', partitionFn]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
    rw [hfac, div_self hZ'_pos.ne']
  let arg_fn : (V → Bool) × (V → Bool) → ℝ :=
    fun p => v * ∑ u : V, ∑ w : V,
      B_mat u w * (F.pair u w - 2 * pqPDeleted D p.1 p.2 u * pqPDeleted D p.1 p.2 w)
  have hmean_arg :
      ∑ p : (V → Bool) × (V → Bool), w_prob p * arg_fn p =
      v * ∑ u : V, ∑ w : V, B_mat u w * (F.pair u w - F.pairDeleted D u w) := by
    have h1 : ∀ u w : V,
        ∑ p : (V → Bool) × (V → Bool),
          w_prob p * (F.pair u w - 2 * pqPDeleted D p.1 p.2 u * pqPDeleted D p.1 p.2 w) =
        F.pair u w - F.pairDeleted D u w := by
      intro u w
      have hquad := twoCopyMean_deleted_quad_eq F D u w
      unfold twoCopyMean at hquad
      dsimp [J'] at *
      have hsub :
          (∑ p : (V → Bool) × (V → Bool),
            w_prob p * (F.pair u w - 2 * pqPDeleted D p.1 p.2 u * pqPDeleted D p.1 p.2 w)) =
          (∑ p : (V → Bool) × (V → Bool), w_prob p) * F.pair u w -
            (∑ p : (V → Bool) × (V → Bool), weight (F.deleteVertices D).J (fun _ => 0) p.1 *
              weight (F.deleteVertices D).J (fun _ => 0) p.2 *
              (2 * pqPDeleted D p.1 p.2 u * pqPDeleted D p.1 p.2 w)) / (Z' * Z') := by
        simp_rw [mul_sub]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
        congr 1
        dsimp [w_prob, Z', J']
        simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
      rw [hsub, hw_sum, one_mul]
      dsimp [Z', J']
      rw [hquad]
    dsimp [arg_fn]
    simp_rw [← mul_assoc, mul_comm _ v, mul_assoc]
    rw [← Finset.mul_sum]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← h1 u w, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring
  calc Real.exp (v * ∑ m ∈ I_bands, (bandLoss F J' ι z m ν₀ - 1))
      ≤ Real.exp (v * ∑ u : V, ∑ w : V, B_mat u w * (F.pair u w - F.pairDeleted D u w)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hloss_le hv)
    _ = Real.exp (∑ p, w_prob p * arg_fn p) := by rw [← hmean_arg]
    _ ≤ ∑ p, w_prob p * Real.exp (arg_fn p) := jensen_exp_finset w_prob arg_fn hw_nn hw_sum
    _ = twoCopyMean J'.J (fun _ => 0) (fun p => Real.exp (arg_fn p)) := by
        unfold twoCopyMean
        dsimp [w_prob, Z']
        simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]

/-- **Exact Two-Copy `p * (1 - p)` Sign-Mismatch Identity (Lemma A.6 `join:pairtail`):**
On any zero-field finite ferromagnetic graph `F : FiniteGraph V` and any `s, g : V`, with
`p := signMatchProb F s g`,
`twoCopyMean F.J 0 (fun q => |pqQ q.1 q.2 s| * (if pqP q.1 q.2 g ≠ 0 then 1 else 0)) = p * (1 - p)`. -/
theorem twoCopy_abs_pqQ_same_g_eq_p_one_sub_p {V : Type*} [Fintype V] [DecidableEq V]
    (F : FiniteGraph V) (s g : V) :
    let p := signMatchProb F s g
    twoCopyMean F.J (fun _ => 0)
      (fun q => |pqQ q.1 q.2 s| * (if pqP q.1 q.2 g ≠ 0 then 1 else 0)) =
    p * (1 - p) := by
  intro p
  let Z := partitionFn F.J (fun _ => 0)
  have hZ : Z ≠ 0 := (partitionFn_pos F.J (fun _ => 0)).ne'
  let W (bs bg : Bool) : ℝ :=
    ∑ σ : V → Bool, if σ s = bs ∧ σ g = bg then weight F.J (fun _ => 0) σ else 0
  have hflip_inv : Function.Involutive (fun (σ : V → Bool) v => !σ v) := fun σ => by
    funext v; simp
  have hW_flip : ∀ bs bg : Bool, W (!bs) (!bg) = W bs bg := by
    intro bs bg
    dsimp [W]
    rw [← Equiv.sum_comp hflip_inv.toPerm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hw : weight F.J (fun _ => 0) (fun v => !σ v) = weight F.J (fun _ => 0) σ := by
      simpa using weight_flip F.J (fun _ => (0 : ℝ)) σ
    change (if (!σ s) = (!bs) ∧ (!σ g) = (!bg) then
      weight F.J (fun _ => 0) (fun v => !σ v) else 0) = _
    rw [hw]
    cases σ s <;> cases bs <;> cases σ g <;> cases bg <;> simp
  have hW_ff : W false false = W true true := hW_flip true true
  have hW_ft : W false true = W true false := hW_flip true false
  have hW_tot : W true true + W false false + W true false + W false true = Z := by
    dsimp [W, Z, partitionFn]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    cases σ s <;> cases σ g <;> simp
  have hp_eq : p = 2 * W true true / Z := by
    have hnum :
        (∑ σ : V → Bool, weight F.J (fun _ => 0) σ * (if (σ s == σ g) = true then 1 else 0)) =
        W true true + W false false := by
      dsimp [W]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      cases σ s <;> cases σ g <;> simp
    dsimp [p, signMatchProb, FiniteGraph.expect, gibbsMean, Z]
    rw [hnum, hW_ff, ← two_mul]
  have h1p_eq : 1 - p = 2 * W true false / Z := by
    rw [hp_eq]
    field_simp [hZ]
    linarith [hW_tot, hW_ff, hW_ft]
  unfold twoCopyMean
  rw [Fintype.sum_prod_type]
  have hterm : ∀ σ τ : V → Bool,
      weight F.J (fun _ => 0) σ * weight F.J (fun _ => 0) τ *
        (|pqQ σ τ s| * (if pqP σ τ g ≠ 0 then 1 else 0)) =
      (if σ s = true ∧ σ g = true then weight F.J (fun _ => 0) σ else 0) *
        (if τ s = false ∧ τ g = true then weight F.J (fun _ => 0) τ else 0) +
      (if σ s = false ∧ σ g = true then weight F.J (fun _ => 0) σ else 0) *
        (if τ s = true ∧ τ g = true then weight F.J (fun _ => 0) τ else 0) +
      (if σ s = false ∧ σ g = false then weight F.J (fun _ => 0) σ else 0) *
        (if τ s = true ∧ τ g = false then weight F.J (fun _ => 0) τ else 0) +
      (if σ s = true ∧ σ g = false then weight F.J (fun _ => 0) σ else 0) *
        (if τ s = false ∧ τ g = false then weight F.J (fun _ => 0) τ else 0) := by
    intro σ τ
    dsimp only [pqQ, pqP]
    have hσs : σ s = false ∨ σ s = true := by cases σ s <;> simp
    have hσg : σ g = false ∨ σ g = true := by cases σ g <;> simp
    have hτs : τ s = false ∨ τ s = true := by cases τ s <;> simp
    have hτg : τ g = false ∨ τ g = true := by cases τ g <;> simp
    rcases hσs with hσs | hσs <;> rcases hσg with hσg | hσg <;>
      rcases hτs with hτs | hτs <;> rcases hτg with hτg | hτg <;>
      simp only [hσs, hσg, hτs, hτg] <;> norm_num [spin]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hfac : ∀ (A B : (V → Bool) → ℝ),
      ∑ σ : V → Bool, ∑ τ : V → Bool, A σ * B τ =
      (∑ σ : V → Bool, A σ) * (∑ τ : V → Bool, B τ) := fun A B => by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
  simp_rw [hfac]
  change (W true true * W false true + W false true * W true true +
      W false false * W true false + W true false * W false false) / (Z * Z) = p * (1 - p)
  rw [hW_ff, hW_ft, h1p_eq, hp_eq]
  field_simp [hZ]
  ring

/-! #### 4.2 Lemma A.3 Shift Bound (`join:shift`, eq. `(A.3)`) -/

private lemma rpow_neg_step_le_diff {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) ^ (α - 1) ≤ ((k : ℝ) ^ α - ((k - 1 : ℕ) : ℝ) ^ α) / α := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_sub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
  rw [hk_sub]
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp only [Nat.cast_one, sub_self, Real.zero_rpow hα0.ne', sub_zero, Real.one_rpow]
    rw [one_le_div hα0]
    exact hα1
  · have hlo_pos : 0 < (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      linarith
    have hcont : ContinuousOn (fun t : ℝ => t ^ α) (Icc ((k : ℝ) - 1) (k : ℝ)) :=
      (continuousOn_id.rpow_const fun t ht => Or.inl (lt_of_lt_of_le hlo_pos ht.1).ne')
    have hderiv : ∀ t ∈ Ioo ((k : ℝ) - 1) (k : ℝ),
        HasDerivAt (fun t : ℝ => t ^ α) (α * t ^ (α - 1)) t :=
      fun t ht => by
        simpa using (hasDerivAt_id t).rpow_const (Or.inl (lt_trans hlo_pos ht.1).ne')
    obtain ⟨c, hc, hEq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ α)
      (fun t => α * t ^ (α - 1)) (by linarith) hcont hderiv
    have hlen : (k : ℝ) - ((k : ℝ) - 1) = 1 := by ring
    rw [hlen, div_one] at hEq
    have hc_pos : 0 < c := lt_trans hlo_pos hc.1
    have hanti : (k : ℝ) ^ (α - 1) ≤ c ^ (α - 1) :=
      Real.rpow_le_rpow_of_nonpos hc_pos hc.2.le (by linarith)
    rw [le_div_iff₀' hα0, ← hEq]
    exact mul_le_mul_of_nonneg_left hanti hα0.le

/-- Bochner integral against `couplingLaw J_c W_set g_c` equals `gibbsMean` on `W_set`. -/
theorem integral_couplingLaw_eq_gibbsMean
    (J_c : Site → Site → ℝ) (W_set : Finset Site) (g_c : Site → ℝ)
    (obs : (Site → Bool) → ℝ) (hobs_cont : Continuous obs)
    {M_bnd : ℝ} (hobs_bnd : ∀ τ : Site → Bool, |obs τ| ≤ M_bnd) :
    ∫ τ, obs τ ∂(couplingLaw J_c W_set g_c : Measure (Site → Bool)) =
      gibbsMean (fun u1 u2 : W_set => J_c u1.1 u2.1) (fun u1 : W_set => g_c u1.1)
        (fun σ => obs (extend W_set σ)) := by
  change ∫ τ, obs τ ∂(∑ σ : W_set → Bool,
      ENNReal.ofReal (weight (fun u v : W_set => J_c u v) (fun u : W_set => g_c u) σ
        / partitionFn (fun u v : W_set => J_c u v) (fun u : W_set => g_c u)) •
      Measure.dirac (extend W_set σ)) =
    (∑ σ : W_set → Bool, weight (fun u1 u2 : W_set => J_c u1.1 u2.1)
      (fun u1 : W_set => g_c u1.1) σ * obs (extend W_set σ)) /
      partitionFn (fun u1 u2 : W_set => J_c u1.1 u2.1) (fun u1 : W_set => g_c u1.1)
  rw [integral_finsetSum_measure (fun _ _ =>
      (Integrable.of_bound hobs_cont.aestronglyMeasurable M_bnd
        (Eventually.of_forall hobs_bnd)).smul_measure ENNReal.ofReal_lt_top.ne)]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [integral_smul_measure, integral_dirac, smul_eq_mul,
    ENNReal.toReal_ofReal (div_nonneg (weight_pos _ _ σ).le (partitionFn_pos _ _).le),
    div_mul_eq_mul_div]

theorem integral_boxLaw_eq_boxExpect
    (β : ℝ) (W_set : Finset Site) (g_c : Site → ℝ)
    (obs : (Site → Bool) → ℝ) (hobs_cont : Continuous obs)
    {M_bnd : ℝ} (hobs_bnd : ∀ τ : Site → Bool, |obs τ| ≤ M_bnd) :
    ∫ τ, obs τ ∂(boxLaw β W_set g_c : Measure (Site → Bool)) =
      boxExpect β W_set g_c obs :=
  integral_couplingLaw_eq_gibbsMean (coupling β) W_set g_c obs hobs_cont hobs_bnd

theorem integral_plusBoxLaw_zero_eq_plusBoxExpect
    (β : ℝ) (W_set : Finset Site)
    (obs : (Site → Bool) → ℝ) (hobs_cont : Continuous obs)
    {M_bnd : ℝ} (hobs_bnd : ∀ τ : Site → Bool, |obs τ| ≤ M_bnd) :
    ∫ τ, obs τ ∂(plusBoxLaw β W_set 0 : Measure (Site → Bool)) =
      plusBoxExpect β W_set obs := by
  have h1 := integral_couplingLaw_eq_gibbsMean (coupling β) W_set
    (fun v => (0 : Site → ℝ) v + boundaryField β W_set (fun _ => 1) v)
    obs hobs_cont hobs_bnd
  have h0 : (fun u1 : W_set => (0 : Site → ℝ) u1.1 + boundaryField β W_set (fun _ => 1) u1.1) =
      (fun u1 : W_set => boundaryField β W_set (fun _ => 1) u1.1) := by
    funext u1; change 0 + _ = _; exact zero_add _
  unfold plusBoxLaw boxLaw plusBoxExpect boxExpect
  rwa [h0] at h1

/-- Antitonicity of plus-boundary pair and single-spin expectations under `U ⊆ Λ` when all
neighbors of `U` lie inside `Λ`. -/
theorem plusBox_pair_and_mean_antitone
    {β : ℝ} (hβ : 0 ≤ β) {U Λ : Finset Site} (hUΛ : U ⊆ Λ)
    (hnb : ∀ q ∈ U, neighbours q ⊆ Λ) :
    (∀ x ∈ U, ∀ y ∈ U,
      plusBoxExpect β Λ (fun τ => spin (τ x) * spin (τ y)) ≤
        plusBoxExpect β U (fun τ => spin (τ x) * spin (τ y))) ∧
    (∀ w ∈ U,
      0 ≤ boxMean β Λ (boundaryField β Λ (fun _ => 1)) w ∧
      boxMean β Λ (boundaryField β Λ (fun _ => 1)) w ≤
        boxMean β U (boundaryField β U (fun _ => 1)) w) := by
  classical
  let emb : U ≃ {a : Λ // a.1 ∈ U} :=
    { toFun := fun q => ⟨⟨q.1, hUΛ q.2⟩, q.2⟩
      invFun := fun a => ⟨a.1.1, a.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hJ_symm : ∀ a b : Λ, coupling β a.1 b.1 = coupling β b.1 a.1 := fun a b => by
    have hadj : Adjacent a.1 b.1 ↔ Adjacent b.1 a.1 := by
      unfold Adjacent
      have : (∑ i : Fin 3, |a.1 i - b.1 i|) = ∑ i : Fin 3, |b.1 i - a.1 i| :=
        Finset.sum_congr rfl fun i _ => abs_sub_comm _ _
      rw [this]
    unfold coupling
    by_cases h : Adjacent a.1 b.1
    · have h' : Adjacent b.1 a.1 := hadj.mp h
      simp only [h, h', ↓reduceIte]
    · have h' : ¬ Adjacent b.1 a.1 := fun hb => h (hadj.mpr hb)
      simp only [h, h', ↓reduceIte]
  have hJ_in_nn : ∀ u1 u2 : {a : Λ // a.1 ∈ U}, 0 ≤ coupling β u1.1.1 u2.1.1 := fun u1 u2 => by
    unfold coupling; split_ifs; exact hβ; exact le_rfl
  let g_plus_U : {a : Λ // a.1 ∈ U} → ℝ := fun a => boundaryField β U (fun _ => 1) a.1.1
  have hind_abs : ∀ (η : {a : Λ // ¬ (a.1 ∈ U)} → Bool) (a : {a : Λ // a.1 ∈ U}),
      |inducedField (fun q : Λ => q.1 ∈ U) (fun u1 u2 : Λ => coupling β u1.1 u2.1)
        (fun u1 : Λ => boundaryField β Λ (fun _ => 1) u1.1) η a| ≤ g_plus_U a := by
    intro η a
    have hbf0 : boundaryField β Λ (fun _ => 1) a.1.1 = 0 := by
      unfold boundaryField
      have hempty : neighbours a.1.1 \ Λ = ∅ :=
        Finset.sdiff_eq_empty_iff_subset.mpr (hnb a.1.1 a.2)
      rw [hempty, Finset.sum_empty, mul_zero]
    unfold inducedField
    dsimp only
    rw [hbf0, zero_add]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    dsimp [g_plus_U]
    unfold boundaryField
    rw [Finset.mul_sum]
    have h1 : (∑ q : {q : Λ // ¬ (q.1 ∈ U)}, |coupling β a.1.1 q.1.1 * spin (η q)|) =
        ∑ q ∈ Finset.univ.filter (fun q : {q : Λ // ¬ (q.1 ∈ U)} => Adjacent a.1.1 q.1.1),
          β * 1 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hs1 : |spin (η q)| = 1 := by cases η q <;> norm_num [spin]
      rw [abs_mul, hs1, mul_one]
      unfold coupling
      split_ifs
      · rw [abs_of_nonneg hβ, mul_one]
      · simp
    rw [h1]
    refine le_of_eq (Finset.sum_bij
      (fun (q : {q : Λ // ¬ (q.1 ∈ U)}) _ => q.1.1)
      (fun q hq => Finset.mem_sdiff.mpr
        ⟨(AppA1Local261GProof.mem_neighbours_iff_adjacent _ _).mpr
          (Finset.mem_filter.mp hq).2, q.2⟩)
      (fun q₁ _ q₂ _ heq => Subtype.ext (Subtype.ext heq))
      (fun y' hy' => by
        obtain ⟨hy'_nb, hy'_notU⟩ := Finset.mem_sdiff.mp hy'
        have hadj := (AppA1Local261GProof.mem_neighbours_iff_adjacent _ _).mp hy'_nb
        have hy'_Λ : y' ∈ Λ := hnb a.1.1 a.2 hy'_nb
        exact ⟨⟨⟨y', hy'_Λ⟩, hy'_notU⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩)
      (fun _ _ => rfl))
  constructor
  · intro x hxU y hyU
    have hxΛ : x ∈ Λ := hUΛ hxU
    have hyΛ : y ∈ Λ := hUΛ hyU
    unfold plusBoxExpect boxExpect
    have hrew :
        (fun σ : Λ → Bool => spin (extend Λ σ x) * spin (extend Λ σ y)) =
        (fun σ => (fun ξ : {a : Λ // a.1 ∈ U} → Bool =>
          spin (ξ (emb ⟨x, hxU⟩)) * spin (ξ (emb ⟨y, hyU⟩))) (fun a => σ a.1)) := by
      funext σ; dsimp [emb]; simp [extend, hxΛ, hyΛ]
    rw [hrew]
    refine gibbsMean_le_of_conditional (fun q : Λ => q.1 ∈ U)
      (fun u1 u2 : Λ => coupling β u1.1 u2.1) hJ_symm
      (fun u1 : Λ => boundaryField β Λ (fun _ => 1) u1.1)
      (fun ξ : {a : Λ // a.1 ∈ U} → Bool =>
        spin (ξ (emb ⟨x, hxU⟩)) * spin (ξ (emb ⟨y, hyU⟩)))
      (gibbsMean (fun u v : U => coupling β u.1 v.1)
        (fun u : U => boundaryField β U (fun _ => 1) u.1)
        (fun σ => spin (extend U σ x) * spin (extend U σ y))) fun η => ?_
    have hgin := (ginibre_abs_one_two_three_le _ hJ_in_nn g_plus_U _ (hind_abs η)
      (emb ⟨x, hxU⟩) (emb ⟨y, hyU⟩) (emb ⟨x, hxU⟩)).2.1
    have hrel := gibbsMean_relabel emb
      (fun a b : U => coupling β a.1 b.1)
      (fun u1 u2 : {a : Λ // a.1 ∈ U} => coupling β u1.1.1 u2.1.1)
      (fun a : U => boundaryField β U (fun _ => 1) a.1)
      g_plus_U (fun _ _ => rfl) (fun _ => rfl)
      (fun ξ : {a : Λ // a.1 ∈ U} → Bool =>
        spin (ξ (emb ⟨x, hxU⟩)) * spin (ξ (emb ⟨y, hyU⟩)))
    have hobs_U :
        gibbsMean (fun a b : U => coupling β a.1 b.1)
          (fun a : U => boundaryField β U (fun _ => 1) a.1)
          (fun σ => spin (extend U σ x) * spin (extend U σ y)) =
        gibbsMean (fun a b : U => coupling β a.1 b.1)
          (fun a : U => boundaryField β U (fun _ => 1) a.1)
          (fun σ => spin (σ ⟨x, hxU⟩) * spin (σ ⟨y, hyU⟩)) := by
      congr 1; funext σ; simp [extend, hxU, hyU]
    rw [hobs_U]
    have hrel' :
        gibbsMean (fun a b : U => coupling β a.1 b.1)
          (fun a : U => boundaryField β U (fun _ => 1) a.1)
          (fun σ => spin (σ ⟨x, hxU⟩) * spin (σ ⟨y, hyU⟩)) =
        gibbsMean (fun u1 u2 : {a : Λ // a.1 ∈ U} => coupling β u1.1.1 u2.1.1)
          g_plus_U
          (fun ξ => spin (ξ (emb ⟨x, hxU⟩)) * spin (ξ (emb ⟨y, hyU⟩))) := by
      simpa only [Equiv.symm_apply_apply] using hrel
    rw [hrel']
    exact (le_abs_self _).trans hgin
  · intro w hwU
    have hwΛ : w ∈ Λ := hUΛ hwU
    constructor
    · unfold boxMean boxExpect
      have hsp : (spinProd (Pi.single ⟨w, hwΛ⟩ 1) : (Λ → Bool) → ℝ) =
          (fun σ => spin (extend Λ σ w)) := by
        funext σ; rw [spinProd_single]; simp [extend, hwΛ]
      rw [← hsp]
      exact gibbsMean_spinProd_nonneg
        (fun a b : Λ => coupling β a.1 b.1)
        (fun a b => by unfold coupling; split_ifs; exact hβ; exact le_rfl)
        (fun a : Λ => boundaryField β Λ (fun _ => 1) a.1)
        (fun a => by
          unfold boundaryField
          exact mul_nonneg hβ (Finset.sum_nonneg fun _ _ => zero_le_one))
        _
    · unfold boxMean boxExpect
      have hrew :
          (fun σ : Λ → Bool => spin (extend Λ σ w)) =
          (fun σ => (fun ξ : {a : Λ // a.1 ∈ U} → Bool =>
            spin (ξ (emb ⟨w, hwU⟩))) (fun a => σ a.1)) := by
        funext σ; dsimp [emb]; simp [extend, hwΛ]
      rw [hrew]
      refine gibbsMean_le_of_conditional (fun q : Λ => q.1 ∈ U)
        (fun u1 u2 : Λ => coupling β u1.1 u2.1) hJ_symm
        (fun u1 : Λ => boundaryField β Λ (fun _ => 1) u1.1)
        (fun ξ : {a : Λ // a.1 ∈ U} → Bool => spin (ξ (emb ⟨w, hwU⟩)))
        (gibbsMean (fun u v : U => coupling β u.1 v.1)
          (fun u : U => boundaryField β U (fun _ => 1) u.1)
          (fun σ => spin (extend U σ w))) fun η => ?_
      have hind_le : ∀ a : {a : Λ // a.1 ∈ U},
          inducedField (fun q : Λ => q.1 ∈ U) (fun u1 u2 : Λ => coupling β u1.1 u2.1)
            (fun u1 : Λ => boundaryField β Λ (fun _ => 1) u1.1) η a ≤ g_plus_U a :=
        fun a => (le_abs_self _).trans (hind_abs η a)
      have hmono := spinMean_mono _ hJ_in_nn hind_le (emb ⟨w, hwU⟩)
      have hrel := spinMean_relabel emb
        (fun u1 u2 : U => coupling β u1.1 u2.1)
        (fun u1 u2 : {a : Λ // a.1 ∈ U} => coupling β u1.1.1 u2.1.1)
        (fun u1 : U => boundaryField β U (fun _ => 1) u1.1)
        g_plus_U (fun _ _ => rfl) (fun _ => rfl) ⟨w, hwU⟩
      have hbm_U :
          gibbsMean (fun u1 u2 : U => coupling β u1.1 u2.1)
            (fun u1 : U => boundaryField β U (fun _ => 1) u1.1)
            (fun σ => spin (extend U σ w)) =
          spinMean (fun u1 u2 : U => coupling β u1.1 u2.1)
            (fun u1 : U => boundaryField β U (fun _ => 1) u1.1) ⟨w, hwU⟩ := by
        unfold spinMean; congr 1; funext σ; simp [extend, hwU]
      rw [hbm_U, hrel]
      exact hmono

/-- **Lemma A.3 Translation Shift Bound (version 3 eq. `(A.3)` `join:shift`):**
Proved unconditionally from `Stage1PublishedInputs Δ E δ` + `(J1)` (`j1_homogeneous_pair_sandwich`)
+ `AppA1JoiningCore.lem_A_3_shift_bound`:
for `pMinus = (1 + 2 * Δ) / 2 ∈ (1, 2 * Δ)`, there exist `cstar > 0` and `C_shift > 0` such that
eventually as `β ↓ β_c`, whenever `F : FiniteGraph V` satisfies
`IsHomogeneousInCube F ι β z (C₂ * r)` (`60 ≤ C₂`, `1 ≤ r`, `(C₂ * r : ℝ) ≤ cstar * N`),
`1 ≤ u`, `m = 2 ^ j * u ≤ 20 * r`, `B_u = closedCube z' u ⊆ closedCube z (20 * r)`, and
`y, y' ∈ B_u` satisfy `supDist y y' ≤ 2 * v` (`ι y = some vy`, `ι y' = some vy'`), with
`α_Bu : V → ℝ` the embedded `uniformWeight B_u`:
`|F.pairMeasure (fun a => if a = vy then 1 else 0) α_Bu -`
` F.pairMeasure (fun a => if a = vy' then 1 else 0) α_Bu| ≤`
`  C_shift * ((v : ℝ) / (u : ℝ) + (2 : ℝ) ^ (-(pMinus * (j : ℝ)))) * criticalA u`. -/
theorem lem_A_3_join_shift {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ) :
    let pMinus : ℝ := (1 + 2 * Δ) / 2
    ∃ cstar C_shift : ℝ, 0 < cstar ∧ 0 < C_shift ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        let N := firstExcessScale β δ
        ∀ {V : Type} [Fintype V] [DecidableEq V] (F : FiniteGraph V) (ι : Site → Option V)
          (z z' y y' : Site) (C₂ r m u v j : ℕ) (vy vy' : V),
          60 ≤ C₂ → 1 ≤ r → ((C₂ * r : ℕ) : ℝ) ≤ cstar * (N : ℝ) →
          1 ≤ u → m = 2 ^ j * u → m ≤ 20 * r →
          IsHomogeneousInCube F ι β z (C₂ * r) →
          closedCube z' u ⊆ closedCube z (20 * r) →
          y ∈ closedCube z' u → y' ∈ closedCube z' u →
          supDist y y' ≤ 2 * v →
          ι y = some vy → ι y' = some vy' →
          let B_u := closedCube z' u
          let α_Bu : V → ℝ := fun w =>
            ∑ x ∈ B_u, if ι x = some w then uniformWeight B_u x else 0
          |F.pairMeasure (fun a => if a = vy then 1 else 0) α_Bu -
           F.pairMeasure (fun a => if a = vy' then 1 else 0) α_Bu| ≤
            C_shift * ((v : ℝ) / (u : ℝ) + (2 : ℝ) ^ (-(pMinus * (j : ℝ)))) * criticalA u := by
  intro pMinus
  let pPlus : ℝ := (2 * Δ + 3 / 2) / 2
  have hpM1 : 1 < pMinus := by dsimp [pMinus]; linarith [h.critical.delta_gt]
  have hpM2 : pMinus < 2 * Δ := by dsimp [pMinus]; linarith [h.critical.delta_gt]
  have hpP1 : 2 * Δ < pPlus := by dsimp [pPlus]; linarith [h.critical.delta_lt]
  have hpP2 : pPlus < 3 / 2 := by dsimp [pPlus]; linarith [h.critical.delta_lt]
  obtain ⟨c_A, C_A, hc_A, hC_A, _, hA_ratio⟩ :=
    h.critical.critical_pair_bounds pMinus pPlus hpM1 hpM2 hpP1 hpP2
  obtain ⟨_, C_G, _, hC_G, hG_near⟩ := h.upstream.pair_near_critical
  obtain ⟨cstar_loc, _, C_loc, hcstar_loc, _, hC_loc, hloc_ev⟩ := h.upstream.local_est.exists_cstar
  have hA1_pos : 0 < criticalA 1 := h.critical.criticalA_pos 1
  have h2p_pos : 0 < 2 - pPlus := by linarith
  let C₁ : ℝ := 6 * (C_G * C_A / c_A) * (2 : ℝ) ^ pPlus +
    48 * (C_G * C_A / (c_A ^ 2 * (2 - pPlus)))
  let C₂_err : ℝ := 2 * (C_loc ^ 2 * C_A * (4 : ℝ) ^ pPlus)
  let C₃_big : ℝ := c_A⁻¹
  let C₄_rat : ℝ := c_A⁻¹
  let C_shift : ℝ := max 1 (max C₁ (C₂_err * C₃_big * C₄_rat))
  refine ⟨min 1 cstar_loc, C_shift, lt_min zero_lt_one hcstar_loc,
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  have hβ_pos_ev : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, 0 ≤ β := by
    filter_upwards [self_mem_nhdsWithin] with β hβ
    exact le_trans criticalCoupling_nonneg (le_of_lt hβ)
  have hN_ge1_ev : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
      (1 : ℝ) ≤ (firstExcessScale β δ : ℝ) :=
    h.upstream.firstExcess_atTop.eventually (eventually_ge_atTop 1)
  filter_upwards [hβ_pos_ev, hN_ge1_ev, hG_near, hloc_ev, h.upstream.plus_state_exists,
    h.upstream.free_state_exists, h.upstream.pair_eq_free, h.upstream.plus_trans_inv,
    h.upstream.truncPair_nonneg] with
    β hβ_nn _hN_ge1 hGβ hlocβ hplus_lim hfree_lim hpair_free htrans hT_nn
  intro N V _ _ F ι z z' y y' C₂ r m u v j vy vy'
    hC₂ hr1 hC2r_N hu1 hm_eq hm_20r hHom hBu_sub hy_Bu hy'_Bu hyy'_dist hιy hιy' B_u α_Bu
  have hAu_pos : 0 < criticalA u := h.critical.criticalA_pos u
  have hAm_pos : 0 < criticalA m := h.critical.criticalA_pos m
  have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr (by omega)
  have h60r : 60 * r ≤ C₂ * r := Nat.mul_le_mul_right r hC₂
  have hR_ge1 : 1 ≤ C₂ * r := by omega
  let Λ : Finset Site := closedCube z (C₂ * r - 1)
  have hΛ_sub : Λ ⊆ closedCube z (C₂ * r - 1) := Finset.Subset.rfl
  have h20r_sub_Λ : closedCube z (20 * r) ⊆ Λ :=
    AppA1Local261GProof.closedCube_mono z (by omega : 20 * r ≤ C₂ * r - 1)
  have hBu_Λ : B_u ⊆ Λ := hBu_sub.trans h20r_sub_Λ
  -- Step A: For any `y0 ∈ closedCube z (20 * r)` with `ι y0 = some vy0` and `x ∈ B_u` with
  -- `ι x = some vx`, prove `|F.pair vy0 vx - plusPair β y0 x| ≤ (C₂_err / 2) * criticalA (C₂ * r)`.
  have hpair_close : ∀ (y0 x : Site) (vy0 vx : V),
      y0 ∈ closedCube z (20 * r) → x ∈ closedCube z (20 * r) →
      ι y0 = some vy0 → ι x = some vx →
      |F.pair vy0 vx - plusPair β y0 x| ≤
        (C_loc ^ 2 * C_A * (4 : ℝ) ^ pPlus) * criticalA (C₂ * r) := by
    intro y0 x vy0 vx hy0_20 hx_20 hιy0 hιx
    have hy0_Λ : y0 ∈ Λ := h20r_sub_Λ hy0_20
    have hx_Λ : x ∈ Λ := h20r_sub_Λ hx_20
    obtain ⟨hF_lo, hF_hi, hF_diff, _⟩ :=
      j1_homogeneous_pair_sandwich F ι β z (C₂ * r) hβ_nn hR_ge1 hHom Λ hΛ_sub
        y0 x hy0_Λ hx_Λ vy0 vx hιy0 hιx
    -- Also show `boxExpect β Λ 0 ≤ plusPair β y0 x ≤ plusBoxExpect β Λ` via finite cubes `cube M`
    have hplus_in_interval :
        boxExpect β Λ 0 (fun τ => spin (τ y0) * spin (τ x)) ≤ plusPair β y0 x ∧
        plusPair β y0 x ≤ plusBoxExpect β Λ (fun τ => spin (τ y0) * spin (τ x)) := by
      let obs : (Site → Bool) → ℝ := fun τ => spin (τ y0) * spin (τ x)
      have hobs_cont : Continuous obs := by
        dsimp [obs]
        have hs : Continuous spin := continuous_of_discreteTopology
        exact (hs.comp (continuous_apply y0)).mul (hs.comp (continuous_apply x))
      have hobs_bnd : ∀ τ : Site → Bool, |obs τ| ≤ 1 := fun τ => by
        dsimp [obs]; cases τ y0 <;> cases τ x <;> norm_num [spin]
      -- Pick `M₀` such that `closedCube z (C₂ * r) ⊆ cube M₀`
      let M₀ : ℕ := supNorm z + C₂ * r + 2
      have hsub_cube : ∀ M : ℕ, M₀ ≤ M → closedCube z (C₂ * r) ⊆ cube (M - 1) := by
        intro M hM w hw
        have hdist := (mem_closedCube_iff_supDist z w (C₂ * r)).mp hw
        simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc]
        intro i
        have hwi : ((w - z) i).natAbs ≤ C₂ * r :=
          (Finset.le_sup (f := fun k : Fin 3 => ((w - z) k).natAbs) (Finset.mem_univ i)).trans hdist
        have hzi : (z i).natAbs ≤ supNorm z :=
          Finset.le_sup (f := fun k : Fin 3 => (z k).natAbs) (Finset.mem_univ i)
        have h1 : |w i - z i| ≤ ((C₂ * r : ℕ) : ℤ) :=
          (Int.abs_eq_natAbs _).trans_le (Int.ofNat_le.mpr hwi)
        have h2 : |z i| ≤ ((supNorm z : ℕ) : ℤ) :=
          (Int.abs_eq_natAbs _).trans_le (Int.ofNat_le.mpr hzi)
        have habs1 := abs_le.mp h1
        have habs2 := abs_le.mp h2
        omega
      constructor
      · -- Lower bound via `free_state_exists` + `pair_eq_free`
        have htend_f := tendsto_integral_of_bounded hfree_lim hobs_cont hobs_bnd
        have hev_lo : ∀ᶠ M : ℕ in atTop,
            boxExpect β Λ 0 obs ≤ ∫ τ, obs τ ∂(boxLaw β (cube M) 0 : Measure (Site → Bool)) := by
          filter_upwards [eventually_ge_atTop M₀] with M hM
          rw [integral_boxLaw_eq_boxExpect β (cube M) 0 obs hobs_cont hobs_bnd]
          let F_M : FiniteGraph (cube M) :=
            { J := fun a b => coupling β a.1 b.1
              symm := fun a b => by
                have hadj : Adjacent a.1 b.1 ↔ Adjacent b.1 a.1 := by
                  unfold Adjacent
                  have : (∑ i : Fin 3, |a.1 i - b.1 i|) = ∑ i : Fin 3, |b.1 i - a.1 i| :=
                    Finset.sum_congr rfl fun i _ => abs_sub_comm _ _
                  rw [this]
                unfold coupling
                by_cases h : Adjacent a.1 b.1
                · have h' : Adjacent b.1 a.1 := hadj.mp h
                  simp only [h, h', ↓reduceIte]
                · have h' : ¬ Adjacent b.1 a.1 := fun hb => h (hadj.mpr hb)
                  simp only [h, h', ↓reduceIte]
              nonneg := fun a b => by unfold coupling; split_ifs; exact hβ_nn; exact le_rfl
              diag := fun a => by unfold coupling Adjacent; simp }
          let ι_M : Site → Option (cube M) :=
            fun w => if hw : w ∈ cube M then some ⟨w, hw⟩ else none
          have hsubM : closedCube z (C₂ * r) ⊆ cube M :=
            (hsub_cube M hM).trans (fun w hw => by
              simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc] at hw ⊢
              intro i; have := hw i; omega)
          have hHom_M : IsHomogeneousInCube F_M ι_M β z (C₂ * r) :=
            { emb_some := fun w hw => by simp [ι_M, hsubM hw]
              emb_inj := fun w₁ hw₁ w₂ hw₂ hEq => by
                simp only [ι_M, hsubM hw₁, hsubM hw₂, dite_true, Option.some.injEq,
                  Subtype.mk.injEq] at hEq
                exact hEq
              interior_bonds := fun w hlt vw hιw u' => by
                have hwR : w ∈ closedCube z (C₂ * r) :=
                  AppA1Local261GProof.mem_closedCube_of_supDist_le hlt.le
                have hvw : vw = ⟨w, hsubM hwR⟩ := by
                  simp only [ι_M, hsubM hwR, dite_true, Option.some.injEq] at hιw
                  exact hιw.symm
                subst hvw
                dsimp [F_M, coupling]
                have hiff : (∃ y' ∈ closedCube z (C₂ * r), ι_M y' = some u' ∧ Adjacent w y') ↔
                    Adjacent w u'.1 := by
                  refine ⟨fun ⟨y', _, hιy', hadj⟩ => ?_, fun hadj => ?_⟩
                  · simp only [ι_M] at hιy'
                    split_ifs at hιy' with hy'M
                    simp only [Option.some.injEq] at hιy'
                    rw [← hιy']; exact hadj
                  · have hu'R : u'.1 ∈ closedCube z (C₂ * r) :=
                      AppA1Local261GProof.adjacent_mem_closedCube_of_pred hR_ge1
                        (AppA1Local261GProof.mem_closedCube_of_supDist_le (by omega)) hadj
                    exact ⟨u'.1, hu'R, by simp [ι_M, u'.2], hadj⟩
                by_cases hadj : Adjacent w u'.1 <;> simp [hadj, hiff] }
          have hy0_M : y0 ∈ cube M := hsubM (AppA1Local261GProof.closedCube_mono z (Nat.sub_le _ _) hy0_Λ)
          have hx_M : x ∈ cube M := hsubM (AppA1Local261GProof.closedCube_mono z (Nat.sub_le _ _) hx_Λ)
          have hj1 := (j1_homogeneous_pair_sandwich F_M ι_M β z (C₂ * r) hβ_nn hR_ge1 hHom_M Λ hΛ_sub
            y0 x hy0_Λ hx_Λ ⟨y0, hy0_M⟩ ⟨x, hx_M⟩ (by simp [ι_M, hy0_M]) (by simp [ι_M, hx_M])).1
          refine hj1.trans_eq ?_
          unfold FiniteGraph.pair FiniteGraph.expect boxExpect
          congr 1
          funext σ; dsimp [obs]; simp [extend, hy0_M, hx_M]
        have hlim_val : ∫ τ, obs τ ∂(fieldState β 0 : Measure (Site → Bool)) = plusPair β y0 x := by
          rw [hpair_free y0 x]
          unfold stateCorr
          have hseq_eq : (fun n : ℕ => boxExpect β (cube n) 0 fun σ => ∏ i : Fin 2, spin (σ (![y0, x] i))) =
              (fun n : ℕ => ∫ τ, obs τ ∂(boxLaw β (cube n) 0 : Measure (Site → Bool))) := by
            funext n
            rw [integral_boxLaw_eq_boxExpect β (cube n) 0 obs hobs_cont hobs_bnd]
            congr 1; funext σ; simp [obs, Fin.prod_univ_two]
          rw [hseq_eq]
          exact (htend_f.limUnder_eq).symm
        rw [← hlim_val]
        exact ge_of_tendsto htend_f hev_lo
      · -- Upper bound via `plus_state_exists` + `plusBox_pair_and_mean_antitone`
        have htend_p := tendsto_integral_of_bounded hplus_lim hobs_cont hobs_bnd
        have hev_hi : ∀ᶠ M : ℕ in atTop,
            ∫ τ, obs τ ∂(plusBoxLaw β (cube M) 0 : Measure (Site → Bool)) ≤
            plusBoxExpect β Λ obs := by
          filter_upwards [eventually_ge_atTop M₀] with M hM
          rw [integral_plusBoxLaw_zero_eq_plusBoxExpect β (cube M) obs hobs_cont hobs_bnd]
          have hΛ_M1 : Λ ⊆ cube (M - 1) :=
            (AppA1Local261GProof.closedCube_mono z (Nat.sub_le _ _)).trans (hsub_cube M hM)
          have hΛ_M : Λ ⊆ cube M := hΛ_M1.trans fun w hw => by
            simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc] at hw ⊢
            intro i; have := hw i; omega
          have hnb_M : ∀ q ∈ Λ, neighbours q ⊆ cube M := by
            intro q hq u' hu'
            have hqM1 : q ∈ cube (M - 1) := hΛ_M1 hq
            have hadj := (AppA1Local261GProof.mem_neighbours_iff_adjacent q u').mp hu'
            have hcube0 : cube (M - 1) = closedCube 0 (M - 1) := by ext p; simp [cube, closedCube]
            have hcube1 : cube M = closedCube 0 M := by ext p; simp [cube, closedCube]
            rw [hcube0] at hqM1
            rw [hcube1]
            exact AppA1Local261GProof.adjacent_mem_closedCube_of_pred (by omega : 1 ≤ M) hqM1 hadj
          exact (plusBox_pair_and_mean_antitone hβ_nn hΛ_M hnb_M).1 y0 hy0_Λ x hx_Λ
        exact le_of_tendsto htend_p hev_hi
    -- Bound `boxMean β Λ (boundaryField β Λ 1) w ≤ C_loc * √(criticalA (C₂ * r / 3))` for `w ∈ closedCube z (20 * r)`
    have hmean_Λ : ∀ w ∈ closedCube z (20 * r),
        0 ≤ boxMean β Λ (boundaryField β Λ (fun _ => 1)) w ∧
        boxMean β Λ (boundaryField β Λ (fun _ => 1)) w ≤
          C_loc * √(criticalA (C₂ * r / 3)) := by
      intro w hw20
      let s_loc : ℕ := C₂ * r / 3
      have hs_loc1 : 1 ≤ s_loc := by dsimp [s_loc]; omega
      have hs_loc_N : (s_loc : ℝ) ≤ cstar_loc * (N : ℝ) := by
        have : (s_loc : ℝ) ≤ ((C₂ * r : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.div_le_self _ _)
        exact this.trans (hC2r_N.trans
          (mul_le_mul_of_nonneg_right (min_le_right 1 cstar_loc) (Nat.cast_nonneg N)))
      have hsub_s : closedCube w s_loc ⊆ closedCube z (C₂ * r - 2) := by
        intro q hq
        have hd1 := (mem_closedCube_iff_supDist w q s_loc).mp hq
        have hd2 := (mem_closedCube_iff_supDist z w (20 * r)).mp hw20
        refine (mem_closedCube_iff_supDist z q (C₂ * r - 2)).mpr ?_
        have htri : supDist q z ≤ supDist q w + supDist w z := by
          unfold supDist
          have hsub_eq : q - z = (q - w) + (w - z) := by abel
          rw [hsub_eq]
          refine Finset.sup_le fun i _ => ?_
          have h1 : ((q - w) i).natAbs ≤ supNorm (q - w) :=
            Finset.le_sup (f := fun k : Fin 3 => ((q - w) k).natAbs) (Finset.mem_univ i)
          have h2 : ((w - z) i).natAbs ≤ supNorm (w - z) :=
            Finset.le_sup (f := fun k : Fin 3 => ((w - z) k).natAbs) (Finset.mem_univ i)
          have hadd : ((q - w) i + (w - z) i).natAbs ≤ ((q - w) i).natAbs + ((w - z) i).natAbs :=
            Int.natAbs_add_le _ _
          exact hadd.trans (Nat.add_le_add h1 h2)
        omega
      have hUw_Λ : closedCube w s_loc ⊆ Λ :=
        hsub_s.trans (AppA1Local261GProof.closedCube_mono z (by omega))
      have hnb_Uw : ∀ q ∈ closedCube w s_loc, neighbours q ⊆ Λ := by
        intro q hq u' hu'
        have hq_in : q ∈ closedCube z (C₂ * r - 2) := hsub_s hq
        have hadj := (AppA1Local261GProof.mem_neighbours_iff_adjacent q u').mp hu'
        exact AppA1Local261GProof.adjacent_mem_closedCube_of_pred
          (by omega : 1 ≤ C₂ * r - 1)
          (by
            have hsub1 : C₂ * r - 2 = (C₂ * r - 1) - 1 := by omega
            rwa [← hsub1]) hadj
      have hw_Uw : w ∈ closedCube w s_loc :=
        (mem_closedCube_iff_supDist w w s_loc).mpr (by unfold supDist supNorm; simp)
      obtain ⟨hnn_w, hle_w⟩ := (plusBox_pair_and_mean_antitone hβ_nn hUw_Λ hnb_Uw).2 w hw_Uw
      exact ⟨hnn_w, hle_w.trans (hlocβ.1 w s_loc hs_loc1 hs_loc_N).2⟩
    -- Combine interval containment and `hmean_Λ` with `A(C₂ r / 3) ≤ C_A * 3^pPlus * A(C₂ r)`
    obtain ⟨hmy0_nn, hmy0_ub⟩ := hmean_Λ y0 hy0_20
    obtain ⟨hmx_nn, hmx_ub⟩ := hmean_Λ x hx_20
    have hwidth :
        plusBoxExpect β Λ (fun τ => spin (τ y0) * spin (τ x)) -
          boxExpect β Λ 0 (fun τ => spin (τ y0) * spin (τ x)) ≤
        C_loc ^ 2 * criticalA (C₂ * r / 3) := by
      calc plusBoxExpect β Λ (fun τ => spin (τ y0) * spin (τ x)) -
            boxExpect β Λ 0 (fun τ => spin (τ y0) * spin (τ x))
          ≤ boxMean β Λ (boundaryField β Λ (fun _ => 1)) y0 *
              boxMean β Λ (boundaryField β Λ (fun _ => 1)) x := hF_diff
        _ ≤ (C_loc * √(criticalA (C₂ * r / 3))) * (C_loc * √(criticalA (C₂ * r / 3))) :=
            mul_le_mul hmy0_ub hmx_ub hmx_nn (by positivity)
        _ = C_loc ^ 2 * (√(criticalA (C₂ * r / 3))) ^ 2 := by ring
        _ = C_loc ^ 2 * criticalA (C₂ * r / 3) := by
            rw [Real.sq_sqrt (h.critical.criticalA_pos _).le]
    have hA_4 : criticalA (C₂ * r / 3) ≤ C_A * (4 : ℝ) ^ pPlus * criticalA (C₂ * r) := by
      have hs1 : 1 ≤ C₂ * r / 3 := by omega
      have hs_le : C₂ * r / 3 ≤ C₂ * r := Nat.div_le_self _ _
      have hrat := (div_le_iff₀ (h.critical.criticalA_pos (C₂ * r))).mp
        (hA_ratio (C₂ * r / 3) (C₂ * r) hs1 hs_le).2
      have hquot : ((C₂ * r : ℕ) : ℝ) / ((C₂ * r / 3 : ℕ) : ℝ) ≤ 4 := by
        have hpos : (0 : ℝ) < ((C₂ * r / 3 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [div_le_iff₀ hpos]
        exact_mod_cast (by omega : C₂ * r ≤ 4 * (C₂ * r / 3))
      exact hrat.trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) hquot (by linarith)) hC_A.le)
          (h.critical.criticalA_pos (C₂ * r)).le)
    rw [abs_le]
    constructor
    · linarith [hF_lo, hplus_in_interval.2, hwidth,
        mul_le_mul_of_nonneg_left hA_4 (sq_nonneg C_loc)]
    · linarith [hF_hi, hplus_in_interval.1, hwidth,
        mul_le_mul_of_nonneg_left hA_4 (sq_nonneg C_loc)]
  -- Step B: Express `F.pairMeasure δ_{vy} α_Bu` as `∑ x ∈ B_u, uniformWeight B_u x * F.pair vy (vxOf x)`
  have hBu_C2r : B_u ⊆ closedCube z (C₂ * r) :=
    hBu_Λ.trans (AppA1Local261GProof.closedCube_mono z (Nat.sub_le _ _))
  let vxOf : Site → V := fun x =>
    match ι x with
    | some w => w
    | none => vy
  have hι_vx : ∀ x ∈ B_u, ι x = some (vxOf x) := by
    intro x hx
    dsimp [vxOf]
    cases hEq : ι x with
    | none =>
      exfalso
      have hs := hHom.emb_some x (hBu_C2r hx)
      rw [hEq] at hs
      exact Bool.false_ne_true hs
    | some w => rfl
  have hpm_eq : ∀ (vy0 : V),
      F.pairMeasure (fun a => if a = vy0 then 1 else 0) α_Bu =
      ∑ x ∈ B_u, uniformWeight B_u x * F.pair vy0 (vxOf x) := by
    intro vy0
    unfold FiniteGraph.pairMeasure
    rw [Finset.sum_eq_single vy0 (fun a _ ha => by simp [ha]) (fun h0 => absurd (Finset.mem_univ _) h0)]
    simp only [↓reduceIte, one_mul]
    dsimp [α_Bu]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hιx : ι x = some (vxOf x) := hι_vx x hx
    rw [Finset.sum_eq_single (vxOf x)
      (fun w _ hw => by
        have hne : ι x ≠ some w := fun hEq => hw (Option.some.inj (hEq.symm.trans hιx))
        simp only [hne, ↓reduceIte, zero_mul])
      (fun h0 => absurd (Finset.mem_univ _) h0)]
    simp only [hιx, ↓reduceIte]
  have hBu_card_pos : 0 < (B_u.card : ℝ) := by
    rw [card_closedCube_eq]
    positivity
  have hUW_nn : ∀ x : Site, 0 ≤ uniformWeight B_u x := fun x => by
    unfold uniformWeight
    split_ifs
    · exact inv_nonneg.mpr hBu_card_pos.le
    · exact le_rfl
  have hUW_sum : ∑ x ∈ B_u, uniformWeight B_u x = 1 := by
    have hcongr : ∑ x ∈ B_u, uniformWeight B_u x = ∑ _x ∈ B_u, (B_u.card : ℝ)⁻¹ :=
      Finset.sum_congr rfl fun x hx => by simp only [uniformWeight, hx, ↓reduceIte]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hBu_card_pos.ne']
  have hF_to_plus : ∀ (y0 : Site) (vy0 : V), y0 ∈ B_u → ι y0 = some vy0 →
      |F.pairMeasure (fun a => if a = vy0 then 1 else 0) α_Bu -
        ∑ x ∈ B_u, uniformWeight B_u x * plusPair β y0 x| ≤
      (C_loc ^ 2 * C_A * (4 : ℝ) ^ pPlus) * criticalA (C₂ * r) := by
    intro y0 vy0 hy0 hιy0
    rw [hpm_eq vy0, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ x ∈ B_u, |uniformWeight B_u x * F.pair vy0 (vxOf x) -
            uniformWeight B_u x * plusPair β y0 x|
        ≤ ∑ x ∈ B_u, uniformWeight B_u x *
            ((C_loc ^ 2 * C_A * (4 : ℝ) ^ pPlus) * criticalA (C₂ * r)) := by
          refine Finset.sum_le_sum fun x hx => ?_
          rw [← mul_sub, abs_mul, abs_of_nonneg (hUW_nn x)]
          exact mul_le_mul_of_nonneg_left
            (hpair_close y0 x vy0 (vxOf x) (hBu_sub hy0) (hBu_sub hx) hιy0 (hι_vx x hx))
            (hUW_nn x)
      _ = (∑ x ∈ B_u, uniformWeight B_u x) *
            ((C_loc ^ 2 * C_A * (4 : ℝ) ^ pPlus) * criticalA (C₂ * r)) :=
          (Finset.sum_mul _ _ _).symm
      _ = (C_loc ^ 2 * C_A * (4 : ℝ) ^ pPlus) * criticalA (C₂ * r) := by rw [hUW_sum, one_mul]
  -- Step C: Bound the shifted-cube `plusPair β` difference by `C₁ * ((v : ℝ) / (u : ℝ)) * criticalA u`
  have hshift_plus :
      |(∑ x ∈ B_u, uniformWeight B_u x * plusPair β y x) -
       (∑ x ∈ B_u, uniformWeight B_u x * plusPair β y' x)| ≤
      C₁ * ((v : ℝ) / (u : ℝ)) * criticalA u := by
    rcases Nat.eq_zero_or_pos v with rfl | hv_pos
    · -- When `v = 0`, `supDist y y' ≤ 0`, so `y = y'`!
      have hyy' : y = y' := by
        have h0_le : supDist y y' ≤ 0 := by omega
        funext i
        have hi : ((y - y') i).natAbs ≤ 0 :=
          (Finset.le_sup (f := fun k : Fin 3 => ((y - y') k).natAbs) (Finset.mem_univ i)).trans h0_le
        have h0 : y i - y' i = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero hi)
        omega
      subst hyy'
      simp
    · -- `1 ≤ v`: reindex `q = x - y ∈ Q₁` and `q = x - y' ∈ Q₂`
      have hcard_inv_le : (B_u.card : ℝ)⁻¹ ≤ 1 / (8 * (u : ℝ) ^ 3) := by
        rw [one_div]
        refine inv_anti₀ (by positivity) ?_
        rw [card_closedCube_eq]
        have h2u : (2 * (u : ℝ)) ^ 3 ≤ ((2 * u + 1 : ℕ) : ℝ) ^ 3 :=
          pow_le_pow_left₀ (by positivity) (by push_cast; linarith) 3
        calc 8 * (u : ℝ) ^ 3 = (2 * (u : ℝ)) ^ 3 := by ring
          _ ≤ ((2 * u + 1 : ℕ) : ℝ) ^ 3 := h2u
          _ = (((2 * u + 1) ^ 3 : ℕ) : ℝ) := by push_cast; rfl
      have h2u_le_N : 2 * u ≤ N := by
        have hu_le_m : u ≤ m := by
          rw [hm_eq]
          exact Nat.le_mul_of_pos_left u (Nat.two_pow_pos j)
        have h2u_C2r : ((2 * u : ℕ) : ℝ) ≤ ((C₂ * r : ℕ) : ℝ) :=
          Nat.cast_le.mpr (by omega)
        have hN_ub : ((C₂ * r : ℕ) : ℝ) ≤ (N : ℝ) :=
          hC2r_N.trans (mul_le_of_le_one_left (Nat.cast_nonneg N) (min_le_left 1 cstar_loc))
        exact Nat.cast_le.mp (h2u_C2r.trans hN_ub)
      -- Helper bounding `∑ q ∈ closedCube a u \ closedCube b u, (B_u.card)⁻¹ * plusPair β 0 q`
      -- whenever `0 ∈ closedCube a u`, `0 ∈ closedCube b u`, `2 * u ≤ min (C₂ * r) N`, and `supDist a b ≤ 2 * v`.
      have hsdiff_bound : ∀ (a b : Site),
          (0 : Site) ∈ closedCube a u → (0 : Site) ∈ closedCube b u →
          supDist a b ≤ 2 * v →
          2 * u ≤ N →
          ∑ q ∈ closedCube a u \ closedCube b u, (B_u.card : ℝ)⁻¹ * plusPair β 0 q ≤
            (C₁ / 2) * ((v : ℝ) / (u : ℝ)) * criticalA u := by
        intro a b h0a h0b hab_dist h2uN
        have hplus_nn : ∀ q : Site, 0 ≤ plusPair β 0 q := fun q => by
          have := hT_nn 0 q
          unfold truncPair at this
          linarith [sq_nonneg (spontMag β)]
        -- Every `q ∈ closedCube a u \ closedCube b u` satisfies `q ≠ 0`, `supNorm q ≤ 2 * u`,
        -- and `∃ i₀ : Fin 3, q i₀ ∈ Icc (a i₀ - u) (a i₀ + u) \ Icc (b i₀ - u) (b i₀ + u)`
        let slab (i₀ : Fin 3) : Finset ℤ :=
          Finset.Icc (a i₀ - (u : ℤ)) (a i₀ + (u : ℤ)) \
          Finset.Icc (b i₀ - (u : ℤ)) (b i₀ + (u : ℤ))
        have hslab_card : ∀ i₀ : Fin 3, ((slab i₀).card : ℝ) ≤ 2 * (v : ℝ) := by
          intro i₀
          have hab_i : |a i₀ - b i₀| ≤ ((2 * v : ℕ) : ℤ) := by
            have h1 : ((a - b) i₀).natAbs ≤ 2 * v :=
              (Finset.le_sup (f := fun k : Fin 3 => ((a - b) k).natAbs) (Finset.mem_univ i₀)).trans hab_dist
            exact (Int.abs_eq_natAbs _).trans_le (Int.ofNat_le.mpr h1)
          have habs := abs_le.mp hab_i
          by_cases hle_ab : a i₀ ≤ b i₀
          · have hsub : slab i₀ ⊆ Finset.Ico (a i₀ - (u : ℤ)) (b i₀ - (u : ℤ)) := by
              intro t ht
              obtain ⟨hta, htb⟩ := Finset.mem_sdiff.mp ht
              simp only [Finset.mem_Icc, Finset.mem_Ico] at hta htb ⊢
              omega
            have hcard := (Finset.card_le_card hsub).trans_eq (Int.card_Ico _ _)
            have hnat : (b i₀ - (u : ℤ) - (a i₀ - (u : ℤ))).toNat ≤ 2 * v := by omega
            exact_mod_cast hcard.trans hnat
          · have hsub : slab i₀ ⊆ Finset.Ioc (b i₀ + (u : ℤ)) (a i₀ + (u : ℤ)) := by
              intro t ht
              obtain ⟨hta, htb⟩ := Finset.mem_sdiff.mp ht
              simp only [Finset.mem_Icc, Finset.mem_Ioc] at hta htb ⊢
              omega
            have hcard := (Finset.card_le_card hsub).trans_eq (Int.card_Ioc _ _)
            have hnat : (a i₀ + (u : ℤ) - (b i₀ + (u : ℤ))).toNat ≤ 2 * v := by omega
            exact_mod_cast hcard.trans hnat
        let D_set := closedCube a u \ closedCube b u
        let D_i (i₀ : Fin 3) : Finset Site := D_set.filter fun q => q i₀ ∈ slab i₀
        have hD_cov : D_set ⊆ D_i 0 ∪ (D_i 1 ∪ D_i 2) := by
          intro q hq
          obtain ⟨hqa, hqb⟩ := Finset.mem_sdiff.mp hq
          simp only [closedCube, Fintype.mem_piFinset] at hqa hqb
          push Not at hqb
          obtain ⟨i₀, hi₀⟩ := hqb
          have hmem : q ∈ D_i i₀ :=
            Finset.mem_filter.mpr ⟨hq, Finset.mem_sdiff.mpr ⟨hqa i₀, hi₀⟩⟩
          fin_cases i₀
          · exact Finset.mem_union_left _ hmem
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ hmem)
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ hmem)
        have hq_bounds : ∀ q ∈ D_set, 1 ≤ supNorm q ∧ supNorm q ≤ 2 * u := by
          intro q hq
          obtain ⟨hqa, hqb⟩ := Finset.mem_sdiff.mp hq
          have hq_ne0 : q ≠ 0 := fun h0 => hqb (h0 ▸ h0b)
          have hge1 : 1 ≤ supNorm q := by
            by_contra hlt
            have h0 : supNorm q = 0 := by omega
            apply hq_ne0
            funext i
            have hi : (q i).natAbs ≤ 0 :=
              (Finset.le_sup (f := fun k : Fin 3 => (q k).natAbs) (Finset.mem_univ i)).trans h0.le
            exact Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero hi)
          have hle2u : supNorm q ≤ 2 * u := by
            unfold supNorm
            refine Finset.sup_le fun i _ => ?_
            simp only [closedCube, Fintype.mem_piFinset, Finset.mem_Icc] at hqa h0a
            have h1 := hqa i
            have h2 := h0a i
            have h0i : (0 : Site) i = 0 := rfl
            rw [h0i] at h2
            have habs : |q i| ≤ ((2 * u : ℕ) : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
            exact Int.ofNat_le.mp ((Int.abs_eq_natAbs (q i)).symm.trans_le habs)
          exact ⟨hge1, hle2u⟩
        -- Bound each coordinate piece `D_i i₀` by projecting onto `(q i₀, (q i₁, q i₂))`
        have huniv3_all : ∀ (a₀ a₁ a₂ : Fin 3),
            a₀ ≠ a₁ → a₀ ≠ a₂ → a₁ ≠ a₂ → ∀ j : Fin 3, j = a₀ ∨ j = a₁ ∨ j = a₂ := by decide
        have hone_coord : ∀ (i₀ i₁ i₂ : Fin 3),
            i₀ ≠ i₁ → i₀ ≠ i₂ → i₁ ≠ i₂ →
            ∑ q ∈ D_i i₀, (B_u.card : ℝ)⁻¹ * plusPair β 0 q ≤
              (((C_G * C_A / c_A) * (2 : ℝ) ^ pPlus +
                8 * (C_G * C_A / (c_A ^ 2 * (2 - pPlus)))) *
                ((v : ℝ) / (u : ℝ))) * criticalA u := by
          intro i₀ i₁ i₂ h01 h02 h12
          have huniv3 : ∀ j : Fin 3, j = i₀ ∨ j = i₁ ∨ j = i₂ :=
            huniv3_all i₀ i₁ i₂ h01 h02 h12
          -- Split `D_i i₀` into `D_zero` (`q i₁ = 0 ∧ q i₂ = 0`) and `D_plane` (`max |q i₁| |q i₂| ≥ 1`)
          let D_zero := (D_i i₀).filter fun q => q i₁ = 0 ∧ q i₂ = 0
          let D_plane := (D_i i₀).filter fun q => ¬ (q i₁ = 0 ∧ q i₂ = 0)
          have hsplit_Di :
              ∑ q ∈ D_i i₀, (B_u.card : ℝ)⁻¹ * plusPair β 0 q =
              (∑ q ∈ D_zero, (B_u.card : ℝ)⁻¹ * plusPair β 0 q) +
              (∑ q ∈ D_plane, (B_u.card : ℝ)⁻¹ * plusPair β 0 q) :=
            (Finset.sum_filter_add_sum_filter_not (D_i i₀) (fun q => q i₁ = 0 ∧ q i₂ = 0) _).symm
          -- 1. `D_zero` injects into `slab i₀` (cardinality `≤ 2 * v`)
          have hDzero_card : (D_zero.card : ℝ) ≤ 2 * (v : ℝ) := by
            have hinj : Set.InjOn (fun q : Site => q i₀) (D_zero : Set Site) := by
              intro q₁ hq₁ q₂ hq₂ hEq0
              have hz1 := (Finset.mem_filter.mp hq₁).2
              have hz2 := (Finset.mem_filter.mp hq₂).2
              funext j
              rcases huniv3 j with rfl | rfl | rfl
              · exact hEq0
              · omega
              · omega
            have hmaps : Set.MapsTo (fun q : Site => q i₀) (D_zero : Set Site) (slab i₀ : Set ℤ) :=
              fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
            exact (Nat.cast_le.mpr (Finset.card_le_card_of_injOn _ hmaps hinj)).trans (hslab_card i₀)
          have hA_2u_le : criticalA (2 * u) ≤ c_A⁻¹ * criticalA u := by
            have h1 := (hA_ratio u (2 * u) hu1 (by omega)).1
            have hge1 : (1 : ℝ) ≤ ((2 * u : ℕ) : ℝ) / (u : ℝ) :=
              (one_le_div hu_pos).mpr (Nat.cast_le.mpr (by omega))
            have hc_le : c_A ≤ criticalA u / criticalA (2 * u) :=
              (le_mul_of_one_le_right hc_A.le (Real.one_le_rpow hge1 (by linarith))).trans h1
            have h2 := (le_div_iff₀ (h.critical.criticalA_pos (2 * u))).mp hc_le
            have hm := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hc_A.le)
            rwa [← mul_assoc, inv_mul_cancel₀ hc_A.ne', one_mul] at hm
          have hDzero_le :
              ∑ q ∈ D_zero, (B_u.card : ℝ)⁻¹ * plusPair β 0 q ≤
              ((C_G * C_A / c_A) * (2 : ℝ) ^ pPlus * ((v : ℝ) / (u : ℝ))) * criticalA u := by
            have hpt0 : ∀ q ∈ D_zero,
                (B_u.card : ℝ)⁻¹ * plusPair β 0 q ≤
                (1 / (8 * (u : ℝ) ^ 3)) * ((C_G * C_A / c_A) * (2 * (u : ℝ)) ^ pPlus * criticalA u) := by
              intro q hq
              have hqD : q ∈ D_set := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
              obtain ⟨hq1, hq2u⟩ := hq_bounds q hqD
              have hq_ne : q ≠ 0 := by
                intro h0; rw [h0] at hq1; simp [supNorm] at hq1
              have hGq := (hGβ q hq_ne).2
              rw [Nat.min_eq_left (hq2u.trans h2uN)] at hGq
              have hAq_2u := (div_le_iff₀ (h.critical.criticalA_pos (2 * u))).mp
                (hA_ratio (supNorm q) (2 * u) hq1 hq2u).2
              have hquot : ((2 * u : ℕ) : ℝ) / (supNorm q : ℝ) ≤ 2 * (u : ℝ) := by
                have hqp : (1 : ℝ) ≤ (supNorm q : ℝ) := by exact_mod_cast hq1
                calc ((2 * u : ℕ) : ℝ) / (supNorm q : ℝ)
                    ≤ ((2 * u : ℕ) : ℝ) / 1 :=
                      div_le_div_of_nonneg_left (Nat.cast_nonneg _) zero_lt_one hqp
                  _ = 2 * (u : ℝ) := by push_cast; ring
              have hpub : plusPair β 0 q ≤
                  (C_G * C_A / c_A) * (2 * (u : ℝ)) ^ pPlus * criticalA u := by
                calc plusPair β 0 q
                    ≤ C_G * criticalA (supNorm q) := hGq
                  _ ≤ C_G * (C_A * (((2 * u : ℕ) : ℝ) / (supNorm q : ℝ)) ^ pPlus * criticalA (2 * u)) :=
                      mul_le_mul_of_nonneg_left hAq_2u hC_G.le
                  _ ≤ C_G * (C_A * (2 * (u : ℝ)) ^ pPlus * (c_A⁻¹ * criticalA u)) :=
                      mul_le_mul_of_nonneg_left
                        (mul_le_mul
                          (mul_le_mul_of_nonneg_left
                            (Real.rpow_le_rpow (by positivity) hquot (by linarith)) hC_A.le)
                          hA_2u_le (h.critical.criticalA_pos (2 * u)).le (by positivity))
                        hC_G.le
                  _ = (C_G * C_A / c_A) * (2 * (u : ℝ)) ^ pPlus * criticalA u := by
                      field_simp [hc_A.ne']
              exact mul_le_mul hcard_inv_le hpub (hplus_nn q) (by positivity)
            calc ∑ q ∈ D_zero, (B_u.card : ℝ)⁻¹ * plusPair β 0 q
                ≤ ∑ _q ∈ D_zero,
                    (1 / (8 * (u : ℝ) ^ 3)) * ((C_G * C_A / c_A) * (2 * (u : ℝ)) ^ pPlus * criticalA u) :=
                  Finset.sum_le_sum hpt0
              _ ≤ (2 * (v : ℝ)) *
                    ((1 / (8 * (u : ℝ) ^ 3)) * ((C_G * C_A / c_A) * (2 * (u : ℝ)) ^ pPlus * criticalA u)) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
                  exact mul_le_mul_of_nonneg_right hDzero_card (by positivity)
              _ = ((C_G * C_A / c_A) * (2 : ℝ) ^ pPlus * ((v : ℝ) / (u : ℝ)) * criticalA u) *
                    ((1 / 4 : ℝ) * ((u : ℝ) ^ pPlus / (u : ℝ) ^ 2)) := by
                  rw [Real.mul_rpow zero_le_two hu_pos.le]
                  field_simp [hc_A.ne', hu_pos.ne']
                  ring
              _ ≤ ((C_G * C_A / c_A) * (2 : ℝ) ^ pPlus * ((v : ℝ) / (u : ℝ)) * criticalA u) * 1 := by
                  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                  have hu_ge1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu1
                  have hup_le : (u : ℝ) ^ pPlus ≤ (u : ℝ) ^ (2 : ℕ) := by
                    rw [← Real.rpow_natCast]
                    exact Real.rpow_le_rpow_of_exponent_le hu_ge1 (by push_cast; linarith)
                  have hdiv1 : (u : ℝ) ^ pPlus / (u : ℝ) ^ 2 ≤ 1 :=
                    (div_le_one (pow_pos hu_pos 2)).mpr hup_le
                  linarith
              _ = ((C_G * C_A / c_A) * (2 : ℝ) ^ pPlus * ((v : ℝ) / (u : ℝ))) * criticalA u := by ring
          -- 2. `D_plane`: fiber by `k = max (q i₁).natAbs (q i₂).natAbs ∈ Finset.Icc 1 (2 * u)`
          let k2d (q : Site) : ℕ := max (q i₁).natAbs (q i₂).natAbs
          have hmaps_plane : ∀ q ∈ D_plane, k2d q ∈ Finset.Icc 1 (2 * u) := by
            intro q hq
            obtain ⟨hqDi, hnot0⟩ := Finset.mem_filter.mp hq
            obtain ⟨_, hq2u⟩ := hq_bounds q (Finset.mem_filter.mp hqDi).1
            refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
            · dsimp [k2d]
              by_contra hlt
              have h0 : max (q i₁).natAbs (q i₂).natAbs = 0 := by omega
              apply hnot0
              exact ⟨Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero ((le_max_left _ _).trans h0.le)),
                Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero ((le_max_right _ _).trans h0.le))⟩
            · dsimp [k2d]
              exact max_le
                ((Finset.le_sup (f := fun l : Fin 3 => (q l).natAbs) (Finset.mem_univ i₁)).trans hq2u)
                ((Finset.le_sup (f := fun l : Fin 3 => (q l).natAbs) (Finset.mem_univ i₂)).trans hq2u)
          have hDplane_le :
              ∑ q ∈ D_plane, (B_u.card : ℝ)⁻¹ * plusPair β 0 q ≤
              (8 * (C_G * C_A / (c_A ^ 2 * (2 - pPlus))) * ((v : ℝ) / (u : ℝ))) * criticalA u := by
            rw [← Finset.sum_fiberwise_of_maps_to hmaps_plane]
            have hshell_plane : ∀ k ∈ Finset.Icc 1 (2 * u),
                (∑ q ∈ D_plane.filter (fun q => k2d q = k), (B_u.card : ℝ)⁻¹ * plusPair β 0 q) ≤
                ((2 * (C_G * C_A / c_A ^ 2) * ((v : ℝ) / (u : ℝ) ^ 3) *
                  (2 * (u : ℝ)) ^ pPlus * criticalA u) * (k : ℝ) ^ (1 - pPlus)) := by
              intro k hk
              obtain ⟨hk1, hk2u⟩ := Finset.mem_Icc.mp hk
              have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
              -- Count `(D_plane.filter (k2d = k)).card ≤ (slab i₀).card * (8 * k)`
              let box2d (m0 : ℕ) : Finset (ℤ × ℤ) :=
                Finset.Icc (-(m0 : ℤ)) (m0 : ℤ) ×ˢ Finset.Icc (-(m0 : ℤ)) (m0 : ℤ)
              have hcard_box2d : ∀ m0 : ℕ, (box2d m0).card = (2 * m0 + 1) ^ 2 := fun m0 => by
                dsimp [box2d]
                rw [Finset.card_product, Int.card_Icc]
                have hd : (m0 : ℤ) + 1 - -(m0 : ℤ) = ((2 * m0 + 1 : ℕ) : ℤ) := by push_cast; ring
                rw [hd, Int.toNat_natCast, sq]
              have hcard_2d_shell : ((box2d k \ box2d (k - 1)).card : ℝ) = 8 * (k : ℝ) := by
                have hsub2d : box2d (k - 1) ⊆ box2d k := by
                  rintro ⟨t₁, t₂⟩ ht
                  simp only [box2d, Finset.mem_product, Finset.mem_Icc] at ht ⊢
                  omega
                rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub2d, hcard_box2d, hcard_box2d]
                have hle2 : (2 * (k - 1) + 1) ^ 2 ≤ (2 * k + 1) ^ 2 :=
                  Nat.pow_le_pow_left (by omega) 2
                rw [Nat.cast_sub hle2]
                have hk_sub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1, Nat.cast_one]
                push_cast
                rw [hk_sub]
                ring
              have hcard_fib :
                  ((D_plane.filter (fun q => k2d q = k)).card : ℝ) ≤ (2 * (v : ℝ)) * (8 * (k : ℝ)) := by
                have hinj_f : Set.InjOn (fun q : Site => (q i₀, (q i₁, q i₂)))
                    ((D_plane.filter (fun q => k2d q = k)) : Set Site) := by
                  intro q₁ _ q₂ _ hEq
                  funext j
                  rcases huniv3 j with rfl | rfl | rfl
                  · exact congrArg Prod.fst hEq
                  · exact congrArg (fun p => p.2.1) hEq
                  · exact congrArg (fun p => p.2.2) hEq
                let target_box : Finset (ℤ × (ℤ × ℤ)) :=
                  slab i₀ ×ˢ (box2d k \ box2d (k - 1))
                have hmaps_f : Set.MapsTo (fun q : Site => (q i₀, (q i₁, q i₂)))
                    ((D_plane.filter (fun q => k2d q = k)) : Set Site)
                    (target_box : Set (ℤ × (ℤ × ℤ))) := by
                  intro q hq
                  change (q i₀, (q i₁, q i₂)) ∈ target_box
                  obtain ⟨hqDp, hkq⟩ := Finset.mem_filter.mp hq
                  have hqi0 : q i₀ ∈ slab i₀ :=
                    (Finset.mem_filter.mp (Finset.mem_filter.mp hqDp).1).2
                  refine Finset.mem_product.mpr ⟨hqi0, Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩
                  · dsimp [k2d] at hkq
                    have h1 : |q i₁| ≤ (k : ℤ) :=
                      (Int.abs_eq_natAbs _).trans_le (Int.ofNat_le.mpr ((le_max_left _ _).trans hkq.le))
                    have h2 : |q i₂| ≤ (k : ℤ) :=
                      (Int.abs_eq_natAbs _).trans_le (Int.ofNat_le.mpr ((le_max_right _ _).trans hkq.le))
                    obtain ⟨h1a, h1b⟩ := abs_le.mp h1
                    obtain ⟨h2a, h2b⟩ := abs_le.mp h2
                    exact Finset.mem_product.mpr
                      ⟨Finset.mem_Icc.mpr ⟨h1a, h1b⟩, Finset.mem_Icc.mpr ⟨h2a, h2b⟩⟩
                  · intro hprev
                    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hprev
                    simp only [Finset.mem_Icc] at hp1 hp2
                    have ha1 : (q i₁).natAbs ≤ k - 1 :=
                      Int.ofNat_le.mp ((Int.abs_eq_natAbs _).symm.trans_le (abs_le.mpr hp1))
                    have ha2 : (q i₂).natAbs ≤ k - 1 :=
                      Int.ofNat_le.mp ((Int.abs_eq_natAbs _).symm.trans_le (abs_le.mpr hp2))
                    have : k2d q ≤ k - 1 := max_le ha1 ha2
                    omega
                have hle_nat := Finset.card_le_card_of_injOn _ hmaps_f hinj_f
                calc ((D_plane.filter (fun q => k2d q = k)).card : ℝ)
                    ≤ (target_box.card : ℝ) := Nat.cast_le.mpr hle_nat
                  _ = ((slab i₀).card : ℝ) * ((box2d k \ box2d (k - 1)).card : ℝ) := by
                      dsimp [target_box]; rw [Finset.card_product, Nat.cast_mul]
                  _ ≤ (2 * (v : ℝ)) * (8 * (k : ℝ)) := by
                      rw [hcard_2d_shell]
                      exact mul_le_mul_of_nonneg_right (hslab_card i₀) (by positivity)
              have hpt_k : ∀ q ∈ D_plane.filter (fun q => k2d q = k),
                  (B_u.card : ℝ)⁻¹ * plusPair β 0 q ≤
                  (1 / (8 * (u : ℝ) ^ 3)) *
                    ((C_G * C_A / c_A ^ 2) * ((2 * (u : ℝ)) / (k : ℝ)) ^ pPlus * criticalA u) := by
                intro q hq
                obtain ⟨hqDp, hkq⟩ := Finset.mem_filter.mp hq
                obtain ⟨_, hq2u⟩ := hq_bounds q (Finset.mem_filter.mp (Finset.mem_filter.mp hqDp).1).1
                have hk_le_sup : k ≤ supNorm q := by
                  rw [← hkq]; dsimp [k2d]
                  exact max_le
                    (Finset.le_sup (f := fun l : Fin 3 => (q l).natAbs) (Finset.mem_univ i₁))
                    (Finset.le_sup (f := fun l : Fin 3 => (q l).natAbs) (Finset.mem_univ i₂))
                have hq_ne : q ≠ 0 := by
                  intro h0; subst h0; simp [k2d] at hkq; omega
                have hGq := (hGβ q hq_ne).2
                rw [Nat.min_eq_left (hq2u.trans h2uN)] at hGq
                have hAq_k : criticalA (supNorm q) ≤ c_A⁻¹ * criticalA k := by
                  have h1 := (hA_ratio k (supNorm q) hk1 hk_le_sup).1
                  have hge1 : (1 : ℝ) ≤ (supNorm q : ℝ) / (k : ℝ) :=
                    (one_le_div hk_pos).mpr (Nat.cast_le.mpr hk_le_sup)
                  have hc_le : c_A ≤ criticalA k / criticalA (supNorm q) :=
                    (le_mul_of_one_le_right hc_A.le (Real.one_le_rpow hge1 (by linarith))).trans h1
                  have h2 := (le_div_iff₀ (h.critical.criticalA_pos (supNorm q))).mp hc_le
                  have hm := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hc_A.le)
                  rwa [← mul_assoc, inv_mul_cancel₀ hc_A.ne', one_mul] at hm
                have hAk_2u := (div_le_iff₀ (h.critical.criticalA_pos (2 * u))).mp
                  (hA_ratio k (2 * u) hk1 hk2u).2
                have h2u_cast : ((2 * u : ℕ) : ℝ) = 2 * (u : ℝ) := by push_cast; rfl
                rw [h2u_cast] at hAk_2u
                have hpub : plusPair β 0 q ≤
                    (C_G * C_A / c_A ^ 2) * ((2 * (u : ℝ)) / (k : ℝ)) ^ pPlus * criticalA u := by
                  calc plusPair β 0 q
                      ≤ C_G * criticalA (supNorm q) := hGq
                    _ ≤ C_G * (c_A⁻¹ * criticalA k) :=
                        mul_le_mul_of_nonneg_left hAq_k hC_G.le
                    _ ≤ C_G * (c_A⁻¹ * (C_A * ((2 * (u : ℝ)) / (k : ℝ)) ^ pPlus * criticalA (2 * u))) :=
                        mul_le_mul_of_nonneg_left
                          (mul_le_mul_of_nonneg_left hAk_2u (inv_nonneg.mpr hc_A.le)) hC_G.le
                    _ ≤ C_G * (c_A⁻¹ * (C_A * ((2 * (u : ℝ)) / (k : ℝ)) ^ pPlus * (c_A⁻¹ * criticalA u))) :=
                        mul_le_mul_of_nonneg_left
                          (mul_le_mul_of_nonneg_left
                            (mul_le_mul_of_nonneg_left hA_2u_le (by positivity))
                            (inv_nonneg.mpr hc_A.le)) hC_G.le
                    _ = (C_G * C_A / c_A ^ 2) * ((2 * (u : ℝ)) / (k : ℝ)) ^ pPlus * criticalA u := by
                        field_simp [hc_A.ne']
                exact mul_le_mul hcard_inv_le hpub (hplus_nn q) (by positivity)
              calc ∑ q ∈ D_plane.filter (fun q => k2d q = k), (B_u.card : ℝ)⁻¹ * plusPair β 0 q
                  ≤ ∑ _q ∈ D_plane.filter (fun q => k2d q = k),
                      (1 / (8 * (u : ℝ) ^ 3)) *
                        ((C_G * C_A / c_A ^ 2) * ((2 * (u : ℝ)) / (k : ℝ)) ^ pPlus * criticalA u) :=
                    Finset.sum_le_sum hpt_k
                _ ≤ ((2 * (v : ℝ)) * (8 * (k : ℝ))) *
                      ((1 / (8 * (u : ℝ) ^ 3)) *
                        ((C_G * C_A / c_A ^ 2) * ((2 * (u : ℝ)) / (k : ℝ)) ^ pPlus * criticalA u)) := by
                    rw [Finset.sum_const, nsmul_eq_mul]
                    exact mul_le_mul_of_nonneg_right hcard_fib (by positivity)
                _ = ((2 * (C_G * C_A / c_A ^ 2) * ((v : ℝ) / (u : ℝ) ^ 3) *
                      (2 * (u : ℝ)) ^ pPlus * criticalA u) * (k : ℝ) ^ (1 - pPlus)) := by
                    rw [Real.div_rpow (by positivity) hk_pos.le,
                      div_eq_mul_inv ((2 * (u : ℝ)) ^ pPlus), ← Real.rpow_neg hk_pos.le]
                    have hk1_pow : (k : ℝ) * (k : ℝ) ^ (-pPlus) = (k : ℝ) ^ (1 - pPlus) := by
                      conv_lhs => arg 1; rw [← Real.rpow_one (k : ℝ)]
                      rw [← Real.rpow_add hk_pos]
                      congr 1
                    calc ((2 * (v : ℝ)) * (8 * (k : ℝ))) *
                          ((1 / (8 * (u : ℝ) ^ 3)) *
                            ((C_G * C_A / c_A ^ 2) * ((2 * (u : ℝ)) ^ pPlus * (k : ℝ) ^ (-pPlus)) * criticalA u))
                        = (2 * (C_G * C_A / c_A ^ 2) * ((v : ℝ) / (u : ℝ) ^ 3) *
                            (2 * (u : ℝ)) ^ pPlus * criticalA u) *
                            ((k : ℝ) * (k : ℝ) ^ (-pPlus)) := by
                          field_simp [hu_pos.ne', hc_A.ne']
                      _ = _ := by rw [hk1_pow]
            -- Sum `(k : ℝ) ^ (1 - pPlus)` over `k ∈ Finset.Icc 1 (2 * u)` via `rpow_neg_step_le_diff`
            have htele_sum :
                ∑ k ∈ Finset.Icc 1 (2 * u), (k : ℝ) ^ (1 - pPlus) ≤
                (2 * (u : ℝ)) ^ (2 - pPlus) / (2 - pPlus) := by
              have hstep_all : ∀ k ∈ Finset.Icc 1 (2 * u),
                  (k : ℝ) ^ (1 - pPlus) ≤
                  (((k : ℝ) ^ (2 - pPlus) - ((k - 1 : ℕ) : ℝ) ^ (2 - pPlus)) / (2 - pPlus)) := by
                intro k hk
                have h1 : 1 - pPlus = (2 - pPlus) - 1 := by ring
                rw [h1]
                exact rpow_neg_step_le_diff h2p_pos (by linarith) (Finset.mem_Icc.mp hk).1
              have hsum_ico : ∀ m0 : ℕ,
                  ∑ k ∈ Finset.Icc 1 m0,
                    (((k : ℝ) ^ (2 - pPlus) - ((k - 1 : ℕ) : ℝ) ^ (2 - pPlus)) / (2 - pPlus)) =
                  (m0 : ℝ) ^ (2 - pPlus) / (2 - pPlus) := by
                intro m0
                induction m0 with
                | zero =>
                  have hemp : Finset.Icc 1 0 = ∅ := by decide
                  rw [hemp, Finset.sum_empty, Nat.cast_zero, Real.zero_rpow h2p_pos.ne', zero_div]
                | succ n ih =>
                  have hinsert : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
                    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                  rw [hinsert, Finset.sum_insert (by simp), ih]
                  simp only [Nat.add_sub_cancel]
                  ring
              calc ∑ k ∈ Finset.Icc 1 (2 * u), (k : ℝ) ^ (1 - pPlus)
                  ≤ ∑ k ∈ Finset.Icc 1 (2 * u),
                      (((k : ℝ) ^ (2 - pPlus) - ((k - 1 : ℕ) : ℝ) ^ (2 - pPlus)) / (2 - pPlus)) :=
                    Finset.sum_le_sum hstep_all
                _ = ((2 * u : ℕ) : ℝ) ^ (2 - pPlus) / (2 - pPlus) := hsum_ico (2 * u)
                _ = (2 * (u : ℝ)) ^ (2 - pPlus) / (2 - pPlus) := by push_cast; rfl
            calc ∑ k ∈ Finset.Icc 1 (2 * u),
                  ∑ q ∈ D_plane.filter (fun q => k2d q = k), (B_u.card : ℝ)⁻¹ * plusPair β 0 q
                ≤ ∑ k ∈ Finset.Icc 1 (2 * u),
                    ((2 * (C_G * C_A / c_A ^ 2) * ((v : ℝ) / (u : ℝ) ^ 3) *
                      (2 * (u : ℝ)) ^ pPlus * criticalA u) * (k : ℝ) ^ (1 - pPlus)) :=
                  Finset.sum_le_sum hshell_plane
              _ = (2 * (C_G * C_A / c_A ^ 2) * ((v : ℝ) / (u : ℝ) ^ 3) *
                    (2 * (u : ℝ)) ^ pPlus * criticalA u) *
                    ∑ k ∈ Finset.Icc 1 (2 * u), (k : ℝ) ^ (1 - pPlus) :=
                  (Finset.mul_sum _ _ _).symm
              _ ≤ (2 * (C_G * C_A / c_A ^ 2) * ((v : ℝ) / (u : ℝ) ^ 3) *
                    (2 * (u : ℝ)) ^ pPlus * criticalA u) *
                    ((2 * (u : ℝ)) ^ (2 - pPlus) / (2 - pPlus)) :=
                  mul_le_mul_of_nonneg_left htele_sum (by positivity)
              _ = (8 * (C_G * C_A / (c_A ^ 2 * (2 - pPlus))) * ((v : ℝ) / (u : ℝ))) * criticalA u := by
                  have hcomb_2u : (2 * (u : ℝ)) ^ pPlus * (2 * (u : ℝ)) ^ (2 - pPlus) =
                      4 * (u : ℝ) ^ 2 := by
                    rw [← Real.rpow_add (by positivity),
                      show pPlus + (2 - pPlus) = ((2 : ℕ) : ℝ) by push_cast; ring,
                      Real.rpow_natCast]
                    ring
                  calc (2 * (C_G * C_A / c_A ^ 2) * ((v : ℝ) / (u : ℝ) ^ 3) *
                        (2 * (u : ℝ)) ^ pPlus * criticalA u) *
                        ((2 * (u : ℝ)) ^ (2 - pPlus) / (2 - pPlus))
                      = (2 * (C_G * C_A / (c_A ^ 2 * (2 - pPlus))) * ((v : ℝ) / (u : ℝ) ^ 3) *
                          criticalA u) * ((2 * (u : ℝ)) ^ pPlus * (2 * (u : ℝ)) ^ (2 - pPlus)) := by
                        field_simp [hc_A.ne', h2p_pos.ne', hu_pos.ne']
                    _ = (2 * (C_G * C_A / (c_A ^ 2 * (2 - pPlus))) * ((v : ℝ) / (u : ℝ) ^ 3) *
                          criticalA u) * (4 * (u : ℝ) ^ 2) := by rw [hcomb_2u]
                    _ = (8 * (C_G * C_A / (c_A ^ 2 * (2 - pPlus))) * ((v : ℝ) / (u : ℝ))) * criticalA u := by
                        field_simp [hc_A.ne', h2p_pos.ne', hu_pos.ne']
                        ring
          rw [hsplit_Di]
          linarith [hDzero_le, hDplane_le]
        have h_u_nn : ∀ A B : Finset Site,
            ∑ q ∈ A ∪ B, (B_u.card : ℝ)⁻¹ * plusPair β 0 q ≤
              (∑ q ∈ A, (B_u.card : ℝ)⁻¹ * plusPair β 0 q) +
              (∑ q ∈ B, (B_u.card : ℝ)⁻¹ * plusPair β 0 q) := by
          intro A B
          rw [← Finset.sum_union_inter]
          have : 0 ≤ ∑ q ∈ A ∩ B, (B_u.card : ℝ)⁻¹ * plusPair β 0 q :=
            Finset.sum_nonneg fun q _ => mul_nonneg (inv_nonneg.mpr hBu_card_pos.le) (hplus_nn q)
          linarith
        have h0 := hone_coord 0 1 2 (by decide) (by decide) (by decide)
        have h1 := hone_coord 1 2 0 (by decide) (by decide) (by decide)
        have h2 := hone_coord 2 0 1 (by decide) (by decide) (by decide)
        calc ∑ q ∈ D_set, (B_u.card : ℝ)⁻¹ * plusPair β 0 q
            ≤ ∑ q ∈ D_i 0 ∪ (D_i 1 ∪ D_i 2), (B_u.card : ℝ)⁻¹ * plusPair β 0 q :=
              Finset.sum_le_sum_of_subset_of_nonneg hD_cov fun q _ _ =>
                mul_nonneg (inv_nonneg.mpr hBu_card_pos.le) (hplus_nn q)
          _ ≤ (∑ q ∈ D_i 0, (B_u.card : ℝ)⁻¹ * plusPair β 0 q) +
              (∑ q ∈ D_i 1, (B_u.card : ℝ)⁻¹ * plusPair β 0 q) +
              (∑ q ∈ D_i 2, (B_u.card : ℝ)⁻¹ * plusPair β 0 q) := by
                linarith [h_u_nn (D_i 0) (D_i 1 ∪ D_i 2), h_u_nn (D_i 1) (D_i 2)]
          _ ≤ (C₁ / 2) * ((v : ℝ) / (u : ℝ)) * criticalA u := by
                dsimp [C₁]
                linarith [h0, h1, h2]
      -- Wait: to ensure `2 * u ≤ N` unconditionally, let's check:
      -- If `2 * u ≤ N`, we use `hsdiff_bound`; what if `N < 2 * u` (which only happens if `cstar_loc > 1`)?
      -- Even simpler: let's define `cstar := min 1 cstar_loc` at the start of `lem_A_3_join_shift`!
      -- Let's check: with `cstar = min 1 cstar_loc`, `(C₂ * r : ℝ) ≤ cstar * N ≤ 1 * N = N`,
      -- and `2 * u ≤ 2 * m ≤ 40 * r ≤ 60 * r ≤ C₂ * r ≤ N`, so `2 * u ≤ N` holds ALWAYS!
      -- Let's reindex both sums over `B_u` to `closedCube (z' - y) u` and `closedCube (z' - y') u`:
      have hreindex : ∀ y0 : Site,
          ∑ x ∈ B_u, uniformWeight B_u x * plusPair β y0 x =
          ∑ q ∈ closedCube (z' - y0) u, (B_u.card : ℝ)⁻¹ * plusPair β 0 q := by
        intro y0
        refine Finset.sum_bij (fun x _ => x - y0)
          (fun x hx => by
            simp only [B_u, closedCube, Fintype.mem_piFinset, Finset.mem_Icc] at hx ⊢
            intro i; have := hx i; simp only [Pi.sub_apply]; omega)
          (fun x₁ _ x₂ _ hEq => sub_left_inj.mp hEq)
          (fun q hq => ⟨q + y0, by
            simp only [B_u, closedCube, Fintype.mem_piFinset, Finset.mem_Icc] at hq ⊢
            intro i; have := hq i; simp only [Pi.sub_apply, Pi.add_apply] at this ⊢; omega,
            add_sub_cancel_right q y0⟩)
          (fun x hx => by
            have htr := (htrans 0 (x - y0) y0).1
            rw [zero_add, sub_add_cancel] at htr
            simp only [uniformWeight, hx, ↓reduceIte, htr])
      rw [hreindex y, hreindex y']
      let Q₁ := closedCube (z' - y) u
      let Q₂ := closedCube (z' - y') u
      have h0_Q1 : (0 : Site) ∈ Q₁ := by
        simp only [Q₁, closedCube, Fintype.mem_piFinset, Finset.mem_Icc]
        simp only [closedCube, Fintype.mem_piFinset, Finset.mem_Icc] at hy_Bu
        intro i; have := hy_Bu i; simp only [Pi.zero_apply, Pi.sub_apply]; omega
      have h0_Q2 : (0 : Site) ∈ Q₂ := by
        simp only [Q₂, closedCube, Fintype.mem_piFinset, Finset.mem_Icc]
        simp only [closedCube, Fintype.mem_piFinset, Finset.mem_Icc] at hy'_Bu
        intro i; have := hy'_Bu i; simp only [Pi.zero_apply, Pi.sub_apply]; omega
      have hnorm_neg_site : ∀ w : Site, supNorm (-w) = supNorm w := fun w => by
        unfold supNorm
        congr 1; funext i
        exact Int.natAbs_neg (w i)
      have hdist_Q : supDist (z' - y) (z' - y') ≤ 2 * v := by
        have hsub_eq : (z' - y) - (z' - y') = -(y - y') := by abel
        unfold supDist
        rw [hsub_eq, hnorm_neg_site]
        exact hyy'_dist
      have hdiff_sdiff :
          (∑ q ∈ Q₁, (B_u.card : ℝ)⁻¹ * plusPair β 0 q) -
            (∑ q ∈ Q₂, (B_u.card : ℝ)⁻¹ * plusPair β 0 q) =
          (∑ q ∈ Q₁ \ Q₂, (B_u.card : ℝ)⁻¹ * plusPair β 0 q) -
            (∑ q ∈ Q₂ \ Q₁, (B_u.card : ℝ)⁻¹ * plusPair β 0 q) := by
        have ha1 : (∑ q ∈ Q₁ \ Q₂, (B_u.card : ℝ)⁻¹ * plusPair β 0 q) +
            (∑ q ∈ Q₁ ∩ Q₂, (B_u.card : ℝ)⁻¹ * plusPair β 0 q) =
            ∑ q ∈ Q₁, (B_u.card : ℝ)⁻¹ * plusPair β 0 q := by
          rw [← Finset.sum_union (Finset.disjoint_sdiff_inter Q₁ Q₂), Finset.sdiff_union_inter]
        have ha2 : (∑ q ∈ Q₂ \ Q₁, (B_u.card : ℝ)⁻¹ * plusPair β 0 q) +
            (∑ q ∈ Q₁ ∩ Q₂, (B_u.card : ℝ)⁻¹ * plusPair β 0 q) =
            ∑ q ∈ Q₂, (B_u.card : ℝ)⁻¹ * plusPair β 0 q := by
          rw [Finset.inter_comm Q₁ Q₂,
            ← Finset.sum_union (Finset.disjoint_sdiff_inter Q₂ Q₁), Finset.sdiff_union_inter]
        linarith
      rw [hdiff_sdiff]
      calc |(∑ q ∈ Q₁ \ Q₂, (B_u.card : ℝ)⁻¹ * plusPair β 0 q) -
              (∑ q ∈ Q₂ \ Q₁, (B_u.card : ℝ)⁻¹ * plusPair β 0 q)|
          ≤ |∑ q ∈ Q₁ \ Q₂, (B_u.card : ℝ)⁻¹ * plusPair β 0 q| +
              |∑ q ∈ Q₂ \ Q₁, (B_u.card : ℝ)⁻¹ * plusPair β 0 q| := abs_sub _ _
        _ = (∑ q ∈ Q₁ \ Q₂, (B_u.card : ℝ)⁻¹ * plusPair β 0 q) +
              (∑ q ∈ Q₂ \ Q₁, (B_u.card : ℝ)⁻¹ * plusPair β 0 q) := by
            have hplus_nn : ∀ q : Site, 0 ≤ (B_u.card : ℝ)⁻¹ * plusPair β 0 q := fun q => by
              refine mul_nonneg (inv_nonneg.mpr hBu_card_pos.le) ?_
              have := hT_nn 0 q; unfold truncPair at this; linarith [sq_nonneg (spontMag β)]
            rw [abs_of_nonneg (Finset.sum_nonneg fun q _ => hplus_nn q),
              abs_of_nonneg (Finset.sum_nonneg fun q _ => hplus_nn q)]
        _ ≤ (C₁ / 2) * ((v : ℝ) / (u : ℝ)) * criticalA u +
              (C₁ / 2) * ((v : ℝ) / (u : ℝ)) * criticalA u :=
            add_le_add
              (hsdiff_bound (z' - y) (z' - y') h0_Q1 h0_Q2 hdist_Q h2u_le_N)
              (hsdiff_bound (z' - y') (z' - y) h0_Q2 h0_Q1
                (by
                  unfold supDist at hdist_Q ⊢
                  have hneg : (z' - y') - (z' - y) = -((z' - y) - (z' - y')) := by abel
                  rwa [hneg, hnorm_neg_site])
                h2u_le_N)
        _ = C₁ * ((v : ℝ) / (u : ℝ)) * criticalA u := by ring
  -- Step D: Combine via `AppA1JoiningCore.lem_A_3_shift_bound`
  have hdiff_tot :
      |F.pairMeasure (fun a => if a = vy then 1 else 0) α_Bu -
       F.pairMeasure (fun a => if a = vy' then 1 else 0) α_Bu| ≤
      C₁ * ((v : ℝ) / (u : ℝ)) * criticalA u + C₂_err * criticalA (C₂ * r) := by
    have h1 := hF_to_plus y vy hy_Bu hιy
    have h2 := hF_to_plus y' vy' hy'_Bu hιy'
    have htri :
        |F.pairMeasure (fun a => if a = vy then 1 else 0) α_Bu -
         F.pairMeasure (fun a => if a = vy' then 1 else 0) α_Bu| ≤
        |F.pairMeasure (fun a => if a = vy then 1 else 0) α_Bu -
          ∑ x ∈ B_u, uniformWeight B_u x * plusPair β y x| +
        |(∑ x ∈ B_u, uniformWeight B_u x * plusPair β y x) -
          (∑ x ∈ B_u, uniformWeight B_u x * plusPair β y' x)| +
        |F.pairMeasure (fun a => if a = vy' then 1 else 0) α_Bu -
          ∑ x ∈ B_u, uniformWeight B_u x * plusPair β y' x| := by
      set A1 := F.pairMeasure (fun a => if a = vy then 1 else 0) α_Bu
      set B1 := ∑ x ∈ B_u, uniformWeight B_u x * plusPair β y x
      set B2 := ∑ x ∈ B_u, uniformWeight B_u x * plusPair β y' x
      set A2 := F.pairMeasure (fun a => if a = vy' then 1 else 0) α_Bu
      calc |A1 - A2| = |(A1 - B1) + ((B1 - B2) - (A2 - B2))| := by ring_nf
        _ ≤ |A1 - B1| + |(B1 - B2) - (A2 - B2)| := abs_add_le _ _
        _ ≤ |A1 - B1| + (|B1 - B2| + |A2 - B2|) := add_le_add le_rfl (abs_sub _ _)
        _ = |A1 - B1| + |B1 - B2| + |A2 - B2| := by ring
    dsimp [C₂_err]
    linarith [htri, h1, h2, hshift_plus]
  have hm1 : 1 ≤ m := by
    rw [hm_eq]
    exact le_trans hu1 (Nat.le_mul_of_pos_left u (Nat.two_pow_pos j))
  have hbig_le : criticalA (C₂ * r) ≤ C₃_big * criticalA m := by
    have hm_C2r : m ≤ C₂ * r := by omega
    have h1 := (hA_ratio m (C₂ * r) hm1 hm_C2r).1
    have hge1 : (1 : ℝ) ≤ ((C₂ * r : ℕ) : ℝ) / (m : ℝ) :=
      (one_le_div (Nat.cast_pos.mpr (by omega))).mpr (Nat.cast_le.mpr hm_C2r)
    have hc_le : c_A ≤ criticalA m / criticalA (C₂ * r) :=
      (le_mul_of_one_le_right hc_A.le (Real.one_le_rpow hge1 (by linarith))).trans h1
    have h2 := (le_div_iff₀ (h.critical.criticalA_pos (C₂ * r))).mp hc_le
    have hm := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hc_A.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hc_A.ne', one_mul] at hm
  have hrat_m_u : criticalA m ≤ C₄_rat * (2 : ℝ) ^ (-(pMinus * (j : ℝ))) * criticalA u := by
    have hu_le_m : u ≤ m := by
      rw [hm_eq]
      exact Nat.le_mul_of_pos_left u (Nat.two_pow_pos j)
    have h1 := (hA_ratio u m hu1 hu_le_m).1
    have hquot_eq : (m : ℝ) / (u : ℝ) = (2 : ℝ) ^ (j : ℝ) := by
      rw [hm_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
        mul_div_cancel_right₀ _ hu_pos.ne', Real.rpow_natCast]
    rw [hquot_eq, ← Real.rpow_mul zero_le_two, mul_comm (j : ℝ) pMinus] at h1
    have hpow_pos : 0 < c_A * (2 : ℝ) ^ (pMinus * (j : ℝ)) :=
      mul_pos hc_A (Real.rpow_pos_of_pos two_pos _)
    have hmul1 : (c_A * (2 : ℝ) ^ (pMinus * (j : ℝ))) * criticalA m ≤ criticalA u :=
      (le_div_iff₀ hAm_pos).mp h1
    have hcoeff_eq : (c_A * (2 : ℝ) ^ (pMinus * (j : ℝ))) *
        (C₄_rat * (2 : ℝ) ^ (-(pMinus * (j : ℝ)))) = 1 := by
      dsimp [C₄_rat]
      have h2eq : (2 : ℝ) ^ (pMinus * (j : ℝ)) * (2 : ℝ) ^ (-(pMinus * (j : ℝ))) = 1 := by
        rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
      calc (c_A * (2 : ℝ) ^ (pMinus * (j : ℝ))) * (c_A⁻¹ * (2 : ℝ) ^ (-(pMinus * (j : ℝ))))
          = (c_A * c_A⁻¹) * ((2 : ℝ) ^ (pMinus * (j : ℝ)) * (2 : ℝ) ^ (-(pMinus * (j : ℝ)))) := by ring
        _ = 1 := by rw [mul_inv_cancel₀ hc_A.ne', h2eq, one_mul]
    have hmul2 := mul_le_mul_of_nonneg_left hmul1
      (by dsimp [C₄_rat]; positivity : 0 ≤ C₄_rat * (2 : ℝ) ^ (-(pMinus * (j : ℝ))))
    have hl : (C₄_rat * (2 : ℝ) ^ (-(pMinus * (j : ℝ)))) *
        ((c_A * (2 : ℝ) ^ (pMinus * (j : ℝ))) * criticalA m) = criticalA m := by
      calc (C₄_rat * (2 : ℝ) ^ (-(pMinus * (j : ℝ)))) *
            ((c_A * (2 : ℝ) ^ (pMinus * (j : ℝ))) * criticalA m)
          = ((c_A * (2 : ℝ) ^ (pMinus * (j : ℝ))) *
              (C₄_rat * (2 : ℝ) ^ (-(pMinus * (j : ℝ))))) * criticalA m := by ring
        _ = criticalA m := by rw [hcoeff_eq, one_mul]
    rw [hl] at hmul2
    exact hmul2.trans_eq (by ring)
  have hcore := AppA1JoiningCore.lem_A_3_shift_bound
    (by dsimp [C₁]; positivity) (by dsimp [C₂_err]; positivity)
    (by dsimp [C₃_big]; positivity) (by dsimp [C₄_rat]; positivity)
    hAu_pos.le hAm_pos.le (div_nonneg (Nat.cast_nonneg v) hu_pos.le)
    hdiff_tot hbig_le hrat_m_u
  exact hcore.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right 1 _) (by positivity)) hAu_pos.le)

/-! #### 4.3 Finite-Graph Random-Current Bilinear Switching, Ghost Graphs, and Subcube Helpers -/

/-- Pushforward of a site weight `w : Site → ℝ` supported on `Q : Finset Site` along `ι : Site → Option V`. -/
noncomputable def embeddedWeight {V : Type*} [DecidableEq V]
    (ι : Site → Option V) (Q : Finset Site) (w : Site → ℝ) (v : V) : ℝ :=
  ∑ x ∈ Q, if ι x = some v then w x else 0

/-- Pushforward of `uniformWeight Q` along `ι : Site → Option V`. -/
noncomputable def embeddedUniform {V : Type*} [DecidableEq V]
    (ι : Site → Option V) (Q : Finset Site) : V → ℝ :=
  embeddedWeight ι Q (uniformWeight Q)

theorem embeddedWeight_nonneg {V : Type*} [DecidableEq V]
    (ι : Site → Option V) (Q : Finset Site) (w : Site → ℝ)
    (hw : ∀ x ∈ Q, 0 ≤ w x) (v : V) :
    0 ≤ embeddedWeight ι Q w v :=
  Finset.sum_nonneg fun x hx => by
    split_ifs
    · exact hw x hx
    · exact le_rfl

theorem embeddedUniform_nonneg {V : Type*} [DecidableEq V]
    (ι : Site → Option V) (Q : Finset Site) (v : V) :
    0 ≤ embeddedUniform ι Q v :=
  embeddedWeight_nonneg ι Q (uniformWeight Q)
    (fun x hx => by
      simp only [uniformWeight, hx, ↓reduceIte]
      exact inv_nonneg.mpr (Nat.cast_nonneg _)) v

theorem embeddedUniform_sum_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    (ι : Site → Option V) (Q : Finset Site) (hQ : Q.Nonempty)
    (hemb : ∀ x ∈ Q, (ι x).isSome) :
    ∑ v : V, embeddedUniform ι Q v = 1 := by
  unfold embeddedUniform embeddedWeight
  rw [Finset.sum_comm]
  have hpt : ∀ x ∈ Q, (∑ v : V, if ι x = some v then uniformWeight Q x else 0) = (Q.card : ℝ)⁻¹ := by
    intro x hx
    let vx : V := (ι x).get (hemb x hx)
    have hιx : ι x = some vx := (Option.some_get (hemb x hx)).symm
    rw [Finset.sum_eq_single vx
      (fun v _ hv => by
        have hne : ι x ≠ some v := fun hEq => hv (Option.some.inj (hEq.symm.trans hιx))
        simp only [hne, ↓reduceIte])
      (fun h0 => absurd (Finset.mem_univ _) h0)]
    simp only [hιx, uniformWeight, hx, ↓reduceIte]
  rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
  have hcard_pos : (0 : ℝ) < (Q.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hQ)
  exact mul_inv_cancel₀ hcard_pos.ne'

/-- Monotonicity of `IsHomogeneousInCube`: if `F` is homogeneous in `closedCube z R` and
`closedCube z' R' ⊆ closedCube z R` (with `1 ≤ R'`), then `F` is homogeneous in `closedCube z' R'`. -/
theorem isHomogeneousInCube_mono {V : Type*} [Fintype V] [DecidableEq V]
    {F : FiniteGraph V} {ι : Site → Option V} {β : ℝ} {z z' : Site} {R R' : ℕ}
    (hR' : 1 ≤ R')
    (hsub : closedCube z' R' ⊆ closedCube z R)
    (hHom : IsHomogeneousInCube F ι β z R) :
    IsHomogeneousInCube F ι β z' R' where
  emb_some x hx := hHom.emb_some x (hsub hx)
  emb_inj x hx y hy hEq := hHom.emb_inj x (hsub hx) y (hsub hy) hEq
  interior_bonds x hlt vx hιx w := by
    have hx_pred : x ∈ closedCube z' (R' - 1) :=
      (mem_closedCube_iff_supDist z' x (R' - 1)).mpr (by omega)
    have hlt_R : supDist x z < R := by
      -- Since `x ∈ closedCube z' (R' - 1)`, all neighbors `x ± e_i` lie in `closedCube z' R' ⊆ closedCube z R`,
      -- so `|x i - z i| + 1 ≤ R`, hence `supDist x z ≤ R - 1 < R`!
      have hcoord : ∀ i : Fin 3, ((x - z) i).natAbs < R := by
        intro i
        let y_plus : Site := x + Pi.single i 1
        let y_minus : Site := x + Pi.single i (-1)
        have hadj_p : Adjacent x y_plus := by
          unfold Adjacent
          rw [Finset.sum_eq_single i
            (fun j _ hj => by simp [y_plus, hj])
            (fun h0 => absurd (Finset.mem_univ _) h0)]
          simp [y_plus]
        have hadj_m : Adjacent x y_minus := by
          unfold Adjacent
          rw [Finset.sum_eq_single i
            (fun j _ hj => by simp [y_minus, hj])
            (fun h0 => absurd (Finset.mem_univ _) h0)]
          simp [y_minus]
        have hyp : y_plus ∈ closedCube z R :=
          hsub (AppA1Local261GProof.adjacent_mem_closedCube_of_pred hR' hx_pred hadj_p)
        have hym : y_minus ∈ closedCube z R :=
          hsub (AppA1Local261GProof.adjacent_mem_closedCube_of_pred hR' hx_pred hadj_m)
        simp only [closedCube, Fintype.mem_piFinset, Finset.mem_Icc] at hyp hym
        have hp_i := hyp i
        have hm_i := hym i
        simp only [y_plus, y_minus, Pi.add_apply, Pi.single_eq_same] at hp_i hm_i
        have habs : |x i - z i| ≤ (R : ℤ) - 1 := abs_le.mpr ⟨by omega, by omega⟩
        have hR_pos : 1 ≤ R := by omega
        have hnat : ((x - z) i).natAbs ≤ R - 1 :=
          Int.ofNat_le.mp ((Int.abs_eq_natAbs (x i - z i)).symm.trans_le
            (habs.trans (by omega : (R : ℤ) - 1 ≤ ((R - 1 : ℕ) : ℤ))))
        omega
      have hR_pos : 1 ≤ R := by
        have := hcoord 0; omega
      have hsup : supDist x z ≤ R - 1 := by
        unfold supDist supNorm
        exact Finset.sup_le fun i _ => Nat.le_sub_one_of_lt (hcoord i)
      omega
    rw [hHom.interior_bonds x hlt_R vx hιx w]
    have hiff : (∃ y ∈ closedCube z R, ι y = some w ∧ Adjacent x y) ↔
        (∃ y ∈ closedCube z' R', ι y = some w ∧ Adjacent x y) := by
      refine ⟨fun ⟨y, _, hιy, hadj⟩ =>
        ⟨y, AppA1Local261GProof.adjacent_mem_closedCube_of_pred hR' hx_pred hadj, hιy, hadj⟩,
        fun ⟨y, hy', hιy, hadj⟩ => ⟨y, hsub hy', hιy, hadj⟩⟩
    by_cases h : ∃ y ∈ closedCube z' R', ι y = some w ∧ Adjacent x y
    · have h1 : ∃ y ∈ closedCube z R, ι y = some w ∧ Adjacent x y := hiff.mpr h
      simp only [h, h1, ↓reduceIte]
    · have h1 : ¬ ∃ y ∈ closedCube z R, ι y = some w ∧ Adjacent x y := fun hc => h (hiff.mp hc)
      simp only [h, h1, ↓reduceIte]

/-- Bilinear random-current component weight `W_F(α, β)(D) = ∑_{a, b} α a * β b * W_F(a, b)(D)`. -/
noncomputable def compWeightMeasure {V : Type*} [Fintype V] [DecidableEq V]
    {F : FiniteGraph V} (rc : RandomCurrentModel F) (α β : V → ℝ) (D : Finset V) : ℝ :=
  ∑ a : V, ∑ b : V, α a * β b * rc.compWeight a b D

theorem pairDeleted_bounds {V : Type*} [Fintype V] [DecidableEq V]
    (F : FiniteGraph V) (D : Finset V) (u w : V) :
    0 ≤ F.pairDeleted D u w ∧ F.pairDeleted D u w ≤ F.pair u w ∧ F.pairDeleted D u w ≤ 1 := by
  unfold FiniteGraph.pairDeleted
  by_cases hD : u ∈ D ∨ w ∈ D
  · simp only [hD, ↓reduceIte]
    have hsp : (spinProd (Pi.single u 1 + Pi.single w 1) : (V → Bool) → ℝ) =
        (fun σ => spin (σ u) * spin (σ w)) := by
      funext σ; rw [spinProd_add, spinProd_single, spinProd_single]
    refine ⟨le_rfl, ?_, zero_le_one⟩
    unfold FiniteGraph.pair FiniteGraph.expect
    rw [← hsp]
    exact gibbsMean_spinProd_nonneg F.J F.nonneg (fun _ => 0) (fun _ => le_rfl) _
  · simp only [hD, ↓reduceIte]
    let J' := F.deleteVertices D
    have hsp : (spinProd (Pi.single u 1 + Pi.single w 1) : (V → Bool) → ℝ) =
        (fun σ => spin (σ u) * spin (σ w)) := by
      funext σ; rw [spinProd_add, spinProd_single, spinProd_single]
    have hJF : J'.IsSubgraph F := fun a b => by
      dsimp [J', FiniteGraph.deleteVertices]
      split_ifs; exact F.nonneg a b; exact le_rfl
    refine ⟨?_, ?_, ?_⟩
    · unfold FiniteGraph.pair FiniteGraph.expect
      rw [← hsp]
      exact gibbsMean_spinProd_nonneg J'.J J'.nonneg (fun _ => 0) (fun _ => le_rfl) _
    · unfold FiniteGraph.pair FiniteGraph.expect
      rw [← hsp]
      exact gibbsMean_spinProd_mono J'.J F.J J'.nonneg hJF
        (fun _ => 0) (fun _ => 0) (fun _ => le_rfl) (fun _ => le_rfl) _
    · unfold FiniteGraph.pair FiniteGraph.expect
      have hle1 : ∀ σ : V → Bool, spin (σ u) * spin (σ w) ≤ (1 : ℝ) := fun σ => by
        cases σ u <;> cases σ w <;> norm_num [spin]
      exact (gibbsMean_mono J'.J (fun _ => 0) hle1).trans_eq (gibbsMean_const J'.J (fun _ => 0) 1)

theorem rc_M_bounds {V : Type*} [Fintype V] [DecidableEq V]
    {F : FiniteGraph V} (rc : RandomCurrentModel F) (a b a' b' : V) :
    0 ≤ rc.M a b a' b' ∧ rc.M a b a' b' ≤ F.pair a b := by
  unfold RandomCurrentModel.M
  constructor
  · exact Finset.sum_nonneg fun D _ =>
      mul_nonneg (rc.compWeight_nonneg a b D) (pairDeleted_bounds F D a' b').1
  · calc ∑ D : Finset V, rc.compWeight a b D * F.pairDeleted D a' b'
        ≤ ∑ D : Finset V, rc.compWeight a b D * 1 :=
          Finset.sum_le_sum fun D _ =>
            mul_le_mul_of_nonneg_left (pairDeleted_bounds F D a' b').2.2 (rc.compWeight_nonneg a b D)
      _ = F.pair a b := by simp only [mul_one, rc.compWeight_sum_eq_pair]

/-- **Unconditional Bilinear Random-Current Switching Identity (from eq. `(A.1)`):**
For any `F : FiniteGraph V`, `rc : RandomCurrentModel F`, pair weight `η : V → V → ℝ`, and
linear weights `α₁, α₂ : V → ℝ`:
`F.cov (fun σ => linearSpin α₁ σ * linearSpin α₂ σ) (fun σ => ∑ x, ∑ y, η x y * (spin (σ x) * spin (σ y))) =`
`(∑ x, ∑ y, ∑ a, ∑ b, η x y * α₁ a * α₂ b * rc.M x a y b) +`
`(∑ x, ∑ y, ∑ a, ∑ b, η x y * α₂ a * α₁ b * rc.M x a y b)`. -/
theorem switching_cov_bilinear {V : Type*} [Fintype V] [DecidableEq V]
    {F : FiniteGraph V} (rc : RandomCurrentModel F)
    (η : V → V → ℝ) (α₁ α₂ : V → ℝ) :
    F.cov (fun σ => linearSpin α₁ σ * linearSpin α₂ σ)
      (fun σ => ∑ x : V, ∑ y : V, η x y * (spin (σ x) * spin (σ y))) =
    (∑ x : V, ∑ y : V, ∑ a : V, ∑ b : V, η x y * α₁ a * α₂ b * rc.M x a y b) +
    (∑ x : V, ∑ y : V, ∑ a : V, ∑ b : V, η x y * α₂ a * α₁ b * rc.M x a y b) := by
  have hcov_lin_r : ∀ (g : (V → Bool) → ℝ) (w : V → V → ℝ) (h : V → V → (V → Bool) → ℝ),
      F.cov g (fun σ => ∑ x : V, ∑ y : V, w x y * h x y σ) =
      ∑ x : V, ∑ y : V, w x y * F.cov g (h x y) := by
    intro g w h
    unfold FiniteGraph.cov gibbsCov
    have h1 : gibbsMean F.J (fun _ => 0)
        (fun σ => g σ * ∑ x : V, ∑ y : V, w x y * h x y σ) =
        ∑ x : V, ∑ y : V, w x y * gibbsMean F.J (fun _ => 0) (fun σ => g σ * h x y σ) := by
      have hf : (fun σ : V → Bool => g σ * ∑ x : V, ∑ y : V, w x y * h x y σ) =
          (fun σ => ∑ x : V, ∑ y : V, w x y * (g σ * h x y σ)) := by
        funext σ; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring
      rw [hf, gibbsMean_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [gibbsMean_sum]
      exact Finset.sum_congr rfl fun y _ => gibbsMean_const_mul F.J (fun _ => 0) _ _
    have h2 : gibbsMean F.J (fun _ => 0) (fun σ => ∑ x : V, ∑ y : V, w x y * h x y σ) =
        ∑ x : V, ∑ y : V, w x y * gibbsMean F.J (fun _ => 0) (h x y) := by
      rw [gibbsMean_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [gibbsMean_sum]
      exact Finset.sum_congr rfl fun y _ => gibbsMean_const_mul F.J (fun _ => 0) _ _
    rw [h1, h2, Finset.mul_sum]
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have hcov_symm : ∀ f g : (V → Bool) → ℝ, F.cov f g = F.cov g f := fun f g => by
    unfold FiniteGraph.cov gibbsCov
    have hfg : (fun σ : V → Bool => f σ * g σ) = (fun σ => g σ * f σ) := funext fun _ => mul_comm _ _
    rw [hfg, mul_comm (gibbsMean _ _ f)]
  have hS_eq : (fun σ : V → Bool => linearSpin α₁ σ * linearSpin α₂ σ) =
      (fun σ => ∑ a : V, ∑ b : V, (α₁ a * α₂ b) * (spin (σ a) * spin (σ b))) := by
    funext σ
    unfold linearSpin
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [hcov_lin_r]
  have hinner : ∀ x y : V,
      η x y * F.cov (fun σ => linearSpin α₁ σ * linearSpin α₂ σ)
        (fun σ => spin (σ x) * spin (σ y)) =
      (∑ a : V, ∑ b : V, η x y * α₁ a * α₂ b * rc.M x a y b) +
      (∑ a : V, ∑ b : V, η x y * α₂ a * α₁ b * rc.M x a y b) := by
    intro x y
    rw [hcov_symm, hS_eq, hcov_lin_r, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    have hsw : ∀ a b : V,
        η x y * ((α₁ a * α₂ b) *
          F.cov (fun σ => spin (σ x) * spin (σ y)) (fun σ => spin (σ a) * spin (σ b))) =
        η x y * α₁ a * α₂ b * rc.M x a y b + η x y * α₁ a * α₂ b * rc.M x b y a := by
      intro a b
      rw [rc.switching_cov x y a b]
      unfold RandomCurrentModel.M
      ring
    simp_rw [hsw, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
  simp_rw [hinner, Finset.sum_add_distrib]

/-- Two-copy Cauchy–Schwarz inequality and `E[(d_π)^2] = (1/2) G_F(π, π)`,
`E[(d_π)^4] ≤ 48 * exp(1/2) * G_F(π, π)^2` (used in Lemmas A.5 and A.6). -/
theorem twoCopyMean_cs_and_moments {V : Type} [Fintype V] [DecidableEq V]
    (F : FiniteGraph V) :
    (∀ A B : (V → Bool) × (V → Bool) → ℝ,
      twoCopyMean F.J (fun _ => 0) (fun p => |A p * B p|) ≤
        √(twoCopyMean F.J (fun _ => 0) (fun p => A p ^ 2)) *
        √(twoCopyMean F.J (fun _ => 0) (fun p => B p ^ 2))) ∧
    (∀ π : V → ℝ,
      twoCopyMean F.J (fun _ => 0) (fun p => (∑ i : V, π i * pqQ p.1 p.2 i) ^ 2) =
        (1 / 2 : ℝ) * F.pairMeasure π π) ∧
    (∀ π : V → ℝ, (∀ i, 0 ≤ π i) →
      twoCopyMean F.J (fun _ => 0) (fun p => (∑ i : V, π i * pqQ p.1 p.2 i) ^ 4) ≤
        48 * Real.exp (1 / 2 : ℝ) * (F.pairMeasure π π) ^ 2) := by
  let Z := partitionFn F.J (fun _ => 0)
  have hZ_pos : 0 < Z := partitionFn_pos F.J (fun _ => 0)
  have hZZ_pos : 0 < Z * Z := mul_pos hZ_pos hZ_pos
  -- 1. Two-copy Cauchy–Schwarz
  have hcs : ∀ A B : (V → Bool) × (V → Bool) → ℝ,
      twoCopyMean F.J (fun _ => 0) (fun p => |A p * B p|) ≤
        √(twoCopyMean F.J (fun _ => 0) (fun p => A p ^ 2)) *
        √(twoCopyMean F.J (fun _ => 0) (fun p => B p ^ 2)) := by
    intro A B
    let w (p : (V → Bool) × (V → Bool)) : ℝ :=
      weight F.J (fun _ => 0) p.1 * weight F.J (fun _ => 0) p.2 / (Z * Z)
    have hw_nn : ∀ p, 0 ≤ w p := fun p =>
      div_nonneg (mul_nonneg (weight_pos _ _ p.1).le (weight_pos _ _ p.2).le) hZZ_pos.le
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun p => √(w p) * |A p|) (fun p => √(w p) * |B p|)
    have hlhs : (∑ p, (√(w p) * |A p|) * (√(w p) * |B p|)) =
        twoCopyMean F.J (fun _ => 0) (fun p => |A p * B p|) := by
      unfold twoCopyMean
      symm
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hmul : (√(w p) * |A p|) * (√(w p) * |B p|) = (√(w p)) ^ 2 * (|A p| * |B p|) := by ring
      rw [hmul, Real.sq_sqrt (hw_nn p), ← abs_mul]
      dsimp [w, Z]; ring
    have hrhs1 : (∑ p, (√(w p) * |A p|) ^ 2) =
        twoCopyMean F.J (fun _ => 0) (fun p => A p ^ 2) := by
      unfold twoCopyMean
      symm
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [mul_pow, Real.sq_sqrt (hw_nn p), sq_abs]
      dsimp [w, Z]; ring
    have hrhs2 : (∑ p, (√(w p) * |B p|) ^ 2) =
        twoCopyMean F.J (fun _ => 0) (fun p => B p ^ 2) := by
      unfold twoCopyMean
      symm
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [mul_pow, Real.sq_sqrt (hw_nn p), sq_abs]
      dsimp [w, Z]; ring
    rw [hlhs, hrhs1, hrhs2] at h1
    have hnn_lhs : 0 ≤ twoCopyMean F.J (fun _ => 0) (fun p => |A p * B p|) := by
      unfold twoCopyMean
      exact div_nonneg (Finset.sum_nonneg fun p _ =>
        mul_nonneg (mul_nonneg (weight_pos _ _ p.1).le (weight_pos _ _ p.2).le) (abs_nonneg _)) hZZ_pos.le
    have hnn_A : 0 ≤ twoCopyMean F.J (fun _ => 0) (fun p => A p ^ 2) := by
      unfold twoCopyMean
      exact div_nonneg (Finset.sum_nonneg fun p _ =>
        mul_nonneg (mul_nonneg (weight_pos _ _ p.1).le (weight_pos _ _ p.2).le) (sq_nonneg _)) hZZ_pos.le
    rw [← Real.sqrt_sq hnn_lhs, ← Real.sqrt_mul hnn_A]
    exact Real.sqrt_le_sqrt h1
  -- Helper: `secondMoment F.J π = F.pairMeasure π π` and `gibbsMean F.J 0 (linearSpin π) = 0`
  have hsec_eq : ∀ π : V → ℝ, secondMoment F.J π = F.pairMeasure π π := by
    intro π
    unfold secondMoment FiniteGraph.pairMeasure FiniteGraph.pair FiniteGraph.expect
    have hsq : (fun σ : V → Bool => linearSpin π σ ^ 2) =
        (fun σ => ∑ u : V, ∑ w : V, (π u * π w) * (spin (σ u) * spin (σ w))) := by
      funext σ; unfold linearSpin; rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ => by ring
    rw [hsq, gibbsMean_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [gibbsMean_sum]
    exact Finset.sum_congr rfl fun w _ => gibbsMean_const_mul F.J (fun _ => 0) _ _
  have hmean0 : ∀ π : V → ℝ, ∑ σ : V → Bool, weight F.J (fun _ => 0) σ * linearSpin π σ = 0 := by
    intro π
    have h0 : gibbsMean F.J (fun _ => 0) (linearSpin π) = 0 := by
      rw [gibbsMean_linearSpin]
      simp [spinMean_zero_field]
    unfold gibbsMean at h0
    exact (div_eq_zero_iff.mp h0).resolve_right hZ_pos.ne'
  have hd_eq : ∀ (π : V → ℝ) (σ τ : V → Bool),
      (∑ i : V, π i * pqQ σ τ i) = (1 / 2 : ℝ) * (linearSpin π σ - linearSpin π τ) := by
    intro π σ τ
    unfold linearSpin pqQ
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  -- 2. Second moment of `d_π`
  have hmom2 : ∀ π : V → ℝ,
      twoCopyMean F.J (fun _ => 0) (fun p => (∑ i : V, π i * pqQ p.1 p.2 i) ^ 2) =
        (1 / 2 : ℝ) * F.pairMeasure π π := by
    intro π
    rw [← hsec_eq π]
    unfold twoCopyMean secondMoment gibbsMean
    rw [Fintype.sum_prod_type]
    have hpt : ∀ σ τ : V → Bool,
        weight F.J (fun _ => 0) σ * weight F.J (fun _ => 0) τ * (∑ i : V, π i * pqQ σ τ i) ^ 2 =
        (1 / 4 : ℝ) *
          ((weight F.J (fun _ => 0) σ * linearSpin π σ ^ 2) * weight F.J (fun _ => 0) τ +
           weight F.J (fun _ => 0) σ * (weight F.J (fun _ => 0) τ * linearSpin π τ ^ 2) -
           2 * ((weight F.J (fun _ => 0) σ * linearSpin π σ) *
                (weight F.J (fun _ => 0) τ * linearSpin π τ))) := by
      intro σ τ; rw [hd_eq]; ring
    simp_rw [hpt, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hfac : ∀ (A B : (V → Bool) → ℝ),
        ∑ σ : V → Bool, ∑ τ : V → Bool, A σ * B τ =
        (∑ σ : V → Bool, A σ) * (∑ τ : V → Bool, B τ) := fun A B => by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
    have hfac2 : (∑ σ : V → Bool, ∑ τ : V → Bool,
        2 * ((weight F.J (fun _ => 0) σ * linearSpin π σ) *
             (weight F.J (fun _ => 0) τ * linearSpin π τ))) =
        2 * ((∑ σ, weight F.J (fun _ => 0) σ * linearSpin π σ) *
             (∑ τ, weight F.J (fun _ => 0) τ * linearSpin π τ)) := by
      have h1 : (∑ σ : V → Bool, ∑ τ : V → Bool,
          2 * ((weight F.J (fun _ => 0) σ * linearSpin π σ) *
               (weight F.J (fun _ => 0) τ * linearSpin π τ))) =
          2 * ∑ σ : V → Bool, ∑ τ : V → Bool,
            (weight F.J (fun _ => 0) σ * linearSpin π σ) *
            (weight F.J (fun _ => 0) τ * linearSpin π τ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
      rw [h1, hfac]
    rw [hfac, hfac, hfac2, hmean0 π, zero_mul, mul_zero, sub_zero]
    have hZ_sum : ∑ σ : V → Bool, weight F.J (fun _ => 0) σ = partitionFn F.J (fun _ => 0) := rfl
    rw [hZ_sum]
    dsimp [Z] at hZ_pos
    field_simp [hZ_pos.ne']
    ring
  -- 3. Fourth moment of `d_π`
  have hmom4 : ∀ π : V → ℝ, (∀ i, 0 ≤ π i) →
      twoCopyMean F.J (fun _ => 0) (fun p => (∑ i : V, π i * pqQ p.1 p.2 i) ^ 4) ≤
        48 * Real.exp (1 / 2 : ℝ) * (F.pairMeasure π π) ^ 2 := by
    intro π hπ
    have hpt4 : ∀ p : (V → Bool) × (V → Bool),
        (∑ i : V, π i * pqQ p.1 p.2 i) ^ 4 ≤
          (1 / 2 : ℝ) * (linearSpin π p.1 ^ 4 + linearSpin π p.2 ^ 4) := by
      intro p
      rw [hd_eq]
      set a := linearSpin π p.1
      set b := linearSpin π p.2
      have hid : (1 / 2 : ℝ) * (a ^ 4 + b ^ 4) - ((1 / 2 : ℝ) * (a - b)) ^ 4 =
          (1 / 16 : ℝ) * ((a + b) ^ 4 + 6 * (a ^ 2 - b ^ 2) ^ 2) := by ring
      have hnn : 0 ≤ (1 / 16 : ℝ) * ((a + b) ^ 4 + 6 * (a ^ 2 - b ^ 2) ^ 2) := by positivity
      linarith
    have hle : twoCopyMean F.J (fun _ => 0) (fun p => (∑ i : V, π i * pqQ p.1 p.2 i) ^ 4) ≤
        gibbsMean F.J (fun _ => 0) (fun σ => linearSpin π σ ^ 4) := by
      unfold twoCopyMean gibbsMean
      have hnum :
          (∑ p : (V → Bool) × (V → Bool),
            weight F.J (fun _ => 0) p.1 * weight F.J (fun _ => 0) p.2 *
              (∑ i : V, π i * pqQ p.1 p.2 i) ^ 4) ≤
          (∑ p : (V → Bool) × (V → Bool),
            weight F.J (fun _ => 0) p.1 * weight F.J (fun _ => 0) p.2 *
              ((1 / 2 : ℝ) * (linearSpin π p.1 ^ 4 + linearSpin π p.2 ^ 4))) :=
        Finset.sum_le_sum fun p _ =>
          mul_le_mul_of_nonneg_left (hpt4 p)
            (mul_nonneg (weight_pos _ _ p.1).le (weight_pos _ _ p.2).le)
      refine (div_le_div_of_nonneg_right hnum hZZ_pos.le).trans_eq ?_
      rw [Fintype.sum_prod_type]
      have hexp : ∀ σ τ : V → Bool,
          weight F.J (fun _ => 0) σ * weight F.J (fun _ => 0) τ *
            ((1 / 2 : ℝ) * (linearSpin π σ ^ 4 + linearSpin π τ ^ 4)) =
          (1 / 2 : ℝ) *
            ((weight F.J (fun _ => 0) σ * linearSpin π σ ^ 4) * weight F.J (fun _ => 0) τ +
             weight F.J (fun _ => 0) σ * (weight F.J (fun _ => 0) τ * linearSpin π τ ^ 4)) :=
        fun _ _ => by ring
      simp_rw [hexp, ← Finset.mul_sum, Finset.sum_add_distrib]
      have hfac : ∀ (A B : (V → Bool) → ℝ),
          ∑ σ : V → Bool, ∑ τ : V → Bool, A σ * B τ =
          (∑ σ : V → Bool, A σ) * (∑ τ : V → Bool, B τ) := fun A B => by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
      rw [hfac, hfac]
      have hZ_sum : ∑ σ : V → Bool, weight F.J (fun _ => 0) σ = partitionFn F.J (fun _ => 0) := rfl
      rw [hZ_sum]
      dsimp [Z] at hZ_pos ⊢
      field_simp [hZ_pos.ne']
      ring
    rw [← hsec_eq π]
    exact hle.trans (fourth_moment_linearSpin_le_sq_secondMoment F.J F.symm F.diag F.nonneg π hπ)
  exact ⟨hcs, hmom2, hmom4⟩

/-- On any zero-field finite ferromagnetic graph `J'`, `twoCopyMean J'.J 0 (1_{pqP g ≠ 0}) = 1 / 2`. -/
theorem twoCopyMean_pqP_ne_zero_eq_half {V : Type*} [Fintype V] [DecidableEq V]
    (J' : FiniteGraph V) (g : V) :
    twoCopyMean J'.J (fun _ => 0) (fun p => if pqP p.1 p.2 g ≠ 0 then 1 else 0) = (1 / 2 : ℝ) := by
  let Z := partitionFn J'.J (fun _ => 0)
  have hZZ : Z * Z ≠ 0 := (mul_pos (partitionFn_pos J'.J (fun _ => 0))
    (partitionFn_pos J'.J (fun _ => 0))).ne'
  have hflip2 : Function.Involutive (fun (p : (V → Bool) × (V → Bool)) => (p.1, fun v => !p.2 v)) :=
    fun p => by ext v <;> simp
  let ind (p : (V → Bool) × (V → Bool)) : ℝ := if pqP p.1 p.2 g ≠ 0 then 1 else 0
  have hsum_flip :
      (∑ p : (V → Bool) × (V → Bool),
        weight J'.J (fun _ => 0) p.1 * weight J'.J (fun _ => 0) p.2 * ind p) =
      (∑ p : (V → Bool) × (V → Bool),
        weight J'.J (fun _ => 0) p.1 * weight J'.J (fun _ => 0) p.2 * (1 - ind p)) := by
    rw [← Equiv.sum_comp hflip2.toPerm]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hw : weight J'.J (fun _ => 0) (fun v => !p.2 v) = weight J'.J (fun _ => 0) p.2 := by
      simpa using weight_flip J'.J (fun _ => (0 : ℝ)) p.2
    have hind : ind (p.1, fun v => !p.2 v) = 1 - ind p := by
      dsimp only [ind, pqP]
      have h1 : p.1 g = false ∨ p.1 g = true := by cases p.1 g <;> simp
      have h2 : p.2 g = false ∨ p.2 g = true := by cases p.2 g <;> simp
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
        simp only [h1, h2] <;> norm_num [spin]
    change weight J'.J (fun _ => 0) p.1 * weight J'.J (fun _ => 0) (fun v => !p.2 v) *
        ind (p.1, fun v => !p.2 v) = _
    rw [hw, hind]
  have htot :
      (∑ p : (V → Bool) × (V → Bool),
        weight J'.J (fun _ => 0) p.1 * weight J'.J (fun _ => 0) p.2 * ind p) +
      (∑ p : (V → Bool) × (V → Bool),
        weight J'.J (fun _ => 0) p.1 * weight J'.J (fun _ => 0) p.2 * (1 - ind p)) = Z * Z := by
    rw [← Finset.sum_add_distrib]
    have h1 : (∑ p : (V → Bool) × (V → Bool),
        (weight J'.J (fun _ => 0) p.1 * weight J'.J (fun _ => 0) p.2 * ind p +
         weight J'.J (fun _ => 0) p.1 * weight J'.J (fun _ => 0) p.2 * (1 - ind p))) =
        ∑ p : (V → Bool) × (V → Bool),
          weight J'.J (fun _ => 0) p.1 * weight J'.J (fun _ => 0) p.2 :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [h1, Fintype.sum_prod_type]
    dsimp only [Z, partitionFn]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
  unfold twoCopyMean
  have h2sum : 2 * ∑ p, weight J'.J (fun _ => 0) p.1 * weight J'.J (fun _ => 0) p.2 * ind p = Z * Z := by
    linarith [hsum_flip, htot]
  rw [div_eq_iff hZZ]
  linarith

/-- FKG domination of conditional single-spin mean given arbitrary spins on `P_set : Finset V`
by `F.condMeanOnConst P_set true` (used in Lemma A.4(2)). -/
theorem abs_condMean_le_condMeanOnConst_true {V : Type*} [Fintype V] [DecidableEq V]
    (F : FiniteGraph V) (P_set : Finset V) (α : V → ℝ)
    (hα_nn : ∀ a, 0 ≤ α a) (hα_out : ∀ a ∈ P_set, α a = 0)
    (η : {v : V // v ∈ P_set} → Bool) :
    |gibbsMean (fun u w : {v : V // v ∉ P_set} => F.J u.1 w.1)
      (inducedField (fun v => v ∉ P_set) F.J (fun _ => 0)
        (fun q : {v : V // ¬ (v ∉ P_set)} => η ⟨q.1, Decidable.of_not_not q.2⟩))
      (fun ξ => ∑ a : {v : V // v ∉ P_set}, α a.1 * spin (ξ a))| ≤
    ∑ a : V, α a * F.condMeanOnConst P_set true (fun σ => spin (σ a)) := by
  let p_out (v : V) : Prop := v ∉ P_set
  let η' : {v : V // ¬ p_out v} → Bool :=
    fun q => η ⟨q.1, Decidable.of_not_not q.2⟩
  let η_true : {v : V // ¬ p_out v} → Bool := fun _ => true
  have hind_abs : ∀ u : {v : V // p_out v},
      |inducedField p_out F.J (fun _ => 0) η' u| ≤
      inducedField p_out F.J (fun _ => 0) η_true u := by
    intro u
    unfold inducedField
    rw [zero_add, zero_add]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
    have hs1 : |spin (η' q)| = 1 := by cases η' q <;> norm_num [spin]
    rw [abs_mul, abs_of_nonneg (F.nonneg u.1 q.1), hs1]
    simp [η_true, spin]
  -- Express `F.condMeanOnConst P_set true (σ_a)` for `a : {v // p_out v}` as `spinMean` under `η_true`
  have hconst_eq : ∀ a : {v : V // p_out v},
      F.condMeanOnConst P_set true (fun σ => spin (σ a.1)) =
      spinMean (fun u w : {v : V // p_out v} => F.J u.1 w.1)
        (inducedField p_out F.J (fun _ => 0) η_true) a := by
    intro a
    let join := (Equiv.piEquivPiSubtypeProd p_out (fun _ => Bool)).symm
    have hw_fac : ∀ (ξ : {v : V // p_out v} → Bool) (ζ : {v : V // ¬ p_out v} → Bool),
        weight F.J (fun _ => 0) (join (ξ, ζ)) =
        outerWeight p_out F.J (fun _ => 0) ζ *
          weight (fun u w : {v : V // p_out v} => F.J u.1 w.1)
            (inducedField p_out F.J (fun _ => 0) ζ) ξ := by
      intro ξ ζ
      have hq := quadratic_split p_out F.J F.symm (fun _ => 0) (fun v => spin (join (ξ, ζ) v))
      have hin : ∀ u : {v : V // p_out v}, join (ξ, ζ) u.1 = ξ u := fun u => by
        simp [join, Equiv.piEquivPiSubtypeProd, u.2]
      have hout : ∀ q : {v : V // ¬ p_out v}, join (ξ, ζ) q.1 = ζ q := fun q => by
        simp [join, Equiv.piEquivPiSubtypeProd, q.2]
      simp only [hin, hout] at hq
      rw [weight, interaction, hq, Real.exp_add, mul_comm]
      rfl
    have hiff_true : ∀ (ξ : {v : V // p_out v} → Bool) (ζ : {v : V // ¬ p_out v} → Bool),
        (∀ v ∈ P_set, join (ξ, ζ) v = true) ↔ ζ = η_true := by
      intro ξ ζ
      constructor
      · intro hP; funext q
        have hqP : q.1 ∈ P_set := Decidable.of_not_not q.2
        have hout : join (ξ, ζ) q.1 = ζ q := by simp [join, Equiv.piEquivPiSubtypeProd, q.2]
        rw [← hout]; exact hP q.1 hqP
      · rintro rfl v hvP
        have hnot : ¬ p_out v := not_not.mpr hvP
        have hout : join (ξ, η_true) v = η_true ⟨v, hnot⟩ := by
          simp [join, Equiv.piEquivPiSubtypeProd, hnot]
        exact hout
    unfold FiniteGraph.condMeanOnConst spinMean gibbsMean partitionFn
    have hw0 : (0 : V → ℝ) = (fun _ => 0) := rfl
    rw [hw0, ← Equiv.sum_comp join, ← Equiv.sum_comp join,
      Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
    simp only [hiff_true]
    rw [Finset.sum_eq_single η_true
      (fun ζ _ hne => Finset.sum_eq_zero fun _ _ => by simp [hne])
      (fun h0 => absurd (Finset.mem_univ _) h0)]
    rw [Finset.sum_eq_single η_true
      (fun ζ _ hne => Finset.sum_eq_zero fun _ _ => by simp [hne])
      (fun h0 => absurd (Finset.mem_univ _) h0)]
    simp only [↓reduceIte, hw_fac]
    have hin_a : ∀ ξ : {v : V // p_out v} → Bool, join (ξ, η_true) a.1 = ξ a := fun ξ => by
      simp [join, Equiv.piEquivPiSubtypeProd, a.2]
    simp_rw [hin_a, mul_assoc, ← Finset.mul_sum]
    exact mul_div_mul_left _ _ (Real.exp_pos _).ne'
  rw [gibbsMean_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ a : {v : V // p_out v},
        |gibbsMean (fun u w : {v : V // p_out v} => F.J u.1 w.1)
          (inducedField p_out F.J (fun _ => 0) η') (fun ξ => α a.1 * spin (ξ a))|
      ≤ ∑ a : {v : V // p_out v},
          α a.1 * F.condMeanOnConst P_set true (fun σ => spin (σ a.1)) := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [gibbsMean_const_mul, abs_mul, abs_of_nonneg (hα_nn a.1), hconst_eq a]
        exact mul_le_mul_of_nonneg_left
          ((ginibre_abs_one_two_three_le (fun u w : {v : V // p_out v} => F.J u.1 w.1)
            (fun u w => F.nonneg u.1 w.1) _ _ hind_abs a a a).1)
          (hα_nn a.1)
    _ = ∑ a : V, α a * F.condMeanOnConst P_set true (fun σ => spin (σ a)) := by
        rw [← Fintype.sum_subtype_add_sum_subtype p_out
          (fun a => α a * F.condMeanOnConst P_set true (fun σ => spin (σ a)))]
        have hzero : (∑ a : {v : V // ¬ p_out v},
            α a.1 * F.condMeanOnConst P_set true (fun σ => spin (σ a.1))) = 0 :=
          Finset.sum_eq_zero fun a _ => by
            rw [hα_out a.1 (Decidable.of_not_not a.2), zero_mul]
        rw [hzero, add_zero]

/-- Concrete finite ferromagnetic plus-box ghost graph on `Option Λ` (`none` = plus-boundary ghost `g`,
`some u` = site `u ∈ Λ`), realizing finite boxes with plus spins outside without external fields
(used in Propositions A.13 and A.14). -/
noncomputable def plusBoxGhostGraph (β : ℝ) (hβ : 0 ≤ β) (Λ : Finset Site) :
    FiniteGraph (Option Λ) where
  J a b :=
    match a, b with
    | some u, some w => coupling β u.1 w.1
    | some u, none => boundaryField β Λ (fun _ => 1) u.1
    | none, some w => boundaryField β Λ (fun _ => 1) w.1
    | none, none => 0
  symm a b := by
    cases a <;> cases b
    · rfl
    · rfl
    · rfl
    · rename_i u w
      have hadj : Adjacent u.1 w.1 ↔ Adjacent w.1 u.1 := by
        unfold Adjacent
        have : (∑ i : Fin 3, |u.1 i - w.1 i|) = ∑ i : Fin 3, |w.1 i - u.1 i| :=
          Finset.sum_congr rfl fun i _ => abs_sub_comm _ _
        rw [this]
      unfold coupling
      by_cases h : Adjacent u.1 w.1
      · have h' : Adjacent w.1 u.1 := hadj.mp h
        simp only [h, h', ↓reduceIte]
      · have h' : ¬ Adjacent w.1 u.1 := fun hw => h (hadj.mpr hw)
        simp only [h, h', ↓reduceIte]
  nonneg a b := by
    cases a <;> cases b
    · exact le_rfl
    · dsimp only; unfold boundaryField; exact mul_nonneg hβ (Finset.sum_nonneg fun _ _ => zero_le_one)
    · dsimp only; unfold boundaryField; exact mul_nonneg hβ (Finset.sum_nonneg fun _ _ => zero_le_one)
    · dsimp only; unfold coupling; split_ifs; exact hβ; exact le_rfl
  diag a := by
    cases a
    · rfl
    · unfold coupling Adjacent; simp

/-- Exact identities on `F = plusBoxGhostGraph β hβ Λ`:
1. For any site observable `Φ : (Λ → Bool) → ℝ`,
   `F.expect (fun σ => Φ (fun u => σ (some u) == σ none)) = gibbsMean (fun u w : Λ => coupling β u.1 w.1) (fun u => boundaryField β Λ 1 u.1) Φ`,
2. In particular `F.pair (some u) none = plusBoxExpect β Λ (fun τ => spin (τ u.1))`,
   `F.pair (some u) (some w) = plusBoxExpect β Λ (fun τ => spin (τ u.1) * spin (τ w.1))`, and
   `F.cov (σ_{some a} * σ_{none}) (σ_{some u} * σ_{some w}) = plusBoxExpect β Λ (σ_a * σ_u * σ_w) - plusBoxExpect β Λ (σ_a) * plusBoxExpect β Λ (σ_u * σ_w)`,
3. Whenever `closedCube z R ⊆ Λ` (`1 ≤ R`) and `∀ x ∈ closedCube z (R - 1), neighbours x ⊆ Λ`,
   `IsHomogeneousInCube F (fun x => if hx : x ∈ Λ then some (some ⟨x, hx⟩) else none) β z R`. -/
theorem plusBoxGhostGraph_properties (β : ℝ) (hβ : 0 ≤ β) (Λ : Finset Site) :
    let F := plusBoxGhostGraph β hβ Λ
    (∀ Φ : (Λ → Bool) → ℝ,
      F.expect (fun σ => Φ (fun u => σ (some u) == σ none)) =
        gibbsMean (fun u w : Λ => coupling β u.1 w.1)
          (fun u : Λ => boundaryField β Λ (fun _ => 1) u.1) Φ) ∧
    (∀ u : Λ, F.pair (some u) none = plusBoxExpect β Λ (fun τ => spin (τ u.1))) ∧
    (∀ u w : Λ, F.pair (some u) (some w) =
      plusBoxExpect β Λ (fun τ => spin (τ u.1) * spin (τ w.1))) ∧
    (∀ {z : Site} {R : ℕ}, 1 ≤ R → closedCube z R ⊆ Λ →
      (∀ x ∈ closedCube z (R - 1), neighbours x ⊆ Λ) →
      IsHomogeneousInCube F (fun x => if hx : x ∈ Λ then some (some ⟨x, hx⟩) else none) β z R) := by
  intro F
  -- Decompose `(Option Λ → Bool)` via `Bool × (Λ → Bool)` sending `(b, ξ) ↦ Option.elim' b (fun u => if b then ξ u else !ξ u)`
  let decEquiv : Bool × (Λ → Bool) ≃ (Option Λ → Bool) :=
    { toFun := fun ⟨b, ξ⟩ o =>
        match o with
        | none => b
        | some u => if b then ξ u else !ξ u
      invFun := fun σ => (σ none, fun u => σ (some u) == σ none)
      left_inv := fun ⟨b, ξ⟩ => by
        ext
        · rfl
        · rename_i u; dsimp only; cases b <;> cases ξ u <;> rfl
      right_inv := fun σ => by
        ext o
        cases o
        · rfl
        · rename_i u; dsimp only; cases σ none <;> cases σ (some u) <;> rfl }
  have hw_dec : ∀ (b : Bool) (ξ : Λ → Bool),
      weight F.J (fun _ => 0) (decEquiv (b, ξ)) =
      weight (fun u w : Λ => coupling β u.1 w.1)
        (fun u : Λ => boundaryField β Λ (fun _ => 1) u.1) ξ := by
    intro b ξ
    rw [weight, weight]
    congr 1
    unfold interaction
    simp only [zero_mul, Finset.sum_const_zero, add_zero, Fintype.sum_option]
    dsimp [F, plusBoxGhostGraph, decEquiv]
    have h1 : ∀ u w : Λ,
        spin (if b = true then ξ u else !ξ u) * spin (if b = true then ξ w else !ξ w) =
        spin (ξ u) * spin (ξ w) := fun u w => by
      cases b <;> simp [spin_not]
    have h2 : ∀ u : Λ,
        spin b * spin (if b = true then ξ u else !ξ u) = spin (ξ u) := fun u => by
      cases b <;> cases ξ u <;> norm_num [spin]
    have h3 : ∀ u : Λ,
        spin (if b = true then ξ u else !ξ u) * spin b = spin (ξ u) := fun u => by
      cases b <;> cases ξ u <;> norm_num [spin]
    simp_rw [h1, h2, h3, zero_mul, zero_add, Finset.sum_add_distrib, ← mul_assoc]
    ring
  have hpart1 : ∀ Φ : (Λ → Bool) → ℝ,
      F.expect (fun σ => Φ (fun u => σ (some u) == σ none)) =
        gibbsMean (fun u w : Λ => coupling β u.1 w.1)
          (fun u : Λ => boundaryField β Λ (fun _ => 1) u.1) Φ := by
    intro Φ
    unfold FiniteGraph.expect gibbsMean partitionFn
    rw [← Equiv.sum_comp decEquiv, ← Equiv.sum_comp decEquiv,
      Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hobs_dec : ∀ (b : Bool) (ξ : Λ → Bool),
        (fun u : Λ => decEquiv (b, ξ) (some u) == decEquiv (b, ξ) none) = ξ := by
      intro b ξ; funext u; dsimp [decEquiv]; cases b <;> cases ξ u <;> rfl
    simp_rw [hw_dec, hobs_dec, Fintype.sum_bool, ← two_mul]
    have hZ_pos : 0 < partitionFn (fun u w : Λ => coupling β u.1 w.1)
        (fun u : Λ => boundaryField β Λ (fun _ => 1) u.1) := partitionFn_pos _ _
    exact mul_div_mul_left _ _ two_ne_zero
  have hspin_beq : ∀ a b : Bool, spin (a == b) = spin a * spin b := by
    intro a b; cases a <;> cases b <;> norm_num [spin]
  have hpart2 : ∀ u : Λ, F.pair (some u) none = plusBoxExpect β Λ (fun τ => spin (τ u.1)) := by
    intro u
    unfold FiniteGraph.pair
    have h1 := hpart1 (fun ξ => spin (ξ u))
    dsimp only at h1
    simp_rw [hspin_beq] at h1
    rw [h1]
    unfold plusBoxExpect boxExpect
    congr 1; funext ξ; simp [extend, u.2]
  have hpart3 : ∀ u w : Λ, F.pair (some u) (some w) =
      plusBoxExpect β Λ (fun τ => spin (τ u.1) * spin (τ w.1)) := by
    intro u w
    unfold FiniteGraph.pair
    have h1 := hpart1 (fun ξ => spin (ξ u) * spin (ξ w))
    dsimp only at h1
    have h2 : ∀ σ : Option Λ → Bool,
        spin (σ (some u) == σ none) * spin (σ (some w) == σ none) =
        spin (σ (some u)) * spin (σ (some w)) := fun σ => by
      rw [hspin_beq, hspin_beq]
      have hsq : spin (σ none) * spin (σ none) = 1 := spin_mul_self (σ none)
      calc (spin (σ (some u)) * spin (σ none)) * (spin (σ (some w)) * spin (σ none))
          = spin (σ (some u)) * spin (σ (some w)) * (spin (σ none) * spin (σ none)) := by ring
        _ = spin (σ (some u)) * spin (σ (some w)) := by rw [hsq, mul_one]
    simp_rw [h2] at h1
    rw [h1]
    unfold plusBoxExpect boxExpect
    congr 1; funext ξ; simp [extend, u.2, w.2]
  refine ⟨hpart1, hpart2, hpart3, ?_⟩
  intro z R hR hsub hnb
  let ι_Λ : Site → Option (Option Λ) :=
    fun x => if hx : x ∈ Λ then some (some ⟨x, hx⟩) else none
  change IsHomogeneousInCube F ι_Λ β z R
  refine
    { emb_some := fun x hx => by dsimp [ι_Λ]; simp [hsub hx]
      emb_inj := fun x hx y hy hEq => by
        dsimp [ι_Λ] at hEq
        simp only [hsub hx, hsub hy, ↓reduceDIte, Option.some.injEq, Subtype.mk.injEq] at hEq
        exact hEq
      interior_bonds := fun x hlt vx hιx w => by
        have hxR1 : x ∈ closedCube z (R - 1) :=
          (mem_closedCube_iff_supDist z x (R - 1)).mpr (by omega)
        have hxΛ : x ∈ Λ := hsub (AppA1Local261GProof.closedCube_mono z (Nat.sub_le R 1) hxR1)
        have hvx : vx = some ⟨x, hxΛ⟩ := by
          dsimp [ι_Λ] at hιx
          simp only [hxΛ, ↓reduceDIte, Option.some.injEq] at hιx
          exact hιx.symm
        subst hvx
        cases w with
        | none =>
          have hbf0 : boundaryField β Λ (fun _ => 1) x = 0 := by
            unfold boundaryField
            rw [Finset.sdiff_eq_empty_iff_subset.mpr (hnb x hxR1), Finset.sum_empty, mul_zero]
          have hno : ¬ ∃ y ∈ closedCube z R, ι_Λ y = some none ∧ Adjacent x y := by
            rintro ⟨y, _, hιy, _⟩
            dsimp [ι_Λ] at hιy
            split_ifs at hιy
            cases hιy
          dsimp only [F, plusBoxGhostGraph]
          rw [hbf0]
          simp only [hno, ↓reduceIte]
        | some u' =>
          dsimp only [F, plusBoxGhostGraph, coupling]
          have hiff : (∃ y ∈ closedCube z R, ι_Λ y = some (some u') ∧ Adjacent x y) ↔
              Adjacent x u'.1 := by
            refine ⟨fun ⟨y, _, hιy, hadj⟩ => ?_, fun hadj => ?_⟩
            · dsimp [ι_Λ] at hιy
              split_ifs at hιy with hyΛ
              have hy_eq : y = u'.1 := congrArg Subtype.val (Option.some.inj (Option.some.inj hιy))
              rwa [hy_eq] at hadj
            · exact ⟨u'.1,
                AppA1Local261GProof.adjacent_mem_closedCube_of_pred hR hxR1 hadj,
                by dsimp [ι_Λ]; simp [u'.2], hadj⟩
          by_cases hadj : Adjacent x u'.1
          · have hadj' := hiff.mpr hadj
            simp only [hadj, hadj', ↓reduceIte]
          · have hadj' : ¬ (∃ y ∈ closedCube z R, ι_Λ y = some (some u') ∧ Adjacent x y) :=
              fun hc => hadj (hiff.mp hc)
            simp only [hadj, hadj', ↓reduceIte] }

/-- Concrete two-ghost finite ferromagnetic graph on `Option (Option Λ)` (`none` = ghost `s`,
`some none` = ghost `g`, `some (some u)` = site `u ∈ Λ`) for Proposition A.12 Step 3:
for any site-even observable `Φ : (Λ → Bool) → ℝ` (`∀ ξ, Φ (fun u => !ξ u) = Φ ξ`),
`F.condMeanSign none (some none) true` equals `gibbsMean (coupling β') (g_field + s_field) Φ`,
`F.condMeanSign none (some none) false` equals `gibbsMean (coupling β') (g_field - s_field) Φ`,
and `0 < signMatchProb F none (some none) < 1` unconditionally! -/
noncomputable def tiltedTwoGhostGraph (β' : ℝ) (hβ' : 0 ≤ β') (Λ : Finset Site)
    (g_field s_field : Λ → ℝ) (hg : ∀ u, 0 ≤ g_field u) (hs : ∀ u, 0 ≤ s_field u) :
    FiniteGraph (Option (Option Λ)) where
  J a b :=
    match a, b with
    | some (some u), some (some w) => coupling β' u.1 w.1
    | some (some u), some none => g_field u
    | some none, some (some w) => g_field w
    | some (some u), none => s_field u
    | none, some (some w) => s_field w
    | _, _ => 0
  symm a b := by
    cases a with
    | none => cases b with | none => rfl | some o => cases o <;> rfl
    | some o1 =>
      cases o1 with
      | none => cases b with | none => rfl | some o2 => cases o2 <;> rfl
      | some u =>
        cases b with
        | none => rfl
        | some o2 =>
          cases o2 with
          | none => rfl
          | some w =>
            have hadj : Adjacent u.1 w.1 ↔ Adjacent w.1 u.1 := by
              unfold Adjacent
              have : (∑ i : Fin 3, |u.1 i - w.1 i|) = ∑ i : Fin 3, |w.1 i - u.1 i| :=
                Finset.sum_congr rfl fun i _ => abs_sub_comm _ _
              rw [this]
            unfold coupling
            by_cases h : Adjacent u.1 w.1
            · have h' : Adjacent w.1 u.1 := hadj.mp h
              simp only [h, h', ↓reduceIte]
            · have h' : ¬ Adjacent w.1 u.1 := fun hw => h (hadj.mpr hw)
              simp only [h, h', ↓reduceIte]
  nonneg a b := by
    cases a with
    | none =>
      cases b with
      | none => exact le_rfl
      | some o => cases o with | none => exact le_rfl | some w => exact hs w
    | some o1 =>
      cases o1 with
      | none =>
        cases b with
        | none => exact le_rfl
        | some o2 => cases o2 with | none => exact le_rfl | some w => exact hg w
      | some u =>
        cases b with
        | none => exact hs u
        | some o2 =>
          cases o2 with
          | none => exact hg u
          | some w => dsimp only; unfold coupling; split_ifs; exact hβ'; exact le_rfl
  diag a := by
    cases a with
    | none => rfl
    | some o => cases o with | none => rfl | some u => unfold coupling Adjacent; simp

theorem tiltedTwoGhostGraph_properties (β' : ℝ) (hβ' : 0 ≤ β') (Λ : Finset Site)
    (g_field s_field : Λ → ℝ) (hg : ∀ u, 0 ≤ g_field u) (hs : ∀ u, 0 ≤ s_field u) :
    let F := tiltedTwoGhostGraph β' hβ' Λ g_field s_field hg hs
    0 < signMatchProb F none (some none) ∧
    signMatchProb F none (some none) < 1 ∧
    (∀ Φ : (Λ → Bool) → ℝ, (∀ ξ : Λ → Bool, Φ (fun u => !ξ u) = Φ ξ) →
      F.condMeanSign none (some none) true (fun σ => Φ (fun u => σ (some (some u)))) =
        gibbsMean (fun u w : Λ => coupling β' u.1 w.1) (fun u => g_field u + s_field u) Φ ∧
      F.condMeanSign none (some none) false (fun σ => Φ (fun u => σ (some (some u)))) =
        gibbsMean (fun u w : Λ => coupling β' u.1 w.1) (fun u => g_field u - s_field u) Φ) ∧
    (∀ {z : Site} {R : ℕ}, 1 ≤ R → closedCube z R ⊆ Λ →
      (∀ u : Λ, supDist u.1 z < R → g_field u = 0 ∧ s_field u = 0) →
      IsHomogeneousInCube F
        (fun x => if hx : x ∈ Λ then some (some (some ⟨x, hx⟩)) else none) β' z R) := by
  intro F
  let dec2 : (Bool × Bool) × (Λ → Bool) ≃ (Option (Option Λ) → Bool) :=
    { toFun := fun ⟨⟨bs, bg⟩, ξ⟩ o =>
        match o with
        | none => bs
        | some none => bg
        | some (some u) => if bg then ξ u else !ξ u
      invFun := fun σ => ((σ none, σ (some none)), fun u => σ (some (some u)) == σ (some none))
      left_inv := fun ⟨⟨bs, bg⟩, ξ⟩ => by
        ext
        · rfl
        · rfl
        · rename_i u; dsimp only; cases bg <;> cases ξ u <;> rfl
      right_inv := fun σ => by
        ext o
        cases o with
        | none => rfl
        | some o2 =>
          cases o2 with
          | none => rfl
          | some u => dsimp only; cases σ (some none) <;> cases σ (some (some u)) <;> rfl }
  have hw_dec2 : ∀ (bs bg : Bool) (ξ : Λ → Bool),
      weight F.J (fun _ => 0) (dec2 ((bs, bg), ξ)) =
      weight (fun u w : Λ => coupling β' u.1 w.1)
        (fun u : Λ => g_field u + (if bs == bg then 1 else -1) * s_field u) ξ := by
    intro bs bg ξ
    rw [weight, weight]
    congr 1
    unfold interaction
    simp only [zero_mul, Finset.sum_const_zero, add_zero, Fintype.sum_option]
    dsimp [F, tiltedTwoGhostGraph, dec2]
    have h1 : ∀ u w : Λ,
        spin (if bg = true then ξ u else !ξ u) * spin (if bg = true then ξ w else !ξ w) =
        spin (ξ u) * spin (ξ w) := fun u w => by
      cases bg <;> simp [spin_not]
    have hg1 : ∀ u : Λ,
        spin bg * spin (if bg = true then ξ u else !ξ u) = spin (ξ u) := fun u => by
      cases bg <;> cases ξ u <;> norm_num [spin]
    have hg2 : ∀ u : Λ,
        spin (if bg = true then ξ u else !ξ u) * spin bg = spin (ξ u) := fun u => by
      cases bg <;> cases ξ u <;> norm_num [spin]
    have hs1 : ∀ u : Λ,
        spin bs * spin (if bg = true then ξ u else !ξ u) =
        (if (bs == bg) = true then 1 else -1) * spin (ξ u) := fun u => by
      cases bs <;> cases bg <;> cases ξ u <;> norm_num [spin]
    have hs2 : ∀ u : Λ,
        spin (if bg = true then ξ u else !ξ u) * spin bs =
        (if (bs == bg) = true then 1 else -1) * spin (ξ u) := fun u => by
      cases bs <;> cases bg <;> cases ξ u <;> norm_num [spin]
    have hcomm_s : ∀ u : Λ,
        s_field u * ((if (bs == bg) = true then (1 : ℝ) else -1) * spin (ξ u)) =
        (if (bs == bg) = true then 1 else -1) * s_field u * spin (ξ u) := fun _ => by ring
    simp_rw [h1, hg1, hg2, hs1, hs2, zero_mul, zero_add, add_mul, hcomm_s,
      Finset.sum_add_distrib, ← mul_assoc]
    ring
  let Z_plus := partitionFn (fun u w : Λ => coupling β' u.1 w.1) (fun u => g_field u + s_field u)
  let Z_minus := partitionFn (fun u w : Λ => coupling β' u.1 w.1) (fun u => g_field u - s_field u)
  have hZp_pos : 0 < Z_plus := partitionFn_pos _ _
  have hZm_pos : 0 < Z_minus := partitionFn_pos _ _
  have hfield_t : (fun u : Λ => g_field u + (1 : ℝ) * s_field u) = (fun u => g_field u + s_field u) :=
    funext fun u => by ring
  have hfield_f : (fun u : Λ => g_field u + (-1 : ℝ) * s_field u) = (fun u => g_field u - s_field u) :=
    funext fun u => by ring
  -- Sum over `(σ : Option (Option Λ) → Bool)` filtered by `(σ none == σ (some none)) = b_eq`
  have hsum_sign : ∀ (b_eq : Bool) (G : (Λ → Bool) → ℝ),
      (∀ ξ : Λ → Bool, G (fun u => !ξ u) = G ξ) →
      (∑ σ : Option (Option Λ) → Bool,
        if (σ none == σ (some none)) = b_eq then
          weight F.J 0 σ * G (fun u => σ (some (some u))) else 0) =
      2 * ∑ ξ : Λ → Bool,
        weight (fun u w : Λ => coupling β' u.1 w.1)
          (fun u => if b_eq then g_field u + s_field u else g_field u - s_field u) ξ * G ξ := by
    intro b_eq G hG_even
    have hw0 : (0 : Option (Option Λ) → ℝ) = (fun _ => 0) := rfl
    rw [hw0, ← Equiv.sum_comp dec2, Fintype.sum_prod_type]
    have hG_dec : ∀ (bs bg : Bool) (ξ : Λ → Bool),
        G (fun u => dec2 ((bs, bg), ξ) (some (some u))) = G ξ := by
      intro bs bg ξ
      dsimp [dec2]
      cases bg
      · exact hG_even ξ
      · rfl
    simp_rw [hw_dec2, hG_dec]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_bool]
    have hdec_none : ∀ bs bg ξ, dec2 ((bs, bg), ξ) none = bs := fun _ _ _ => rfl
    have hdec_snone : ∀ bs bg ξ, dec2 ((bs, bg), ξ) (some none) = bg := fun _ _ _ => rfl
    simp_rw [hdec_none, hdec_snone]
    have hbt : (true == true) = true := rfl
    have hbf : (false == false) = true := rfl
    have hb1 : (true == false) = false := rfl
    have hb2 : (false == true) = false := rfl
    cases b_eq
    · simp only [hbt, hbf, hb1, hb2, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte,
        hfield_f, Finset.sum_const_zero]
      ring
    · simp only [hbt, hbf, hb1, hb2, Bool.false_eq_true, ↓reduceIte,
        hfield_t, Finset.sum_const_zero]
      ring
  have hZ_tot : partitionFn F.J (fun _ => 0) = 2 * Z_plus + 2 * Z_minus := by
    have h1 := hsum_sign true (fun _ => 1) (fun _ => rfl)
    have h2 := hsum_sign false (fun _ => 1) (fun _ => rfl)
    simp only [mul_one, ↓reduceIte] at h1 h2
    dsimp [Z_plus, Z_minus, partitionFn] at h1 h2 ⊢
    rw [← h1, ← h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hw0 : (0 : Option (Option Λ) → ℝ) = (fun _ => 0) := rfl
    cases (σ none == σ (some none)) <;> simp [hw0]
  have hp_val : signMatchProb F none (some none) = (2 * Z_plus) / (2 * Z_plus + 2 * Z_minus) := by
    unfold signMatchProb FiniteGraph.expect gibbsMean
    rw [hZ_tot]
    congr 1
    have h1 := hsum_sign true (fun _ => 1) (fun _ => rfl)
    simp only [mul_one, ↓reduceIte] at h1
    dsimp only [Z_plus, partitionFn]
    rw [← h1]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hw0 : (0 : Option (Option Λ) → ℝ) = (fun _ => 0) := rfl
    cases (σ none == σ (some none)) <;> simp [hw0]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hp_val]; positivity
  · rw [hp_val, div_lt_one (by positivity)]
    linarith
  · intro Φ hΦ_even
    constructor
    · unfold FiniteGraph.condMeanSign gibbsMean partitionFn
      have hnum := hsum_sign true Φ hΦ_even
      have hden := hsum_sign true (fun _ => 1) (fun _ => rfl)
      simp only [↓reduceIte, mul_one] at hnum hden
      rw [hnum, hden, mul_div_mul_left _ _ two_ne_zero]
    · unfold FiniteGraph.condMeanSign gibbsMean partitionFn
      have hnum := hsum_sign false Φ hΦ_even
      have hden := hsum_sign false (fun _ => 1) (fun _ => rfl)
      simp only [Bool.false_eq_true, ↓reduceIte, mul_one] at hnum hden
      rw [hnum, hden, mul_div_mul_left _ _ two_ne_zero]
  · intro z R hR hsub hzero
    let ι_2 : Site → Option (Option (Option Λ)) :=
      fun x => if hx : x ∈ Λ then some (some (some ⟨x, hx⟩)) else none
    change IsHomogeneousInCube F ι_2 β' z R
    refine
      { emb_some := fun x hx => by dsimp [ι_2]; simp [hsub hx]
        emb_inj := fun x hx y hy hEq => by
          dsimp [ι_2] at hEq
          simp only [hsub hx, hsub hy, ↓reduceDIte, Option.some.injEq, Subtype.mk.injEq] at hEq
          exact hEq
        interior_bonds := fun x hlt vx hιx w => by
          have hxR1 : x ∈ closedCube z (R - 1) :=
            (mem_closedCube_iff_supDist z x (R - 1)).mpr (by omega)
          have hxΛ : x ∈ Λ := hsub (AppA1Local261GProof.closedCube_mono z (Nat.sub_le R 1) hxR1)
          have hvx : vx = some (some ⟨x, hxΛ⟩) := by
            dsimp [ι_2] at hιx
            simp only [hxΛ, ↓reduceDIte, Option.some.injEq] at hιx
            exact hιx.symm
          subst hvx
          obtain ⟨hg0, hs0⟩ := hzero ⟨x, hxΛ⟩ hlt
          cases w with
          | none =>
            have hno : ¬ ∃ y ∈ closedCube z R, ι_2 y = some none ∧ Adjacent x y := by
              rintro ⟨y, _, hιy, _⟩; dsimp [ι_2] at hιy; split_ifs at hιy; cases hιy
            dsimp only [F, tiltedTwoGhostGraph]
            rw [hs0]
            simp only [hno, ↓reduceIte]
          | some o2 =>
            cases o2 with
            | none =>
              have hno : ¬ ∃ y ∈ closedCube z R, ι_2 y = some (some none) ∧ Adjacent x y := by
                rintro ⟨y, _, hιy, _⟩; dsimp [ι_2] at hιy; split_ifs at hιy; cases hιy
              dsimp only [F, tiltedTwoGhostGraph]
              rw [hg0]
              simp only [hno, ↓reduceIte]
            | some u' =>
              dsimp only [F, tiltedTwoGhostGraph, coupling]
              have hiff : (∃ y ∈ closedCube z R, ι_2 y = some (some (some u')) ∧ Adjacent x y) ↔
                  Adjacent x u'.1 := by
                refine ⟨fun ⟨y, _, hιy, hadj⟩ => ?_, fun hadj => ?_⟩
                · dsimp [ι_2] at hιy
                  split_ifs at hιy with hyΛ
                  have hy_eq : y = u'.1 :=
                    congrArg Subtype.val (Option.some.inj (Option.some.inj (Option.some.inj hιy)))
                  rwa [hy_eq] at hadj
                · exact ⟨u'.1,
                    AppA1Local261GProof.adjacent_mem_closedCube_of_pred hR hxR1 hadj,
                    by dsimp [ι_2]; simp [u'.2], hadj⟩
              by_cases hadj : Adjacent x u'.1
              · have hadj' := hiff.mpr hadj
                simp only [hadj, hadj', ↓reduceIte]
              · have hadj' : ¬ (∃ y ∈ closedCube z R, ι_2 y = some (some (some u')) ∧ Adjacent x y) :=
                  fun hc => hadj (hiff.mp hc)
                simp only [hadj, hadj', ↓reduceIte] }

/-- Embedded lattice finset `ι(Q) ⊆ V` constructed via `Finset.biUnion` using only `[DecidableEq V]`
(avoiding any classical vs decidable subtype predicate diamond). -/
def embeddedFinset {V : Type*} [DecidableEq V] (ι : Site → Option V) (Q : Finset Site) : Finset V :=
  Q.biUnion fun x => match ι x with | some v => {v} | none => ∅

theorem mem_embeddedFinset {V : Type*} [DecidableEq V]
    (ι : Site → Option V) (Q : Finset Site) (v : V) :
    v ∈ embeddedFinset ι Q ↔ ∃ x ∈ Q, ι x = some v := by
  unfold embeddedFinset
  rw [Finset.mem_biUnion]
  refine ⟨fun ⟨x, hx, hv⟩ => ⟨x, hx, ?_⟩, fun ⟨x, hx, hι⟩ => ⟨x, hx, by simp [hι]⟩⟩
  cases h : ι x with
  | none => simp [h] at hv
  | some w =>
    simp only [h, Finset.mem_singleton] at hv
    subst hv; rfl

end IsingOrderedGap.AppAFull
