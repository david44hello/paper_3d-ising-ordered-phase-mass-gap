-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Earlier material and modification notices are listed in NOTICE.
module

public import IsingOrderedGap.Proofs.AppA_A4Harnack
public import IsingOrderedGap.Proofs.AppA_A5LossMoment
import all IsingOrderedGap.Proofs.AppA_Identities
import all IsingOrderedGap.Proofs.AppA_LossMatrix

/-!
# Appendix A.3 Band-Cut Foundation: Positive Prediction, Shift Bounds, and Passing-Cube Lower Rows

This module provides the first half of the local discharge of `therm_ordered_band_and_pin`
(version 3 Lemma A.3 / `LowTemp` Lemmas A.6–A.7 / `Ordered` Appendix A):

1. **Verbatim generic finite-graph `Huang` inequalities** (zero `β > β_c`, `N`, `criticalA`,
   or any of the paper’s extra parameters):
   - `HuangPositivePrediction` (`Huang` Theorem 4.6 / eq. `(4.13)`, `LowTemp` eq. `(A.7)`):
     `J.pair i j - (J.deleteVertices D).pair i j ≤ 2 * posPred J D i * posPred J D j`.
   - `HuangVisitMoments` (`Huang` eqs. `(2.4), (2.7)`, `LowTemp` lines 1184–1187):
     exact 1-visit identity and 2-visit upper bound for `W_J(i, j)`.
2. **Finite-graph `posPred` & `recEnergy` algebra:**
   - `posPred_sq_subadd`, `recEnergy_sq_subadd` (subadditivity over finite covers by Cauchy–Schwarz);
   - `posPred_le_condMeanOnConst` (`posPred J D i ≤ J.condMeanOnConst D true (σ_i)` via
     `abs_condMean_le_condMeanOnConst_true`);
   - `recEnergy_passing_group` & `posPred_passing_group` (using `HuangTwoVisit`).
3. **Half-open dyadic cube shift bound (`bandCell_shift_bound`)** and **passing-cube lower row
   bound (`passing_cube_lower_row`, `LowTemp` eq. `(A.13)`):**
   if every nested dyadic grid cube `B_k ⊆ E_m(z)` through `x` up to side `u = 2^k ≤ τ₀ m`
   passes (`d_J(B) ≤ (side(B) / m)^{ν₀} A_{side(B)}`), then `J.pairMeasure δ_{vx} α_{B_k} ≥ c A_u`.
-/

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators ENNReal

namespace IsingOrderedGap.AppAFull

/-! ### 1. Positive Prediction Norms & Verbatim Generic Finite-Graph `Huang` Inequalities -/

/-- Positive-prediction norm `p_D^J(i) = sup_π G_J(i, π) / √(G_J(π, π))` over probability
measures `π` supported on `D : Finset V` (0 if `D` is empty). -/
noncomputable def posPred {V : Type*} [Fintype V] [DecidableEq V]
    (J : FiniteGraph V) (D : Finset V) (i : V) : ℝ :=
  sSup {r : ℝ | r = 0 ∨ ∃ π : V → ℝ, (∀ v, 0 ≤ π v) ∧ (∀ v, v ∉ D → π v = 0) ∧
    (∑ v ∈ D, π v = 1) ∧ 0 < J.pairMeasure π π ∧
    r = J.pairMeasure (fun v => if v = i then 1 else 0) π / √(J.pairMeasure π π)}

/-- Reciprocal-energy norm `c_D^J = sup_π G_J(π, π)^{-1/2}` over probability measures `π`
supported on `D : Finset V` (0 if `D` is empty). -/
noncomputable def recEnergy {V : Type*} [Fintype V] [DecidableEq V]
    (J : FiniteGraph V) (D : Finset V) : ℝ :=
  sSup {r : ℝ | r = 0 ∨ ∃ π : V → ℝ, (∀ v, 0 ≤ π v) ∧ (∀ v, v ∉ D → π v = 0) ∧
    (∑ v ∈ D, π v = 1) ∧ 0 < J.pairMeasure π π ∧
    r = 1 / √(J.pairMeasure π π)}

/-- **`Huang` Theorem 4.6 / eq. `(4.13)` (`LowTemp` eq. `(A.7)`):**
Positive-prediction vertex-deletion bound on any finite zero-field ferromagnetic graph `J`. -/
def HuangPositivePrediction : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (J : FiniteGraph V) (D : Finset V) (i j : V),
    J.pair i j - (J.deleteVertices D).pair i j ≤ 2 * posPred J D i * posPred J D j

/-- **`Huang` eqs. `(2.4), (2.7)` (`LowTemp` lines 1184–1187):**
Random-current single-visit identity and two-visit upper bound on any finite zero-field
ferromagnetic graph `J`. -/
def HuangVisitMoments : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (J : FiniteGraph V) (i j : V),
    ∃ μ : Finset V → ℝ,
      (∀ C, 0 ≤ μ C) ∧
      (∑ C : Finset V, μ C = J.pair i j) ∧
      (∀ z : V, ∑ C ∈ Finset.univ.filter (fun C : Finset V => z ∈ C), μ C =
        J.pair i z * J.pair z j) ∧
      (∀ z w : V, ∑ C ∈ Finset.univ.filter (fun C : Finset V => z ∈ C ∧ w ∈ C), μ C ≤
        J.pair i z * J.pair z w * J.pair w j + J.pair i w * J.pair w z * J.pair z j)

/-! ### 2. Basic Finite-Graph & `posPred` / `recEnergy` Lemmas -/

lemma fg_pair_nonneg {V : Type*} [Fintype V] [DecidableEq V] (J : FiniteGraph V) (a b : V) :
    0 ≤ J.pair a b := by
  unfold FiniteGraph.pair
  have hrew : (fun σ : V → Bool => spin (σ a) * spin (σ b)) =
      spinProd (Pi.single a 1 + Pi.single b 1) := by
    funext σ; rw [spinProd_add, spinProd_single, spinProd_single]
  rw [hrew]
  exact gibbsMean_spinProd_nonneg J.J J.nonneg (fun _ => 0) (fun _ => le_rfl) _

private lemma finset_sum_biUnion_le {α β : Type*} [DecidableEq α] {s : Finset β}
    {t : β → Finset α} {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ b ∈ s, ∑ x ∈ t b, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    calc ∑ x ∈ t a ∪ s.biUnion t, f x
        ≤ ∑ x ∈ t a, f x + ∑ x ∈ s.biUnion t, f x := by
          rw [← Finset.sum_union_inter]
          linarith [Finset.sum_nonneg (s := t a ∩ s.biUnion t) (f := f) fun x _ => hf x]
      _ ≤ ∑ x ∈ t a, f x + ∑ b ∈ s, ∑ x ∈ t b, f x := add_le_add le_rfl ih

lemma fg_pair_self {V : Type*} [Fintype V] [DecidableEq V] (J : FiniteGraph V) (a : V) :
    J.pair a a = 1 := by
  unfold FiniteGraph.pair FiniteGraph.expect gibbsMean partitionFn
  have h1 : ∀ σ : V → Bool, spin (σ a) * spin (σ a) = 1 := fun σ => spin_mul_self (σ a)
  simp_rw [h1, mul_one]
  exact div_self (partitionFn_pos J.J (fun _ => 0)).ne'

lemma fg_pair_le_one {V : Type*} [Fintype V] [DecidableEq V] (J : FiniteGraph V) (a b : V) :
    J.pair a b ≤ 1 := by
  unfold FiniteGraph.pair FiniteGraph.expect
  have h := abs_gibbsMean_le J.J (fun _ => 0) (fun σ => spin (σ a) * spin (σ b)) 1
    fun σ => by cases σ a <;> cases σ b <;> norm_num [spin]
  exact (abs_le.mp h).2

lemma fg_pair_symm {V : Type*} [Fintype V] [DecidableEq V] (J : FiniteGraph V) (a b : V) :
    J.pair a b = J.pair b a := by
  unfold FiniteGraph.pair
  congr 1; funext σ; ring

lemma fg_pair_mono {V : Type*} [Fintype V] [DecidableEq V] {F J : FiniteGraph V}
    (hJF : J.IsSubgraph F) (a b : V) :
    J.pair a b ≤ F.pair a b := by
  unfold FiniteGraph.pair FiniteGraph.expect
  have hrew : (fun σ : V → Bool => spin (σ a) * spin (σ b)) =
      spinProd (Pi.single a 1 + Pi.single b 1) := by
    funext σ; rw [spinProd_add, spinProd_single, spinProd_single]
  rw [hrew]
  exact gibbsMean_spinProd_mono J.J F.J J.nonneg hJF (fun _ => 0) (fun _ => 0)
    (fun _ => le_rfl) (fun _ => le_rfl) _

lemma fg_pairMeasure_eq_expect_sq {V : Type*} [Fintype V] [DecidableEq V]
    (J : FiniteGraph V) (π : V → ℝ) :
    J.pairMeasure π π = J.expect (fun σ => (∑ v : V, π v * spin (σ v)) ^ 2) := by
  unfold FiniteGraph.pairMeasure FiniteGraph.pair FiniteGraph.expect gibbsMean
  have hinner : ∀ a b : V, π a * π b *
      ((∑ σ : V → Bool, weight J.J (fun _ => 0) σ * (spin (σ a) * spin (σ b))) /
        partitionFn J.J (fun _ => 0)) =
      (∑ σ : V → Bool, weight J.J (fun _ => 0) σ * ((π a * spin (σ a)) * (π b * spin (σ b)))) /
        partitionFn J.J (fun _ => 0) := fun a b => by
    rw [mul_div_assoc', Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun σ _ => by ring
  simp_rw [hinner, ← Finset.sum_div]
  congr 1
  calc ∑ a : V, ∑ b : V, ∑ σ : V → Bool,
          weight J.J (fun _ => 0) σ * ((π a * spin (σ a)) * (π b * spin (σ b)))
      = ∑ a : V, ∑ σ : V → Bool, ∑ b : V,
          weight J.J (fun _ => 0) σ * ((π a * spin (σ a)) * (π b * spin (σ b))) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ σ : V → Bool, ∑ a : V, ∑ b : V,
          weight J.J (fun _ => 0) σ * ((π a * spin (σ a)) * (π b * spin (σ b))) := Finset.sum_comm
    _ = ∑ σ : V → Bool, weight J.J (fun _ => 0) σ * (∑ v : V, π v * spin (σ v)) ^ 2 := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]

lemma fg_pairMeasure_delta_eq_expect {V : Type*} [Fintype V] [DecidableEq V]
    (J : FiniteGraph V) (i : V) (π : V → ℝ) :
    J.pairMeasure (fun v => if v = i then 1 else 0) π =
      J.expect (fun σ => spin (σ i) * ∑ v : V, π v * spin (σ v)) := by
  unfold FiniteGraph.pairMeasure FiniteGraph.pair FiniteGraph.expect gibbsMean
  rw [Finset.sum_eq_single i (fun a _ ha => by simp [ha]) (fun hi => absurd (Finset.mem_univ i) hi)]
  dsimp only
  have h1 : ∀ b : V, (if i = i then (1 : ℝ) else 0) * π b *
      ((∑ σ : V → Bool, weight J.J (fun _ => 0) σ * (spin (σ i) * spin (σ b))) /
        partitionFn J.J (fun _ => 0)) =
      (∑ σ : V → Bool, weight J.J (fun _ => 0) σ * (spin (σ i) * (π b * spin (σ b)))) /
        partitionFn J.J (fun _ => 0) := fun b => by
    rw [if_pos rfl, one_mul, mul_div_assoc', Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun σ _ => by ring
  rw [Finset.sum_congr rfl fun b _ => h1 b, ← Finset.sum_div]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]

lemma fg_pairMeasure_delta_cs {V : Type*} [Fintype V] [DecidableEq V]
    (J : FiniteGraph V) (i : V) (π : V → ℝ) :
    J.pairMeasure (fun v => if v = i then 1 else 0) π ^ 2 ≤ J.pairMeasure π π := by
  rw [fg_pairMeasure_delta_eq_expect, fg_pairMeasure_eq_expect_sq]
  unfold FiniteGraph.expect gibbsMean
  set Z := partitionFn J.J (fun _ => 0)
  have hZ : 0 < Z := partitionFn_pos J.J (fun _ => 0)
  let f : (V → Bool) → ℝ := fun σ => spin (σ i)
  let g : (V → Bool) → ℝ := fun σ => ∑ v : V, π v * spin (σ v)
  have hcs : (∑ σ : V → Bool, weight J.J (fun _ => 0) σ * (f σ * g σ)) ^ 2 ≤
      (∑ σ : V → Bool, weight J.J (fun _ => 0) σ * f σ ^ 2) *
      (∑ σ : V → Bool, weight J.J (fun _ => 0) σ * g σ ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun σ : V → Bool => √(weight J.J (fun _ => 0) σ) * f σ)
      (fun σ : V → Bool => √(weight J.J (fun _ => 0) σ) * g σ)
    convert h using 2
    · refine Finset.sum_congr rfl fun σ _ => ?_
      have hw := (weight_pos J.J (fun _ => 0) σ).le
      calc weight J.J (fun _ => 0) σ * (f σ * g σ)
          = (√(weight J.J (fun _ => 0) σ) * √(weight J.J (fun _ => 0) σ)) * (f σ * g σ) := by
              rw [Real.mul_self_sqrt hw]
        _ = (√(weight J.J (fun _ => 0) σ) * f σ) * (√(weight J.J (fun _ => 0) σ) * g σ) := by ring
    · refine Finset.sum_congr rfl fun σ _ => ?_
      have hw := (weight_pos J.J (fun _ => 0) σ).le
      rw [mul_pow, Real.sq_sqrt hw]
    · refine Finset.sum_congr rfl fun σ _ => ?_
      have hw := (weight_pos J.J (fun _ => 0) σ).le
      rw [mul_pow, Real.sq_sqrt hw]
  have hf1 : ∑ σ : V → Bool, weight J.J (fun _ => 0) σ * f σ ^ 2 = Z := by
    have : ∀ σ, f σ ^ 2 = 1 := fun σ => by dsimp [f]; rw [sq, spin_mul_self]
    simp [this, Z, partitionFn]
  rw [hf1] at hcs
  rw [div_pow, div_le_div_iff₀ (pow_pos hZ 2) hZ]
  nlinarith

lemma fg_pairMeasure_prob_pos {V : Type*} [Fintype V] [DecidableEq V]
    (J : FiniteGraph V) (D : Finset V) (π : V → ℝ)
    (hπ_nn : ∀ v, 0 ≤ π v) (hπ_supp : ∀ v, v ∉ D → π v = 0) (hπ_sum : ∑ v ∈ D, π v = 1) :
    (D.card : ℝ)⁻¹ ≤ J.pairMeasure π π := by
  have hD_ne : D.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hπ_sum
    norm_num at hπ_sum
  have hcard_pos : (0 : ℝ) < (D.card : ℝ) := Nat.cast_pos.mpr hD_ne.card_pos
  have hdiag : ∑ v ∈ D, π v ^ 2 ≤ J.pairMeasure π π := by
    unfold FiniteGraph.pairMeasure
    calc ∑ v ∈ D, π v ^ 2
        = ∑ v ∈ D, π v * π v * J.pair v v := by
            refine Finset.sum_congr rfl fun v _ => by rw [fg_pair_self, mul_one, sq]
      _ ≤ ∑ v ∈ D, ∑ w : V, π v * π w * J.pair v w :=
            Finset.sum_le_sum fun v _ =>
              Finset.single_le_sum (fun w _ => mul_nonneg (mul_nonneg (hπ_nn v) (hπ_nn w))
                (fg_pair_nonneg J v w)) (Finset.mem_univ v)
      _ ≤ ∑ v : V, ∑ w : V, π v * π w * J.pair v w :=
            Finset.sum_le_univ_sum_of_nonneg fun v =>
              Finset.sum_nonneg fun w _ =>
                mul_nonneg (mul_nonneg (hπ_nn v) (hπ_nn w)) (fg_pair_nonneg J v w)
  have hcs : (∑ v ∈ D, π v) ^ 2 ≤ (D.card : ℝ) * ∑ v ∈ D, π v ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq D (fun _ => (1 : ℝ)) π
    simpa [Finset.sum_const, nsmul_eq_mul] using h
  rw [hπ_sum, one_pow] at hcs
  calc (D.card : ℝ)⁻¹
      ≤ ∑ v ∈ D, π v ^ 2 := by
        rw [inv_le_iff_one_le_mul₀ hcard_pos]
        linarith
    _ ≤ J.pairMeasure π π := hdiag

lemma posPred_bddAbove {V : Type*} [Fintype V] [DecidableEq V]
    (J : FiniteGraph V) (D : Finset V) (i : V) :
    BddAbove {r : ℝ | r = 0 ∨ ∃ π : V → ℝ, (∀ v, 0 ≤ π v) ∧ (∀ v, v ∉ D → π v = 0) ∧
      (∑ v ∈ D, π v = 1) ∧ 0 < J.pairMeasure π π ∧
      r = J.pairMeasure (fun v => if v = i then 1 else 0) π / √(J.pairMeasure π π)} := by
  refine ⟨1, ?_⟩
  rintro r (rfl | ⟨π, _, _, _, hpos, rfl⟩)
  · norm_num
  · rw [div_le_one (Real.sqrt_pos.mpr hpos)]
    have h := fg_pairMeasure_delta_cs J i π
    have hsqrt := Real.le_sqrt_of_sq_le h
    exact hsqrt

lemma recEnergy_bddAbove {V : Type*} [Fintype V] [DecidableEq V]
    (J : FiniteGraph V) (D : Finset V) :
    BddAbove {r : ℝ | r = 0 ∨ ∃ π : V → ℝ, (∀ v, 0 ≤ π v) ∧ (∀ v, v ∉ D → π v = 0) ∧
      (∑ v ∈ D, π v = 1) ∧ 0 < J.pairMeasure π π ∧
      r = 1 / √(J.pairMeasure π π)} := by
  refine ⟨√(D.card : ℝ), ?_⟩
  rintro r (rfl | ⟨π, hnn, hsupp, hsum, hpos, rfl⟩)
  · exact Real.sqrt_nonneg _
  · have hlb := fg_pairMeasure_prob_pos J D π hnn hsupp hsum
    have hD_ne : D.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hsum
      norm_num at hsum
    have hcard_pos : (0 : ℝ) < (D.card : ℝ) := Nat.cast_pos.mpr hD_ne.card_pos
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hpos)]
    have h1 : (1 : ℝ) ≤ (D.card : ℝ) * J.pairMeasure π π := by
      have := (inv_le_iff_one_le_mul₀ hcard_pos).mp hlb
      linarith
    calc (1 : ℝ) = √1 := by simp
      _ ≤ √((D.card : ℝ) * J.pairMeasure π π) := Real.sqrt_le_sqrt h1
      _ = √(D.card : ℝ) * √(J.pairMeasure π π) := Real.sqrt_mul hcard_pos.le _

lemma posPred_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (J : FiniteGraph V) (D : Finset V) (i : V) : 0 ≤ posPred J D i :=
  le_csSup (posPred_bddAbove J D i) (Or.inl rfl)

lemma recEnergy_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (J : FiniteGraph V) (D : Finset V) : 0 ≤ recEnergy J D :=
  le_csSup (recEnergy_bddAbove J D) (Or.inl rfl)

lemma posPred_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (J : FiniteGraph V) (D : Finset V) (i : V) : posPred J D i ≤ 1 := by
  refine csSup_le ⟨0, Or.inl rfl⟩ ?_
  rintro r (rfl | ⟨π, _, _, _, hpos, rfl⟩)
  · norm_num
  · rw [div_le_one (Real.sqrt_pos.mpr hpos)]
    exact Real.le_sqrt_of_sq_le (fg_pairMeasure_delta_cs J i π)

lemma posPred_le_of_bound {V : Type*} [Fintype V] [DecidableEq V]
    (J : FiniteGraph V) (D : Finset V) (i : V) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ π : V → ℝ, (∀ v, 0 ≤ π v) → (∀ v, v ∉ D → π v = 0) →
      (∑ v ∈ D, π v = 1) → 0 < J.pairMeasure π π →
      J.pairMeasure (fun v => if v = i then 1 else 0) π ≤ B * √(J.pairMeasure π π)) :
    posPred J D i ≤ B := by
  refine csSup_le ⟨0, Or.inl rfl⟩ ?_
  rintro r (rfl | ⟨π, hnn, hsupp, hsum, hpos, rfl⟩)
  · exact hB
  · exact (div_le_iff₀ (Real.sqrt_pos.mpr hpos)).mpr (h π hnn hsupp hsum hpos)

lemma recEnergy_le_of_bound {V : Type*} [Fintype V] [DecidableEq V]
    (J : FiniteGraph V) (D : Finset V) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ π : V → ℝ, (∀ v, 0 ≤ π v) → (∀ v, v ∉ D → π v = 0) →
      (∑ v ∈ D, π v = 1) → 0 < J.pairMeasure π π →
      1 ≤ B * √(J.pairMeasure π π)) :
    recEnergy J D ≤ B := by
  refine csSup_le ⟨0, Or.inl rfl⟩ ?_
  rintro r (rfl | ⟨π, hnn, hsupp, hsum, hpos, rfl⟩)
  · exact hB
  · exact (div_le_iff₀ (Real.sqrt_pos.mpr hpos)).mpr (h π hnn hsupp hsum hpos)

lemma pairMeasure_delta_le_posPred_mul {V : Type*} [Fintype V] [DecidableEq V]
    (J : FiniteGraph V) (D : Finset V) (i : V) (π : V → ℝ)
    (hnn : ∀ v, 0 ≤ π v) (hsupp : ∀ v, v ∉ D → π v = 0) :
    J.pairMeasure (fun v => if v = i then 1 else 0) π ≤
      posPred J D i * √(J.pairMeasure π π) := by
  set W := ∑ v ∈ D, π v
  have hW_nn : 0 ≤ W := Finset.sum_nonneg fun v _ => hnn v
  by_cases hW0 : W = 0
  · have hπ0 : ∀ v, π v = 0 := fun v => by
      by_cases hv : v ∈ D
      · exact (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => hnn w)).mp hW0 v hv
      · exact hsupp v hv
    have hpm0 : J.pairMeasure (fun v => if v = i then 1 else 0) π = 0 := by
      unfold FiniteGraph.pairMeasure
      simp [hπ0]
    rw [hpm0]
    exact mul_nonneg (posPred_nonneg J D i) (Real.sqrt_nonneg _)
  · have hW_pos : 0 < W := lt_of_le_of_ne hW_nn (Ne.symm hW0)
    let π' : V → ℝ := fun v => π v / W
    have hπ'_nn : ∀ v, 0 ≤ π' v := fun v => div_nonneg (hnn v) hW_pos.le
    have hπ'_supp : ∀ v, v ∉ D → π' v = 0 := fun v hv => by simp [π', hsupp v hv]
    have hπ'_sum : ∑ v ∈ D, π' v = 1 := by
      dsimp [π']
      rw [← Finset.sum_div, div_self hW_pos.ne']
    have hpm'_pos : 0 < J.pairMeasure π' π' := by
      have hD_ne : D.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hπ'_sum
        norm_num at hπ'_sum
      exact lt_of_lt_of_le (inv_pos.mpr (Nat.cast_pos.mpr hD_ne.card_pos))
        (fg_pairMeasure_prob_pos J D π' hπ'_nn hπ'_supp hπ'_sum)
    have hle : J.pairMeasure (fun v => if v = i then 1 else 0) π' / √(J.pairMeasure π' π') ≤
        posPred J D i :=
      le_csSup (posPred_bddAbove J D i)
        (Or.inr ⟨π', hπ'_nn, hπ'_supp, hπ'_sum, hpm'_pos, rfl⟩)
    have hmul' : J.pairMeasure (fun v => if v = i then 1 else 0) π' ≤
        posPred J D i * √(J.pairMeasure π' π') :=
      (div_le_iff₀ (Real.sqrt_pos.mpr hpm'_pos)).mp hle
    have hscale1 : J.pairMeasure (fun v => if v = i then 1 else 0) π =
        W * J.pairMeasure (fun v => if v = i then 1 else 0) π' := by
      unfold FiniteGraph.pairMeasure
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      dsimp [π']; field_simp [hW_pos.ne']
    have hscale2 : J.pairMeasure π π = W ^ 2 * J.pairMeasure π' π' := by
      unfold FiniteGraph.pairMeasure
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      dsimp [π']; field_simp [hW_pos.ne']
    rw [hscale1, hscale2, Real.sqrt_mul (sq_nonneg W), Real.sqrt_sq hW_pos.le]
    nlinarith

lemma sum_le_recEnergy_mul {V : Type*} [Fintype V] [DecidableEq V]
    (J : FiniteGraph V) (D : Finset V) (π : V → ℝ)
    (hnn : ∀ v, 0 ≤ π v) (hsupp : ∀ v, v ∉ D → π v = 0) :
    ∑ v ∈ D, π v ≤ recEnergy J D * √(J.pairMeasure π π) := by
  set W := ∑ v ∈ D, π v
  have hW_nn : 0 ≤ W := Finset.sum_nonneg fun v _ => hnn v
  by_cases hW0 : W = 0
  · rw [hW0]; exact mul_nonneg (recEnergy_nonneg J D) (Real.sqrt_nonneg _)
  · have hW_pos : 0 < W := lt_of_le_of_ne hW_nn (Ne.symm hW0)
    let π' : V → ℝ := fun v => π v / W
    have hπ'_nn : ∀ v, 0 ≤ π' v := fun v => div_nonneg (hnn v) hW_pos.le
    have hπ'_supp : ∀ v, v ∉ D → π' v = 0 := fun v hv => by simp [π', hsupp v hv]
    have hπ'_sum : ∑ v ∈ D, π' v = 1 := by
      dsimp [π']; rw [← Finset.sum_div, div_self hW_pos.ne']
    have hpm'_pos : 0 < J.pairMeasure π' π' := by
      have hD_ne : D.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hπ'_sum
        norm_num at hπ'_sum
      exact lt_of_lt_of_le (inv_pos.mpr (Nat.cast_pos.mpr hD_ne.card_pos))
        (fg_pairMeasure_prob_pos J D π' hπ'_nn hπ'_supp hπ'_sum)
    have hle : 1 / √(J.pairMeasure π' π') ≤ recEnergy J D :=
      le_csSup (recEnergy_bddAbove J D)
        (Or.inr ⟨π', hπ'_nn, hπ'_supp, hπ'_sum, hpm'_pos, rfl⟩)
    have hmul' : 1 ≤ recEnergy J D * √(J.pairMeasure π' π') :=
      (div_le_iff₀ (Real.sqrt_pos.mpr hpm'_pos)).mp hle
    have hscale2 : J.pairMeasure π π = W ^ 2 * J.pairMeasure π' π' := by
      unfold FiniteGraph.pairMeasure
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      dsimp [π']; field_simp [hW_pos.ne']
    rw [hscale2, Real.sqrt_mul (sq_nonneg W), Real.sqrt_sq hW_pos.le]
    nlinarith

/-- **Subadditivity of `posPred^2` over finite covers:**
if `D ⊆ ⋃_{k ∈ I} D_k`, then `posPred J D i ^ 2 ≤ ∑_{k ∈ I} posPred J (D_k) i ^ 2`. -/
theorem posPred_sq_subadd {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι]
    (J : FiniteGraph V) (D : Finset V) (i : V) (I : Finset ι) (D_fam : ι → Finset V)
    (hcov : D ⊆ I.biUnion D_fam) :
    posPred J D i ^ 2 ≤ ∑ k ∈ I, posPred J (D_fam k) i ^ 2 := by
  have hsum_nn : 0 ≤ ∑ k ∈ I, posPred J (D_fam k) i ^ 2 :=
    Finset.sum_nonneg fun k _ => sq_nonneg _
  suffices h : posPred J D i ≤ √(∑ k ∈ I, posPred J (D_fam k) i ^ 2) by
    have hsq := pow_le_pow_left₀ (posPred_nonneg J D i) h 2
    rwa [Real.sq_sqrt hsum_nn] at hsq
  refine posPred_le_of_bound J D i (Real.sqrt_nonneg _) fun π hnn hsupp hsum hpos => ?_
  -- Assign each `v ∈ D` to one `k ∈ I` with `v ∈ D_fam k`
  classical
  let assign : V → Option ι := fun v =>
    if h : ∃ k ∈ I, v ∈ D_fam k then some (Classical.choose h) else none
  have hassign_some : ∀ v ∈ D, ∃ k ∈ I, assign v = some k ∧ v ∈ D_fam k := by
    intro v hv
    have hex : ∃ k ∈ I, v ∈ D_fam k := Finset.mem_biUnion.mp (hcov hv)
    refine ⟨Classical.choose hex, (Classical.choose_spec hex).1, ?_, (Classical.choose_spec hex).2⟩
    dsimp [assign]; rw [dif_pos hex]
  let π_k (k : ι) (v : V) : ℝ := if assign v = some k then π v else 0
  have hπk_nn : ∀ k v, 0 ≤ π_k k v := fun k v => by
    dsimp [π_k]; split_ifs
    · exact hnn v
    · exact le_rfl
  have hπk_supp : ∀ k v, v ∉ D_fam k → π_k k v = 0 := fun k v hv => by
    dsimp [π_k]; split_ifs with h
    · exfalso
      dsimp [assign] at h
      split_ifs at h with hex
      · have hk := Option.some.inj h
        rw [← hk] at hv
        exact hv (Classical.choose_spec hex).2
    · rfl
  have hπ_decomp : ∀ v, π v = ∑ k ∈ I, π_k k v := fun v => by
    by_cases hv : v ∈ D
    · obtain ⟨k₀, hk₀I, hk₀eq, _⟩ := hassign_some v hv
      rw [Finset.sum_eq_single k₀
        (fun k _ hne => by dsimp [π_k]; rw [hk₀eq, if_neg (by intro he; exact hne (Option.some.inj he).symm)])
        (fun h => absurd hk₀I h)]
      simp [π_k, hk₀eq]
    · rw [hsupp v hv]
      symm; refine Finset.sum_eq_zero fun k _ => ?_
      dsimp [π_k]; split_ifs <;> simp [hsupp v hv]
  have hlin : J.pairMeasure (fun v => if v = i then 1 else 0) π =
      ∑ k ∈ I, J.pairMeasure (fun v => if v = i then 1 else 0) (π_k k) := by
    unfold FiniteGraph.pairMeasure
    simp_rw [hπ_decomp, Finset.mul_sum, Finset.sum_mul]
    calc ∑ a : V, ∑ b : V, ∑ k ∈ I, (if a = i then 1 else 0) * π_k k b * J.pair a b
        = ∑ a : V, ∑ k ∈ I, ∑ b : V, (if a = i then 1 else 0) * π_k k b * J.pair a b :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ k ∈ I, ∑ a : V, ∑ b : V, (if a = i then 1 else 0) * π_k k b * J.pair a b := Finset.sum_comm
  have henergy : ∑ k ∈ I, J.pairMeasure (π_k k) (π_k k) ≤ J.pairMeasure π π := by
    unfold FiniteGraph.pairMeasure
    calc ∑ k ∈ I, ∑ a : V, ∑ b : V, π_k k a * π_k k b * J.pair a b
        = ∑ a : V, ∑ b : V, (∑ k ∈ I, π_k k a * π_k k b) * J.pair a b := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_mul]
      _ ≤ ∑ a : V, ∑ b : V, (π a * π b) * J.pair a b := by
            refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
              mul_le_mul_of_nonneg_right ?_ (fg_pair_nonneg J a b)
            rw [hπ_decomp a, hπ_decomp b, Finset.sum_mul]
            refine Finset.sum_le_sum fun k _ => ?_
            rw [Finset.mul_sum]
            exact Finset.single_le_sum (fun l _ => mul_nonneg (hπk_nn k a) (hπk_nn l b)) (by
              -- wait: k ∈ I
              assumption)
  have hbound : J.pairMeasure (fun v => if v = i then 1 else 0) π ≤
      ∑ k ∈ I, posPred J (D_fam k) i * √(J.pairMeasure (π_k k) (π_k k)) := by
    rw [hlin]
    exact Finset.sum_le_sum fun k _ =>
      pairMeasure_delta_le_posPred_mul J (D_fam k) i (π_k k) (hπk_nn k) (hπk_supp k)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq I
    (fun k => posPred J (D_fam k) i)
    (fun k => √(J.pairMeasure (π_k k) (π_k k)))
  have hpmk_nn : ∀ k, 0 ≤ J.pairMeasure (π_k k) (π_k k) := fun k => by
    unfold FiniteGraph.pairMeasure
    exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      mul_nonneg (mul_nonneg (hπk_nn k a) (hπk_nn k b)) (fg_pair_nonneg J a b)
  have hsq_eq : ∑ k ∈ I, (√(J.pairMeasure (π_k k) (π_k k))) ^ 2 =
      ∑ k ∈ I, J.pairMeasure (π_k k) (π_k k) :=
    Finset.sum_congr rfl fun k _ => Real.sq_sqrt (hpmk_nn k)
  rw [hsq_eq] at hcs
  have hle_prod : (∑ k ∈ I, posPred J (D_fam k) i * √(J.pairMeasure (π_k k) (π_k k))) ^ 2 ≤
      (∑ k ∈ I, posPred J (D_fam k) i ^ 2) * J.pairMeasure π π :=
    hcs.trans (mul_le_mul_of_nonneg_left henergy hsum_nn)
  have hsqrt := Real.le_sqrt_of_sq_le hle_prod
  rw [Real.sqrt_mul hsum_nn] at hsqrt
  exact hbound.trans hsqrt

/-- **Subadditivity of `recEnergy^2` over finite covers:**
if `D ⊆ ⋃_{k ∈ I} D_k`, then `recEnergy J D ^ 2 ≤ ∑_{k ∈ I} recEnergy J (D_fam k) ^ 2`. -/
theorem recEnergy_sq_subadd {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι]
    (J : FiniteGraph V) (D : Finset V) (I : Finset ι) (D_fam : ι → Finset V)
    (hcov : D ⊆ I.biUnion D_fam) :
    recEnergy J D ^ 2 ≤ ∑ k ∈ I, recEnergy J (D_fam k) ^ 2 := by
  have hsum_nn : 0 ≤ ∑ k ∈ I, recEnergy J (D_fam k) ^ 2 :=
    Finset.sum_nonneg fun k _ => sq_nonneg _
  suffices h : recEnergy J D ≤ √(∑ k ∈ I, recEnergy J (D_fam k) ^ 2) by
    have hsq := pow_le_pow_left₀ (recEnergy_nonneg J D) h 2
    rwa [Real.sq_sqrt hsum_nn] at hsq
  refine recEnergy_le_of_bound J D (Real.sqrt_nonneg _) fun π hnn hsupp hsum _ => ?_
  classical
  let assign : V → Option ι := fun v =>
    if h : ∃ k ∈ I, v ∈ D_fam k then some (Classical.choose h) else none
  have hassign_some : ∀ v ∈ D, ∃ k ∈ I, assign v = some k ∧ v ∈ D_fam k := by
    intro v hv
    have hex : ∃ k ∈ I, v ∈ D_fam k := Finset.mem_biUnion.mp (hcov hv)
    refine ⟨Classical.choose hex, (Classical.choose_spec hex).1, ?_, (Classical.choose_spec hex).2⟩
    dsimp [assign]; rw [dif_pos hex]
  let π_k (k : ι) (v : V) : ℝ := if assign v = some k then π v else 0
  have hπk_nn : ∀ k v, 0 ≤ π_k k v := fun k v => by
    dsimp [π_k]; split_ifs
    · exact hnn v
    · exact le_rfl
  have hπk_supp : ∀ k v, v ∉ D_fam k → π_k k v = 0 := fun k v hv => by
    dsimp [π_k]; split_ifs with h
    · exfalso; dsimp [assign] at h
      split_ifs at h with hex
      · rw [← Option.some.inj h] at hv; exact hv (Classical.choose_spec hex).2
    · rfl
  have hπ_decomp : ∀ v, π v = ∑ k ∈ I, π_k k v := fun v => by
    by_cases hv : v ∈ D
    · obtain ⟨k₀, hk₀I, hk₀eq, _⟩ := hassign_some v hv
      rw [Finset.sum_eq_single k₀
        (fun k _ hne => by dsimp [π_k]; rw [hk₀eq, if_neg (by intro he; exact hne (Option.some.inj he).symm)])
        (fun h => absurd hk₀I h)]
      simp [π_k, hk₀eq]
    · rw [hsupp v hv]
      symm; refine Finset.sum_eq_zero fun k _ => ?_
      dsimp [π_k]; split_ifs <;> simp [hsupp v hv]
  have hsum_eq : (1 : ℝ) = ∑ k ∈ I, ∑ v ∈ D_fam k, π_k k v := by
    rw [← hsum]
    calc ∑ v ∈ D, π v = ∑ v : V, π v :=
            Finset.sum_subset (Finset.subset_univ D) fun v _ hv => hsupp v hv
      _ = ∑ v : V, ∑ k ∈ I, π_k k v := Finset.sum_congr rfl fun v _ => hπ_decomp v
      _ = ∑ k ∈ I, ∑ v : V, π_k k v := Finset.sum_comm
      _ = ∑ k ∈ I, ∑ v ∈ D_fam k, π_k k v := by
            refine Finset.sum_congr rfl fun k _ => ?_
            symm; exact Finset.sum_subset (Finset.subset_univ _) fun v _ hv => hπk_supp k v hv
  have henergy : ∑ k ∈ I, J.pairMeasure (π_k k) (π_k k) ≤ J.pairMeasure π π := by
    unfold FiniteGraph.pairMeasure
    calc ∑ k ∈ I, ∑ a : V, ∑ b : V, π_k k a * π_k k b * J.pair a b
        = ∑ a : V, ∑ b : V, (∑ k ∈ I, π_k k a * π_k k b) * J.pair a b := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_mul]
      _ ≤ ∑ a : V, ∑ b : V, (π a * π b) * J.pair a b := by
            refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
              mul_le_mul_of_nonneg_right ?_ (fg_pair_nonneg J a b)
            rw [hπ_decomp a, hπ_decomp b, Finset.sum_mul]
            refine Finset.sum_le_sum fun k hk => ?_
            rw [Finset.mul_sum]
            exact Finset.single_le_sum (fun l _ => mul_nonneg (hπk_nn k a) (hπk_nn l b)) hk
  have hbound : (1 : ℝ) ≤ ∑ k ∈ I, recEnergy J (D_fam k) * √(J.pairMeasure (π_k k) (π_k k)) := by
    rw [hsum_eq]
    exact Finset.sum_le_sum fun k _ => sum_le_recEnergy_mul J (D_fam k) (π_k k) (hπk_nn k) (hπk_supp k)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq I
    (fun k => recEnergy J (D_fam k))
    (fun k => √(J.pairMeasure (π_k k) (π_k k)))
  have hpmk_nn : ∀ k, 0 ≤ J.pairMeasure (π_k k) (π_k k) := fun k => by
    unfold FiniteGraph.pairMeasure
    exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      mul_nonneg (mul_nonneg (hπk_nn k a) (hπk_nn k b)) (fg_pair_nonneg J a b)
  rw [Finset.sum_congr rfl fun k _ => Real.sq_sqrt (hpmk_nn k)] at hcs
  have hle_prod := hcs.trans (mul_le_mul_of_nonneg_left henergy hsum_nn)
  have hsqrt := Real.le_sqrt_of_sq_le hle_prod
  rw [Real.sqrt_mul hsum_nn] at hsqrt
  exact hbound.trans hsqrt

lemma posPred_singleton_le {V : Type*} [Fintype V] [DecidableEq V]
    (J : FiniteGraph V) (v i : V) : posPred J {v} i ≤ J.pair i v := by
  refine posPred_le_of_bound J {v} i (fg_pair_nonneg J i v) fun π _ hsupp hsum _ => ?_
  have hπv : π v = 1 := by simpa using hsum
  have hpm : J.pairMeasure π π = 1 := by
    unfold FiniteGraph.pairMeasure
    rw [Finset.sum_eq_single v (fun a _ ha => by simp [hsupp a (by simpa using ha)])
      (fun h => absurd (Finset.mem_univ v) h)]
    rw [Finset.sum_eq_single v (fun b _ hb => by simp [hsupp b (by simpa using hb)])
      (fun h => absurd (Finset.mem_univ v) h)]
    rw [hπv, one_mul, one_mul, fg_pair_self]
  have hd : J.pairMeasure (fun a => if a = i then 1 else 0) π = J.pair i v := by
    unfold FiniteGraph.pairMeasure
    rw [Finset.sum_eq_single i (fun a _ ha => by simp [ha]) (fun h => absurd (Finset.mem_univ i) h)]
    rw [Finset.sum_eq_single v (fun b _ hb => by simp [hsupp b (by simpa using hb)])
      (fun h => absurd (Finset.mem_univ v) h)]
    simp [hπv]
  rw [hpm, hd, Real.sqrt_one, mul_one]

lemma recEnergy_singleton_le {V : Type*} [Fintype V] [DecidableEq V]
    (J : FiniteGraph V) (v : V) : recEnergy J {v} ≤ 1 := by
  refine recEnergy_le_of_bound J {v} zero_le_one fun π _ hsupp hsum _ => ?_
  have hπv : π v = 1 := by simpa using hsum
  have hpm : J.pairMeasure π π = 1 := by
    unfold FiniteGraph.pairMeasure
    rw [Finset.sum_eq_single v (fun a _ ha => by simp [hsupp a (by simpa using ha)])
      (fun h => absurd (Finset.mem_univ v) h)]
    rw [Finset.sum_eq_single v (fun b _ hb => by simp [hsupp b (by simpa using hb)])
      (fun h => absurd (Finset.mem_univ v) h)]
    rw [hπv, one_mul, one_mul, fg_pair_self]
  rw [hpm, Real.sqrt_one, mul_one]

/-- **Prediction bound by pinned mean:**
for `i ∉ D`, `posPred J D i ≤ J.condMeanOnConst D true (fun σ => spin (σ i))`. -/
theorem posPred_le_condMeanOnConst {V : Type*} [Fintype V] [DecidableEq V]
    (J : FiniteGraph V) (D : Finset V) (i : V) (hi : i ∉ D) :
    posPred J D i ≤ J.condMeanOnConst D true (fun σ => spin (σ i)) := by
  set M := J.condMeanOnConst D true (fun σ => spin (σ i))
  -- First show `0 ≤ M`
  have hM_nn : 0 ≤ M := by
    let α : V → ℝ := fun v => if v = i then 1 else 0
    have hα_nn : ∀ a, 0 ≤ α a := fun a => by dsimp [α]; split_ifs <;> norm_num
    have hα_out : ∀ a ∈ D, α a = 0 := fun a ha => by
      dsimp [α]; split_ifs with h
      · exact absurd (h ▸ ha) hi
      · rfl
    have h := abs_condMean_le_condMeanOnConst_true J D α hα_nn hα_out (fun _ => true)
    have hsum : ∑ a : V, α a * J.condMeanOnConst D true (fun σ => spin (σ a)) = M := by
      rw [Finset.sum_eq_single i (fun a _ ha => by simp [α, ha])
        (fun h => absurd (Finset.mem_univ i) h)]
      simp [α, M]
    rw [hsum] at h
    exact (abs_nonneg _).trans h
  refine posPred_le_of_bound J D i hM_nn fun π hnn hsupp hsum hpos => ?_
  -- Condition on `σ|_D = η` in `J.expect (σ_i * X_π)` where `X_π(σ) = ∑_{v ∈ D} π v σ_v` depends only on `D`
  let p_out (v : V) : Prop := v ∉ D
  let eqv := (Equiv.piEquivPiSubtypeProd p_out (fun _ => Bool)).symm
  let X (η : {v : V // ¬ p_out v} → Bool) : ℝ :=
    ∑ v : {v : V // ¬ p_out v}, π v.1 * spin (η v)
  have hX_eq : ∀ ξ η, (∑ v : V, π v * spin (eqv (ξ, η) v)) = X η := by
    intro ξ η
    rw [← Finset.sum_subset (Finset.subset_univ D) (fun v _ hv => by simp [hsupp v hv])]
    symm
    refine Finset.sum_bij (fun (v : {v : V // ¬ p_out v}) _ => v.1)
      (fun v _ => Decidable.of_not_not v.2)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun v hv => ⟨⟨v, not_not.mpr hv⟩, Finset.mem_univ _, rfl⟩)
      (fun v _ => by
        congr 1
        dsimp [eqv]
        simp [Equiv.piEquivPiSubtypeProd, v.2])
  -- Conditional expectation decomposition over `(ξ, η)`
  set Z := partitionFn J.J (fun _ => 0)
  have hZ : 0 < Z := partitionFn_pos J.J (fun _ => 0)
  let Z_η (η : {v : V // ¬ p_out v} → Bool) : ℝ :=
    ∑ ξ : {v : V // p_out v} → Bool, weight J.J (fun _ => 0) (eqv (ξ, η))
  have hZ_η_pos : ∀ η, 0 < Z_η η := fun η =>
    Finset.sum_pos (fun ξ _ => weight_pos J.J (fun _ => 0) _) Finset.univ_nonempty
  have hZ_sum : ∑ η, Z_η η = Z := by
    dsimp [Z_η, Z, partitionFn]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']
    exact Fintype.sum_equiv eqv _ _ fun _ => rfl
  -- Bound `|∑_ξ weight(eqv(ξ, η)) * spin (ξ ⟨i, hi⟩)| ≤ M * Z_η η` via `abs_condMean_le_condMeanOnConst_true`
  have hcond_bd : ∀ η : {v : V // ¬ p_out v} → Bool,
      |∑ ξ : {v : V // p_out v} → Bool,
          weight J.J (fun _ => 0) (eqv (ξ, η)) * spin (eqv (ξ, η) i)| ≤ M * Z_η η := by
    intro η
    let η' : {v : V // v ∈ D} → Bool := fun q => η ⟨q.1, not_not.mpr q.2⟩
    let α : V → ℝ := fun v => if v = i then 1 else 0
    have hα_nn : ∀ a, 0 ≤ α a := fun a => by dsimp [α]; split_ifs <;> norm_num
    have hα_out : ∀ a ∈ D, α a = 0 := fun a ha => by
      dsimp [α]; split_ifs with h
      · exact absurd (h ▸ ha) hi
      · rfl
    have hbd := abs_condMean_le_condMeanOnConst_true J D α hα_nn hα_out η'
    have hsum_rhs : ∑ a : V, α a * J.condMeanOnConst D true (fun σ => spin (σ a)) = M := by
      rw [Finset.sum_eq_single i (fun a _ ha => by simp [α, ha])
        (fun h => absurd (Finset.mem_univ i) h)]
      simp [α, M]
    rw [hsum_rhs] at hbd
    have hfun_eq : (fun ξ : {v : V // p_out v} → Bool =>
        ∑ a : {v : V // p_out v}, α a.1 * spin (ξ a)) = fun ξ => spin (ξ ⟨i, hi⟩) := by
      funext ξ
      rw [Finset.sum_eq_single (⟨i, hi⟩ : {v : V // p_out v})
        (fun a _ ha => by
          have hne : a.1 ≠ i := fun h => ha (Subtype.ext h)
          simp [α, hne])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp [α]
    rw [hfun_eq] at hbd
    -- Factor `weight J.J 0 (eqv (ξ, η)) = C(η) * weight J_in (inducedField ...) ξ`
    obtain ⟨Cη, hCη_pos, hfac⟩ : ∃ Cη : ℝ, 0 < Cη ∧
        ∀ ξ : {v : V // p_out v} → Bool,
          weight J.J (fun _ => 0) (eqv (ξ, η)) =
            Cη * weight (fun u w : {v : V // p_out v} => J.J u.1 w.1)
              (inducedField p_out J.J (fun _ => 0) η) ξ := by
      refine ⟨Real.exp ((1 / 2 : ℝ) * ∑ u : {v : V // ¬ p_out v},
          ∑ w : {v : V // ¬ p_out v}, J.J u.1 w.1 * spin (η u) * spin (η w)),
        Real.exp_pos _, fun ξ => ?_⟩
      unfold weight
      rw [← Real.exp_add]
      congr 1
      unfold interaction inducedField
      simp only [zero_mul, Finset.sum_const_zero, add_zero, zero_add]
      have hsplit : ∀ f : V → ℝ,
          ∑ v : V, f v = (∑ u : {v : V // p_out v}, f u.1) + ∑ u : {v : V // ¬ p_out v}, f u.1 :=
        fun f => (Fintype.sum_subtype_add_sum_subtype p_out f).symm
      rw [hsplit]
      have h1 : ∀ u : {v : V // p_out v},
          ∑ w : V, J.J u.1 w * (spin (eqv (ξ, η) u.1) * spin (eqv (ξ, η) w)) =
          (∑ w : {v : V // p_out v}, J.J u.1 w.1 * (spin (ξ u) * spin (ξ w))) +
          (∑ w : {v : V // ¬ p_out v}, J.J u.1 w.1 * (spin (ξ u) * spin (η w))) := fun u => by
        rw [hsplit]
        congr 1
        · refine Finset.sum_congr rfl fun w _ => by
            simp [eqv, Equiv.piEquivPiSubtypeProd, u.2, w.2]
        · refine Finset.sum_congr rfl fun w _ => by
            simp [eqv, Equiv.piEquivPiSubtypeProd, u.2, w.2]
      have h2 : ∀ u : {v : V // ¬ p_out v},
          ∑ w : V, J.J u.1 w * (spin (eqv (ξ, η) u.1) * spin (eqv (ξ, η) w)) =
          (∑ w : {v : V // p_out v}, J.J w.1 u.1 * (spin (ξ w) * spin (η u))) +
          (∑ w : {v : V // ¬ p_out v}, J.J u.1 w.1 * (spin (η u) * spin (η w))) := fun u => by
        rw [hsplit]
        congr 1
        · refine Finset.sum_congr rfl fun w _ => by
            rw [show eqv (ξ, η) u.1 = η u by simp [eqv, Equiv.piEquivPiSubtypeProd, u.2],
                show eqv (ξ, η) w.1 = ξ w by simp [eqv, Equiv.piEquivPiSubtypeProd, w.2],
                J.symm u.1 w.1]
            ring
        · refine Finset.sum_congr rfl fun w _ => by
            simp [eqv, Equiv.piEquivPiSubtypeProd, u.2, w.2]
      simp_rw [h1, h2, Finset.sum_add_distrib]
      have hcomm : (∑ u : {v : V // ¬ p_out v}, ∑ w : {v : V // p_out v},
            J.J w.1 u.1 * (spin (ξ w) * spin (η u))) =
          ∑ w : {v : V // p_out v}, ∑ u : {v : V // ¬ p_out v},
            J.J w.1 u.1 * (spin (ξ w) * spin (η u)) := Finset.sum_comm
      rw [hcomm]
      have hlin_f : (∑ u : {v : V // p_out v},
            (∑ q : {v : V // ¬ p_out v}, J.J u.1 q.1 * spin (η q)) * spin (ξ u)) =
          ∑ u : {v : V // p_out v}, ∑ q : {v : V // ¬ p_out v},
            J.J u.1 q.1 * (spin (ξ u) * spin (η q)) := by
        refine Finset.sum_congr rfl fun u _ => by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun q _ => by ring
      have hlast : (∑ u : {v : V // ¬ p_out v}, ∑ w : {v : V // ¬ p_out v},
            J.J u.1 w.1 * spin (η u) * spin (η w)) =
          ∑ u : {v : V // ¬ p_out v}, ∑ w : {v : V // ¬ p_out v},
            J.J u.1 w.1 * (spin (η u) * spin (η w)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [hlin_f, hlast]; ring
    have hZ_eq : Z_η η = Cη * partitionFn (fun u w : {v : V // p_out v} => J.J u.1 w.1)
        (inducedField p_out J.J (fun _ => 0) η) := by
      dsimp [Z_η, partitionFn]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ξ _ => hfac ξ
    have hnum_eq : (∑ ξ : {v : V // p_out v} → Bool,
          weight J.J (fun _ => 0) (eqv (ξ, η)) * spin (eqv (ξ, η) i)) =
        Cη * (∑ ξ : {v : V // p_out v} → Bool,
          weight (fun u w : {v : V // p_out v} => J.J u.1 w.1)
            (inducedField p_out J.J (fun _ => 0) η) ξ * spin (ξ ⟨i, hi⟩)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      rw [hfac ξ]
      have hsi : eqv (ξ, η) i = ξ ⟨i, hi⟩ := by
        change (if h : p_out i then ξ ⟨i, h⟩ else η ⟨i, h⟩) = ξ ⟨i, hi⟩
        rw [dif_pos hi]
      rw [hsi]; ring
    have hη_eq : (fun q : {v : V // ¬ p_out v} => η' ⟨q.1, Decidable.of_not_not q.2⟩) = η := by
      funext q; rfl
    rw [hη_eq] at hbd
    unfold gibbsMean at hbd
    have hZp : 0 < partitionFn (fun u w : {v : V // p_out v} => J.J u.1 w.1)
        (inducedField p_out J.J (fun _ => 0) η) := partitionFn_pos _ _
    rw [abs_div, abs_of_pos hZp, div_le_iff₀ hZp] at hbd
    rw [hnum_eq, hZ_eq, abs_mul, abs_of_pos hCη_pos]
    nlinarith
  -- Now bound `J.pairMeasure δ_i π = (∑_η X η * ∑_ξ weight(eqv(ξ, η)) * spin i) / Z`
  rw [fg_pairMeasure_delta_eq_expect, fg_pairMeasure_eq_expect_sq]
  unfold FiniteGraph.expect gibbsMean
  have hnum_split : (∑ σ : V → Bool, weight J.J (fun _ => 0) σ *
        (spin (σ i) * ∑ v : V, π v * spin (σ v))) =
      ∑ η, X η * ∑ ξ, weight J.J (fun _ => 0) (eqv (ξ, η)) * spin (eqv (ξ, η) i) := by
    rw [← Fintype.sum_equiv eqv _ _ fun _ => rfl, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun η _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [hX_eq ξ η]; ring
  have hden_split : (∑ σ : V → Bool, weight J.J (fun _ => 0) σ *
        (∑ v : V, π v * spin (σ v)) ^ 2) =
      ∑ η, Z_η η * X η ^ 2 := by
    rw [← Fintype.sum_equiv eqv _ _ fun _ => rfl, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun η _ => ?_
    dsimp [Z_η]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [hX_eq ξ η]
  rw [hnum_split, hden_split]
  have h1 : (∑ η, X η * ∑ ξ, weight J.J (fun _ => 0) (eqv (ξ, η)) * spin (eqv (ξ, η) i)) ≤
      M * ∑ η, Z_η η * |X η| := by
    calc (∑ η, X η * ∑ ξ, weight J.J (fun _ => 0) (eqv (ξ, η)) * spin (eqv (ξ, η) i))
        ≤ ∑ η, |X η| * |∑ ξ, weight J.J (fun _ => 0) (eqv (ξ, η)) * spin (eqv (ξ, η) i)| :=
            Finset.sum_le_sum fun η _ => by rw [← abs_mul]; exact le_abs_self _
      _ ≤ ∑ η, |X η| * (M * Z_η η) :=
            Finset.sum_le_sum fun η _ => mul_le_mul_of_nonneg_left (hcond_bd η) (abs_nonneg _)
      _ = M * ∑ η, Z_η η * |X η| := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun η _ => by ring
  have hcs : (∑ η, Z_η η * |X η|) ^ 2 ≤ Z * ∑ η, Z_η η * X η ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun η => √(Z_η η)) (fun η => √(Z_η η) * |X η|)
    have hl : (∑ η, √(Z_η η) * (√(Z_η η) * |X η|)) = ∑ η, Z_η η * |X η| :=
      Finset.sum_congr rfl fun η _ => by
        rw [← mul_assoc, Real.mul_self_sqrt (hZ_η_pos η).le]
    have hr1 : (∑ η, √(Z_η η) ^ 2) = Z := by
      rw [← hZ_sum]; exact Finset.sum_congr rfl fun η _ => Real.sq_sqrt (hZ_η_pos η).le
    have hr2 : (∑ η, (√(Z_η η) * |X η|) ^ 2) = ∑ η, Z_η η * X η ^ 2 :=
      Finset.sum_congr rfl fun η _ => by
        rw [mul_pow, Real.sq_sqrt (hZ_η_pos η).le, sq_abs]
    rwa [hl, hr1, hr2] at h
  have hcs_sqrt : (∑ η, Z_η η * |X η|) / Z ≤ √((∑ η, Z_η η * X η ^ 2) / Z) := by
    have hnn_lhs : 0 ≤ (∑ η, Z_η η * |X η|) / Z :=
      div_nonneg (Finset.sum_nonneg fun η _ => mul_nonneg (hZ_η_pos η).le (abs_nonneg _)) hZ.le
    refine Real.le_sqrt_of_sq_le ?_
    rw [div_pow, div_le_div_iff₀ (pow_pos hZ 2) hZ]
    nlinarith
  calc (∑ η, X η * ∑ ξ, weight J.J (fun _ => 0) (eqv (ξ, η)) * spin (eqv (ξ, η) i)) / Z
      ≤ (M * ∑ η, Z_η η * |X η|) / Z := div_le_div_of_nonneg_right h1 hZ.le
    _ = M * ((∑ η, Z_η η * |X η|) / Z) := by ring
    _ ≤ M * √((∑ η, Z_η η * X η ^ 2) / Z) := mul_le_mul_of_nonneg_left hcs_sqrt hM_nn

/-- **Two-visit inequality from `HuangVisitMoments` (`Huang` eq. `(2.8)`):**
also works for any nonnegative measure `α` on the right endpoint. -/
theorem huang_two_visit_measure {V : Type} [Fintype V] [DecidableEq V]
    (hVisit : HuangVisitMoments) (J : FiniteGraph V) (i : V) (α : V → ℝ)
    (hα_nn : ∀ v, 0 ≤ α v) (S : Finset V) (π : V → ℝ) (hπ_nn : ∀ q ∈ S, 0 ≤ π q) :
    (∑ q ∈ S, π q * J.pair i q * J.pairMeasure (fun v => if v = q then 1 else 0) α) ^ 2 ≤
      2 * J.pairMeasure (fun v => if v = i then 1 else 0) α *
        ∑ q ∈ S, ∑ q' ∈ S, π q * π q' * J.pair i q * J.pair q q' *
          J.pairMeasure (fun v => if v = q' then 1 else 0) α := by
  classical
  choose μ hμ_nn hμ_tot hμ_one hμ_two using fun j : V => hVisit J i j
  let w (C : Finset V) : ℝ := ∑ j : V, α j * μ j C
  have hw_nn : ∀ C, 0 ≤ w C := fun C =>
    Finset.sum_nonneg fun j _ => mul_nonneg (hα_nn j) (hμ_nn j C)
  have hw_tot : ∑ C : Finset V, w C = J.pairMeasure (fun v => if v = i then 1 else 0) α := by
    dsimp [w]; rw [Finset.sum_comm]
    unfold FiniteGraph.pairMeasure
    symm
    rw [Finset.sum_eq_single i (fun a _ ha => by simp [ha]) (fun h => absurd (Finset.mem_univ i) h)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, hμ_tot j]; simp [mul_comm]
  let Z (C : Finset V) : ℝ := ∑ q ∈ S, if q ∈ C then π q else 0
  have hZ_one : ∑ C : Finset V, w C * Z C =
      ∑ q ∈ S, π q * J.pair i q * J.pairMeasure (fun v => if v = q then 1 else 0) α := by
    dsimp [Z]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q hq => ?_
    calc ∑ C : Finset V, w C * (if q ∈ C then π q else 0)
        = π q * ∑ C ∈ Finset.univ.filter (fun C : Finset V => q ∈ C), w C := by
            rw [Finset.mul_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl fun C _ => by split_ifs <;> ring
      _ = π q * ∑ j : V, α j * (J.pair i q * J.pair q j) := by
            congr 1; dsimp [w]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum, hμ_one j q]
      _ = π q * J.pair i q * J.pairMeasure (fun v => if v = q then 1 else 0) α := by
            unfold FiniteGraph.pairMeasure
            symm
            rw [Finset.sum_eq_single q (fun a _ ha => by simp [ha])
              (fun h => absurd (Finset.mem_univ q) h)]
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by simp; ring
  have hZ_two : ∑ C : Finset V, w C * Z C ^ 2 ≤
      2 * ∑ q ∈ S, ∑ q' ∈ S, π q * π q' * J.pair i q * J.pair q q' *
        J.pairMeasure (fun v => if v = q' then 1 else 0) α := by
    have hexp : ∑ C : Finset V, w C * Z C ^ 2 =
        ∑ q ∈ S, ∑ q' ∈ S, π q * π q' *
          ∑ C ∈ Finset.univ.filter (fun C : Finset V => q ∈ C ∧ q' ∈ C), w C := by
      dsimp [Z]
      have h1 : ∀ C : Finset V,
          w C * (∑ q ∈ S, if q ∈ C then π q else 0) ^ 2 =
          ∑ q ∈ S, ∑ q' ∈ S, w C * ((if q ∈ C then π q else 0) * (if q' ∈ C then π q' else 0)) := fun C => by
        have hsq : (∑ q ∈ S, if q ∈ C then π q else 0) ^ 2 =
            ∑ q ∈ S, ∑ q' ∈ S, (if q ∈ C then π q else 0) * (if q' ∈ C then π q' else 0) := by
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun q _ => by rw [Finset.mul_sum]
        rw [hsq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => by rw [Finset.mul_sum]
      simp_rw [h1]
      rw [Finset.sum_comm (s := Finset.univ) (t := S)]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_comm (s := Finset.univ) (t := S)]
      refine Finset.sum_congr rfl fun q' _ => ?_
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun C _ => by
        by_cases h1 : q ∈ C <;> by_cases h2 : q' ∈ C <;> simp [h1, h2] <;> ring
    rw [hexp]
    have hinner : ∀ q ∈ S, ∀ q' ∈ S,
        ∑ C ∈ Finset.univ.filter (fun C : Finset V => q ∈ C ∧ q' ∈ C), w C ≤
          J.pair i q * J.pair q q' * J.pairMeasure (fun v => if v = q' then 1 else 0) α +
          J.pair i q' * J.pair q' q * J.pairMeasure (fun v => if v = q then 1 else 0) α := by
      intro q _ q' _
      dsimp [w]; rw [Finset.sum_comm]
      calc ∑ j : V, ∑ C ∈ Finset.univ.filter (fun C : Finset V => q ∈ C ∧ q' ∈ C), α j * μ j C
          = ∑ j : V, α j * ∑ C ∈ Finset.univ.filter (fun C : Finset V => q ∈ C ∧ q' ∈ C), μ j C :=
              Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
        _ ≤ ∑ j : V, α j * (J.pair i q * J.pair q q' * J.pair q' j +
              J.pair i q' * J.pair q' q * J.pair q j) :=
              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hμ_two j q q') (hα_nn j)
        _ = J.pair i q * J.pair q q' * J.pairMeasure (fun v => if v = q' then 1 else 0) α +
            J.pair i q' * J.pair q' q * J.pairMeasure (fun v => if v = q then 1 else 0) α := by
              unfold FiniteGraph.pairMeasure
              have hq' : (∑ u : V, ∑ v : V, (if u = q' then (1 : ℝ) else 0) * α v * J.pair u v) =
                  ∑ j : V, α j * J.pair q' j := by
                rw [Finset.sum_eq_single q' (fun a _ ha => by simp [ha])
                  (fun h => absurd (Finset.mem_univ q') h)]
                refine Finset.sum_congr rfl fun j _ => by simp
              have hq : (∑ u : V, ∑ v : V, (if u = q then (1 : ℝ) else 0) * α v * J.pair u v) =
                  ∑ j : V, α j * J.pair q j := by
                rw [Finset.sum_eq_single q (fun a _ ha => by simp [ha])
                  (fun h => absurd (Finset.mem_univ q) h)]
                refine Finset.sum_congr rfl fun j _ => by simp
              rw [hq', hq]
              simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
              congr 1 <;> refine Finset.sum_congr rfl fun j _ => by ring
    calc ∑ q ∈ S, ∑ q' ∈ S, π q * π q' *
            ∑ C ∈ Finset.univ.filter (fun C : Finset V => q ∈ C ∧ q' ∈ C), w C
        ≤ ∑ q ∈ S, ∑ q' ∈ S, π q * π q' *
            (J.pair i q * J.pair q q' * J.pairMeasure (fun v => if v = q' then 1 else 0) α +
             J.pair i q' * J.pair q' q * J.pairMeasure (fun v => if v = q then 1 else 0) α) :=
            Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun q' hq' =>
              mul_le_mul_of_nonneg_left (hinner q hq q' hq') (mul_nonneg (hπ_nn q hq) (hπ_nn q' hq'))
      _ = 2 * ∑ q ∈ S, ∑ q' ∈ S, π q * π q' * J.pair i q * J.pair q q' *
            J.pairMeasure (fun v => if v = q' then 1 else 0) α := by
            simp_rw [mul_add, Finset.sum_add_distrib]
            have hswap : (∑ q ∈ S, ∑ q' ∈ S, π q * π q' *
                (J.pair i q' * J.pair q' q * J.pairMeasure (fun v => if v = q then 1 else 0) α)) =
                ∑ q ∈ S, ∑ q' ∈ S, π q * π q' * J.pair i q * J.pair q q' *
                  J.pairMeasure (fun v => if v = q' then 1 else 0) α := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun q' _ => by ring
            rw [hswap, two_mul]
            congr 1
            refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun q' _ => by ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun C : Finset V => √(w C)) (fun C : Finset V => √(w C) * Z C)
  have hl : (∑ C : Finset V, √(w C) * (√(w C) * Z C)) = ∑ C : Finset V, w C * Z C :=
    Finset.sum_congr rfl fun C _ => by rw [← mul_assoc, Real.mul_self_sqrt (hw_nn C)]
  have hr1 : (∑ C : Finset V, √(w C) ^ 2) = ∑ C : Finset V, w C :=
    Finset.sum_congr rfl fun C _ => Real.sq_sqrt (hw_nn C)
  have hr2 : (∑ C : Finset V, (√(w C) * Z C) ^ 2) = ∑ C : Finset V, w C * Z C ^ 2 :=
    Finset.sum_congr rfl fun C _ => by rw [mul_pow, Real.sq_sqrt (hw_nn C)]
  rw [hl, hr1, hr2, hZ_one, hw_tot] at hcs
  have htot_nn : 0 ≤ J.pairMeasure (fun v => if v = i then 1 else 0) α := by
    rw [← hw_tot]; exact Finset.sum_nonneg fun C _ => hw_nn C
  calc (∑ q ∈ S, π q * J.pair i q * J.pairMeasure (fun v => if v = q then 1 else 0) α) ^ 2
      ≤ J.pairMeasure (fun v => if v = i then 1 else 0) α * (∑ C : Finset V, w C * Z C ^ 2) := hcs
    _ ≤ J.pairMeasure (fun v => if v = i then 1 else 0) α *
          (2 * ∑ q ∈ S, ∑ q' ∈ S, π q * π q' * J.pair i q * J.pair q q' *
            J.pairMeasure (fun v => if v = q' then 1 else 0) α) :=
          mul_le_mul_of_nonneg_left hZ_two htot_nn
    _ = 2 * J.pairMeasure (fun v => if v = i then 1 else 0) α *
          ∑ q ∈ S, ∑ q' ∈ S, π q * π q' * J.pair i q * J.pair q q' *
            J.pairMeasure (fun v => if v = q' then 1 else 0) α := by ring

/-- **Reciprocal energy on a passing group:**
if every `v ∈ S` satisfies `c_lo ≤ J.pairMeasure δ_v α`, and `J.pairMeasure α α ≤ C_hi`,
then `recEnergy J S ^ 2 ≤ C_hi / c_lo ^ 2`. -/
theorem recEnergy_sq_of_row_lower {V : Type*} [Fintype V] [DecidableEq V]
    (J : FiniteGraph V) (S : Finset V) (α : V → ℝ) {c_lo C_hi : ℝ}
    (hc : 0 < c_lo) (hC : 0 ≤ C_hi)
    (hrow : ∀ v ∈ S, c_lo ≤ J.pairMeasure (fun w => if w = v then 1 else 0) α)
    (hα_en : J.pairMeasure α α ≤ C_hi) :
    recEnergy J S ^ 2 ≤ C_hi / c_lo ^ 2 := by
  have hB : 0 ≤ √(C_hi / c_lo ^ 2) := Real.sqrt_nonneg _
  suffices h : recEnergy J S ≤ √(C_hi / c_lo ^ 2) by
    have hsq := pow_le_pow_left₀ (recEnergy_nonneg J S) h 2
    rwa [Real.sq_sqrt (div_nonneg hC (sq_nonneg c_lo))] at hsq
  refine recEnergy_le_of_bound J S hB fun π hnn hsupp hsum hpos => ?_
  -- `c_lo ≤ J.pairMeasure π α ≤ √(J.pairMeasure π π) * √(J.pairMeasure α α)`
  have hlb : c_lo ≤ J.pairMeasure π α := by
    calc c_lo = ∑ v ∈ S, π v * c_lo := by rw [← Finset.sum_mul, hsum, one_mul]
      _ ≤ ∑ v ∈ S, π v * J.pairMeasure (fun w => if w = v then 1 else 0) α :=
          Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hrow v hv) (hnn v)
      _ = J.pairMeasure π α := by
          unfold FiniteGraph.pairMeasure
          rw [← Finset.sum_subset (Finset.subset_univ S) (fun v _ hv => by
            simp [hsupp v hv])]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_eq_single v (fun a _ ha => by simp [ha])
            (fun h => absurd (Finset.mem_univ v) h)]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by simp; ring
  have hcs_pm : J.pairMeasure π α ^ 2 ≤ J.pairMeasure π π * J.pairMeasure α α := by
    have h1 : J.pairMeasure π α =
        J.expect (fun σ => (∑ a : V, π a * spin (σ a)) * (∑ b : V, α b * spin (σ b))) := by
      unfold FiniteGraph.pairMeasure FiniteGraph.pair FiniteGraph.expect gibbsMean
      have hinner : ∀ a b : V, π a * α b *
          ((∑ σ : V → Bool, weight J.J (fun _ => 0) σ * (spin (σ a) * spin (σ b))) /
            partitionFn J.J (fun _ => 0)) =
          (∑ σ : V → Bool, weight J.J (fun _ => 0) σ * ((π a * spin (σ a)) * (α b * spin (σ b)))) /
            partitionFn J.J (fun _ => 0) := fun a b => by
        rw [mul_div_assoc', Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun σ _ => by ring
      simp_rw [hinner, ← Finset.sum_div]
      congr 1
      calc ∑ a : V, ∑ b : V, ∑ σ : V → Bool,
              weight J.J (fun _ => 0) σ * ((π a * spin (σ a)) * (α b * spin (σ b)))
          = ∑ a : V, ∑ σ : V → Bool, ∑ b : V,
              weight J.J (fun _ => 0) σ * ((π a * spin (σ a)) * (α b * spin (σ b))) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ σ : V → Bool, ∑ a : V, ∑ b : V,
              weight J.J (fun _ => 0) σ * ((π a * spin (σ a)) * (α b * spin (σ b))) := Finset.sum_comm
        _ = ∑ σ : V → Bool, weight J.J (fun _ => 0) σ *
              ((∑ a : V, π a * spin (σ a)) * (∑ b : V, α b * spin (σ b))) := by
              refine Finset.sum_congr rfl fun σ _ => ?_
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
    rw [h1, fg_pairMeasure_eq_expect_sq J π, fg_pairMeasure_eq_expect_sq J α]
    unfold FiniteGraph.expect gibbsMean
    set Z := partitionFn J.J (fun _ => 0)
    have hZ : 0 < Z := partitionFn_pos J.J (fun _ => 0)
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun σ : V → Bool => √(weight J.J (fun _ => 0) σ) * ∑ a : V, π a * spin (σ a))
      (fun σ : V → Bool => √(weight J.J (fun _ => 0) σ) * ∑ b : V, α b * spin (σ b))
    have hl : (∑ σ : V → Bool, (√(weight J.J (fun _ => 0) σ) * ∑ a, π a * spin (σ a)) *
        (√(weight J.J (fun _ => 0) σ) * ∑ b, α b * spin (σ b))) =
        ∑ σ : V → Bool, weight J.J (fun _ => 0) σ *
          ((∑ a, π a * spin (σ a)) * (∑ b, α b * spin (σ b))) :=
      Finset.sum_congr rfl fun σ _ => by
        have hw := (weight_pos J.J (fun _ => 0) σ).le
        calc (√(weight J.J (fun _ => 0) σ) * ∑ a, π a * spin (σ a)) *
              (√(weight J.J (fun _ => 0) σ) * ∑ b, α b * spin (σ b))
            = (√(weight J.J (fun _ => 0) σ) * √(weight J.J (fun _ => 0) σ)) *
                ((∑ a, π a * spin (σ a)) * (∑ b, α b * spin (σ b))) := by ring
          _ = _ := by rw [Real.mul_self_sqrt hw]
    have hr1 : (∑ σ : V → Bool, (√(weight J.J (fun _ => 0) σ) * ∑ a, π a * spin (σ a)) ^ 2) =
        ∑ σ : V → Bool, weight J.J (fun _ => 0) σ * (∑ a, π a * spin (σ a)) ^ 2 :=
      Finset.sum_congr rfl fun σ _ => by rw [mul_pow, Real.sq_sqrt (weight_pos J.J (fun _ => 0) σ).le]
    have hr2 : (∑ σ : V → Bool, (√(weight J.J (fun _ => 0) σ) * ∑ b, α b * spin (σ b)) ^ 2) =
        ∑ σ : V → Bool, weight J.J (fun _ => 0) σ * (∑ b, α b * spin (σ b)) ^ 2 :=
      Finset.sum_congr rfl fun σ _ => by rw [mul_pow, Real.sq_sqrt (weight_pos J.J (fun _ => 0) σ).le]
    rw [hl, hr1, hr2] at h
    rw [div_pow, div_mul_div_comm, ← sq]
    exact div_le_div_of_nonneg_right h (sq_nonneg Z)
  have hc_sq : c_lo ^ 2 ≤ J.pairMeasure π π * C_hi :=
    (pow_le_pow_left₀ hc.le hlb 2).trans
      (hcs_pm.trans (mul_le_mul_of_nonneg_left hα_en hpos.le))
  have h1 : 1 ≤ (C_hi / c_lo ^ 2) * J.pairMeasure π π := by
    rw [div_mul_eq_mul_div, one_le_div (pow_pos hc 2)]
    linarith
  calc (1 : ℝ) = √1 := by simp
    _ ≤ √((C_hi / c_lo ^ 2) * J.pairMeasure π π) := Real.sqrt_le_sqrt h1
    _ = √(C_hi / c_lo ^ 2) * √(J.pairMeasure π π) :=
        Real.sqrt_mul (div_nonneg hC (sq_nonneg c_lo)) _

/-- **Passing top-group prediction bound (`LowTemp` lines 1502–1506):**
if every `v ∈ S` satisfies `c_lo ≤ J.pairMeasure δ_v α ≤ C_hi` and `J.pair i v ≤ q_max`,
then `posPred J S i ^ 2 ≤ (2 * C_hi / c_lo ^ 2) * q_max * J.pairMeasure δ_i α`. -/
theorem posPred_sq_of_passing_group {V : Type} [Fintype V] [DecidableEq V]
    (hVisit : HuangVisitMoments) (J : FiniteGraph V) (S : Finset V) (i : V) (α : V → ℝ)
    (hα_nn : ∀ v, 0 ≤ α v) {c_lo C_hi q_max : ℝ}
    (hc : 0 < c_lo) (hC : 0 ≤ C_hi) (hq_nn : 0 ≤ q_max)
    (hrow_lo : ∀ v ∈ S, c_lo ≤ J.pairMeasure (fun w => if w = v then 1 else 0) α)
    (hrow_hi : ∀ v ∈ S, J.pairMeasure (fun w => if w = v then 1 else 0) α ≤ C_hi)
    (hq_hi : ∀ v ∈ S, J.pair i v ≤ q_max) :
    posPred J S i ^ 2 ≤
      (2 * C_hi / c_lo ^ 2) * q_max * J.pairMeasure (fun w => if w = i then 1 else 0) α := by
  have hi_nn : 0 ≤ J.pairMeasure (fun w => if w = i then 1 else 0) α := by
    unfold FiniteGraph.pairMeasure
    exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => by
      dsimp only; split_ifs
      · exact mul_nonneg (mul_nonneg zero_le_one (hα_nn b)) (fg_pair_nonneg J a b)
      · simp
  have hrhs_nn : 0 ≤ (2 * C_hi / c_lo ^ 2) * q_max *
      J.pairMeasure (fun w => if w = i then 1 else 0) α := by positivity
  suffices h : posPred J S i ≤
      √((2 * C_hi / c_lo ^ 2) * q_max * J.pairMeasure (fun w => if w = i then 1 else 0) α) by
    have hsq := pow_le_pow_left₀ (posPred_nonneg J S i) h 2
    rwa [Real.sq_sqrt hrhs_nn] at hsq
  refine posPred_le_of_bound J S i (Real.sqrt_nonneg _) fun π hnn hsupp _ hpos => ?_
  have htv := huang_two_visit_measure hVisit J i α hα_nn S π (fun q _ => hnn q)
  have hlhs : c_lo * J.pairMeasure (fun w => if w = i then 1 else 0) π ≤
      ∑ q ∈ S, π q * J.pair i q * J.pairMeasure (fun w => if w = q then 1 else 0) α := by
    unfold FiniteGraph.pairMeasure
    rw [Finset.sum_eq_single i (fun a _ ha => by simp [ha]) (fun h => absurd (Finset.mem_univ i) h)]
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun b _ hb => by simp [hsupp b hb])]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q hq => ?_
    simp only [↓reduceIte, one_mul]
    have hq_lo := hrow_lo q hq
    unfold FiniteGraph.pairMeasure at hq_lo
    calc c_lo * (π q * J.pair i q)
        = (π q * J.pair i q) * c_lo := by ring
      _ ≤ (π q * J.pair i q) * _ :=
          mul_le_mul_of_nonneg_left hq_lo (mul_nonneg (hnn q) (fg_pair_nonneg J i q))
  have hrhs : ∑ q ∈ S, ∑ q' ∈ S, π q * π q' * J.pair i q * J.pair q q' *
        J.pairMeasure (fun w => if w = q' then 1 else 0) α ≤
      q_max * C_hi * J.pairMeasure π π := by
    calc ∑ q ∈ S, ∑ q' ∈ S, π q * π q' * J.pair i q * J.pair q q' *
            J.pairMeasure (fun w => if w = q' then 1 else 0) α
        ≤ ∑ q ∈ S, ∑ q' ∈ S, π q * π q' * q_max * J.pair q q' * C_hi := by
            refine Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun q' hq' => ?_
            have h1 := hq_hi q hq
            have h2 := hrow_hi q' hq'
            have h0 : 0 ≤ π q * π q' * J.pair q q' :=
              mul_nonneg (mul_nonneg (hnn q) (hnn q')) (fg_pair_nonneg J q q')
            have h3 : 0 ≤ J.pairMeasure (fun w => if w = q' then 1 else 0) α := by
              unfold FiniteGraph.pairMeasure
              exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => by
                dsimp only; split_ifs
                · exact mul_nonneg (mul_nonneg zero_le_one (hα_nn b)) (fg_pair_nonneg J a b)
                · simp
            have ha : π q * π q' * J.pair i q * J.pair q q' *
                J.pairMeasure (fun w => if w = q' then 1 else 0) α ≤
                π q * π q' * q_max * J.pair q q' *
                J.pairMeasure (fun w => if w = q' then 1 else 0) α := by
              nlinarith [mul_nonneg h0 h3]
            have hb : π q * π q' * q_max * J.pair q q' *
                J.pairMeasure (fun w => if w = q' then 1 else 0) α ≤
                π q * π q' * q_max * J.pair q q' * C_hi := by
              nlinarith [mul_nonneg h0 hq_nn]
            exact ha.trans hb
      _ = q_max * C_hi * ∑ q ∈ S, ∑ q' ∈ S, π q * π q' * J.pair q q' := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q' _ => by ring
      _ = q_max * C_hi * J.pairMeasure π π := by
            congr 1; unfold FiniteGraph.pairMeasure
            calc ∑ q ∈ S, ∑ q' ∈ S, π q * π q' * J.pair q q'
                = ∑ q ∈ S, ∑ q' : V, π q * π q' * J.pair q q' :=
                  Finset.sum_congr rfl fun a _ =>
                    Finset.sum_subset (Finset.subset_univ S) fun b _ hb => by simp [hsupp b hb]
              _ = ∑ q : V, ∑ q' : V, π q * π q' * J.pair q q' :=
                  Finset.sum_subset (Finset.subset_univ S) fun a _ ha =>
                    Finset.sum_eq_zero fun b _ => by simp [hsupp a ha]
  have hpm_nn : 0 ≤ J.pairMeasure (fun w => if w = i then 1 else 0) π := by
    unfold FiniteGraph.pairMeasure
    exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => by
      dsimp only; split_ifs
      · exact mul_nonneg (mul_nonneg zero_le_one (hnn b)) (fg_pair_nonneg J a b)
      · simp
  have hsq : (c_lo * J.pairMeasure (fun w => if w = i then 1 else 0) π) ^ 2 ≤
      2 * J.pairMeasure (fun w => if w = i then 1 else 0) α * (q_max * C_hi * J.pairMeasure π π) :=
    (pow_le_pow_left₀ (mul_nonneg hc.le hpm_nn) hlhs 2).trans
      (htv.trans (mul_le_mul_of_nonneg_left hrhs (by positivity)))
  have hsq2 : J.pairMeasure (fun w => if w = i then 1 else 0) π ^ 2 ≤
      ((2 * C_hi / c_lo ^ 2) * q_max * J.pairMeasure (fun w => if w = i then 1 else 0) α) *
        J.pairMeasure π π := by
    have hc2 : 0 < c_lo ^ 2 := pow_pos hc 2
    rw [mul_pow] at hsq
    calc J.pairMeasure (fun w => if w = i then 1 else 0) π ^ 2
        = (c_lo ^ 2 * J.pairMeasure (fun w => if w = i then 1 else 0) π ^ 2) / c_lo ^ 2 := by
            field_simp [hc2.ne']
      _ ≤ (2 * J.pairMeasure (fun w => if w = i then 1 else 0) α *
            (q_max * C_hi * J.pairMeasure π π)) / c_lo ^ 2 :=
            div_le_div_of_nonneg_right hsq hc2.le
      _ = _ := by ring
  have hsqrt := Real.le_sqrt_of_sq_le hsq2
  rwa [Real.sqrt_mul hrhs_nn] at hsqrt

/-! ### 3. Dyadic Grid Geometry on `bandSet z m` -/

/-- Unique dyadic grid corner `x` of side `u` (based at `z`) whose `bandCell x u` contains `p`. -/
def dyadicCorner (z p : Site) (u : ℕ) : Site :=
  fun i => z i + (u : ℤ) * ((p i - z i) / (u : ℤ))

lemma mem_bandCell_iff {x q : Site} {u : ℕ} :
    q ∈ bandCell x u ↔ ∀ i : Fin 3, x i ≤ q i ∧ q i < x i + (u : ℤ) := by
  unfold bandCell
  simp [Fintype.mem_piFinset, Finset.mem_Ico]

lemma card_bandCell (x : Site) (u : ℕ) : (bandCell x u).card = u ^ 3 := by
  unfold bandCell
  rw [Fintype.card_piFinset]
  have h : ∀ i : Fin 3, (Finset.Ico (x i) (x i + (u : ℤ))).card = u := fun i => by
    rw [Int.card_Ico]; omega
  simp [h]

lemma mem_bandCell_dyadicCorner (z p : Site) {u : ℕ} (hu : 1 ≤ u) :
    p ∈ bandCell (dyadicCorner z p u) u := by
  rw [mem_bandCell_iff]
  intro i
  dsimp [dyadicCorner]
  have hu_pos : (0 : ℤ) < (u : ℤ) := Nat.cast_pos.mpr hu
  have hmod := Int.emod_add_mul_ediv (p i - z i) (u : ℤ)
  have h0 := Int.emod_nonneg (p i - z i) hu_pos.ne'
  have h1 := Int.emod_lt_of_pos (p i - z i) hu_pos
  omega

lemma dyadicCorner_dvd (z p : Site) (u : ℕ) (i : Fin 3) :
    (u : ℤ) ∣ dyadicCorner z p u i - z i := by
  dsimp [dyadicCorner]
  exact ⟨(p i - z i) / (u : ℤ), by ring⟩

lemma bandCell_supDist_lt {x p q : Site} {u : ℕ}
    (hp : p ∈ bandCell x u) (hq : q ∈ bandCell x u) :
    supDist p q < u := by
  rw [mem_bandCell_iff] at hp hq
  unfold supDist supNorm
  have hu : 0 < u := by
    have := hp 0; omega
  rw [Finset.sup_lt_iff hu]
  intro i _
  have hpi := hp i; have hqi := hq i
  have hdiff : ((p - q) i).natAbs < u := by
    change (p i - q i).natAbs < u; omega
  exact hdiff

lemma bandCell_nested {z p : Site} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    bandCell (dyadicCorner z p (2 ^ k₁)) (2 ^ k₁) ⊆
      bandCell (dyadicCorner z p (2 ^ k₂)) (2 ^ k₂) := by
  intro q hq
  rw [mem_bandCell_iff] at hq ⊢
  intro i
  dsimp [dyadicCorner] at hq ⊢
  set u₁ : ℤ := ((2 ^ k₁ : ℕ) : ℤ)
  set u₂ : ℤ := ((2 ^ k₂ : ℕ) : ℤ)
  set d : ℤ := ((2 ^ (k₂ - k₁) : ℕ) : ℤ)
  have hu1_pos : 0 < u₁ := by positivity
  have hd_pos : 0 < d := by positivity
  have hu2_eq : u₂ = u₁ * d := by
    dsimp [u₁, u₂, d]; norm_cast; rw [← pow_add, Nat.add_sub_of_le hk]
  have hdiv : (p i - z i) / u₂ = ((p i - z i) / u₁) / d := by
    rw [hu2_eq, Int.ediv_ediv_of_nonneg hu1_pos.le]
  have hq_i := hq i
  have hrem := Int.emod_add_mul_ediv ((p i - z i) / u₁) d
  have hr0 := Int.emod_nonneg ((p i - z i) / u₁) hd_pos.ne'
  have hr1 := Int.emod_lt_of_pos ((p i - z i) / u₁) hd_pos
  have hmul_lo : u₂ * ((p i - z i) / u₂) ≤ u₁ * ((p i - z i) / u₁) := by
    rw [hdiv, hu2_eq, mul_assoc]; nlinarith
  have hmul_hi : u₁ * ((p i - z i) / u₁) + u₁ ≤ u₂ * ((p i - z i) / u₂) + u₂ := by
    rw [hdiv, hu2_eq, mul_assoc]; nlinarith
  have hu1_eq : (2 : ℤ) ^ k₁ = u₁ := by dsimp [u₁]
  have hu2_eq' : (2 : ℤ) ^ k₂ = u₂ := by dsimp [u₂]
  rw [hu1_eq] at hq_i
  rw [hu2_eq']
  omega

lemma dyadicCorner_eq_of_mem {z x p : Site} {u : ℕ} (hu : 1 ≤ u)
    (hdvd : ∀ i : Fin 3, (u : ℤ) ∣ x i - z i) (hp : p ∈ bandCell x u) :
    dyadicCorner z p u = x := by
  funext i
  dsimp [dyadicCorner]
  rcases hdvd i with ⟨k, hk⟩
  rw [mem_bandCell_iff] at hp
  have hpi := hp i
  have hu_pos : (0 : ℤ) < (u : ℤ) := Nat.cast_pos.mpr hu
  have hdiv : (p i - z i) / (u : ℤ) = k := by
    have h1 : p i - z i = (p i - x i) + (u : ℤ) * k := by omega
    rw [h1, Int.add_mul_ediv_left _ _ hu_pos.ne']
    have h0 : (p i - x i) / (u : ℤ) = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
    omega
  rw [hdiv]; omega

lemma bandCell_dyadicCorner_sub_bandSet {z p : Site} {m u : ℕ}
    (hu1 : 1 ≤ u) (hu_le : 4 * u ≤ m)
    (hp_lo : 5 * m ≤ 2 * supDist p z) (hp_hi : supDist p z ≤ 5 * m) :
    dyadicCorner z p u ∈ bandGridCorners z m u := by
  have hsub : bandCell (dyadicCorner z p u) u ⊆ bandSet z m := by
    intro q hq
    have hp_in := mem_bandCell_dyadicCorner z p hu1
    have hpq : supDist p q < u := bandCell_supDist_lt hp_in hq
    have hqp : supDist q p < u := by
      have : supDist q p = supDist p q := by
        unfold supDist supNorm
        refine Finset.sup_congr rfl fun i _ => ?_
        have h : (q - p) i = -((p - q) i) := by simp [Pi.sub_apply]
        rw [h, Int.natAbs_neg]
      omega
    have htri1 : supDist q z ≤ supDist q p + supDist p z := by
      unfold supDist supNorm
      refine Finset.sup_le fun i _ => ?_
      have h1 : ((q - p) i).natAbs ≤ Finset.univ.sup (fun j : Fin 3 => ((q - p) j).natAbs) :=
        Finset.le_sup (f := fun j : Fin 3 => ((q - p) j).natAbs) (Finset.mem_univ i)
      have h2 : ((p - z) i).natAbs ≤ Finset.univ.sup (fun j : Fin 3 => ((p - z) j).natAbs) :=
        Finset.le_sup (f := fun j : Fin 3 => ((p - z) j).natAbs) (Finset.mem_univ i)
      have hadd : (q - z) i = (q - p) i + (p - z) i := by simp [Pi.sub_apply]
      have h3 : ((q - z) i).natAbs ≤ ((q - p) i).natAbs + ((p - z) i).natAbs := by
        rw [hadd]; exact Int.natAbs_add_le _ _
      omega
    have htri2 : supDist p z ≤ supDist p q + supDist q z := by
      unfold supDist supNorm
      refine Finset.sup_le fun i _ => ?_
      have h1 : ((p - q) i).natAbs ≤ Finset.univ.sup (fun j : Fin 3 => ((p - q) j).natAbs) :=
        Finset.le_sup (f := fun j : Fin 3 => ((p - q) j).natAbs) (Finset.mem_univ i)
      have h2 : ((q - z) i).natAbs ≤ Finset.univ.sup (fun j : Fin 3 => ((q - z) j).natAbs) :=
        Finset.le_sup (f := fun j : Fin 3 => ((q - z) j).natAbs) (Finset.mem_univ i)
      have hadd : (p - z) i = (p - q) i + (q - z) i := by simp [Pi.sub_apply]
      have h3 : ((p - z) i).natAbs ≤ ((p - q) i).natAbs + ((q - z) i).natAbs := by
        rw [hadd]; exact Int.natAbs_add_le _ _
      omega
    have hlo : 2 * m ≤ supDist q z := by omega
    have hhi : supDist q z ≤ 6 * m := by omega
    unfold bandSet
    rw [Finset.mem_sdiff, mem_closedCube_iff_supDist]
    refine ⟨hhi, ?_⟩
    intro hopen
    unfold openCube at hopen
    rw [Fintype.mem_piFinset] at hopen
    have hlt : supDist q z < 2 * m := by
      unfold supDist supNorm
      rw [Finset.sup_lt_iff (by omega : 0 < 2 * m)]
      intro i _
      have hi := Finset.mem_Ioo.mp (hopen i)
      change (q i - z i).natAbs < 2 * m; omega
    omega
  have hcorn_mem : dyadicCorner z p u ∈ bandCell (dyadicCorner z p u) u := by
    rw [mem_bandCell_iff]; intro i; omega
  unfold bandGridCorners
  rw [Finset.mem_filter]
  exact ⟨hsub hcorn_mem, dyadicCorner_dvd z p u, hsub⟩

/-! ### 4. Two-Sided `(J1)` Pair Bounds, 2D Slab Shift Bound, and Squared-Row Sum on `bandCell` -/

/-- Sum of `d^(1 - pPlus)` for `1 ≤ d ≤ u` is `≤ (u : ℝ)^(2 - pPlus) / (2 - pPlus) + 1`. -/
private lemma sum_rpow_2d_slab {pPlus : ℝ} (hp1 : 1 < pPlus) (hp2 : pPlus < 2) (u : ℕ) (hu : 1 ≤ u) :
    ∑ d ∈ Finset.Icc 1 u, (d : ℝ) ^ (1 - pPlus) ≤
      (2 / (2 - pPlus)) * (u : ℝ) ^ (2 - pPlus) := by
  have h2p : 0 < 2 - pPlus := by linarith
  have hterm : ∀ d : ℕ, 1 ≤ d →
      (d : ℝ) ^ (1 - pPlus) ≤
        ((d : ℝ) ^ (2 - pPlus) - ((d - 1 : ℕ) : ℝ) ^ (2 - pPlus)) / (2 - pPlus) := by
    intro d hd
    have hle1 : (d : ℝ) ^ (1 - pPlus) ≤
        ((d : ℝ) ^ (2 - pPlus) - ((d - 1 : ℕ) : ℝ) ^ (2 - pPlus)) / (2 - pPlus) := by
      rw [le_div_iff₀ h2p]
      by_cases hd1 : d = 1
      · subst hd1; simp [Real.zero_rpow h2p.ne']; linarith
      · have hd2 : 2 ≤ d := by omega
        have hdm1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
        have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
          rw [Nat.cast_sub hd]; simp
        -- Mean Value Theorem on `f(t) = t^(2 - pPlus)` on `[d - 1, d]`:
        -- `f'(t) = (2 - pPlus) * t^(1 - pPlus) ≥ (2 - pPlus) * d^(1 - pPlus)` since `1 - pPlus < 0`.
        have hderiv : ∀ t ∈ Set.Icc ((d : ℝ) - 1) (d : ℝ),
            HasDerivAt (fun x : ℝ => x ^ (2 - pPlus)) ((2 - pPlus) * t ^ (1 - pPlus)) t := by
          intro t ht
          have ht_pos : 0 < t := lt_of_lt_of_le (by linarith) ht.1
          have h := Real.hasDerivAt_rpow_const (x := t) (p := 2 - pPlus) (Or.inl ht_pos.ne')
          have hexp : 2 - pPlus - 1 = 1 - pPlus := by ring
          rwa [hexp] at h
        have hcont : ContinuousOn (fun x : ℝ => x ^ (2 - pPlus)) (Set.Icc ((d : ℝ) - 1) (d : ℝ)) :=
          fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
        have hdiff : DifferentiableOn ℝ (fun x : ℝ => x ^ (2 - pPlus)) (Set.Ioo ((d : ℝ) - 1) (d : ℝ)) :=
          fun t ht => (hderiv t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
        obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope (fun x : ℝ => x ^ (2 - pPlus))
          (by linarith : (d : ℝ) - 1 < (d : ℝ)) hcont hdiff
        have hc_eq : deriv (fun x : ℝ => x ^ (2 - pPlus)) c = (2 - pPlus) * c ^ (1 - pPlus) :=
          (hderiv c (Set.Ioo_subset_Icc_self hc)).deriv
        rw [hc_eq] at hmv
        have hsub1 : (d : ℝ) - ((d : ℝ) - 1) = 1 := by ring
        rw [hsub1, div_one] at hmv
        rw [hcast, ← hmv]
        have hc_pos : 0 < c := lt_of_lt_of_le (by linarith) hc.1.le
        have hrp : (d : ℝ) ^ (1 - pPlus) ≤ c ^ (1 - pPlus) := by
          have hneg : 1 - pPlus ≤ 0 := by linarith
          have h1 : c ^ (pPlus - 1) ≤ (d : ℝ) ^ (pPlus - 1) :=
            Real.rpow_le_rpow hc_pos.le hc.2.le (by linarith)
          have h2 : (d : ℝ) ^ (1 - pPlus) = ((d : ℝ) ^ (pPlus - 1))⁻¹ := by
            rw [← Real.rpow_neg hd_pos.le]; congr 1; ring
          have h3 : c ^ (1 - pPlus) = (c ^ (pPlus - 1))⁻¹ := by
            rw [← Real.rpow_neg hc_pos.le]; congr 1; ring
          rw [h2, h3]
          exact inv_anti₀ (Real.rpow_pos_of_pos hc_pos _) h1
        nlinarith
    exact hle1
  have htel : ∑ d ∈ Finset.Icc 1 u,
      ((d : ℝ) ^ (2 - pPlus) - ((d - 1 : ℕ) : ℝ) ^ (2 - pPlus)) = (u : ℝ) ^ (2 - pPlus) := by
    have hrew : Finset.Icc 1 u = (Finset.range u).image (· + 1) := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨d - 1, by omega, by omega⟩
      · rintro ⟨k, hk, rfl⟩; omega
    rw [hrew, Finset.sum_image (fun _ _ _ _ h => by omega)]
    have hstep : ∀ k, ((k + 1 : ℕ) : ℝ) ^ (2 - pPlus) - (((k + 1) - 1 : ℕ) : ℝ) ^ (2 - pPlus) =
        ((k + 1 : ℕ) : ℝ) ^ (2 - pPlus) - (k : ℝ) ^ (2 - pPlus) := fun k => by simp
    simp_rw [hstep]
    rw [Finset.sum_range_sub (fun k : ℕ => (k : ℝ) ^ (2 - pPlus)) u]
    simp [Real.zero_rpow h2p.ne']
  calc ∑ d ∈ Finset.Icc 1 u, (d : ℝ) ^ (1 - pPlus)
      ≤ ∑ d ∈ Finset.Icc 1 u,
          ((d : ℝ) ^ (2 - pPlus) - ((d - 1 : ℕ) : ℝ) ^ (2 - pPlus)) / (2 - pPlus) :=
          Finset.sum_le_sum fun d hd => hterm d (Finset.mem_Icc.mp hd).1
    _ = (u : ℝ) ^ (2 - pPlus) / (2 - pPlus) := by rw [← Finset.sum_div, htel]
    _ ≤ (2 / (2 - pPlus)) * (u : ℝ) ^ (2 - pPlus) := by
        have hpow_nn : 0 ≤ (u : ℝ) ^ (2 - pPlus) := Real.rpow_nonneg (Nat.cast_nonneg u) _
        rw [div_eq_mul_inv, div_mul_eq_mul_div, mul_comm (2 : ℝ)]
        have : (u : ℝ) ^ (2 - pPlus) * (2 - pPlus)⁻¹ =
            (1 * (u : ℝ) ^ (2 - pPlus)) / (2 - pPlus) := by ring
        rw [this]
        exact div_le_div_of_nonneg_right (by linarith) h2p.le

/-- Sum of `d^(2 - 2 * pPlus)` for `1 ≤ d ≤ u` is `≤ (2 / (3 - 2 * pPlus)) * u^(3 - 2 * pPlus)`. -/
private lemma sum_rpow_3d_sq {pPlus : ℝ} (hp1 : 1 < pPlus) (hp2 : pPlus < 3 / 2) (u : ℕ) :
    ∑ d ∈ Finset.Icc 1 u, (d : ℝ) ^ (2 - 2 * pPlus) ≤
      (2 / (3 - 2 * pPlus)) * (u : ℝ) ^ (3 - 2 * pPlus) := by
  have h3p : 0 < 3 - 2 * pPlus := by linarith
  have hterm : ∀ d : ℕ, 1 ≤ d →
      (d : ℝ) ^ (2 - 2 * pPlus) ≤
        ((d : ℝ) ^ (3 - 2 * pPlus) - ((d - 1 : ℕ) : ℝ) ^ (3 - 2 * pPlus)) / (3 - 2 * pPlus) := by
    intro d hd
    rw [le_div_iff₀ h3p]
    by_cases hd1 : d = 1
    · subst hd1; simp [Real.zero_rpow h3p.ne']; linarith
    · have hd2 : 2 ≤ d := by omega
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
      have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub hd]; simp
      have hderiv : ∀ t ∈ Set.Icc ((d : ℝ) - 1) (d : ℝ),
          HasDerivAt (fun x : ℝ => x ^ (3 - 2 * pPlus))
            ((3 - 2 * pPlus) * t ^ (2 - 2 * pPlus)) t := by
        intro t ht
        have ht_pos : 0 < t := lt_of_lt_of_le (by linarith [show (2 : ℝ) ≤ (d : ℝ) by exact_mod_cast hd2]) ht.1
        have h := Real.hasDerivAt_rpow_const (x := t) (p := 3 - 2 * pPlus) (Or.inl ht_pos.ne')
        have hexp : 3 - 2 * pPlus - 1 = 2 - 2 * pPlus := by ring
        rwa [hexp] at h
      have hcont : ContinuousOn (fun x : ℝ => x ^ (3 - 2 * pPlus)) (Set.Icc ((d : ℝ) - 1) (d : ℝ)) :=
        fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
      have hdiff : DifferentiableOn ℝ (fun x : ℝ => x ^ (3 - 2 * pPlus)) (Set.Ioo ((d : ℝ) - 1) (d : ℝ)) :=
        fun t ht => (hderiv t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
      obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope (fun x : ℝ => x ^ (3 - 2 * pPlus))
        (by linarith : (d : ℝ) - 1 < (d : ℝ)) hcont hdiff
      have hc_eq : deriv (fun x : ℝ => x ^ (3 - 2 * pPlus)) c =
          (3 - 2 * pPlus) * c ^ (2 - 2 * pPlus) :=
        (hderiv c (Set.Ioo_subset_Icc_self hc)).deriv
      rw [hc_eq] at hmv
      have hsub1 : (d : ℝ) - ((d : ℝ) - 1) = 1 := by ring
      rw [hsub1, div_one] at hmv
      rw [hcast, ← hmv]
      have hc_pos : 0 < c := lt_of_lt_of_le (by linarith [show (2 : ℝ) ≤ (d : ℝ) by exact_mod_cast hd2]) hc.1.le
      have hrp : (d : ℝ) ^ (2 - 2 * pPlus) ≤ c ^ (2 - 2 * pPlus) := by
        have h1 : c ^ (2 * pPlus - 2) ≤ (d : ℝ) ^ (2 * pPlus - 2) :=
          Real.rpow_le_rpow hc_pos.le hc.2.le (by linarith)
        have h2 : (d : ℝ) ^ (2 - 2 * pPlus) = ((d : ℝ) ^ (2 * pPlus - 2))⁻¹ := by
          rw [← Real.rpow_neg hd_pos.le]; congr 1; ring
        have h3 : c ^ (2 - 2 * pPlus) = (c ^ (2 * pPlus - 2))⁻¹ := by
          rw [← Real.rpow_neg hc_pos.le]; congr 1; ring
        rw [h2, h3]
        exact inv_anti₀ (Real.rpow_pos_of_pos hc_pos _) h1
      nlinarith
  have htel : ∑ d ∈ Finset.Icc 1 u,
      ((d : ℝ) ^ (3 - 2 * pPlus) - ((d - 1 : ℕ) : ℝ) ^ (3 - 2 * pPlus)) = (u : ℝ) ^ (3 - 2 * pPlus) := by
    have hrew : Finset.Icc 1 u = (Finset.range u).image (· + 1) := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨d - 1, by omega, by omega⟩
      · rintro ⟨k, hk, rfl⟩; omega
    rw [hrew, Finset.sum_image (fun _ _ _ _ h => by omega)]
    have hstep : ∀ k, ((k + 1 : ℕ) : ℝ) ^ (3 - 2 * pPlus) - (((k + 1) - 1 : ℕ) : ℝ) ^ (3 - 2 * pPlus) =
        ((k + 1 : ℕ) : ℝ) ^ (3 - 2 * pPlus) - (k : ℝ) ^ (3 - 2 * pPlus) := fun k => by simp
    simp_rw [hstep]
    rw [Finset.sum_range_sub (fun k : ℕ => (k : ℝ) ^ (3 - 2 * pPlus)) u]
    simp [Real.zero_rpow h3p.ne']
  calc ∑ d ∈ Finset.Icc 1 u, (d : ℝ) ^ (2 - 2 * pPlus)
      ≤ ∑ d ∈ Finset.Icc 1 u,
          ((d : ℝ) ^ (3 - 2 * pPlus) - ((d - 1 : ℕ) : ℝ) ^ (3 - 2 * pPlus)) / (3 - 2 * pPlus) :=
          Finset.sum_le_sum fun d hd => hterm d (Finset.mem_Icc.mp hd).1
    _ = (u : ℝ) ^ (3 - 2 * pPlus) / (3 - 2 * pPlus) := by rw [← Finset.sum_div, htel]
    _ ≤ (2 / (3 - 2 * pPlus)) * (u : ℝ) ^ (3 - 2 * pPlus) := by
        have hpow_nn : 0 ≤ (u : ℝ) ^ (3 - 2 * pPlus) := Real.rpow_nonneg (Nat.cast_nonneg u) _
        have hrew : (2 / (3 - 2 * pPlus)) * (u : ℝ) ^ (3 - 2 * pPlus) =
            (2 * (u : ℝ) ^ (3 - 2 * pPlus)) / (3 - 2 * pPlus) := by ring
        rw [hrew]
        exact div_le_div_of_nonneg_right (by linarith) h3p.le

/-- **Elementary 3D squared-row sum on `bandCell x u`:**
if `∀ y ∈ bandCell x u, f y ≤ C_hi * criticalA (max 1 (supDist p y))` for `p ∈ bandCell x u`,
then `u^{-3} ∑_{y ∈ bandCell x u} f y ^ 2 ≤ C_sq * criticalA u ^ 2`. -/
lemma bandCell_sq_row_sum_le {pMinus pPlus c_A C_A C_hi : ℝ}
    (hpM1 : 1 < pMinus) (hpP1 : pMinus < pPlus) (hpP2 : pPlus < 3 / 2)
    (hc_A : 0 < c_A) (hC_A : 0 < C_A) (hC_hi : 0 ≤ C_hi)
    (hA_pos : ∀ r, 0 < criticalA r)
    (hA_ratio : ∀ r r' : ℕ, 1 ≤ r → r ≤ r' →
      c_A * ((r' : ℝ) / (r : ℝ)) ^ pMinus ≤ criticalA r / criticalA r' ∧
      criticalA r / criticalA r' ≤ C_A * ((r' : ℝ) / (r : ℝ)) ^ pPlus)
    (x p : Site) (u : ℕ) (hu : 1 ≤ u) (hp : p ∈ bandCell x u)
    (f : Site → ℝ) (hf_nn : ∀ y ∈ bandCell x u, 0 ≤ f y)
    (hf_le : ∀ y ∈ bandCell x u, f y ≤ C_hi * criticalA (max 1 (supDist p y))) :
    (u : ℝ) ^ (-(3 : ℤ)) * ∑ y ∈ bandCell x u, f y ^ 2 ≤
      C_hi ^ 2 * (C_A ^ 2 + 54 * C_A ^ 2 * (2 / (3 - 2 * pPlus))) * criticalA u ^ 2 := by
  have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr hu
  have hAu_pos : 0 < criticalA u := hA_pos u
  have hterm : ∀ y ∈ bandCell x u,
      f y ^ 2 ≤ C_hi ^ 2 * C_A ^ 2 * ((u : ℝ) / (max 1 (supDist p y) : ℕ)) ^ (2 * pPlus) *
        criticalA u ^ 2 := by
    intro y hy
    have hdist_lt : supDist p y < u := bandCell_supDist_lt hp hy
    have hd_le : max 1 (supDist p y) ≤ u := by omega
    have hd1 : 1 ≤ max 1 (supDist p y) := le_max_left 1 _
    have hrat := (hA_ratio (max 1 (supDist p y)) u hd1 hd_le).2
    have hA_le : criticalA (max 1 (supDist p y)) ≤
        C_A * ((u : ℝ) / ((max 1 (supDist p y) : ℕ) : ℝ)) ^ pPlus * criticalA u :=
      (div_le_iff₀ hAu_pos).mp hrat
    have hfy : f y ≤ C_hi * (C_A * ((u : ℝ) / ((max 1 (supDist p y) : ℕ) : ℝ)) ^ pPlus *
        criticalA u) := (hf_le y hy).trans (mul_le_mul_of_nonneg_left hA_le hC_hi)
    have hsq := pow_le_pow_left₀ (hf_nn y hy) hfy 2
    calc f y ^ 2 ≤ (C_hi * (C_A * ((u : ℝ) / ((max 1 (supDist p y) : ℕ) : ℝ)) ^ pPlus *
            criticalA u)) ^ 2 := hsq
      _ = C_hi ^ 2 * C_A ^ 2 *
            (((u : ℝ) / ((max 1 (supDist p y) : ℕ) : ℝ)) ^ pPlus) ^ 2 * criticalA u ^ 2 := by ring
      _ = C_hi ^ 2 * C_A ^ 2 *
            ((u : ℝ) / ((max 1 (supDist p y) : ℕ) : ℝ)) ^ (2 * pPlus) * criticalA u ^ 2 := by
            congr 2
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            congr 1; ring
  -- Group `y ∈ bandCell x u` by `d = supDist p y ∈ {0, 1, ..., u - 1}`
  have hsum_bd : ∑ y ∈ bandCell x u,
      ((u : ℝ) / ((max 1 (supDist p y) : ℕ) : ℝ)) ^ (2 * pPlus) ≤
      (1 + 54 * (2 / (3 - 2 * pPlus))) * (u : ℝ) ^ 3 := by
    have hpart : ∑ y ∈ bandCell x u,
        ((u : ℝ) / ((max 1 (supDist p y) : ℕ) : ℝ)) ^ (2 * pPlus) =
        ∑ d ∈ Finset.range u,
          ∑ y ∈ (bandCell x u).filter (fun y => supDist p y = d),
            ((u : ℝ) / ((max 1 d : ℕ) : ℝ)) ^ (2 * pPlus) := by
      have hbi : bandCell x u =
          (Finset.range u).biUnion (fun d => (bandCell x u).filter (fun y => supDist p y = d)) := by
        ext y; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
        exact ⟨fun hy => ⟨supDist p y, bandCell_supDist_lt hp hy, hy, rfl⟩, fun ⟨_, _, hy, _⟩ => hy⟩
      conv_lhs => rw [hbi]
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun y hy => ?_
        rw [(Finset.mem_filter.mp hy).2]
      · intro d₁ _ d₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        exact hne ((Finset.mem_filter.mp hy1).2.symm.trans (Finset.mem_filter.mp hy2).2)
    rw [hpart]
    have hshell_card : ∀ d : ℕ, 1 ≤ d →
        ((bandCell x u).filter (fun y => supDist p y = d)).card ≤ 54 * d ^ 2 := by
      intro d hd
      have hsub : (bandCell x u).filter (fun y => supDist p y = d) ⊆
          (Finset.univ : Finset (Fin 3)).biUnion fun i =>
            ({p i - (d : ℤ), p i + (d : ℤ)} : Finset ℤ).biUnion fun val =>
              (Fintype.piFinset fun j : Fin 3 =>
                if j = i then ({val} : Finset ℤ)
                else Finset.Icc (p j - (d : ℤ)) (p j + (d : ℤ))) := by
        intro y hy
        have hdist : supDist p y = d := (Finset.mem_filter.mp hy).2
        have hex_i : ∃ i : Fin 3, ((p - y) i).natAbs = d := by
          have hne : (Finset.univ : Finset (Fin 3)).Nonempty := Finset.univ_nonempty
          obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ hne
            (fun j : Fin 3 => ((p - y) j).natAbs)
          exact ⟨i, hi.symm.trans hdist⟩
        obtain ⟨i, hi⟩ := hex_i
        refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩
        have hval : y i = p i - (d : ℤ) ∨ y i = p i + (d : ℤ) := by
          change (p i - y i).natAbs = d at hi
          omega
        refine Finset.mem_biUnion.mpr ⟨y i, by rcases hval with h | h <;> simp [h], ?_⟩
        rw [Fintype.mem_piFinset]
        intro j
        split_ifs with hji
        · subst hji; simp
        · rw [Finset.mem_Icc]
          have hj : ((p - y) j).natAbs ≤ d := by
            rw [← hdist]
            exact Finset.le_sup (f := fun k : Fin 3 => ((p - y) k).natAbs) (Finset.mem_univ j)
          change (p j - y j).natAbs ≤ d at hj
          omega
      have hcard_Icc : ∀ a : ℤ, (Finset.Icc (a - (d : ℤ)) (a + (d : ℤ))).card = 2 * d + 1 := fun a => by
        rw [Int.card_Icc]; omega
      calc ((bandCell x u).filter (fun y => supDist p y = d)).card
          ≤ ∑ i : Fin 3, ∑ val ∈ ({p i - (d : ℤ), p i + (d : ℤ)} : Finset ℤ),
              (Fintype.piFinset fun j : Fin 3 =>
                if j = i then ({val} : Finset ℤ)
                else Finset.Icc (p j - (d : ℤ)) (p j + (d : ℤ))).card :=
            (Finset.card_le_card hsub).trans
              ((Finset.card_biUnion_le).trans
                (Finset.sum_le_sum fun i _ => Finset.card_biUnion_le))
        _ ≤ ∑ i : Fin 3, ∑ _val ∈ ({p i - (d : ℤ), p i + (d : ℤ)} : Finset ℤ), (2 * d + 1) ^ 2 := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun val _ => ?_
            rw [Fintype.card_piFinset]
            fin_cases i <;>
              simp [Fin.prod_univ_three, hcard_Icc] <;> ring_nf <;> exact le_rfl
        _ ≤ 3 * (2 * (2 * d + 1) ^ 2) := by
            have h1 : ∀ i : Fin 3,
                ∑ _val ∈ ({p i - (d : ℤ), p i + (d : ℤ)} : Finset ℤ), (2 * d + 1) ^ 2 ≤
                  2 * (2 * d + 1) ^ 2 := fun i => by
              rw [Finset.sum_const, smul_eq_mul]
              exact Nat.mul_le_mul_right _ (Finset.card_le_two)
            calc ∑ i : Fin 3, _ ≤ ∑ _i : Fin 3, 2 * (2 * d + 1) ^ 2 :=
                  Finset.sum_le_sum fun i _ => h1 i
              _ = 3 * (2 * (2 * d + 1) ^ 2) := by simp
        _ ≤ 54 * d ^ 2 := by nlinarith
    have hzero_card : ((bandCell x u).filter (fun y => supDist p y = 0)).card ≤ 1 := by
      have hsub : (bandCell x u).filter (fun y => supDist p y = 0) ⊆ {p} := by
        intro y hy
        rw [Finset.mem_singleton]
        have h0 : supDist p y = 0 := (Finset.mem_filter.mp hy).2
        funext i
        have hi : ((p - y) i).natAbs ≤ 0 := by
          rw [← h0]; exact Finset.le_sup (f := fun j : Fin 3 => ((p - y) j).natAbs) (Finset.mem_univ i)
        change (p i - y i).natAbs ≤ 0 at hi
        omega
      exact (Finset.card_le_card hsub).trans (by simp)
    rw [Finset.sum_range_eq_add_Ico _ hu]
    have h0_term : ∑ y ∈ (bandCell x u).filter (fun y => supDist p y = 0),
        ((u : ℝ) / ((max 1 0 : ℕ) : ℝ)) ^ (2 * pPlus) ≤ (u : ℝ) ^ 3 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hc1 : (((bandCell x u).filter (fun y => supDist p y = 0)).card : ℝ) ≤ 1 := by
        exact_mod_cast hzero_card
      have hp_le3 : (u : ℝ) ^ (2 * pPlus) ≤ (u : ℝ) ^ (3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hu) (by linarith)
      have hm10 : max 1 0 = 1 := rfl
      rw [hm10, Nat.cast_one, div_one]
      calc (((bandCell x u).filter (fun y => supDist p y = 0)).card : ℝ) * (u : ℝ) ^ (2 * pPlus)
          ≤ 1 * (u : ℝ) ^ (3 : ℝ) := mul_le_mul hc1 hp_le3 (by positivity) zero_le_one
        _ = (u : ℝ) ^ 3 := by rw [one_mul]; norm_cast
    have hpos_terms : ∑ d ∈ Finset.Ico 1 u,
        ∑ y ∈ (bandCell x u).filter (fun y => supDist p y = d),
          ((u : ℝ) / ((max 1 d : ℕ) : ℝ)) ^ (2 * pPlus) ≤
        54 * (2 / (3 - 2 * pPlus)) * (u : ℝ) ^ 3 := by
      calc ∑ d ∈ Finset.Ico 1 u,
            ∑ y ∈ (bandCell x u).filter (fun y => supDist p y = d),
              ((u : ℝ) / ((max 1 d : ℕ) : ℝ)) ^ (2 * pPlus)
          ≤ ∑ d ∈ Finset.Ico 1 u,
              (54 * (d : ℝ) ^ 2) * ((u : ℝ) / (d : ℝ)) ^ (2 * pPlus) := by
              refine Finset.sum_le_sum fun d hd => ?_
              have hd1 : 1 ≤ d := (Finset.mem_Ico.mp hd).1
              rw [Finset.sum_const, nsmul_eq_mul, Nat.max_eq_right hd1]
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hshell_card d hd1) (by positivity)
        _ = 54 * (u : ℝ) ^ (2 * pPlus) * ∑ d ∈ Finset.Ico 1 u, (d : ℝ) ^ (2 - 2 * pPlus) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun d hd => ?_
              have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by have := (Finset.mem_Ico.mp hd).1; omega)
              rw [Real.div_rpow hu_pos.le hd_pos.le]
              have hpow_d : (d : ℝ) ^ 2 / (d : ℝ) ^ (2 * pPlus) = (d : ℝ) ^ (2 - 2 * pPlus) := by
                rw [Real.rpow_sub hd_pos]; norm_cast
              calc (54 * (d : ℝ) ^ 2) * ((u : ℝ) ^ (2 * pPlus) / (d : ℝ) ^ (2 * pPlus))
                  = 54 * (u : ℝ) ^ (2 * pPlus) * ((d : ℝ) ^ 2 / (d : ℝ) ^ (2 * pPlus)) := by ring
                _ = 54 * (u : ℝ) ^ (2 * pPlus) * (d : ℝ) ^ (2 - 2 * pPlus) := by rw [hpow_d]
        _ ≤ 54 * (u : ℝ) ^ (2 * pPlus) * ∑ d ∈ Finset.Icc 1 u, (d : ℝ) ^ (2 - 2 * pPlus) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact Finset.sum_le_sum_of_subset_of_nonneg
                (fun d hd => Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hd).1, (Finset.mem_Ico.mp hd).2.le⟩)
                (fun d _ _ => by positivity)
        _ ≤ 54 * (u : ℝ) ^ (2 * pPlus) * ((2 / (3 - 2 * pPlus)) * (u : ℝ) ^ (3 - 2 * pPlus)) :=
              mul_le_mul_of_nonneg_left (sum_rpow_3d_sq (hpM1.trans hpP1) hpP2 u) (by positivity)
        _ = 54 * (2 / (3 - 2 * pPlus)) * (u : ℝ) ^ 3 := by
              have hmul : (u : ℝ) ^ (2 * pPlus) * (u : ℝ) ^ (3 - 2 * pPlus) = (u : ℝ) ^ 3 := by
                rw [← Real.rpow_add hu_pos]
                have : 2 * pPlus + (3 - 2 * pPlus) = (3 : ℕ) := by push_cast; ring
                rw [this, Real.rpow_natCast]
              calc 54 * (u : ℝ) ^ (2 * pPlus) * ((2 / (3 - 2 * pPlus)) * (u : ℝ) ^ (3 - 2 * pPlus))
                  = 54 * (2 / (3 - 2 * pPlus)) * ((u : ℝ) ^ (2 * pPlus) * (u : ℝ) ^ (3 - 2 * pPlus)) := by ring
                _ = 54 * (2 / (3 - 2 * pPlus)) * (u : ℝ) ^ 3 := by rw [hmul]
    linarith
  calc (u : ℝ) ^ (-(3 : ℤ)) * ∑ y ∈ bandCell x u, f y ^ 2
      ≤ (u : ℝ) ^ (-(3 : ℤ)) *
          ∑ y ∈ bandCell x u, C_hi ^ 2 * C_A ^ 2 *
            ((u : ℝ) / ((max 1 (supDist p y) : ℕ) : ℝ)) ^ (2 * pPlus) * criticalA u ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
    _ = (u : ℝ) ^ (-(3 : ℤ)) * (C_hi ^ 2 * C_A ^ 2 * criticalA u ^ 2) *
          ∑ y ∈ bandCell x u, ((u : ℝ) / ((max 1 (supDist p y) : ℕ) : ℝ)) ^ (2 * pPlus) := by
          rw [mul_assoc]; congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by ring
    _ ≤ (u : ℝ) ^ (-(3 : ℤ)) * (C_hi ^ 2 * C_A ^ 2 * criticalA u ^ 2) *
          ((1 + 54 * (2 / (3 - 2 * pPlus))) * (u : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left hsum_bd (by positivity)
    _ = C_hi ^ 2 * (C_A ^ 2 + 54 * C_A ^ 2 * (2 / (3 - 2 * pPlus))) * criticalA u ^ 2 := by
          have hu3 : (u : ℝ) ^ (-(3 : ℤ)) * (u : ℝ) ^ 3 = 1 := by
            rw [zpow_neg, show (u : ℝ) ^ (3 : ℤ) = (u : ℝ) ^ 3 from rfl,
              inv_mul_cancel₀ (pow_pos hu_pos 3).ne']
          calc (u : ℝ) ^ (-(3 : ℤ)) * (C_hi ^ 2 * C_A ^ 2 * criticalA u ^ 2) *
                ((1 + 54 * (2 / (3 - 2 * pPlus))) * (u : ℝ) ^ 3)
              = ((u : ℝ) ^ (-(3 : ℤ)) * (u : ℝ) ^ 3) *
                  (C_hi ^ 2 * (C_A ^ 2 + 54 * C_A ^ 2 * (2 / (3 - 2 * pPlus))) * criticalA u ^ 2) := by ring
            _ = _ := by rw [hu3, one_mul]

/-- **2D slab translation-shift bound for `plusPair β` on `bandCell x u`:**
for any `y, y' ∈ bandCell x u` with `supDist y y' ≤ v`,
`u^{-3} |∑_{w ∈ bandCell x u} plusPair β y w - ∑_{w ∈ bandCell x u} plusPair β y' w| ≤ C * (v/u) * A_u`. -/
lemma bandCell_plusPair_shift {pMinus pPlus c_A C_A C_G : ℝ}
    (hpM1 : 1 < pMinus) (hpP1 : pMinus < pPlus) (hpP2 : pPlus < 3 / 2)
    (hc_A : 0 < c_A) (hC_A : 0 < C_A) (hC_G : 0 < C_G)
    (hA_pos : ∀ r, 0 < criticalA r)
    (hA_ratio : ∀ r r' : ℕ, 1 ≤ r → r ≤ r' →
      c_A * ((r' : ℝ) / (r : ℝ)) ^ pMinus ≤ criticalA r / criticalA r' ∧
      criticalA r / criticalA r' ≤ C_A * ((r' : ℝ) / (r : ℝ)) ^ pPlus)
    {β : ℝ} {N : ℕ}
    (htrans : ∀ a b c : Site, plusPair β (a + c) (b + c) = plusPair β a b)
    (hG_ub : ∀ w : Site, w ≠ 0 → plusPair β 0 w ≤ C_G * criticalA (min (supNorm w) N))
    (hG_diag : plusPair β 0 0 ≤ 1)
    (hG_nn : ∀ a b : Site, 0 ≤ plusPair β a b)
    (x y y' : Site) (u v : ℕ) (hu : 1 ≤ u) (hu_N : u ≤ N)
    (hy : y ∈ bandCell x u) (hy' : y' ∈ bandCell x u) (hyy' : supDist y y' ≤ v) :
    (u : ℝ) ^ (-(3 : ℤ)) *
      |∑ w ∈ bandCell x u, plusPair β y w - ∑ w ∈ bandCell x u, plusPair β y' w| ≤
      6 * (max (1 / criticalA 1) C_G * C_A) * (1 + 8 * (2 / (2 - pPlus))) *
        ((v : ℝ) / (u : ℝ)) * criticalA u := by
  have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr hu
  have hAu_pos : 0 < criticalA u := hA_pos u
  have hA1_pos : 0 < criticalA 1 := hA_pos 1
  let C_0 : ℝ := max (1 / criticalA 1) C_G
  have hC0_pos : 0 < C_0 := lt_of_lt_of_le hC_G (le_max_right _ _)
  let C_eff : ℝ := C_0 * C_A
  have hCeff_pos : 0 < C_eff := mul_pos hC0_pos hC_A
  have hG_pw : ∀ a b : Site, supDist a b ≤ u →
      plusPair β a b ≤ C_eff * ((u : ℝ) / ((max 1 (supDist a b) : ℕ) : ℝ)) ^ pPlus * criticalA u := by
    intro a b hab
    have hshift : plusPair β a b = plusPair β 0 (b - a) := by
      have := htrans a b (-a)
      have h1 : a + (-a) = 0 := add_neg_cancel a
      have h2 : b + (-a) = b - a := (sub_eq_add_neg b a).symm
      rw [h1, h2] at this; exact this.symm
    rw [hshift]
    have hsn : supNorm (b - a) = supDist a b := by
      unfold supDist supNorm
      refine Finset.sup_congr rfl fun i _ => ?_
      have h : (b - a) i = -((a - b) i) := by simp [Pi.sub_apply]
      rw [h, Int.natAbs_neg]
    by_cases hba : b - a = 0
    · rw [hba]
      have h0 : supDist a b = 0 := by rw [← hsn, hba]; simp [supNorm]
      rw [h0]
      have hm10 : max 1 0 = 1 := rfl
      rw [hm10, Nat.cast_one, div_one]
      have hrat := (hA_ratio 1 u le_rfl hu).2
      have hA1 : criticalA 1 ≤ C_A * (u : ℝ) ^ pPlus * criticalA u := by
        simpa using (div_le_iff₀ hAu_pos).mp hrat
      have h1_le : (1 : ℝ) ≤ C_0 * criticalA 1 := by
        calc (1 : ℝ) = (1 / criticalA 1) * criticalA 1 := by field_simp [hA1_pos.ne']
          _ ≤ C_0 * criticalA 1 := mul_le_mul_of_nonneg_right (le_max_left _ _) hA1_pos.le
      calc plusPair β 0 0 ≤ 1 := hG_diag
        _ ≤ C_0 * criticalA 1 := h1_le
        _ ≤ C_0 * (C_A * (u : ℝ) ^ pPlus * criticalA u) :=
            mul_le_mul_of_nonneg_left hA1 hC0_pos.le
        _ = C_eff * (u : ℝ) ^ pPlus * criticalA u := by dsimp [C_eff]; ring
    · have hpos : 1 ≤ supNorm (b - a) := by
        by_contra h0
        push Not at h0
        have heq0 : supNorm (b - a) = 0 := by omega
        apply hba; funext i
        have hi : ((b - a) i).natAbs ≤ 0 := by
          rw [← heq0]; exact Finset.le_sup (f := fun j : Fin 3 => ((b - a) j).natAbs) (Finset.mem_univ i)
        change (b - a) i = 0; omega
      have hmin : min (supNorm (b - a)) N = supDist a b := by omega
      have h1 := hG_ub (b - a) hba
      rw [hmin] at h1
      have hd1 : 1 ≤ supDist a b := by omega
      have hrat := (hA_ratio (supDist a b) u hd1 hab).2
      have hA_le : criticalA (supDist a b) ≤
          C_A * ((u : ℝ) / (supDist a b : ℝ)) ^ pPlus * criticalA u :=
        (div_le_iff₀ hAu_pos).mp hrat
      rw [Nat.max_eq_right hd1]
      calc plusPair β 0 (b - a)
          ≤ C_G * criticalA (supDist a b) := h1
        _ ≤ C_0 * criticalA (supDist a b) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (hA_pos _).le
        _ ≤ C_0 * (C_A * ((u : ℝ) / (supDist a b : ℝ)) ^ pPlus * criticalA u) :=
            mul_le_mul_of_nonneg_left hA_le hC0_pos.le
        _ = C_eff * ((u : ℝ) / (supDist a b : ℝ)) ^ pPlus * criticalA u := by dsimp [C_eff]; ring
  -- Helper: one-sided slab bound for any `a ∈ bandCell x u` and shift `Δ` with `supNorm Δ ≤ v`
  have honeside : ∀ (a Δ : Site), a ∈ bandCell x u → supNorm Δ ≤ v →
      ∑ w ∈ (bandCell x u).filter (fun w => w - Δ ∉ bandCell x u), plusPair β a w ≤
        3 * C_eff * (1 + 8 * (2 / (2 - pPlus))) * (v : ℝ) * (u : ℝ) ^ 2 * criticalA u := by
    intro a Δ ha hΔ
    let B := bandCell x u
    let S_i (i : Fin 3) : Finset Site :=
      B.filter fun w => ¬ (x i ≤ w i - Δ i ∧ w i - Δ i < x i + (u : ℤ))
    have hcov : B.filter (fun w => w - Δ ∉ B) ⊆ (Finset.univ : Finset (Fin 3)).biUnion S_i := by
      intro w hw
      rw [Finset.mem_filter] at hw
      have hnot : ¬ ∀ i : Fin 3, x i ≤ w i - Δ i ∧ w i - Δ i < x i + (u : ℤ) := fun hall =>
        hw.2 (mem_bandCell_iff.mpr hall)
      push Not at hnot
      rcases hnot with ⟨i, hi⟩
      refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hw.1, ?_⟩⟩
      intro h; exact absurd h.2 (not_lt.mpr (hi h.1))
    -- For each coordinate `i : Fin 3`, bound `∑_{w ∈ S_i i} plusPair β a w`
    have hcoord : ∀ i : Fin 3,
        ∑ w ∈ S_i i, plusPair β a w ≤
          C_eff * (1 + 8 * (2 / (2 - pPlus))) * (v : ℝ) * (u : ℝ) ^ 2 * criticalA u := by
      intro i
      -- Set of values `val = w i` that can occur in `S_i i`
      let vals : Finset ℤ :=
        (Finset.Ico (x i) (x i + (u : ℤ))).filter fun t =>
          ¬ (x i ≤ t - Δ i ∧ t - Δ i < x i + (u : ℤ))
      have hvals_card : vals.card ≤ v := by
        have hΔi : (Δ i).natAbs ≤ v :=
          (Finset.le_sup (f := fun j : Fin 3 => (Δ j).natAbs) (Finset.mem_univ i)).trans hΔ
        by_cases hpos : 0 ≤ Δ i
        · have hsub : vals ⊆ Finset.Ico (x i) (x i + Δ i) := by
            intro t ht; simp only [vals, Finset.mem_filter, Finset.mem_Ico] at ht ⊢; omega
          exact (Finset.card_le_card hsub).trans (by rw [Int.card_Ico]; omega)
        · have hsub : vals ⊆ Finset.Ico (x i + (u : ℤ) + Δ i) (x i + (u : ℤ)) := by
            intro t ht; simp only [vals, Finset.mem_filter, Finset.mem_Ico] at ht ⊢; omega
          exact (Finset.card_le_card hsub).trans (by rw [Int.card_Ico]; omega)
      -- Partition `S_i i` by `w i ∈ vals`
      have hpart_i : ∑ w ∈ S_i i, plusPair β a w ≤
          ∑ val ∈ vals, ∑ w ∈ B.filter (fun w => w i = val), plusPair β a w := by
        calc ∑ w ∈ S_i i, plusPair β a w
            ≤ ∑ w ∈ vals.biUnion (fun val => B.filter (fun w => w i = val)), plusPair β a w := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (fun w hw => ?_) (fun _ _ _ => hG_nn _ _)
              rw [Finset.mem_filter] at hw
              refine Finset.mem_biUnion.mpr ⟨w i, ?_, Finset.mem_filter.mpr ⟨hw.1, rfl⟩⟩
              simp only [vals, Finset.mem_filter, Finset.mem_Ico]
              exact ⟨(mem_bandCell_iff.mp hw.1) i, hw.2⟩
          _ ≤ ∑ val ∈ vals, ∑ w ∈ B.filter (fun w => w i = val), plusPair β a w :=
              finset_sum_biUnion_le (fun w => hG_nn a w)
      -- On each fixed slice `w i = val`, group by 2D sup-distance `d_2(w) = max_{j ≠ i} |w j - a j|`
      have hslice : ∀ val ∈ vals,
          ∑ w ∈ B.filter (fun w => w i = val), plusPair β a w ≤
            C_eff * (1 + 8 * (2 / (2 - pPlus))) * (u : ℝ) ^ 2 * criticalA u := by
        intro val _
        let slice := B.filter (fun w => w i = val)
        let d2 (w : Site) : ℕ :=
          (Finset.univ.filter (fun j : Fin 3 => j ≠ i)).sup fun j => ((a - w) j).natAbs
        have hd2_le_sup : ∀ w, d2 w ≤ supDist a w := fun w => by
          unfold d2 supDist supNorm
          exact Finset.sup_mono (Finset.filter_subset _ _)
        have hd2_lt_u : ∀ w ∈ slice, d2 w < u := fun w hw =>
          lt_of_le_of_lt (hd2_le_sup w) (bandCell_supDist_lt ha (Finset.mem_filter.mp hw).1)
        have hpw_d2 : ∀ w ∈ slice,
            plusPair β a w ≤ C_eff * ((u : ℝ) / ((max 1 (d2 w) : ℕ) : ℝ)) ^ pPlus * criticalA u := by
          intro w hw
          have hdist_lt : supDist a w < u := bandCell_supDist_lt ha (Finset.mem_filter.mp hw).1
          have h1 := hG_pw a w hdist_lt.le
          have hd_le : max 1 (d2 w) ≤ max 1 (supDist a w) := max_le_max le_rfl (hd2_le_sup w)
          have hrat_le : ((u : ℝ) / ((max 1 (supDist a w) : ℕ) : ℝ)) ^ pPlus ≤
              ((u : ℝ) / ((max 1 (d2 w) : ℕ) : ℝ)) ^ pPlus := by
            refine Real.rpow_le_rpow (by positivity) ?_ (by linarith)
            exact div_le_div_of_nonneg_left hu_pos.le
              (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hd_le)
          exact h1.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hrat_le hCeff_pos.le) hAu_pos.le)
        -- Count points in `slice` with `d2 w = d`
        have hcard0 : (slice.filter (fun w => d2 w = 0)).card ≤ 1 := by
          let w₀ : Site := fun j => if j = i then val else a j
          have hsub : slice.filter (fun w => d2 w = 0) ⊆ {w₀} := by
            intro w hw
            rw [Finset.mem_singleton]
            have hw1 := (Finset.mem_filter.mp hw).1
            have hw2 := (Finset.mem_filter.mp hw).2
            funext j
            by_cases hji : j = i
            · subst hji; simpa [w₀] using (Finset.mem_filter.mp hw1).2
            · simp only [w₀, if_neg hji]
              have hj : ((a - w) j).natAbs ≤ 0 := by
                rw [← hw2]
                exact Finset.le_sup (f := fun k : Fin 3 => ((a - w) k).natAbs)
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hji⟩)
              change (a j - w j).natAbs ≤ 0 at hj
              omega
          exact (Finset.card_le_card hsub).trans (by simp)
        have hcard_d : ∀ d : ℕ, 1 ≤ d → (slice.filter (fun w => d2 w = d)).card ≤ 8 * d := by
          intro d hd
          -- The two coordinates `≠ i` lie on the boundary of a 2D square of radius `d` around `a`
          let S_other := Finset.univ.filter (fun j : Fin 3 => j ≠ i)
          have hsub : slice.filter (fun w => d2 w = d) ⊆
              S_other.biUnion fun j₁ =>
                ({a j₁ - (d : ℤ), a j₁ + (d : ℤ)} : Finset ℤ).biUnion fun v₁ =>
                  (Fintype.piFinset fun k : Fin 3 =>
                    if k = i then ({val} : Finset ℤ)
                    else if k = j₁ then ({v₁} : Finset ℤ)
                    else Finset.Icc (a k - (d : ℤ)) (a k + (d : ℤ))) := by
            intro w hw
            have hw1 := (Finset.mem_filter.mp hw).1
            have hw2 := (Finset.mem_filter.mp hw).2
            have hne_o : S_other.Nonempty := by
              fin_cases i
              · exact ⟨1, by simp [S_other]⟩
              · exact ⟨0, by simp [S_other]⟩
              · exact ⟨0, by simp [S_other]⟩
            obtain ⟨j₁, hj₁_mem, hj₁_eq⟩ := Finset.exists_mem_eq_sup S_other hne_o
              (fun k : Fin 3 => ((a - w) k).natAbs)
            have hj₁_d : ((a - w) j₁).natAbs = d := hj₁_eq.symm.trans hw2
            refine Finset.mem_biUnion.mpr ⟨j₁, hj₁_mem, ?_⟩
            have hv₁ : w j₁ = a j₁ - (d : ℤ) ∨ w j₁ = a j₁ + (d : ℤ) := by
              change (a j₁ - w j₁).natAbs = d at hj₁_d; omega
            refine Finset.mem_biUnion.mpr ⟨w j₁, by rcases hv₁ with h | h <;> simp [h], ?_⟩
            rw [Fintype.mem_piFinset]
            intro k
            split_ifs with hki hkj₁
            · subst hki; simpa using (Finset.mem_filter.mp hw1).2
            · subst hkj₁; simp
            · rw [Finset.mem_Icc]
              have hk_le : ((a - w) k).natAbs ≤ d := by
                rw [← hw2]
                exact Finset.le_sup (f := fun r : Fin 3 => ((a - w) r).natAbs)
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hki⟩)
              change (a k - w k).natAbs ≤ d at hk_le; omega
          -- Actually use `2 * d + 1` → `2 * 2 * (2 * d + 1) ≤ 12 * d`, or notice corners double-counted:
          -- wait: `8 * d` for `d = 1` is `8`, while `4 * (2 * 1 + 1) = 12`! Let's bound by `12 * d` or exact `8 * d`:
          -- Actually `4 * (2 * d)` by using `Ico` on the second coordinate? No, even easier: let's check `8 * d` vs `12 * d`!
          -- Better yet: bound by `(2 * d + 1)^2 - (2 * d - 1)^2 = 8 * d` directly via `card_sdiff`!
          let sq_out : Finset Site := Fintype.piFinset fun k : Fin 3 =>
            if k = i then ({val} : Finset ℤ) else Finset.Icc (a k - (d : ℤ)) (a k + (d : ℤ))
          let sq_in : Finset Site := Fintype.piFinset fun k : Fin 3 =>
            if k = i then ({val} : Finset ℤ) else Finset.Icc (a k - ((d - 1 : ℕ) : ℤ)) (a k + ((d - 1 : ℕ) : ℤ))
          have hsub_sdiff : slice.filter (fun w => d2 w = d) ⊆ sq_out \ sq_in := by
            intro w hw
            have hw1 := (Finset.mem_filter.mp hw).1
            have hw2 := (Finset.mem_filter.mp hw).2
            rw [Finset.mem_sdiff]
            refine ⟨?_, ?_⟩
            · rw [Fintype.mem_piFinset]; intro k; split_ifs with hki
              · subst hki; simpa using (Finset.mem_filter.mp hw1).2
              · rw [Finset.mem_Icc]
                have hk : ((a - w) k).natAbs ≤ d := by
                  rw [← hw2]
                  exact Finset.le_sup (f := fun r : Fin 3 => ((a - w) r).natAbs)
                    (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hki⟩)
                change (a k - w k).natAbs ≤ d at hk; omega
            · intro hwin
              rw [Fintype.mem_piFinset] at hwin
              have hle : d2 w ≤ d - 1 := by
                unfold d2
                refine Finset.sup_le fun k hk => ?_
                have hki : k ≠ i := (Finset.mem_filter.mp hk).2
                have hwk := hwin k
                simp only [if_neg hki, Finset.mem_Icc] at hwk
                change (a k - w k).natAbs ≤ d - 1; omega
              omega
          have hin_sub : sq_in ⊆ sq_out := by
            intro w hw; rw [Fintype.mem_piFinset] at hw ⊢; intro k
            have hwk := hw k; split_ifs at hwk ⊢ with hki
            · exact hwk
            · simp only [Finset.mem_Icc] at hwk ⊢; omega
          have hcard_Icc : ∀ (c : ℤ) (r : ℕ), (Finset.Icc (c - (r : ℤ)) (c + (r : ℤ))).card = 2 * r + 1 :=
            fun c r => by rw [Int.card_Icc]; omega
          have hcard_out : sq_out.card = (2 * d + 1) ^ 2 := by
            dsimp [sq_out]; rw [Fintype.card_piFinset]
            fin_cases i <;> simp [Fin.prod_univ_three, hcard_Icc] <;> ring
          have hcard_in : sq_in.card = (2 * (d - 1) + 1) ^ 2 := by
            dsimp [sq_in]; rw [Fintype.card_piFinset]
            fin_cases i <;> simp [Fin.prod_univ_three, hcard_Icc] <;> ring
          calc (slice.filter (fun w => d2 w = d)).card
              ≤ (sq_out \ sq_in).card := Finset.card_le_card hsub_sdiff
            _ = sq_out.card - sq_in.card := Finset.card_sdiff_of_subset hin_sub
            _ = (2 * d + 1) ^ 2 - (2 * (d - 1) + 1) ^ 2 := by rw [hcard_out, hcard_in]
            _ = 8 * d := by
                have h2d : 2 * (d - 1) + 1 = 2 * d - 1 := by omega
                rw [h2d]
                have hle_sq : (2 * d - 1) ^ 2 ≤ (2 * d + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
                zify [show 1 ≤ 2 * d by omega, hle_sq]
                ring
        -- Sum over `d ∈ Finset.range u`
        have hpart_s : ∑ w ∈ slice, ((u : ℝ) / ((max 1 (d2 w) : ℕ) : ℝ)) ^ pPlus =
            ∑ d ∈ Finset.range u,
              ∑ w ∈ slice.filter (fun w => d2 w = d), ((u : ℝ) / ((max 1 d : ℕ) : ℝ)) ^ pPlus := by
          have hbi : slice = (Finset.range u).biUnion (fun d => slice.filter (fun w => d2 w = d)) := by
            ext w; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
            exact ⟨fun hw => ⟨d2 w, hd2_lt_u w hw, hw, rfl⟩, fun ⟨_, _, hw, _⟩ => hw⟩
          conv_lhs => rw [hbi]
          rw [Finset.sum_biUnion]
          · refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun w hw => ?_
            rw [(Finset.mem_filter.mp hw).2]
          · intro d₁ _ d₂ _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro w h1 h2
            exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        have hsum_s : ∑ w ∈ slice, ((u : ℝ) / ((max 1 (d2 w) : ℕ) : ℝ)) ^ pPlus ≤
            (1 + 8 * (2 / (2 - pPlus))) * (u : ℝ) ^ 2 := by
          rw [hpart_s, Finset.sum_range_eq_add_Ico _ hu]
          have h0_s : ∑ w ∈ slice.filter (fun w => d2 w = 0),
              ((u : ℝ) / ((max 1 0 : ℕ) : ℝ)) ^ pPlus ≤ (u : ℝ) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
            have hm10 : max 1 0 = 1 := rfl
            rw [hm10, Nat.cast_one, div_one]
            have hc1 : ((slice.filter (fun w => d2 w = 0)).card : ℝ) ≤ 1 := by exact_mod_cast hcard0
            have hp2 : (u : ℝ) ^ pPlus ≤ (u : ℝ) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hu) (by linarith)
            calc ((slice.filter (fun w => d2 w = 0)).card : ℝ) * (u : ℝ) ^ pPlus
                ≤ 1 * (u : ℝ) ^ (2 : ℝ) := mul_le_mul hc1 hp2 (by positivity) zero_le_one
              _ = (u : ℝ) ^ 2 := by rw [one_mul]; norm_cast
          have hpos_s : ∑ d ∈ Finset.Ico 1 u,
              ∑ w ∈ slice.filter (fun w => d2 w = d), ((u : ℝ) / ((max 1 d : ℕ) : ℝ)) ^ pPlus ≤
              8 * (2 / (2 - pPlus)) * (u : ℝ) ^ 2 := by
            calc ∑ d ∈ Finset.Ico 1 u,
                  ∑ w ∈ slice.filter (fun w => d2 w = d), ((u : ℝ) / ((max 1 d : ℕ) : ℝ)) ^ pPlus
                ≤ ∑ d ∈ Finset.Ico 1 u, (8 * (d : ℝ)) * ((u : ℝ) / (d : ℝ)) ^ pPlus := by
                  refine Finset.sum_le_sum fun d hd => ?_
                  have hd1 : 1 ≤ d := (Finset.mem_Ico.mp hd).1
                  rw [Finset.sum_const, nsmul_eq_mul, Nat.max_eq_right hd1]
                  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_d d hd1) (by positivity)
              _ = 8 * (u : ℝ) ^ pPlus * ∑ d ∈ Finset.Ico 1 u, (d : ℝ) ^ (1 - pPlus) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun d hd => ?_
                  have hd_pos : (0 : ℝ) < (d : ℝ) :=
                    Nat.cast_pos.mpr (by have := (Finset.mem_Ico.mp hd).1; omega)
                  rw [Real.div_rpow hu_pos.le hd_pos.le]
                  have hd_pow : (d : ℝ) / (d : ℝ) ^ pPlus = (d : ℝ) ^ (1 - pPlus) := by
                    rw [Real.rpow_sub hd_pos, Real.rpow_one]
                  calc (8 * (d : ℝ)) * ((u : ℝ) ^ pPlus / (d : ℝ) ^ pPlus)
                      = 8 * (u : ℝ) ^ pPlus * ((d : ℝ) / (d : ℝ) ^ pPlus) := by ring
                    _ = 8 * (u : ℝ) ^ pPlus * (d : ℝ) ^ (1 - pPlus) := by rw [hd_pow]
              _ ≤ 8 * (u : ℝ) ^ pPlus * ∑ d ∈ Finset.Icc 1 u, (d : ℝ) ^ (1 - pPlus) := by
                  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                  exact Finset.sum_le_sum_of_subset_of_nonneg
                    (fun d hd => Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hd).1, (Finset.mem_Ico.mp hd).2.le⟩)
                    (fun d _ _ => by positivity)
              _ ≤ 8 * (u : ℝ) ^ pPlus * ((2 / (2 - pPlus)) * (u : ℝ) ^ (2 - pPlus)) :=
                  mul_le_mul_of_nonneg_left
                    (sum_rpow_2d_slab (hpM1.trans hpP1) (by linarith) u hu) (by positivity)
              _ = 8 * (2 / (2 - pPlus)) * (u : ℝ) ^ 2 := by
                  have hmul : (u : ℝ) ^ pPlus * (u : ℝ) ^ (2 - pPlus) = (u : ℝ) ^ 2 := by
                    rw [← Real.rpow_add hu_pos]
                    have : pPlus + (2 - pPlus) = (2 : ℕ) := by push_cast; ring
                    rw [this, Real.rpow_natCast]
                  calc 8 * (u : ℝ) ^ pPlus * ((2 / (2 - pPlus)) * (u : ℝ) ^ (2 - pPlus))
                      = 8 * (2 / (2 - pPlus)) * ((u : ℝ) ^ pPlus * (u : ℝ) ^ (2 - pPlus)) := by ring
                    _ = 8 * (2 / (2 - pPlus)) * (u : ℝ) ^ 2 := by rw [hmul]
          linarith
        calc ∑ w ∈ slice, plusPair β a w
            ≤ ∑ w ∈ slice, C_eff * ((u : ℝ) / ((max 1 (d2 w) : ℕ) : ℝ)) ^ pPlus * criticalA u :=
              Finset.sum_le_sum hpw_d2
          _ = C_eff * criticalA u * ∑ w ∈ slice, ((u : ℝ) / ((max 1 (d2 w) : ℕ) : ℝ)) ^ pPlus := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => by ring
          _ ≤ C_eff * criticalA u * ((1 + 8 * (2 / (2 - pPlus))) * (u : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left hsum_s (by positivity)
          _ = C_eff * (1 + 8 * (2 / (2 - pPlus))) * (u : ℝ) ^ 2 * criticalA u := by ring
      calc ∑ w ∈ S_i i, plusPair β a w
          ≤ ∑ val ∈ vals, ∑ w ∈ B.filter (fun w => w i = val), plusPair β a w := hpart_i
        _ ≤ ∑ _val ∈ vals, C_eff * (1 + 8 * (2 / (2 - pPlus))) * (u : ℝ) ^ 2 * criticalA u :=
            Finset.sum_le_sum hslice
        _ = (vals.card : ℝ) * (C_eff * (1 + 8 * (2 / (2 - pPlus))) * (u : ℝ) ^ 2 * criticalA u) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (v : ℝ) * (C_eff * (1 + 8 * (2 / (2 - pPlus))) * (u : ℝ) ^ 2 * criticalA u) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hvals_card)
              (by have h2p : 0 < 2 - pPlus := by linarith
                  positivity)
        _ = C_eff * (1 + 8 * (2 / (2 - pPlus))) * (v : ℝ) * (u : ℝ) ^ 2 * criticalA u := by ring
    calc ∑ w ∈ B.filter (fun w => w - Δ ∉ B), plusPair β a w
        ≤ ∑ w ∈ (Finset.univ : Finset (Fin 3)).biUnion S_i, plusPair β a w :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => hG_nn _ _)
      _ ≤ ∑ i : Fin 3, ∑ w ∈ S_i i, plusPair β a w :=
          finset_sum_biUnion_le (fun w => hG_nn a w)
      _ ≤ ∑ _i : Fin 3, C_eff * (1 + 8 * (2 / (2 - pPlus))) * (v : ℝ) * (u : ℝ) ^ 2 * criticalA u :=
          Finset.sum_le_sum fun i _ => hcoord i
      _ = 3 * C_eff * (1 + 8 * (2 / (2 - pPlus))) * (v : ℝ) * (u : ℝ) ^ 2 * criticalA u := by
          simp; ring
  -- Combine the two symmetric-difference pieces
  let Δ := y - y'
  have hΔ_le : supNorm Δ ≤ v := hyy'
  have hΔ_neg_le : supNorm (-Δ) ≤ v := by
    have : supNorm (-Δ) = supNorm Δ := by
      unfold supNorm; refine Finset.sup_congr rfl fun i _ => by simp [Pi.neg_apply]
    rwa [this]
  have hrew : ∑ w ∈ bandCell x u, plusPair β y' w =
      ∑ w ∈ (bandCell x u).image (· + Δ), plusPair β y w := by
    rw [Finset.sum_image (fun a _ b _ h => by exact add_right_cancel h)]
    refine Finset.sum_congr rfl fun w _ => ?_
    have h := htrans y' w Δ
    have hy'Δ : y' + Δ = y := by dsimp [Δ]; abel
    rw [hy'Δ] at h; exact h.symm
  let B := bandCell x u
  let B' := B.image (· + Δ)
  have hdiff : |∑ w ∈ B, plusPair β y w - ∑ w ∈ B', plusPair β y w| ≤
      ∑ w ∈ B \ B', plusPair β y w + ∑ w ∈ B' \ B, plusPair β y w := by
    have hd1 : Disjoint (B ∩ B') (B \ B') := by
      rw [Finset.disjoint_left]; intro w h1 h2
      exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
    have hd2 : Disjoint (B' ∩ B) (B' \ B) := by
      rw [Finset.disjoint_left]; intro w h1 h2
      exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
    have hun1 : (B ∩ B') ∪ (B \ B') = B := by ext w; simp; tauto
    have hun2 : (B' ∩ B) ∪ (B' \ B) = B' := by ext w; simp; tauto
    have h1 : ∑ w ∈ B, plusPair β y w = ∑ w ∈ B ∩ B', plusPair β y w + ∑ w ∈ B \ B', plusPair β y w := by
      rw [← Finset.sum_union hd1, hun1]
    have h2 : ∑ w ∈ B', plusPair β y w = ∑ w ∈ B ∩ B', plusPair β y w + ∑ w ∈ B' \ B, plusPair β y w := by
      rw [Finset.inter_comm, ← Finset.sum_union hd2, hun2]
    rw [h1, h2]
    have hsub : (∑ w ∈ B ∩ B', plusPair β y w + ∑ w ∈ B \ B', plusPair β y w) -
        (∑ w ∈ B ∩ B', plusPair β y w + ∑ w ∈ B' \ B, plusPair β y w) =
        ∑ w ∈ B \ B', plusPair β y w - ∑ w ∈ B' \ B, plusPair β y w := by ring
    rw [hsub]
    calc |∑ w ∈ B \ B', plusPair β y w - ∑ w ∈ B' \ B, plusPair β y w|
        ≤ |∑ w ∈ B \ B', plusPair β y w| + |∑ w ∈ B' \ B, plusPair β y w| := abs_sub _ _
      _ = ∑ w ∈ B \ B', plusPair β y w + ∑ w ∈ B' \ B, plusPair β y w := by
          rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => hG_nn _ _),
              abs_of_nonneg (Finset.sum_nonneg fun _ _ => hG_nn _ _)]
  have hpiece1 : ∑ w ∈ B \ B', plusPair β y w =
      ∑ w ∈ B.filter (fun w => w - Δ ∉ B), plusPair β y w := by
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext w; simp only [B', Finset.mem_sdiff, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨hwB, hnot⟩
      refine ⟨hwB, fun hwsub => hnot ⟨w - Δ, hwsub, sub_add_cancel w Δ⟩⟩
    · rintro ⟨hwB, hnot⟩
      refine ⟨hwB, fun ⟨w', hw'B, hw'eq⟩ => hnot (by
        have : w - Δ = w' := by rw [← hw'eq]; abel
        rwa [this])⟩
  have hpiece2 : ∑ w ∈ B' \ B, plusPair β y w =
      ∑ w ∈ B.filter (fun w => w - (-Δ) ∉ B), plusPair β y' w := by
    have hbij : B' \ B = (B.filter (fun w => w - (-Δ) ∉ B)).image (· + Δ) := by
      ext w; simp only [B', Finset.mem_sdiff, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨⟨w', hw'B, rfl⟩, hnot⟩
        exact ⟨w', ⟨hw'B, by simpa [sub_neg_eq_add] using hnot⟩, rfl⟩
      · rintro ⟨w', ⟨hw'B, hnot⟩, rfl⟩
        exact ⟨⟨w', hw'B, rfl⟩, by simpa [sub_neg_eq_add] using hnot⟩
    rw [hbij, Finset.sum_image (fun a _ b _ h => add_right_cancel h)]
    refine Finset.sum_congr rfl fun w _ => ?_
    have h := htrans y' w Δ
    have hy'Δ : y' + Δ = y := by dsimp [Δ]; abel
    rw [hy'Δ] at h; exact h
  rw [hrew]
  have htot : |∑ w ∈ B, plusPair β y w - ∑ w ∈ B', plusPair β y w| ≤
      3 * C_eff * (1 + 8 * (2 / (2 - pPlus))) * (v : ℝ) * (u : ℝ) ^ 2 * criticalA u +
      3 * C_eff * (1 + 8 * (2 / (2 - pPlus))) * (v : ℝ) * (u : ℝ) ^ 2 * criticalA u := by
    refine hdiff.trans ?_
    rw [hpiece1, hpiece2]
    exact add_le_add (honeside y Δ hy hΔ_le) (honeside y' (-Δ) hy' hΔ_neg_le)
  calc (u : ℝ) ^ (-(3 : ℤ)) * |∑ w ∈ B, plusPair β y w - ∑ w ∈ B', plusPair β y w|
      ≤ (u : ℝ) ^ (-(3 : ℤ)) *
          (3 * C_eff * (1 + 8 * (2 / (2 - pPlus))) * (v : ℝ) * (u : ℝ) ^ 2 * criticalA u +
           3 * C_eff * (1 + 8 * (2 / (2 - pPlus))) * (v : ℝ) * (u : ℝ) ^ 2 * criticalA u) :=
        mul_le_mul_of_nonneg_left htot (by positivity)
    _ = 6 * C_eff * (1 + 8 * (2 / (2 - pPlus))) * ((v : ℝ) / (u : ℝ)) * criticalA u := by
        rw [zpow_neg]
        field_simp [hu_pos.ne']
        ring

/-! ### 5. Passing-Cube Lower Row Bound (`LowTemp` eq. `(A.13)`) via One-Line Strong Induction -/

/-- Pure algebraic variance-reduction step for `passing_cube_lower_row`:
expands `0 ≤ ∑_C w C * (1 - n⁻¹ ∑_{i ∈ S_idx} Z_sc i C)^2` without graph/site dependencies. -/
private lemma variance_drop_algebra {V : Type*} [Fintype V] [DecidableEq V]
    (S_idx : Finset ℕ) (w : Finset V → ℝ) (Z_sc : ℕ → Finset V → ℝ)
    (α_val : ℕ → ℝ) (r_k a_k α_min C_1 C_2 C_3 dec_j : ℝ) (k : ℕ)
    (hS_ne : S_idx.Nonempty) (hS_lt : ∀ i ∈ S_idx, i < k)
    (hw_nn : ∀ C, 0 ≤ w C) (hw_tot : ∑ C : Finset V, w C = r_k / a_k)
    (hα_min_nn : 0 ≤ α_min) (hα_ge : ∀ i ∈ S_idx, α_min ≤ α_val i)
    (hC1 : 0 ≤ C_1) (hC2 : 0 ≤ C_2) (hC3 : 0 ≤ C_3) (hdec : 0 ≤ dec_j)
    (hmom1 : ∀ i ∈ S_idx, α_val i - C_1 * dec_j ≤ ∑ C : Finset V, w C * Z_sc i C)
    (hmom2_diag : ∀ i ∈ S_idx, ∑ C : Finset V, w C * Z_sc i C ^ 2 ≤ C_3)
    (hmom2_off : ∀ i ∈ S_idx, ∀ l ∈ S_idx, i < l →
      ∑ C : Finset V, w C * (Z_sc i C * Z_sc l C) ≤
        α_val i + C_2 * ((2 : ℝ) ^ (-((l - i : ℕ) : ℝ)) + dec_j)) :
    α_min ≤ r_k / a_k +
      ((2 * C_1 + C_2) * dec_j + (C_3 + 2 * C_2) * (S_idx.card : ℝ)⁻¹) := by
  let n : ℕ := S_idx.card
  have hn1 : 1 ≤ n := hS_ne.card_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hvar_nn : 0 ≤ ∑ C : Finset V, w C * (1 - (n : ℝ)⁻¹ * ∑ i ∈ S_idx, Z_sc i C) ^ 2 :=
    Finset.sum_nonneg fun C _ => mul_nonneg (hw_nn C) (sq_nonneg _)
  have hexpand : ∑ C : Finset V, w C * (1 - (n : ℝ)⁻¹ * ∑ i ∈ S_idx, Z_sc i C) ^ 2 =
      r_k / a_k - 2 * (n : ℝ)⁻¹ * ∑ i ∈ S_idx, ∑ C : Finset V, w C * Z_sc i C +
      ((n : ℝ) ^ 2)⁻¹ * (∑ i ∈ S_idx, ∑ C : Finset V, w C * Z_sc i C ^ 2 +
        2 * ∑ i ∈ S_idx, ∑ l ∈ S_idx.filter (fun l => i < l),
          ∑ C : Finset V, w C * (Z_sc i C * Z_sc l C)) := by
    have hsq_exp : ∀ C : Finset V,
        w C * (1 - (n : ℝ)⁻¹ * ∑ i ∈ S_idx, Z_sc i C) ^ 2 =
        w C - 2 * (n : ℝ)⁻¹ * ∑ i ∈ S_idx, w C * Z_sc i C +
        ((n : ℝ) ^ 2)⁻¹ * (∑ i ∈ S_idx, w C * Z_sc i C ^ 2 +
          2 * ∑ i ∈ S_idx, ∑ l ∈ S_idx.filter (fun l => i < l), w C * (Z_sc i C * Z_sc l C)) := by
      intro C
      have hsum_sq : (∑ i ∈ S_idx, Z_sc i C) ^ 2 =
          ∑ i ∈ S_idx, Z_sc i C ^ 2 +
            2 * ∑ i ∈ S_idx, ∑ l ∈ S_idx.filter (fun l => i < l), Z_sc i C * Z_sc l C := by
        rw [sq, Finset.sum_mul]
        have hpair : ∀ i ∈ S_idx, Z_sc i C * ∑ l ∈ S_idx, Z_sc l C =
            Z_sc i C ^ 2 +
            ∑ l ∈ S_idx.filter (fun l => i < l), Z_sc i C * Z_sc l C +
            ∑ l ∈ S_idx.filter (fun l => l < i), Z_sc i C * Z_sc l C := by
          intro i hi
          rw [Finset.mul_sum]
          have hpart : S_idx = ({i} ∪ S_idx.filter (fun l => i < l)) ∪ S_idx.filter (fun l => l < i) := by
            ext l; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter]
            constructor
            · intro hl; rcases lt_trichotomy i l with h | rfl | h
              · exact Or.inl (Or.inr ⟨hl, h⟩)
              · exact Or.inl (Or.inl rfl)
              · exact Or.inr ⟨hl, h⟩
            · rintro ((rfl | ⟨hl, _⟩) | ⟨hl, _⟩)
              · exact hi
              · exact hl
              · exact hl
          have hd1 : Disjoint ({i} : Finset ℕ) (S_idx.filter (fun l => i < l)) := by
            rw [Finset.disjoint_left]; intro l hl1 hl2
            rw [Finset.mem_singleton] at hl1; rw [Finset.mem_filter] at hl2; omega
          have hd2 : Disjoint ({i} ∪ S_idx.filter (fun l => i < l)) (S_idx.filter (fun l => l < i)) := by
            rw [Finset.disjoint_left]; intro l hl1 hl2
            rw [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter] at hl1
            rw [Finset.mem_filter] at hl2; rcases hl1 with rfl | ⟨_, _⟩ <;> omega
          conv_lhs => rw [hpart]
          rw [Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton, sq]
        rw [Finset.sum_congr rfl hpair, Finset.sum_add_distrib, Finset.sum_add_distrib]
        have hsym_lt : ∑ i ∈ S_idx, ∑ l ∈ S_idx.filter (fun l => l < i), Z_sc i C * Z_sc l C =
            ∑ i ∈ S_idx, ∑ l ∈ S_idx.filter (fun l => i < l), Z_sc i C * Z_sc l C := by
          simp_rw [Finset.sum_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
          split_ifs <;> ring
        rw [hsym_lt]; ring
      have h1 : w C * (1 - (n : ℝ)⁻¹ * ∑ i ∈ S_idx, Z_sc i C) ^ 2 =
          w C - 2 * (n : ℝ)⁻¹ * (w C * ∑ i ∈ S_idx, Z_sc i C) +
          ((n : ℝ) ^ 2)⁻¹ * (w C * (∑ i ∈ S_idx, Z_sc i C) ^ 2) := by ring
      rw [h1, hsum_sq, mul_add, mul_left_comm (w C) 2, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      congr 2; congr 1; congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl fun C _ => hsq_exp C, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        hw_tot, ← Finset.mul_sum, ← Finset.mul_sum]
    congr 1
    · congr 1; congr 1; rw [Finset.sum_comm]
    · congr 1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      · rw [Finset.sum_comm]
      · congr 1; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [hexpand] at hvar_nn
  have hcoeff_neg : ∀ i ∈ S_idx,
      (2 * (n : ℝ)⁻¹ - 2 * ((n : ℝ) ^ 2)⁻¹ * ((S_idx.filter (fun l => i < l)).card : ℝ)) ≥ 0 := by
    intro i _
    have hcard_le : ((S_idx.filter (fun l => i < l)).card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Finset.card_filter_le S_idx _
    have h1 : 2 * ((n : ℝ) ^ 2)⁻¹ * ((S_idx.filter (fun l => i < l)).card : ℝ) ≤ 2 * (n : ℝ)⁻¹ := by
      calc 2 * ((n : ℝ) ^ 2)⁻¹ * ((S_idx.filter (fun l => i < l)).card : ℝ)
          ≤ 2 * ((n : ℝ) ^ 2)⁻¹ * (n : ℝ) := mul_le_mul_of_nonneg_left hcard_le (by positivity)
        _ = 2 * (n : ℝ)⁻¹ := by field_simp [hn_pos.ne']
    linarith
  have hsum_filt_card : ∑ i ∈ S_idx, ((S_idx.filter (fun l => i < l)).card : ℝ) =
      (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    have hnat : 2 * ∑ i ∈ S_idx, (S_idx.filter (fun l => i < l)).card = n * (n - 1) := by
      have hpairs : ∑ i ∈ S_idx, (S_idx.filter (fun l => i < l)).card +
          ∑ i ∈ S_idx, (S_idx.filter (fun l => l < i)).card + n = n * n := by
        have h1 : ∀ i ∈ S_idx, (S_idx.filter (fun l => i < l)).card +
            (S_idx.filter (fun l => l < i)).card + 1 = n := fun i hi => by
          have hpart : S_idx = ({i} ∪ S_idx.filter (fun l => i < l)) ∪ S_idx.filter (fun l => l < i) := by
            ext l; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter]
            constructor
            · intro hl; rcases lt_trichotomy i l with h | rfl | h
              · exact Or.inl (Or.inr ⟨hl, h⟩)
              · exact Or.inl (Or.inl rfl)
              · exact Or.inr ⟨hl, h⟩
            · rintro ((rfl | ⟨hl, _⟩) | ⟨hl, _⟩)
              · exact hi
              · exact hl
              · exact hl
          have hd1 : Disjoint ({i} : Finset ℕ) (S_idx.filter (fun l => i < l)) := by
            rw [Finset.disjoint_left]; intro l hl1 hl2
            rw [Finset.mem_singleton] at hl1; rw [Finset.mem_filter] at hl2; omega
          have hd2 : Disjoint ({i} ∪ S_idx.filter (fun l => i < l)) (S_idx.filter (fun l => l < i)) := by
            rw [Finset.disjoint_left]; intro l hl1 hl2
            rw [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter] at hl1
            rw [Finset.mem_filter] at hl2; rcases hl1 with rfl | ⟨_, _⟩ <;> omega
          have hc := congrArg Finset.card hpart
          rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, Finset.card_singleton] at hc
          dsimp [n]; omega
        have hsum := Finset.sum_congr rfl h1
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
            Finset.sum_const, smul_eq_mul, mul_one] at hsum
        exact hsum
      have hsym : ∑ i ∈ S_idx, (S_idx.filter (fun l => l < i)).card =
          ∑ i ∈ S_idx, (S_idx.filter (fun l => i < l)).card := by
        simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
      have hmul_sub : n * (n - 1) + n = n * n := by zify [hn1]; ring
      omega
    have hcast : (2 : ℝ) * ∑ i ∈ S_idx, ((S_idx.filter (fun l => i < l)).card : ℝ) =
        (n : ℝ) * ((n : ℝ) - 1) := by
      have := congrArg (Nat.cast (R := ℝ)) hnat
      push_cast [Nat.cast_sub hn1] at this
      exact this
    linarith
  have hgeom_li : ∀ i ∈ S_idx,
      ∑ l ∈ S_idx.filter (fun l => i < l), (2 : ℝ) ^ (-((l - i : ℕ) : ℝ)) ≤ 1 := by
    intro i _
    have hsub : S_idx.filter (fun l => i < l) ⊆ (Finset.Icc 1 (k - i)).image (· + i) := by
      intro l hl
      rw [Finset.mem_filter] at hl
      rw [Finset.mem_image]
      refine ⟨l - i, Finset.mem_Icc.mpr ⟨by omega, ?_⟩, by omega⟩
      have hlk := hS_lt l hl.1; omega
    calc ∑ l ∈ S_idx.filter (fun l => i < l), (2 : ℝ) ^ (-((l - i : ℕ) : ℝ))
        ≤ ∑ l ∈ (Finset.Icc 1 (k - i)).image (· + i), (2 : ℝ) ^ (-((l - i : ℕ) : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = ∑ d ∈ Finset.Icc 1 (k - i), ((1 / 2 : ℝ)) ^ d := by
          rw [Finset.sum_image (fun a _ b _ h => by omega)]
          refine Finset.sum_congr rfl fun d _ => ?_
          have hd_sub : d + i - i = d := by omega
          rw [hd_sub, Real.rpow_neg zero_le_two, Real.rpow_natCast, one_div, inv_pow]
      _ ≤ 1 := by
          have hrew : Finset.Icc 1 (k - i) = (Finset.range (k - i)).image (· + 1) := by
            ext d; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
            exact ⟨fun ⟨h1, h2⟩ => ⟨d - 1, by omega, by omega⟩, fun ⟨r, hr, h⟩ => by omega⟩
          rw [hrew, Finset.sum_image (fun _ _ _ _ h => by omega)]
          have hpull : ∑ r ∈ Finset.range (k - i), (1 / 2 : ℝ) ^ (r + 1) =
              (1 / 2 : ℝ) * ∑ r ∈ Finset.range (k - i), (1 / 2 : ℝ) ^ r := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
          rw [hpull, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
          have hpow_nn : 0 ≤ (1 / 2 : ℝ) ^ (k - i) := by positivity
          have hdiv : ((1 / 2 : ℝ) ^ (k - i) - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ (k - i)) := by ring
          rw [hdiv]; linarith
  have hstep1 : ∑ i ∈ S_idx, (α_val i - C_1 * dec_j) ≤
      ∑ i ∈ S_idx, ∑ C : Finset V, w C * Z_sc i C := Finset.sum_le_sum hmom1
  have hstep2 : ∑ i ∈ S_idx, ∑ C : Finset V, w C * Z_sc i C ^ 2 ≤ (n : ℝ) * C_3 := by
    calc _ ≤ ∑ _i ∈ S_idx, C_3 := Finset.sum_le_sum hmom2_diag
      _ = (n : ℝ) * C_3 := by rw [Finset.sum_const, nsmul_eq_mul]
  have hstep3 : ∑ i ∈ S_idx, ∑ l ∈ S_idx.filter (fun l => i < l),
        ∑ C : Finset V, w C * (Z_sc i C * Z_sc l C) ≤
      ∑ i ∈ S_idx, ((S_idx.filter (fun l => i < l)).card : ℝ) * α_val i +
      C_2 * (n : ℝ) + C_2 * ((n : ℝ) ^ 2 / 2) * dec_j := by
    calc ∑ i ∈ S_idx, ∑ l ∈ S_idx.filter (fun l => i < l),
          ∑ C : Finset V, w C * (Z_sc i C * Z_sc l C)
        ≤ ∑ i ∈ S_idx, ∑ l ∈ S_idx.filter (fun l => i < l),
            (α_val i + C_2 * ((2 : ℝ) ^ (-((l - i : ℕ) : ℝ)) + dec_j)) :=
          Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun l hl =>
            hmom2_off i hi l (Finset.mem_filter.mp hl).1 (Finset.mem_filter.mp hl).2
      _ = ∑ i ∈ S_idx, ((S_idx.filter (fun l => i < l)).card : ℝ) * α_val i +
          C_2 * (∑ i ∈ S_idx, ∑ l ∈ S_idx.filter (fun l => i < l), (2 : ℝ) ^ (-((l - i : ℕ) : ℝ))) +
          C_2 * (∑ i ∈ S_idx, ((S_idx.filter (fun l => i < l)).card : ℝ)) * dec_j := by
          simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add,
            Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul]
          ring
      _ ≤ ∑ i ∈ S_idx, ((S_idx.filter (fun l => i < l)).card : ℝ) * α_val i +
          C_2 * (n : ℝ) + C_2 * ((n : ℝ) ^ 2 / 2) * dec_j := by
          have hg1 : ∑ i ∈ S_idx, ∑ l ∈ S_idx.filter (fun l => i < l), (2 : ℝ) ^ (-((l - i : ℕ) : ℝ)) ≤ (n : ℝ) := by
            calc _ ≤ ∑ _i ∈ S_idx, (1 : ℝ) := Finset.sum_le_sum hgeom_li
              _ = (n : ℝ) := by simp [n]
          have hg2 : ∑ i ∈ S_idx, ((S_idx.filter (fun l => i < l)).card : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
            rw [hsum_filt_card]; nlinarith
          have h1 := mul_le_mul_of_nonneg_left hg1 hC2
          have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg2 hC2) hdec
          linarith
  have hα_comb : α_min ≤
      ∑ i ∈ S_idx, (2 * (n : ℝ)⁻¹ - 2 * ((n : ℝ) ^ 2)⁻¹ * ((S_idx.filter (fun l => i < l)).card : ℝ)) *
        α_val i := by
    have hsum_c : ∑ i ∈ S_idx,
        (2 * (n : ℝ)⁻¹ - 2 * ((n : ℝ) ^ 2)⁻¹ * ((S_idx.filter (fun l => i < l)).card : ℝ)) =
        1 + (n : ℝ)⁻¹ := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hsum_filt_card]
      field_simp [hn_pos.ne']; ring
    calc α_min ≤ (1 + (n : ℝ)⁻¹) * α_min := by nlinarith [inv_pos.mpr hn_pos]
      _ = ∑ i ∈ S_idx, (2 * (n : ℝ)⁻¹ - 2 * ((n : ℝ) ^ 2)⁻¹ * ((S_idx.filter (fun l => i < l)).card : ℝ)) * α_min := by
          rw [← Finset.sum_mul, hsum_c]
      _ ≤ ∑ i ∈ S_idx, (2 * (n : ℝ)⁻¹ - 2 * ((n : ℝ) ^ 2)⁻¹ * ((S_idx.filter (fun l => i < l)).card : ℝ)) * α_val i :=
          Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hα_ge i hi) (hcoeff_neg i hi)
  have h1 : 2 * (n : ℝ)⁻¹ * ∑ i ∈ S_idx, α_val i - 2 * C_1 * dec_j ≤
      2 * (n : ℝ)⁻¹ * ∑ i ∈ S_idx, ∑ C : Finset V, w C * Z_sc i C := by
    have hrew : ∑ i ∈ S_idx, (α_val i - C_1 * dec_j) =
        ∑ i ∈ S_idx, α_val i - (n : ℝ) * (C_1 * dec_j) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [hrew] at hstep1
    have hmul := mul_le_mul_of_nonneg_left hstep1 (by positivity : 0 ≤ 2 * (n : ℝ)⁻¹)
    have hcancel : 2 * (n : ℝ)⁻¹ * (∑ i ∈ S_idx, α_val i - (n : ℝ) * (C_1 * dec_j)) =
        2 * (n : ℝ)⁻¹ * ∑ i ∈ S_idx, α_val i - 2 * C_1 * dec_j := by field_simp [hn_pos.ne']
    rwa [hcancel] at hmul
  have h2 : ((n : ℝ) ^ 2)⁻¹ * (∑ i ∈ S_idx, ∑ C : Finset V, w C * Z_sc i C ^ 2 +
        2 * ∑ i ∈ S_idx, ∑ l ∈ S_idx.filter (fun l => i < l),
          ∑ C : Finset V, w C * (Z_sc i C * Z_sc l C)) ≤
      2 * ((n : ℝ) ^ 2)⁻¹ * ∑ i ∈ S_idx, ((S_idx.filter (fun l => i < l)).card : ℝ) * α_val i +
      (C_3 + 2 * C_2) * (n : ℝ)⁻¹ + C_2 * dec_j := by
    have hadd := add_le_add hstep2 (mul_le_mul_of_nonneg_left hstep3 zero_le_two)
    have hmul := mul_le_mul_of_nonneg_left hadd (by positivity : 0 ≤ ((n : ℝ) ^ 2)⁻¹)
    have hsim : ((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) * C_3 +
        2 * (∑ i ∈ S_idx, ((S_idx.filter (fun l => i < l)).card : ℝ) * α_val i +
          C_2 * (n : ℝ) + C_2 * ((n : ℝ) ^ 2 / 2) * dec_j)) =
        2 * ((n : ℝ) ^ 2)⁻¹ * ∑ i ∈ S_idx, ((S_idx.filter (fun l => i < l)).card : ℝ) * α_val i +
        (C_3 + 2 * C_2) * (n : ℝ)⁻¹ + C_2 * dec_j := by field_simp [hn_pos.ne']; ring
    rwa [hsim] at hmul
  have hsplit_α : ∑ i ∈ S_idx, (2 * (n : ℝ)⁻¹ - 2 * ((n : ℝ) ^ 2)⁻¹ * ((S_idx.filter (fun l => i < l)).card : ℝ)) *
        α_val i =
      2 * (n : ℝ)⁻¹ * ∑ i ∈ S_idx, α_val i -
      2 * ((n : ℝ) ^ 2)⁻¹ * ∑ i ∈ S_idx, ((S_idx.filter (fun l => i < l)).card : ℝ) * α_val i := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsplit_α] at hα_comb
  linarith

/-- Estimate for `passing_cube_lower_row`: 2-visit expansion of `∑_C w C * (Z_sc i C * Z_sc l C)`. -/
private lemma passing_cube_mom2_split_aux {V : Type} [Fintype V] [DecidableEq V]
    (J : FiniteGraph V) (vp : V) (embSite : Site → V) (α_k : V → ℝ) (a_k : ℝ)
    (w : Finset V → ℝ) (B_i B_l : Finset Site) (u_i u_l : ℕ) (a_i a_l : ℝ)
    (hai_pos : 0 < a_i) (hal_pos : 0 < a_l) (hak_pos : 0 < a_k)
    (hw_two : ∀ z₀ z₁ : V,
      ∑ C ∈ Finset.univ.filter (fun C : Finset V => z₀ ∈ C ∧ z₁ ∈ C), w C ≤
        a_k⁻¹ * (J.pair vp z₀ * J.pair z₀ z₁ *
            J.pairMeasure (fun v => if v = z₁ then 1 else 0) α_k +
          J.pair vp z₁ * J.pair z₁ z₀ *
            J.pairMeasure (fun v => if v = z₀ then 1 else 0) α_k)) :
    ∑ C : Finset V, w C *
        ((a_i⁻¹ * (u_i : ℝ) ^ (-(3 : ℤ)) * ∑ y ∈ B_i, if embSite y ∈ C then (1 : ℝ) else 0) *
         (a_l⁻¹ * (u_l : ℝ) ^ (-(3 : ℤ)) * ∑ q ∈ B_l, if embSite q ∈ C then (1 : ℝ) else 0)) ≤
      a_i⁻¹ * a_l⁻¹ * a_k⁻¹ * (u_i : ℝ) ^ (-(3 : ℤ)) * (u_l : ℝ) ^ (-(3 : ℤ)) *
        (∑ y ∈ B_i, ∑ q ∈ B_l,
          J.pair vp (embSite y) * J.pair (embSite y) (embSite q) *
            J.pairMeasure (fun v => if v = embSite q then 1 else 0) α_k +
         ∑ q ∈ B_l, ∑ y ∈ B_i,
          J.pair vp (embSite q) * J.pair (embSite q) (embSite y) *
            J.pairMeasure (fun v => if v = embSite y then 1 else 0) α_k) := by
  have hexp : ∑ C : Finset V, w C *
        ((a_i⁻¹ * (u_i : ℝ) ^ (-(3 : ℤ)) * ∑ y ∈ B_i, if embSite y ∈ C then (1 : ℝ) else 0) *
         (a_l⁻¹ * (u_l : ℝ) ^ (-(3 : ℤ)) * ∑ q ∈ B_l, if embSite q ∈ C then (1 : ℝ) else 0)) =
      a_i⁻¹ * a_l⁻¹ * (u_i : ℝ) ^ (-(3 : ℤ)) * (u_l : ℝ) ^ (-(3 : ℤ)) *
        ∑ y ∈ B_i, ∑ q ∈ B_l,
          ∑ C ∈ Finset.univ.filter (fun C : Finset V => embSite y ∈ C ∧ embSite q ∈ C), w C := by
    have h1 : ∀ C : Finset V, w C *
        ((a_i⁻¹ * (u_i : ℝ) ^ (-(3 : ℤ)) * ∑ y ∈ B_i, if embSite y ∈ C then (1 : ℝ) else 0) *
         (a_l⁻¹ * (u_l : ℝ) ^ (-(3 : ℤ)) * ∑ q ∈ B_l, if embSite q ∈ C then (1 : ℝ) else 0)) =
        (a_i⁻¹ * a_l⁻¹ * (u_i : ℝ) ^ (-(3 : ℤ)) * (u_l : ℝ) ^ (-(3 : ℤ))) *
        ∑ y ∈ B_i, ∑ q ∈ B_l,
          w C * (if embSite y ∈ C ∧ embSite q ∈ C then (1 : ℝ) else 0) := fun C => by
      have hprod : (∑ y ∈ B_i, if embSite y ∈ C then (1 : ℝ) else 0) *
          (∑ q ∈ B_l, if embSite q ∈ C then (1 : ℝ) else 0) =
          ∑ y ∈ B_i, ∑ q ∈ B_l, if embSite y ∈ C ∧ embSite q ∈ C then (1 : ℝ) else 0 := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => by
          by_cases hy : embSite y ∈ C <;> by_cases hq : embSite q ∈ C <;> simp [hy, hq]
      calc w C *
            ((a_i⁻¹ * (u_i : ℝ) ^ (-(3 : ℤ)) * ∑ y ∈ B_i, if embSite y ∈ C then (1 : ℝ) else 0) *
             (a_l⁻¹ * (u_l : ℝ) ^ (-(3 : ℤ)) * ∑ q ∈ B_l, if embSite q ∈ C then (1 : ℝ) else 0))
          = (a_i⁻¹ * a_l⁻¹ * (u_i : ℝ) ^ (-(3 : ℤ)) * (u_l : ℝ) ^ (-(3 : ℤ))) *
            (w C * ((∑ y ∈ B_i, if embSite y ∈ C then (1 : ℝ) else 0) *
                    (∑ q ∈ B_l, if embSite q ∈ C then (1 : ℝ) else 0))) := by ring
        _ = (a_i⁻¹ * a_l⁻¹ * (u_i : ℝ) ^ (-(3 : ℤ)) * (u_l : ℝ) ^ (-(3 : ℤ))) *
            ∑ y ∈ B_i, ∑ q ∈ B_l, w C * (if embSite y ∈ C ∧ embSite q ∈ C then (1 : ℝ) else 0) := by
            rw [hprod, Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun y _ => by rw [Finset.mul_sum]
    simp_rw [h1]
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun C _ => by split_ifs <;> ring
  rw [hexp]
  have hterm_le : ∑ y ∈ B_i, ∑ q ∈ B_l,
        ∑ C ∈ Finset.univ.filter (fun C : Finset V => embSite y ∈ C ∧ embSite q ∈ C), w C ≤
      a_k⁻¹ * (∑ y ∈ B_i, ∑ q ∈ B_l,
          J.pair vp (embSite y) * J.pair (embSite y) (embSite q) *
            J.pairMeasure (fun v => if v = embSite q then 1 else 0) α_k +
        ∑ q ∈ B_l, ∑ y ∈ B_i,
          J.pair vp (embSite q) * J.pair (embSite q) (embSite y) *
            J.pairMeasure (fun v => if v = embSite y then 1 else 0) α_k) := by
    calc ∑ y ∈ B_i, ∑ q ∈ B_l,
          ∑ C ∈ Finset.univ.filter (fun C : Finset V => embSite y ∈ C ∧ embSite q ∈ C), w C
        ≤ ∑ y ∈ B_i, ∑ q ∈ B_l,
            a_k⁻¹ * (J.pair vp (embSite y) * J.pair (embSite y) (embSite q) *
              J.pairMeasure (fun v => if v = embSite q then 1 else 0) α_k +
            J.pair vp (embSite q) * J.pair (embSite q) (embSite y) *
              J.pairMeasure (fun v => if v = embSite y then 1 else 0) α_k) :=
          Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun q _ => hw_two _ _
      _ = a_k⁻¹ * (∑ y ∈ B_i, ∑ q ∈ B_l,
            (J.pair vp (embSite y) * J.pair (embSite y) (embSite q) *
              J.pairMeasure (fun v => if v = embSite q then 1 else 0) α_k +
            J.pair vp (embSite q) * J.pair (embSite q) (embSite y) *
              J.pairMeasure (fun v => if v = embSite y then 1 else 0) α_k)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by rw [Finset.mul_sum]
      _ = _ := by
          congr 1; simp_rw [Finset.sum_add_distrib]
          congr 1; exact Finset.sum_comm
  calc a_i⁻¹ * a_l⁻¹ * (u_i : ℝ) ^ (-(3 : ℤ)) * (u_l : ℝ) ^ (-(3 : ℤ)) *
        ∑ y ∈ B_i, ∑ q ∈ B_l,
          ∑ C ∈ Finset.univ.filter (fun C : Finset V => embSite y ∈ C ∧ embSite q ∈ C), w C
      ≤ a_i⁻¹ * a_l⁻¹ * (u_i : ℝ) ^ (-(3 : ℤ)) * (u_l : ℝ) ^ (-(3 : ℤ)) *
        (a_k⁻¹ * (∑ y ∈ B_i, ∑ q ∈ B_l,
            J.pair vp (embSite y) * J.pair (embSite y) (embSite q) *
              J.pairMeasure (fun v => if v = embSite q then 1 else 0) α_k +
          ∑ q ∈ B_l, ∑ y ∈ B_i,
            J.pair vp (embSite q) * J.pair (embSite q) (embSite y) *
              J.pairMeasure (fun v => if v = embSite y then 1 else 0) α_k)) :=
        mul_le_mul_of_nonneg_left hterm_le (by positivity)
    _ = _ := by ring

/-- Estimate for `passing_cube_lower_row`: reverse-order Cauchy–Schwarz bound on `B_i ⊆ B_l`. -/
private lemma passing_cube_rev_bd_aux {V : Type} [Fintype V] [DecidableEq V]
    (F J : FiniteGraph V) (hJF : J.IsSubgraph F) (vp : V) (embSite : Site → V) (α_k : V → ℝ)
    (B_i B_l : Finset Site) (u_i u_l : ℕ) (a_i a_l a_k A_i A_l A_u c_F C_F C_sq : ℝ)
    (hc_F : 0 < c_F) (hC_F : 0 < C_F) (hC_sq : 0 < C_sq)
    (hAi_pos : 0 < A_i) (hAl_pos : 0 < A_l) (hAu_pos : 0 < A_u)
    (hai_pos : 0 < a_i) (hal_pos : 0 < a_l) (hak_pos : 0 < a_k)
    (ha_i_lo : c_F * A_i ≤ a_i) (ha_l_lo : c_F * A_l ≤ a_l) (ha_k_lo : c_F * A_u ≤ a_k)
    (hcard_i : (B_i.card : ℝ) * (u_i : ℝ) ^ (-(3 : ℤ)) = 1)
    (hsq_p : (u_l : ℝ) ^ (-(3 : ℤ)) * ∑ q ∈ B_l, F.pair vp (embSite q) ^ 2 ≤ C_sq * A_l ^ 2)
    (hsq_y : ∀ y ∈ B_i, (u_l : ℝ) ^ (-(3 : ℤ)) * ∑ q ∈ B_l, F.pair (embSite y) (embSite q) ^ 2 ≤ C_sq * A_l ^ 2)
    (hrow_nn : ∀ y ∈ B_i, 0 ≤ J.pairMeasure (fun v => if v = embSite y then 1 else 0) α_k)
    (hrow_le : ∀ y ∈ B_i, J.pairMeasure (fun v => if v = embSite y then 1 else 0) α_k ≤ C_F * A_u) :
    a_i⁻¹ * a_l⁻¹ * a_k⁻¹ * (u_i : ℝ) ^ (-(3 : ℤ)) * (u_l : ℝ) ^ (-(3 : ℤ)) *
      ∑ q ∈ B_l, ∑ y ∈ B_i,
        J.pair vp (embSite q) * J.pair (embSite q) (embSite y) *
          J.pairMeasure (fun v => if v = embSite y then 1 else 0) α_k ≤
      (C_F / c_F) * (C_sq / c_F ^ 2) * (A_l / A_i) := by
  have hinner_y : ∀ y ∈ B_i,
      (u_l : ℝ) ^ (-(3 : ℤ)) *
        ∑ q ∈ B_l, J.pair vp (embSite q) * J.pair (embSite q) (embSite y) ≤
        C_sq * A_l ^ 2 := by
    intro y hy
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq B_l
      (fun q => F.pair vp (embSite q)) (fun q => F.pair (embSite y) (embSite q))
    have hle_F : ∑ q ∈ B_l, J.pair vp (embSite q) * J.pair (embSite q) (embSite y) ≤
        ∑ q ∈ B_l, F.pair vp (embSite q) * F.pair (embSite y) (embSite q) :=
      Finset.sum_le_sum fun q _ => by
        rw [fg_pair_symm F (embSite y) (embSite q)]
        exact mul_le_mul (fg_pair_mono hJF _ _) (fg_pair_mono hJF _ _)
          (fg_pair_nonneg J _ _) (fg_pair_nonneg F _ _)
    have hsq : ((u_l : ℝ) ^ (-(3 : ℤ)) *
        ∑ q ∈ B_l, F.pair vp (embSite q) * F.pair (embSite y) (embSite q)) ^ 2 ≤
        (C_sq * A_l ^ 2) ^ 2 := by
      calc ((u_l : ℝ) ^ (-(3 : ℤ)) *
            ∑ q ∈ B_l, F.pair vp (embSite q) * F.pair (embSite y) (embSite q)) ^ 2
          = (u_l : ℝ) ^ (-(3 : ℤ)) * (u_l : ℝ) ^ (-(3 : ℤ)) *
              (∑ q ∈ B_l, F.pair vp (embSite q) * F.pair (embSite y) (embSite q)) ^ 2 := by ring
        _ ≤ (u_l : ℝ) ^ (-(3 : ℤ)) * (u_l : ℝ) ^ (-(3 : ℤ)) *
              ((∑ q ∈ B_l, F.pair vp (embSite q) ^ 2) *
               (∑ q ∈ B_l, F.pair (embSite y) (embSite q) ^ 2)) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = ((u_l : ℝ) ^ (-(3 : ℤ)) * ∑ q ∈ B_l, F.pair vp (embSite q) ^ 2) *
            ((u_l : ℝ) ^ (-(3 : ℤ)) * ∑ q ∈ B_l, F.pair (embSite y) (embSite q) ^ 2) := by ring
        _ ≤ (C_sq * A_l ^ 2) * (C_sq * A_l ^ 2) :=
            mul_le_mul hsq_p (hsq_y y hy)
              (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (by positivity)
        _ = (C_sq * A_l ^ 2) ^ 2 := by ring
    have hlin : (u_l : ℝ) ^ (-(3 : ℤ)) *
        ∑ q ∈ B_l, F.pair vp (embSite q) * F.pair (embSite y) (embSite q) ≤ C_sq * A_l ^ 2 := by
      have := Real.le_sqrt_of_sq_le hsq
      rwa [Real.sqrt_sq (by positivity)] at this
    exact (mul_le_mul_of_nonneg_left hle_F (by positivity)).trans hlin
  have hsum_bd : (u_i : ℝ) ^ (-(3 : ℤ)) * (u_l : ℝ) ^ (-(3 : ℤ)) *
      ∑ q ∈ B_l, ∑ y ∈ B_i,
        J.pair vp (embSite q) * J.pair (embSite q) (embSite y) *
          J.pairMeasure (fun v => if v = embSite y then 1 else 0) α_k ≤
      (C_F * A_u) * (C_sq * A_l ^ 2) := by
    rw [Finset.sum_comm]
    calc (u_i : ℝ) ^ (-(3 : ℤ)) * (u_l : ℝ) ^ (-(3 : ℤ)) *
          ∑ y ∈ B_i, ∑ q ∈ B_l,
            J.pair vp (embSite q) * J.pair (embSite q) (embSite y) *
              J.pairMeasure (fun v => if v = embSite y then 1 else 0) α_k
        = (u_i : ℝ) ^ (-(3 : ℤ)) *
          ∑ y ∈ B_i, J.pairMeasure (fun v => if v = embSite y then 1 else 0) α_k *
            ((u_l : ℝ) ^ (-(3 : ℤ)) *
              ∑ q ∈ B_l, J.pair vp (embSite q) * J.pair (embSite q) (embSite y)) := by
          rw [mul_assoc]; congr 1
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => by ring
      _ ≤ (u_i : ℝ) ^ (-(3 : ℤ)) *
          ∑ _y ∈ B_i, (C_F * A_u) * (C_sq * A_l ^ 2) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y hy => ?_) (by positivity)
          have hnn1 : 0 ≤ (u_l : ℝ) ^ (-(3 : ℤ)) *
              ∑ q ∈ B_l, J.pair vp (embSite q) * J.pair (embSite q) (embSite y) :=
            mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
              mul_nonneg (fg_pair_nonneg J _ _) (fg_pair_nonneg J _ _))
          exact mul_le_mul (hrow_le y hy) (hinner_y y hy) hnn1 (by positivity)
      _ = (B_i.card : ℝ) * (u_i : ℝ) ^ (-(3 : ℤ)) * ((C_F * A_u) * (C_sq * A_l ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ = (C_F * A_u) * (C_sq * A_l ^ 2) := by rw [hcard_i, one_mul]
  have hAi_ai : a_i⁻¹ ≤ c_F⁻¹ * A_i⁻¹ := by
    calc a_i⁻¹ ≤ (c_F * A_i)⁻¹ := inv_anti₀ (mul_pos hc_F hAi_pos) ha_i_lo
      _ = c_F⁻¹ * A_i⁻¹ := mul_inv _ _
  have hAl_al : a_l⁻¹ ≤ c_F⁻¹ * A_l⁻¹ := by
    calc a_l⁻¹ ≤ (c_F * A_l)⁻¹ := inv_anti₀ (mul_pos hc_F hAl_pos) ha_l_lo
      _ = c_F⁻¹ * A_l⁻¹ := mul_inv _ _
  have hAu_ak : a_k⁻¹ ≤ c_F⁻¹ * A_u⁻¹ := by
    calc a_k⁻¹ ≤ (c_F * A_u)⁻¹ := inv_anti₀ (mul_pos hc_F hAu_pos) ha_k_lo
      _ = c_F⁻¹ * A_u⁻¹ := mul_inv _ _
  calc a_i⁻¹ * a_l⁻¹ * a_k⁻¹ * (u_i : ℝ) ^ (-(3 : ℤ)) * (u_l : ℝ) ^ (-(3 : ℤ)) *
        ∑ q ∈ B_l, ∑ y ∈ B_i,
          J.pair vp (embSite q) * J.pair (embSite q) (embSite y) *
            J.pairMeasure (fun v => if v = embSite y then 1 else 0) α_k
      = (a_i⁻¹ * a_l⁻¹ * a_k⁻¹) *
        ((u_i : ℝ) ^ (-(3 : ℤ)) * (u_l : ℝ) ^ (-(3 : ℤ)) *
          ∑ q ∈ B_l, ∑ y ∈ B_i,
            J.pair vp (embSite q) * J.pair (embSite q) (embSite y) *
              J.pairMeasure (fun v => if v = embSite y then 1 else 0) α_k) := by ring
    _ ≤ ((c_F⁻¹ * A_i⁻¹) * (c_F⁻¹ * A_l⁻¹) * (c_F⁻¹ * A_u⁻¹)) *
        ((C_F * A_u) * (C_sq * A_l ^ 2)) := by
        have hinv_le : a_i⁻¹ * a_l⁻¹ * a_k⁻¹ ≤
            (c_F⁻¹ * A_i⁻¹) * (c_F⁻¹ * A_l⁻¹) * (c_F⁻¹ * A_u⁻¹) :=
          mul_le_mul (mul_le_mul hAi_ai hAl_al (inv_nonneg.mpr hal_pos.le) (by positivity))
            hAu_ak (inv_nonneg.mpr hak_pos.le) (by positivity)
        have hnn_s : 0 ≤ (u_i : ℝ) ^ (-(3 : ℤ)) * (u_l : ℝ) ^ (-(3 : ℤ)) *
            ∑ q ∈ B_l, ∑ y ∈ B_i,
              J.pair vp (embSite q) * J.pair (embSite q) (embSite y) *
                J.pairMeasure (fun v => if v = embSite y then 1 else 0) α_k :=
          mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun y hy =>
            mul_nonneg (mul_nonneg (fg_pair_nonneg J _ _) (fg_pair_nonneg J _ _)) (hrow_nn y hy))
        exact mul_le_mul hinv_le hsum_bd hnn_s (by positivity)
    _ = (C_F / c_F) * (C_sq / c_F ^ 2) * (A_l / A_i) := by
        field_simp [hc_F.ne', hAl_pos.ne', hAi_pos.ne', hAu_pos.ne']

/-- Estimate for `passing_cube_lower_row`: forward-order algebraic combination in `hmom2_off`. -/
private lemma passing_cube_fwd_bd_aux {V : Type} [Fintype V] [DecidableEq V]
    (J : FiniteGraph V) (vp : V) (embSite : Site → V) (α_k : V → ℝ)
    (B_i B_l : Finset Site) (u_i u_l : ℕ) (a_i a_l a_k r_i ε_k ε_l : ℝ)
    (hai_pos : 0 < a_i) (hal_pos : 0 < a_l) (hak_pos : 0 < a_k)
    (hεk_nn : 0 ≤ ε_k) (hεl_nn : 0 ≤ ε_l)
    (hri_eq : r_i = (u_i : ℝ) ^ (-(3 : ℤ)) * ∑ y ∈ B_i, J.pair vp (embSite y))
    (hri_le : r_i / a_i ≤ 1)
    (hq_bd : ∀ q ∈ B_l, a_k⁻¹ * J.pairMeasure (fun v => if v = embSite q then 1 else 0) α_k ≤ 1 + ε_k)
    (hy_bd : ∀ y ∈ B_i, a_l⁻¹ * ((u_l : ℝ) ^ (-(3 : ℤ)) * ∑ q ∈ B_l, J.pair (embSite y) (embSite q)) ≤ 1 + ε_l) :
    a_i⁻¹ * a_l⁻¹ * a_k⁻¹ * (u_i : ℝ) ^ (-(3 : ℤ)) * (u_l : ℝ) ^ (-(3 : ℤ)) *
      ∑ y ∈ B_i, ∑ q ∈ B_l,
        J.pair vp (embSite y) * J.pair (embSite y) (embSite q) *
          J.pairMeasure (fun v => if v = embSite q then 1 else 0) α_k ≤
      r_i / a_i + (ε_l + ε_k + ε_l * ε_k) := by
  have hcomb : a_i⁻¹ * a_l⁻¹ * a_k⁻¹ * (u_i : ℝ) ^ (-(3 : ℤ)) * (u_l : ℝ) ^ (-(3 : ℤ)) *
        ∑ y ∈ B_i, ∑ q ∈ B_l,
          J.pair vp (embSite y) * J.pair (embSite y) (embSite q) *
            J.pairMeasure (fun v => if v = embSite q then 1 else 0) α_k ≤
      (r_i / a_i) * ((1 + ε_l) * (1 + ε_k)) := by
    calc a_i⁻¹ * a_l⁻¹ * a_k⁻¹ * (u_i : ℝ) ^ (-(3 : ℤ)) * (u_l : ℝ) ^ (-(3 : ℤ)) *
          ∑ y ∈ B_i, ∑ q ∈ B_l,
            J.pair vp (embSite y) * J.pair (embSite y) (embSite q) *
              J.pairMeasure (fun v => if v = embSite q then 1 else 0) α_k
        = a_i⁻¹ * (u_i : ℝ) ^ (-(3 : ℤ)) *
          ∑ y ∈ B_i, J.pair vp (embSite y) *
            (a_l⁻¹ * (u_l : ℝ) ^ (-(3 : ℤ)) *
              ∑ q ∈ B_l, J.pair (embSite y) (embSite q) *
                (a_k⁻¹ * J.pairMeasure (fun v => if v = embSite q then 1 else 0) α_k)) := by
          rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => by ring
      _ ≤ a_i⁻¹ * (u_i : ℝ) ^ (-(3 : ℤ)) *
          ∑ y ∈ B_i, J.pair vp (embSite y) *
            (a_l⁻¹ * (u_l : ℝ) ^ (-(3 : ℤ)) *
              ∑ q ∈ B_l, J.pair (embSite y) (embSite q) * (1 + ε_k)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) (by positivity)
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun q hq =>
              mul_le_mul_of_nonneg_left (hq_bd q hq) (fg_pair_nonneg J _ _))
            (by positivity)) (fg_pair_nonneg J _ _)
      _ = a_i⁻¹ * (u_i : ℝ) ^ (-(3 : ℤ)) *
          ∑ y ∈ B_i, J.pair vp (embSite y) *
            ((a_l⁻¹ * ((u_l : ℝ) ^ (-(3 : ℤ)) *
              ∑ q ∈ B_l, J.pair (embSite y) (embSite q))) * (1 + ε_k)) := by
          congr 1; refine Finset.sum_congr rfl fun y _ => by rw [← Finset.sum_mul]; ring
      _ ≤ a_i⁻¹ * (u_i : ℝ) ^ (-(3 : ℤ)) *
          ∑ y ∈ B_i, J.pair vp (embSite y) * ((1 + ε_l) * (1 + ε_k)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y hy => ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hy_bd y hy) (by positivity)) (fg_pair_nonneg J _ _)
      _ = (r_i / a_i) * ((1 + ε_l) * (1 + ε_k)) := by
          rw [← Finset.sum_mul, hri_eq]; ring
  have hnonneg : 0 ≤ ε_l + ε_k + ε_l * ε_k := by positivity
  have hrew : (r_i / a_i) * ((1 + ε_l) * (1 + ε_k)) =
      r_i / a_i + (r_i / a_i) * (ε_l + ε_k + ε_l * ε_k) := by ring
  nlinarith

set_option maxHeartbeats 1600000 in
/-- **Passing-cube lower row (`LowTemp` Lemma A.6 eq. `(A.13)`):**
In a finite graph `F` with subgraph `J ≤ F`, suppose all nested dyadic cells `B_k` (`0 ≤ k ≤ k_top`,
`u_k = 2^k`) through `p` satisfy two-sided `(J1)` bounds, shift bounds, and pass the loss test
`d_J(B_k) ≤ (u_k / m)^{ν₀} A_{u_k}` (`ν₀ = (pMinus - 1) / 4`). Then for `j = j_top - k ≥ j_0`
large enough (depending ONLY on `pMinus, pPlus, c_A, C_A, c_F, C_F, C_sh`),
`1 / 2 ≤ J.pairMeasure δ_{vp} α_{B_k} / F.pairMeasure δ_{vp} α_{B_k}`! -/
theorem passing_cube_lower_row
    (hVisit : HuangVisitMoments)
    {pMinus pPlus c_A C_A c_F C_F C_sh : ℝ}
    (hpM1 : 1 < pMinus) (hpP1 : pMinus < pPlus) (hpP2 : pPlus < 3 / 2)
    (hc_A : 0 < c_A) (hC_A : 0 < C_A) (hc_F : 0 < c_F) (hC_F : 0 < C_F) (hC_sh : 0 < C_sh)
    (hA_pos : ∀ r, 0 < criticalA r)
    (hA_ratio : ∀ r r' : ℕ, 1 ≤ r → r ≤ r' →
      c_A * ((r' : ℝ) / (r : ℝ)) ^ pMinus ≤ criticalA r / criticalA r' ∧
      criticalA r / criticalA r' ≤ C_A * ((r' : ℝ) / (r : ℝ)) ^ pPlus) :
    let ν₀ : ℝ := (pMinus - 1) / 4
    ∃ j₀ : ℕ, 16 ≤ j₀ ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V]
        (F J : FiniteGraph V) (ι : Site → Option V) (z p : Site) (m k_top : ℕ) (vp : V),
        J.IsSubgraph F → 1 ≤ m → ι p = some vp →
        (∀ k ≤ k_top, 2 ^ k ≤ m) →
        -- Every site in `B_{k_top}` embeds via `ι` and `B_k` satisfies `(J1)`, shift, and passing
        (∀ q ∈ bandCell (dyadicCorner z p (2 ^ k_top)) (2 ^ k_top), (ι q).isSome) →
        (∀ q₁ ∈ bandCell (dyadicCorner z p (2 ^ k_top)) (2 ^ k_top),
         ∀ q₂ ∈ bandCell (dyadicCorner z p (2 ^ k_top)) (2 ^ k_top),
           ι q₁ = ι q₂ → q₁ = q₂) →
        (∀ q₁ ∈ bandCell (dyadicCorner z p (2 ^ k_top)) (2 ^ k_top),
         ∀ q₂ ∈ bandCell (dyadicCorner z p (2 ^ k_top)) (2 ^ k_top),
         ∀ v₁ v₂ : V, ι q₁ = some v₁ → ι q₂ = some v₂ →
           F.pair v₁ v₂ ≤ C_F * criticalA (max 1 (supDist q₁ q₂))) →
        (∀ k ≤ k_top,
          let B_k := bandCell (dyadicCorner z p (2 ^ k)) (2 ^ k)
          let α_k := embeddedUniform ι B_k
          c_F * criticalA (2 ^ k) ≤ F.pairMeasure (fun v => if v = vp then 1 else 0) α_k ∧
          F.pairMeasure (fun v => if v = vp then 1 else 0) α_k ≤ C_F * criticalA (2 ^ k) ∧
          (∀ y ∈ B_k, ∀ vy : V, ι y = some vy →
            F.pairMeasure (fun v => if v = vy then 1 else 0) α_k ≤ C_F * criticalA (2 ^ k)) ∧
          (∀ y ∈ B_k, ∀ y' ∈ B_k, ∀ (v_d : ℕ) (vy vy' : V), supDist y y' ≤ v_d →
            ι y = some vy → ι y' = some vy' →
            |F.pairMeasure (fun v => if v = vy then 1 else 0) α_k -
             F.pairMeasure (fun v => if v = vy' then 1 else 0) α_k| ≤
              C_sh * ((v_d : ℝ) / ((2 ^ k : ℕ) : ℝ) +
                (((2 ^ k : ℕ) : ℝ) / (m : ℝ)) ^ pMinus) * criticalA (2 ^ k)) ∧
          F.pairMeasure α_k α_k - J.pairMeasure α_k α_k ≤
            (((2 ^ k : ℕ) : ℝ) / (m : ℝ)) ^ ν₀ * criticalA (2 ^ k)) →
        ∀ k ≤ k_top, j₀ ≤ Nat.log 2 m - k →
          let B_k := bandCell (dyadicCorner z p (2 ^ k)) (2 ^ k)
          let α_k := embeddedUniform ι B_k
          (1 / 2 : ℝ) * F.pairMeasure (fun v => if v = vp then 1 else 0) α_k ≤
            J.pairMeasure (fun v => if v = vp then 1 else 0) α_k := by
  intro ν₀
  have hν₀_pos : 0 < ν₀ := by dsimp [ν₀]; linarith
  let b₀ : ℝ := ν₀ / 12
  have hb₀_pos : 0 < b₀ := by dsimp [b₀]; positivity
  have hb₀_lt : b₀ < 1 / 4 := by dsimp [b₀, ν₀]; linarith
  -- Squared-row sum constant
  let C_sq : ℝ := C_F ^ 2 * (C_A ^ 2 + 54 * C_A ^ 2 * (2 / (3 - 2 * pPlus)))
  have hCsq_pos : 0 < C_sq := by
    have : 0 < 3 - 2 * pPlus := by linarith
    dsimp [C_sq]; positivity
  -- Constant `C_err` for the one-step variance drop `α_k ≥ α_min - C_err / j`
  let c_dec : ℝ := min (b₀ / 4) (3 * ν₀ / 8)
  have hcdec_pos : 0 < c_dec := lt_min (by positivity) (by positivity)
  let C_1 : ℝ := (C_sh / c_F) * (1 + 2 ^ pMinus) +
    (√C_sq / c_F) * (√C_F / c_F)
  have hC1_pos : 0 < C_1 := by positivity
  let C_2 : ℝ := (C_sh / c_F) * (4 + 2 ^ pMinus) +
    2 * (C_sh / c_F) ^ 2 * (1 + 2 ^ pMinus) ^ 2 +
    (C_F / c_F) * (C_sq / (c_F ^ 2 * c_A))
  have hC2_pos : 0 < C_2 := by positivity
  let C_3 : ℝ := 2 * (C_F / c_F) * (C_sq / c_F ^ 2)
  have hC3_pos : 0 < C_3 := by positivity
  -- Geometric series bound for `2 * C_1 * 2^{-c_dec j} + (C_3 + 4 C_2) / n` with `n ≥ (b₀ / 4) * j`
  let C_exp : ℝ := 2 / (Real.log 2 * c_dec)
  have hCexp_pos : 0 < C_exp := div_pos zero_lt_two (mul_pos (Real.log_pos one_lt_two) hcdec_pos)
  let C_err : ℝ := max 1 ((2 * C_1 + 2 * C_2) * C_exp + (C_3 + 4 * C_2) * (4 / b₀))
  have hCerr_pos : 0 < C_err := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let M : ℝ := max (c_F⁻¹ * (2 / (Real.log 2 * (3 * ν₀ / 4)))) (C_err * (1 + 2 / b₀))
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  let j₀ : ℕ := max 16 (max (⌈2 * M⌉₊ + 1) (⌈8 / b₀⌉₊ + 4))
  refine ⟨j₀, le_max_left _ _, ?_⟩
  intro V _ _ F J ι z p m k_top vp hJF hm1 hιp hk_le_m hemb_some hemb_inj hJ1_pw hcell
  -- Strong induction proving `1 - M / j ≤ α_k` for all `k ≤ k_top` with `j₀ ≤ Nat.log 2 m - k`
  have hind : ∀ k : ℕ, k ≤ k_top → j₀ ≤ Nat.log 2 m - k →
      let B_k := bandCell (dyadicCorner z p (2 ^ k)) (2 ^ k)
      let α_k := embeddedUniform ι B_k
      1 - M / ((Nat.log 2 m - k : ℕ) : ℝ) ≤
        J.pairMeasure (fun v => if v = vp then 1 else 0) α_k /
          F.pairMeasure (fun v => if v = vp then 1 else 0) α_k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    intro hk_top hj_ge
    set j : ℕ := Nat.log 2 m - k
    have hj16 : 16 ≤ j := (le_max_left _ _).trans hj_ge
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_ge : k + j = Nat.log 2 m := by omega
    set u : ℕ := 2 ^ k
    have hu1 : 1 ≤ u := Nat.one_le_pow k 2 (by norm_num)
    have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr hu1
    set B_k := bandCell (dyadicCorner z p u) u
    set α_k := embeddedUniform ι B_k
    set a_k := F.pairMeasure (fun v => if v = vp then 1 else 0) α_k
    set r_k := J.pairMeasure (fun v => if v = vp then 1 else 0) α_k
    have hck := hcell k hk_top
    have ha_lo : c_F * criticalA u ≤ a_k := hck.1
    have ha_hi : a_k ≤ C_F * criticalA u := hck.2.1
    have hAu_pos : 0 < criticalA u := hA_pos u
    have ha_pos : 0 < a_k := lt_of_lt_of_le (mul_pos hc_F hAu_pos) ha_lo
    have hB_sub : B_k ⊆ bandCell (dyadicCorner z p (2 ^ k_top)) (2 ^ k_top) :=
      bandCell_nested hk_top
    have hp_in_Bk : p ∈ B_k := mem_bandCell_dyadicCorner z p hu1
    -- `u / m ≤ 2^{-j}` since `2^(Nat.log 2 m) ≤ m`
    have hu_div_m : (u : ℝ) / (m : ℝ) ≤ (2 : ℝ) ^ (-(j : ℝ)) := by
      have h2log : 2 ^ (k + j) ≤ m := by rw [hlog_ge]; exact Nat.pow_log_le_self 2 (by omega)
      have hcast : (u : ℝ) * (2 : ℝ) ^ (j : ℝ) ≤ (m : ℝ) := by
        have h1 : (2 : ℝ) ^ (j : ℝ) = ((2 ^ j : ℕ) : ℝ) := by rw [Real.rpow_natCast]; norm_cast
        rw [h1]; dsimp [u]; exact_mod_cast (by rwa [← pow_add])
      rw [Real.rpow_neg zero_le_two, div_le_iff₀ (Nat.cast_pos.mpr hm1)]
      have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (j : ℝ) := Real.rpow_pos_of_pos zero_lt_two _
      calc (u : ℝ) = (u : ℝ) * (2 : ℝ) ^ (j : ℝ) * ((2 : ℝ) ^ (j : ℝ))⁻¹ := by
            field_simp [hpos2.ne']
        _ ≤ (m : ℝ) * ((2 : ℝ) ^ (j : ℝ))⁻¹ :=
            mul_le_mul_of_nonneg_right hcast (inv_nonneg.mpr hpos2.le)
        _ = ((2 : ℝ) ^ (j : ℝ))⁻¹ * (m : ℝ) := by ring
    -- Useful helper: `x * exp (-x) ≤ 1` → `2^{-c * j} ≤ (1 / (log 2 * c)) / j`
    have hpow_le_inv : ∀ c : ℝ, 0 < c → (2 : ℝ) ^ (-(c * (j : ℝ))) ≤ (1 / (Real.log 2 * c)) / (j : ℝ) := by
      intro c hc
      have h1 : (2 : ℝ) ^ (-(c * (j : ℝ))) = Real.exp (-(Real.log 2 * c * (j : ℝ))) := by
        rw [Real.rpow_def_of_pos zero_lt_two]; congr 1; ring
      rw [h1]
      set t : ℝ := Real.log 2 * c * (j : ℝ)
      have ht_pos : 0 < t := mul_pos (mul_pos (Real.log_pos one_lt_two) hc) hj_pos
      have hexp : t ≤ Real.exp t := (lt_of_lt_of_le (by linarith) (Real.add_one_le_exp t)).le
      have hinv : Real.exp (-t) ≤ t⁻¹ := by
        rw [Real.exp_neg]
        exact inv_anti₀ ht_pos hexp
      calc Real.exp (-t) ≤ t⁻¹ := hinv
        _ = (1 / (Real.log 2 * c)) / (j : ℝ) := by dsimp [t]; field_simp [hj_pos.ne']
    -- Helper: total site embedding `embSite q := (ι q).getD vp` (matches `ι q` on `B_{k_top}`)
    let embSite (q : Site) : V := (ι q).getD vp
    have hemb_eq : ∀ q ∈ bandCell (dyadicCorner z p (2 ^ k_top)) (2 ^ k_top),
        ι q = some (embSite q) := fun q hq => by
      dsimp [embSite]
      have hs := hemb_some q hq
      cases h : ι q with
      | none => simp [h] at hs
      | some v => simp
    have hemb_p : embSite p = vp := by simp [embSite, hιp]
    -- Helper: express `pairMeasure δ_{vy} α_{k'}` as `(2^{k'})^{-3} ∑_{w ∈ B_{k'}} pair vy (embSite w)`
    have hpm_row : ∀ (G : FiniteGraph V) (vy : V) (k' : ℕ) (hk' : k' ≤ k_top),
        let Bk' := bandCell (dyadicCorner z p (2 ^ k')) (2 ^ k')
        G.pairMeasure (fun v => if v = vy then 1 else 0) (embeddedUniform ι Bk') =
          ((2 ^ k' : ℕ) : ℝ) ^ (-(3 : ℤ)) * ∑ w ∈ Bk', G.pair vy (embSite w) := by
      intro G vy k' hk' Bk'
      unfold FiniteGraph.pairMeasure embeddedUniform embeddedWeight uniformWeight
      rw [Finset.sum_eq_single vy (fun a _ ha => by simp [ha]) (fun h => absurd (Finset.mem_univ vy) h)]
      simp only [↓reduceIte, one_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      have hcard : (Bk'.card : ℝ) = ((2 ^ k' : ℕ) : ℝ) ^ 3 := by
        dsimp [Bk']; rw [card_bandCell]; push_cast; ring
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w hw => ?_
      have hιw : ι w = some (embSite w) := hemb_eq w (bandCell_nested hk' hw)
      rw [Finset.sum_eq_single (embSite w)
        (fun b _ hb => by
          have hne : ι w ≠ some b := fun h => hb (Option.some.inj (h.symm.trans hιw))
          simp [hne])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp only [hιw, hw, ↓reduceIte, hcard, zpow_neg, show ((2 ^ k' : ℕ) : ℝ) ^ (3 : ℤ) = ((2 ^ k' : ℕ) : ℝ) ^ 3 from rfl]
    -- Helper: `G.pairMeasure α_k α_k = u^{-3} ∑_{y ∈ B_k} G.pairMeasure δ_{embSite y} α_k`
    have hpm_diag_avg : ∀ (G : FiniteGraph V),
        G.pairMeasure α_k α_k =
          (u : ℝ) ^ (-(3 : ℤ)) *
            ∑ y ∈ B_k, G.pairMeasure (fun v => if v = embSite y then 1 else 0) α_k := by
      intro G
      have hcard : (B_k.card : ℝ) = (u : ℝ) ^ 3 := by
        dsimp [B_k]; rw [card_bandCell]; push_cast; ring
      calc G.pairMeasure α_k α_k
          = ∑ a : V, α_k a * G.pairMeasure (fun v => if v = a then 1 else 0) α_k := by
              unfold FiniteGraph.pairMeasure
              refine Finset.sum_congr rfl fun a _ => ?_
              symm
              rw [Finset.sum_eq_single a (fun c _ hc => by simp [hc]) (fun h => absurd (Finset.mem_univ a) h)]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ => by simp; ring
        _ = (u : ℝ) ^ (-(3 : ℤ)) *
              ∑ y ∈ B_k, G.pairMeasure (fun v => if v = embSite y then 1 else 0) α_k := by
              dsimp [α_k]; unfold embeddedUniform embeddedWeight uniformWeight
              simp_rw [Finset.sum_mul]
              rw [Finset.sum_comm, Finset.mul_sum]
              refine Finset.sum_congr rfl fun y hy => ?_
              have hιy : ι y = some (embSite y) := hemb_eq y (hB_sub hy)
              rw [Finset.sum_eq_single (embSite y)
                (fun a _ ha => by
                  have hne : ι y ≠ some a := fun h => ha (Option.some.inj (h.symm.trans hιy))
                  simp [hne])
                (fun h => absurd (Finset.mem_univ _) h)]
              simp only [hιy, hy, ↓reduceIte, hcard, zpow_neg, show (u : ℝ) ^ (3 : ℤ) = (u : ℝ) ^ 3 from rfl]
    -- Nonnegativity of pointwise row loss `F.row y - J.row y ≥ 0`
    have hrow_loss_nn : ∀ y ∈ B_k,
        0 ≤ F.pairMeasure (fun v => if v = embSite y then 1 else 0) α_k -
            J.pairMeasure (fun v => if v = embSite y then 1 else 0) α_k := by
      intro y _
      rw [hpm_row F (embSite y) k hk_top, hpm_row J (embSite y) k hk_top]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      exact mul_nonneg (by positivity)
        (Finset.sum_nonneg fun w _ => sub_nonneg.mpr (fg_pair_mono hJF _ _))
    -- **Case 1: Small scale `(u : ℝ) < 2 ^ (b₀ * j)` (direct single-row loss bound)**
    by_cases hsmall : (u : ℝ) < (2 : ℝ) ^ (b₀ * (j : ℝ))
    · have hsingle : a_k - r_k ≤ (u : ℝ) ^ 3 * (F.pairMeasure α_k α_k - J.pairMeasure α_k α_k) := by
        have havg : F.pairMeasure α_k α_k - J.pairMeasure α_k α_k =
            (u : ℝ) ^ (-(3 : ℤ)) *
              ∑ y ∈ B_k, (F.pairMeasure (fun v => if v = embSite y then 1 else 0) α_k -
                          J.pairMeasure (fun v => if v = embSite y then 1 else 0) α_k) := by
          rw [hpm_diag_avg F, hpm_diag_avg J, ← mul_sub, ← Finset.sum_sub_distrib]
        have hle_sum : a_k - r_k ≤
            ∑ y ∈ B_k, (F.pairMeasure (fun v => if v = embSite y then 1 else 0) α_k -
                        J.pairMeasure (fun v => if v = embSite y then 1 else 0) α_k) := by
          have hterm_p : a_k - r_k =
              F.pairMeasure (fun v => if v = embSite p then 1 else 0) α_k -
              J.pairMeasure (fun v => if v = embSite p then 1 else 0) α_k := by
            simp [a_k, r_k, hemb_p]
          rw [hterm_p]
          exact Finset.single_le_sum hrow_loss_nn hp_in_Bk
        rw [havg, ← mul_assoc]
        have hu3 : (u : ℝ) ^ 3 * (u : ℝ) ^ (-(3 : ℤ)) = 1 := by
          rw [zpow_neg, show (u : ℝ) ^ (3 : ℤ) = (u : ℝ) ^ 3 from rfl, mul_inv_cancel₀ (pow_pos hu_pos 3).ne']
        rwa [hu3, one_mul]
      have hloss_bd : F.pairMeasure α_k α_k - J.pairMeasure α_k α_k ≤
          ((u : ℝ) / (m : ℝ)) ^ ν₀ * criticalA u := hck.2.2.2.2
      have hpow_um : ((u : ℝ) / (m : ℝ)) ^ ν₀ ≤ (2 : ℝ) ^ (-(ν₀ * (j : ℝ))) := by
        calc ((u : ℝ) / (m : ℝ)) ^ ν₀
            ≤ ((2 : ℝ) ^ (-(j : ℝ))) ^ ν₀ := Real.rpow_le_rpow (by positivity) hu_div_m hν₀_pos.le
          _ = (2 : ℝ) ^ (-(ν₀ * (j : ℝ))) := by
              rw [← Real.rpow_mul zero_le_two]; congr 1; ring
      have hu3_lt : (u : ℝ) ^ 3 ≤ (2 : ℝ) ^ (3 * b₀ * (j : ℝ)) := by
        have h1 := pow_le_pow_left₀ hu_pos.le hsmall.le 3
        calc (u : ℝ) ^ 3 ≤ ((2 : ℝ) ^ (b₀ * (j : ℝ))) ^ 3 := h1
          _ = (2 : ℝ) ^ (3 * b₀ * (j : ℝ)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; congr 1; push_cast; ring
      have hdiff_le : a_k - r_k ≤ (2 : ℝ) ^ (-(3 * ν₀ / 4 * (j : ℝ))) * criticalA u := by
        calc a_k - r_k
            ≤ (u : ℝ) ^ 3 * (((u : ℝ) / (m : ℝ)) ^ ν₀ * criticalA u) :=
              hsingle.trans (mul_le_mul_of_nonneg_left hloss_bd (by positivity))
          _ ≤ (2 : ℝ) ^ (3 * b₀ * (j : ℝ)) * ((2 : ℝ) ^ (-(ν₀ * (j : ℝ))) * criticalA u) :=
              mul_le_mul hu3_lt (mul_le_mul_of_nonneg_right hpow_um hAu_pos.le) (by positivity) (by positivity)
          _ = ((2 : ℝ) ^ (3 * b₀ * (j : ℝ)) * (2 : ℝ) ^ (-(ν₀ * (j : ℝ)))) * criticalA u := by ring
          _ = (2 : ℝ) ^ (-(3 * ν₀ / 4 * (j : ℝ))) * criticalA u := by
              rw [← Real.rpow_add zero_lt_two]; congr 2; dsimp [b₀]; ring
      have hratio_err : 1 - r_k / a_k ≤ M / (j : ℝ) := by
        have h1 : 1 - r_k / a_k = (a_k - r_k) / a_k := by field_simp [ha_pos.ne']
        rw [h1]
        have h2 : (a_k - r_k) / a_k ≤ c_F⁻¹ * (2 : ℝ) ^ (-(3 * ν₀ / 4 * (j : ℝ))) := by
          rw [div_le_iff₀ ha_pos]
          calc a_k - r_k ≤ (2 : ℝ) ^ (-(3 * ν₀ / 4 * (j : ℝ))) * criticalA u := hdiff_le
            _ = c_F⁻¹ * (2 : ℝ) ^ (-(3 * ν₀ / 4 * (j : ℝ))) * (c_F * criticalA u) := by
                field_simp [hc_F.ne']
            _ ≤ c_F⁻¹ * (2 : ℝ) ^ (-(3 * ν₀ / 4 * (j : ℝ))) * a_k :=
                mul_le_mul_of_nonneg_left ha_lo (by positivity)
        have h3 := hpow_le_inv (3 * ν₀ / 4) (by positivity)
        have hM_ge : c_F⁻¹ * (1 / (Real.log 2 * (3 * ν₀ / 4))) ≤ M := by
          have h12 : (1 : ℝ) / (Real.log 2 * (3 * ν₀ / 4)) ≤ 2 / (Real.log 2 * (3 * ν₀ / 4)) :=
            div_le_div_of_nonneg_right (by norm_num) (mul_pos (Real.log_pos one_lt_two) (by positivity)).le
          exact (mul_le_mul_of_nonneg_left h12 (inv_nonneg.mpr hc_F.le)).trans (le_max_left _ _)
        calc (a_k - r_k) / a_k
            ≤ c_F⁻¹ * ((1 / (Real.log 2 * (3 * ν₀ / 4))) / (j : ℝ)) :=
              h2.trans (mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hc_F.le))
          _ = (c_F⁻¹ * (1 / (Real.log 2 * (3 * ν₀ / 4)))) / (j : ℝ) := by ring
          _ ≤ M / (j : ℝ) := div_le_div_of_nonneg_right hM_ge hj_pos.le
      linarith
    -- **Case 2: Large scale `2 ^ (b₀ * j) ≤ u` (variance reduction over `n ≍ j` scales)**
    push Not at hsmall
    let d_lo : ℕ := ⌊b₀ * (j : ℝ)⌋₊
    let d_hi : ℕ := ⌈b₀ * (j : ℝ) / 2⌉₊
    have hd_lo_le_k : d_lo ≤ k := by
      have h1 : (2 : ℝ) ^ (d_lo : ℝ) ≤ (2 : ℝ) ^ (k : ℝ) := by
        have hfl : (d_lo : ℝ) ≤ b₀ * (j : ℝ) := Nat.floor_le (by positivity)
        have h2k : (2 : ℝ) ^ (k : ℝ) = (u : ℝ) := by dsimp [u]; rw [Real.rpow_natCast]; norm_cast
        rw [h2k]
        exact (Real.rpow_le_rpow_of_exponent_le one_le_two hfl).trans hsmall
      have h2 : (d_lo : ℝ) ≤ (k : ℝ) := by
        by_contra hlt; push Not at hlt
        exact not_lt_of_ge h1 (Real.rpow_lt_rpow_of_exponent_lt one_lt_two hlt)
      exact_mod_cast h2
    have hbj_ge8 : 8 ≤ b₀ * (j : ℝ) := by
      have h1 : (⌈8 / b₀⌉₊ + 4 : ℕ) ≤ j :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans hj_ge
      have h2 : 8 / b₀ ≤ (⌈8 / b₀⌉₊ : ℝ) := Nat.le_ceil _
      have h3 : (⌈8 / b₀⌉₊ : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : ⌈8 / b₀⌉₊ ≤ j)
      have h4 : 8 / b₀ ≤ (j : ℝ) := h2.trans h3
      have h5 := (div_le_iff₀ hb₀_pos).mp h4
      linarith
    have hd_hi_lt_lo : d_hi + 1 ≤ d_lo := by
      have h1 : (d_hi : ℝ) < b₀ * (j : ℝ) / 2 + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : b₀ * (j : ℝ) - 1 < (d_lo : ℝ) := Nat.sub_one_lt_floor _
      have h3 : (d_hi : ℝ) + 1 < (d_lo : ℝ) := by linarith
      exact_mod_cast h3.le
    let S_idx : Finset ℕ := Finset.Icc (k - d_lo) (k - d_hi)
    let n : ℕ := S_idx.card
    have hn_eq : n = d_lo - d_hi + 1 := by
      dsimp [n, S_idx]
      rw [Nat.card_Icc]
      omega
    have hn_ge_bj4 : (b₀ / 4) * (j : ℝ) ≤ (n : ℝ) := by
      have h1 : (d_hi : ℝ) < b₀ * (j : ℝ) / 2 + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : b₀ * (j : ℝ) - 1 < (d_lo : ℝ) := Nat.sub_one_lt_floor _
      have h3 : (n : ℝ) = (d_lo : ℝ) - (d_hi : ℝ) + 1 := by
        rw [hn_eq, Nat.cast_add, Nat.cast_sub (by omega : d_hi ≤ d_lo)]; simp
      linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hn_ge_bj4
    -- Every `i ∈ S_idx` satisfies `i < k`, `i ≤ k_top`, and `j_i ≥ (1 + b₀ / 2) * j ≥ j₀`
    let α_min : ℝ := 1 - M / ((1 + b₀ / 2) * (j : ℝ))
    have hidx_props : ∀ i ∈ S_idx,
        i < k ∧ i ≤ k_top ∧ j₀ ≤ Nat.log 2 m - i ∧
        (b₀ / 2) * (j : ℝ) ≤ ((k - i : ℕ) : ℝ) ∧ ((k - i : ℕ) : ℝ) ≤ b₀ * (j : ℝ) ∧
        α_min ≤ J.pairMeasure (fun v => if v = vp then 1 else 0)
            (embeddedUniform ι (bandCell (dyadicCorner z p (2 ^ i)) (2 ^ i))) /
          F.pairMeasure (fun v => if v = vp then 1 else 0)
            (embeddedUniform ι (bandCell (dyadicCorner z p (2 ^ i)) (2 ^ i))) := by
      intro i hi
      rw [Finset.mem_Icc] at hi
      have hd_hi_pos : 1 ≤ d_hi := Nat.one_le_iff_ne_zero.mpr (by
        intro h0; have := Nat.le_ceil (b₀ * (j : ℝ) / 2); rw [show ⌈b₀ * (j : ℝ) / 2⌉₊ = 0 from h0] at this; linarith)
      have hik : i < k := by omega
      have hik_top : i ≤ k_top := by omega
      have hki_lo : (b₀ / 2) * (j : ℝ) ≤ ((k - i : ℕ) : ℝ) := by
        have h1 : d_hi ≤ k - i := by omega
        have h2 : b₀ * (j : ℝ) / 2 ≤ (d_hi : ℝ) := Nat.le_ceil _
        have h3 : (d_hi : ℝ) ≤ ((k - i : ℕ) : ℝ) := by exact_mod_cast h1
        linarith
      have hki_hi : ((k - i : ℕ) : ℝ) ≤ b₀ * (j : ℝ) := by
        have h1 : k - i ≤ d_lo := by omega
        have h2 : (d_lo : ℝ) ≤ b₀ * (j : ℝ) := Nat.floor_le (by positivity)
        have h3 : ((k - i : ℕ) : ℝ) ≤ (d_lo : ℝ) := by exact_mod_cast h1
        exact h3.trans h2
      have hji_ge : j₀ ≤ Nat.log 2 m - i := by omega
      have hji_real : (1 + b₀ / 2) * (j : ℝ) ≤ ((Nat.log 2 m - i : ℕ) : ℝ) := by
        have heq : Nat.log 2 m - i = j + (k - i) := by omega
        rw [heq, Nat.cast_add]; linarith
      have hih := ih i hik hik_top hji_ge
      have hM_le : M / ((Nat.log 2 m - i : ℕ) : ℝ) ≤ M / ((1 + b₀ / 2) * (j : ℝ)) :=
        div_le_div_of_nonneg_left hM_pos.le (by positivity) hji_real
      refine ⟨hik, hik_top, hji_ge, hki_lo, hki_hi, by linarith⟩
    -- Build the measure `w(C) = a_k⁻¹ * u^{-3} * ∑_{q ∈ B_k} μ_{vp, embSite q}(C)` from `hVisit`
    choose μ_vis hμ_nn hμ_tot hμ_one hμ_two using fun q : V => hVisit J vp q
    let w (C : Finset V) : ℝ := a_k⁻¹ * (u : ℝ) ^ (-(3 : ℤ)) * ∑ q ∈ B_k, μ_vis (embSite q) C
    have hw_nn : ∀ C, 0 ≤ w C := fun C =>
      mul_nonneg (by positivity) (Finset.sum_nonneg fun q _ => hμ_nn _ C)
    have hw_tot : ∑ C : Finset V, w C = r_k / a_k := by
      dsimp [w]
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hsum : ∑ q ∈ B_k, ∑ C : Finset V, μ_vis (embSite q) C =
          ∑ q ∈ B_k, J.pair vp (embSite q) := Finset.sum_congr rfl fun q _ => hμ_tot _
      rw [hsum, show r_k = (u : ℝ) ^ (-(3 : ℤ)) * ∑ q ∈ B_k, J.pair vp (embSite q) from
        hpm_row J vp k hk_top]
      ring
    -- Helper: `∑_{C ∋ z₀} w C = a_k⁻¹ * J.pair vp z₀ * J.pairMeasure δ_{z₀} α_k`
    have hw_one : ∀ z₀ : V,
        ∑ C ∈ Finset.univ.filter (fun C : Finset V => z₀ ∈ C), w C =
          a_k⁻¹ * J.pair vp z₀ * J.pairMeasure (fun v => if v = z₀ then 1 else 0) α_k := by
      intro z₀
      dsimp [w]
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hsum : ∑ q ∈ B_k, ∑ C ∈ Finset.univ.filter (fun C : Finset V => z₀ ∈ C),
          μ_vis (embSite q) C = ∑ q ∈ B_k, J.pair vp z₀ * J.pair z₀ (embSite q) :=
        Finset.sum_congr rfl fun q _ => hμ_one _ z₀
      rw [hsum, ← Finset.mul_sum, hpm_row J z₀ k hk_top]
      ring
    -- Helper: `∑_{C ∋ z₀, z₁} w C ≤ a_k⁻¹ * (J.pair vp z₀ * J.pair z₀ z₁ * J.row z₁ + swap)`
    have hw_two : ∀ z₀ z₁ : V,
        ∑ C ∈ Finset.univ.filter (fun C : Finset V => z₀ ∈ C ∧ z₁ ∈ C), w C ≤
          a_k⁻¹ * (J.pair vp z₀ * J.pair z₀ z₁ *
              J.pairMeasure (fun v => if v = z₁ then 1 else 0) α_k +
            J.pair vp z₁ * J.pair z₁ z₀ *
              J.pairMeasure (fun v => if v = z₀ then 1 else 0) α_k) := by
      intro z₀ z₁
      dsimp [w]
      rw [← Finset.mul_sum, Finset.sum_comm]
      calc a_k⁻¹ * (u : ℝ) ^ (-(3 : ℤ)) *
            ∑ q ∈ B_k, ∑ C ∈ Finset.univ.filter (fun C : Finset V => z₀ ∈ C ∧ z₁ ∈ C),
              μ_vis (embSite q) C
          ≤ a_k⁻¹ * (u : ℝ) ^ (-(3 : ℤ)) *
            ∑ q ∈ B_k, (J.pair vp z₀ * J.pair z₀ z₁ * J.pair z₁ (embSite q) +
              J.pair vp z₁ * J.pair z₁ z₀ * J.pair z₀ (embSite q)) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun q _ => hμ_two _ z₀ z₁) (by positivity)
        _ = a_k⁻¹ * (J.pair vp z₀ * J.pair z₀ z₁ *
              ((u : ℝ) ^ (-(3 : ℤ)) * ∑ q ∈ B_k, J.pair z₁ (embSite q)) +
            J.pair vp z₁ * J.pair z₁ z₀ *
              ((u : ℝ) ^ (-(3 : ℤ)) * ∑ q ∈ B_k, J.pair z₀ (embSite q))) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
        _ = _ := by rw [← hpm_row J z₁ k hk_top, ← hpm_row J z₀ k hk_top]
    -- Define `a_i`, `α_i`, `Z_i(C)` for `i ∈ S_idx`
    let B_sc (i : ℕ) : Finset Site := bandCell (dyadicCorner z p (2 ^ i)) (2 ^ i)
    let α_sc (i : ℕ) : V → ℝ := embeddedUniform ι (B_sc i)
    let a_sc (i : ℕ) : ℝ := F.pairMeasure (fun v => if v = vp then 1 else 0) (α_sc i)
    let r_sc (i : ℕ) : ℝ := J.pairMeasure (fun v => if v = vp then 1 else 0) (α_sc i)
    let Z_sc (i : ℕ) (C : Finset V) : ℝ :=
      (a_sc i)⁻¹ * ((2 ^ i : ℕ) : ℝ) ^ (-(3 : ℤ)) *
        ∑ y ∈ B_sc i, if embSite y ∈ C then (1 : ℝ) else 0
    have ha_sc_pos : ∀ i ∈ S_idx, 0 < a_sc i := fun i hi =>
      lt_of_lt_of_le (mul_pos hc_F (hA_pos (2 ^ i))) (hcell i (hidx_props i hi).2.1).1
    -- Helper: squared-row bound on `B_sc i` for any `x₀ ∈ B_sc i`
    have hsq_row_Bi : ∀ i ∈ S_idx, ∀ x₀ ∈ B_sc i,
        ((2 ^ i : ℕ) : ℝ) ^ (-(3 : ℤ)) * ∑ y ∈ B_sc i, F.pair (embSite x₀) (embSite y) ^ 2 ≤
          C_sq * criticalA (2 ^ i) ^ 2 := by
      intro i hi x₀ hx₀
      have hik_top := (hidx_props i hi).2.1
      exact bandCell_sq_row_sum_le hpM1 hpP1 hpP2 hc_A hC_A hC_F.le hA_pos hA_ratio
        (dyadicCorner z p (2 ^ i)) x₀ (2 ^ i) (Nat.one_le_pow i 2 (by norm_num)) hx₀
        (fun y => F.pair (embSite x₀) (embSite y))
        (fun y _ => fg_pair_nonneg F _ _)
        (fun y hy => hJ1_pw x₀ (bandCell_nested hik_top hx₀) y (bandCell_nested hik_top hy)
          _ _ (hemb_eq x₀ (bandCell_nested hik_top hx₀)) (hemb_eq y (bandCell_nested hik_top hy)))
    -- **Moment 1: `∑_C w C * Z_sc i C ≥ r_sc i / a_sc i - C_1 * 2^{-c_dec * j}`**
    have hmom1 : ∀ i ∈ S_idx,
        r_sc i / a_sc i - C_1 * (2 : ℝ) ^ (-(c_dec * (j : ℝ))) ≤
          ∑ C : Finset V, w C * Z_sc i C := by
      intro i hi
      obtain ⟨hik, hik_top, _, hki_lo, hki_hi, _⟩ := hidx_props i hi
      have hai_pos : 0 < a_sc i := ha_sc_pos i hi
      have hci := hcell i hik_top
      have hBi_sub_Bk : B_sc i ⊆ B_k := bandCell_nested hik.le
      have hp_in_Bi : p ∈ B_sc i := mem_bandCell_dyadicCorner z p (Nat.one_le_pow i 2 (by norm_num))
      -- Exact 1-visit expansion
      have hexp1 : ∑ C : Finset V, w C * Z_sc i C =
          (a_sc i)⁻¹ * ((2 ^ i : ℕ) : ℝ) ^ (-(3 : ℤ)) *
            ∑ y ∈ B_sc i, J.pair vp (embSite y) *
              (a_k⁻¹ * J.pairMeasure (fun v => if v = embSite y then 1 else 0) α_k) := by
        dsimp [Z_sc]
        have h1 : ∀ C : Finset V, w C * ((a_sc i)⁻¹ * ((2 ^ i : ℕ) : ℝ) ^ (-(3 : ℤ)) *
            ∑ y ∈ B_sc i, if embSite y ∈ C then (1 : ℝ) else 0) =
            ((a_sc i)⁻¹ * ((2 ^ i : ℕ) : ℝ) ^ (-(3 : ℤ))) *
            ∑ y ∈ B_sc i, w C * (if embSite y ∈ C then (1 : ℝ) else 0) := fun C => by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by ring
        rw [Finset.sum_congr rfl fun C _ => h1 C, ← Finset.mul_sum, Finset.sum_comm]
        congr 1; refine Finset.sum_congr rfl fun y _ => ?_
        have hfilt : ∑ C : Finset V, w C * (if embSite y ∈ C then (1 : ℝ) else 0) =
            ∑ C ∈ Finset.univ.filter (fun C : Finset V => embSite y ∈ C), w C := by
          rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun C _ => by split_ifs <;> ring
        rw [hfilt, hw_one (embSite y)]; ring
      rw [hexp1]
      -- Split `J.row y / a_k = 1 + (F.row y - a_k) / a_k - (F.row y - J.row y) / a_k`
      have hsplit : (a_sc i)⁻¹ * ((2 ^ i : ℕ) : ℝ) ^ (-(3 : ℤ)) *
            ∑ y ∈ B_sc i, J.pair vp (embSite y) *
              (a_k⁻¹ * J.pairMeasure (fun v => if v = embSite y then 1 else 0) α_k) =
          r_sc i / a_sc i +
          (a_sc i)⁻¹ * ((2 ^ i : ℕ) : ℝ) ^ (-(3 : ℤ)) *
            ∑ y ∈ B_sc i, J.pair vp (embSite y) *
              (a_k⁻¹ * (F.pairMeasure (fun v => if v = embSite y then 1 else 0) α_k - a_k)) -
          (a_sc i)⁻¹ * ((2 ^ i : ℕ) : ℝ) ^ (-(3 : ℤ)) *
            ∑ y ∈ B_sc i, J.pair vp (embSite y) *
              (a_k⁻¹ * (F.pairMeasure (fun v => if v = embSite y then 1 else 0) α_k -
                        J.pairMeasure (fun v => if v = embSite y then 1 else 0) α_k)) := by
        have hmain : r_sc i / a_sc i =
            (a_sc i)⁻¹ * ((2 ^ i : ℕ) : ℝ) ^ (-(3 : ℤ)) * ∑ y ∈ B_sc i, J.pair vp (embSite y) := by
          dsimp [r_sc]; rw [hpm_row J vp i hik_top]; ring
        rw [hmain]
        have hrew : ∀ y ∈ B_sc i,
            J.pair vp (embSite y) * (a_k⁻¹ * J.pairMeasure (fun v => if v = embSite y then 1 else 0) α_k) =
            J.pair vp (embSite y) +
            J.pair vp (embSite y) * (a_k⁻¹ * (F.pairMeasure (fun v => if v = embSite y then 1 else 0) α_k - a_k)) -
            J.pair vp (embSite y) * (a_k⁻¹ * (F.pairMeasure (fun v => if v = embSite y then 1 else 0) α_k -
              J.pairMeasure (fun v => if v = embSite y then 1 else 0) α_k)) := fun y _ => by
          field_simp [ha_pos.ne']; ring
        rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        ring
      rw [hsplit]
      -- Bound shift term `|T_sh| ≤ (C_sh / c_F) * (1 + 2^pMinus) * 2^{-c_dec * j}`
      have hTsh : |(a_sc i)⁻¹ * ((2 ^ i : ℕ) : ℝ) ^ (-(3 : ℤ)) *
            ∑ y ∈ B_sc i, J.pair vp (embSite y) *
              (a_k⁻¹ * (F.pairMeasure (fun v => if v = embSite y then 1 else 0) α_k - a_k))| ≤
          (C_sh / c_F) * (1 + (2 : ℝ) ^ pMinus) * (2 : ℝ) ^ (-(c_dec * (j : ℝ))) := by
        have hpw_sh : ∀ y ∈ B_sc i,
            |F.pairMeasure (fun v => if v = embSite y then 1 else 0) α_k - a_k| ≤
              C_sh * ((2 : ℝ) ^ (-(b₀ / 2 * (j : ℝ))) + (2 : ℝ) ^ (-(pMinus * (j : ℝ)))) * criticalA u := by
          intro y hy
          have hdist : supDist y p ≤ 2 ^ i := (bandCell_supDist_lt hy hp_in_Bi).le
          have hsh := hck.2.2.2.1 y (hBi_sub_Bk hy) p hp_in_Bk (2 ^ i) (embSite y) vp
            hdist (hemb_eq y (bandCell_nested hik_top hy)) hιp
          have hrat_iu : ((2 ^ i : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ) ≤ (2 : ℝ) ^ (-(b₀ / 2 * (j : ℝ))) := by
            have heq : ((2 ^ i : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ (-((k - i : ℕ) : ℝ)) := by
              rw [Real.rpow_neg zero_le_two, Real.rpow_natCast]
              have hk_eq : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by rw [← pow_add, Nat.add_sub_of_le hik.le]
              rw [hk_eq, Nat.cast_mul]; push_cast; field_simp
            rw [heq]
            exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
          have hum_p : (((2 ^ k : ℕ) : ℝ) / (m : ℝ)) ^ pMinus ≤ (2 : ℝ) ^ (-(pMinus * (j : ℝ))) := by
            calc (((2 ^ k : ℕ) : ℝ) / (m : ℝ)) ^ pMinus
                ≤ ((2 : ℝ) ^ (-(j : ℝ))) ^ pMinus := Real.rpow_le_rpow (by positivity) hu_div_m (by linarith)
              _ = (2 : ℝ) ^ (-(pMinus * (j : ℝ))) := by rw [← Real.rpow_mul zero_le_two]; congr 1; ring
          exact hsh.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (add_le_add hrat_iu hum_p) hC_sh.le) hAu_pos.le)
        have hdec_le : (2 : ℝ) ^ (-(b₀ / 2 * (j : ℝ))) + (2 : ℝ) ^ (-(pMinus * (j : ℝ))) ≤
            (1 + (2 : ℝ) ^ pMinus) * (2 : ℝ) ^ (-(c_dec * (j : ℝ))) := by
          have h1 : (2 : ℝ) ^ (-(b₀ / 2 * (j : ℝ))) ≤ (2 : ℝ) ^ (-(c_dec * (j : ℝ))) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two
              (neg_le_neg (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (by linarith : b₀ / 4 ≤ b₀ / 2)) hj_pos.le))
          have h2 : (2 : ℝ) ^ (-(pMinus * (j : ℝ))) ≤ (2 : ℝ) ^ (-(c_dec * (j : ℝ))) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two
              (neg_le_neg (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (by dsimp [b₀, ν₀]; linarith)) hj_pos.le))
          have h2p_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ pMinus := Real.one_le_rpow one_le_two (by linarith)
          have h2j_nn : 0 ≤ (2 : ℝ) ^ (-(c_dec * (j : ℝ))) := by positivity
          have h3 : (2 : ℝ) ^ (-(c_dec * (j : ℝ))) ≤ (2 : ℝ) ^ pMinus * (2 : ℝ) ^ (-(c_dec * (j : ℝ))) := by
            simpa using mul_le_mul_of_nonneg_right h2p_ge1 h2j_nn
          linarith
        have hri_le : r_sc i / a_sc i ≤ 1 := by
          rw [div_le_one hai_pos]
          dsimp [r_sc, a_sc]
          rw [hpm_row J vp i hik_top, hpm_row F vp i hik_top]
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => fg_pair_mono hJF _ _) (by positivity)
        calc |(a_sc i)⁻¹ * ((2 ^ i : ℕ) : ℝ) ^ (-(3 : ℤ)) *
              ∑ y ∈ B_sc i, J.pair vp (embSite y) *
                (a_k⁻¹ * (F.pairMeasure (fun v => if v = embSite y then 1 else 0) α_k - a_k))|
            = (a_sc i)⁻¹ * ((2 ^ i : ℕ) : ℝ) ^ (-(3 : ℤ)) *
              |∑ y ∈ B_sc i, J.pair vp (embSite y) *
                (a_k⁻¹ * (F.pairMeasure (fun v => if v = embSite y then 1 else 0) α_k - a_k))| := by
                rw [abs_mul, abs_of_nonneg (by positivity)]
          _ ≤ (a_sc i)⁻¹ * ((2 ^ i : ℕ) : ℝ) ^ (-(3 : ℤ)) *
              ∑ y ∈ B_sc i, J.pair vp (embSite y) *
                (a_k⁻¹ * |F.pairMeasure (fun v => if v = embSite y then 1 else 0) α_k - a_k|) := by
                refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (by positivity)
                refine Finset.sum_le_sum fun y _ => ?_
                rw [abs_mul, abs_of_nonneg (fg_pair_nonneg J _ _), abs_mul, abs_of_nonneg (inv_nonneg.mpr ha_pos.le)]
          _ ≤ (a_sc i)⁻¹ * ((2 ^ i : ℕ) : ℝ) ^ (-(3 : ℤ)) *
              ∑ y ∈ B_sc i, J.pair vp (embSite y) *
                (a_k⁻¹ * (C_sh * ((1 + (2 : ℝ) ^ pMinus) * (2 : ℝ) ^ (-(c_dec * (j : ℝ)))) * criticalA u)) := by
                refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y hy => ?_) (by positivity)
                refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr ha_pos.le)) (fg_pair_nonneg J _ _)
                exact (hpw_sh y hy).trans (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hdec_le hC_sh.le) hAu_pos.le)
          _ = (r_sc i / a_sc i) * (criticalA u / a_k) *
                (C_sh * (1 + (2 : ℝ) ^ pMinus) * (2 : ℝ) ^ (-(c_dec * (j : ℝ)))) := by
                rw [← Finset.sum_mul, show r_sc i = ((2 ^ i : ℕ) : ℝ) ^ (-(3 : ℤ)) * ∑ y ∈ B_sc i, J.pair vp (embSite y) from
                  hpm_row J vp i hik_top]; ring
          _ ≤ 1 * c_F⁻¹ * (C_sh * (1 + (2 : ℝ) ^ pMinus) * (2 : ℝ) ^ (-(c_dec * (j : ℝ)))) := by
                have hAu_ak : criticalA u / a_k ≤ c_F⁻¹ := by
                  rw [div_le_iff₀ ha_pos, inv_mul_eq_div, le_div_iff₀ hc_F]; linarith
                have hri_nn : 0 ≤ r_sc i / a_sc i := div_nonneg (by
                  dsimp [r_sc]; rw [hpm_row J vp i hik_top]
                  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => fg_pair_nonneg J _ _)) hai_pos.le
                have hprod : (r_sc i / a_sc i) * (criticalA u / a_k) ≤ 1 * c_F⁻¹ :=
                  mul_le_mul hri_le hAu_ak (div_nonneg hAu_pos.le ha_pos.le) zero_le_one
                exact mul_le_mul_of_nonneg_right hprod (by positivity)
          _ = (C_sh / c_F) * (1 + (2 : ℝ) ^ pMinus) * (2 : ℝ) ^ (-(c_dec * (j : ℝ))) := by ring
      -- Bound loss term `T_loss ≤ (√C_sq / c_F) * (√C_F / c_F) * 2^{-c_dec * j}` by Cauchy–Schwarz
      have hTloss : (a_sc i)⁻¹ * ((2 ^ i : ℕ) : ℝ) ^ (-(3 : ℤ)) *
            ∑ y ∈ B_sc i, J.pair vp (embSite y) *
              (a_k⁻¹ * (F.pairMeasure (fun v => if v = embSite y then 1 else 0) α_k -
                        J.pairMeasure (fun v => if v = embSite y then 1 else 0) α_k)) ≤
          (√C_sq / c_F) * (√C_F / c_F) * (2 : ℝ) ^ (-(c_dec * (j : ℝ))) := by
        let L (y : Site) : ℝ :=
          F.pairMeasure (fun v => if v = embSite y then 1 else 0) α_k -
          J.pairMeasure (fun v => if v = embSite y then 1 else 0) α_k
        have hL_nn : ∀ y ∈ B_sc i, 0 ≤ L y := fun y hy => hrow_loss_nn y (hBi_sub_Bk hy)
        have hL_pw : ∀ y ∈ B_sc i, L y ≤ C_F * criticalA u := fun y hy => by
          have hJnn : 0 ≤ J.pairMeasure (fun v => if v = embSite y then 1 else 0) α_k := by
            rw [hpm_row J (embSite y) k hk_top]
            exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => fg_pair_nonneg J _ _)
          have hFhi := hck.2.2.1 y (hBi_sub_Bk hy) (embSite y) (hemb_eq y (bandCell_nested hik_top hy))
          dsimp [L]; linarith
        have hL_avg : ((2 ^ i : ℕ) : ℝ) ^ (-(3 : ℤ)) * ∑ y ∈ B_sc i, L y ≤
            (2 : ℝ) ^ (-(3 * ν₀ / 4 * (j : ℝ))) * criticalA u := by
          have hsub_sum : ∑ y ∈ B_sc i, L y ≤ ∑ y ∈ B_k, L y :=
            Finset.sum_le_sum_of_subset_of_nonneg hBi_sub_Bk (fun y hy _ => hrow_loss_nn y hy)
          have havg_k : (u : ℝ) ^ (-(3 : ℤ)) * ∑ y ∈ B_k, L y ≤
              (2 : ℝ) ^ (-(ν₀ * (j : ℝ))) * criticalA u := by
            have h1 : (u : ℝ) ^ (-(3 : ℤ)) * ∑ y ∈ B_k, L y =
                F.pairMeasure α_k α_k - J.pairMeasure α_k α_k := by
              rw [hpm_diag_avg F, hpm_diag_avg J, ← mul_sub, ← Finset.sum_sub_distrib]
            rw [h1]
            exact hck.2.2.2.2.trans (mul_le_mul_of_nonneg_right
              ((Real.rpow_le_rpow (by positivity) hu_div_m hν₀_pos.le).trans
                (le_of_eq (by rw [← Real.rpow_mul zero_le_two]; congr 1; ring))) hAu_pos.le)
          have hrat_cube : ((2 ^ i : ℕ) : ℝ) ^ (-(3 : ℤ)) * (u : ℝ) ^ 3 ≤ (2 : ℝ) ^ (3 * b₀ * (j : ℝ)) := by
            have hk_eq : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by rw [← pow_add, Nat.add_sub_of_le hik.le]
            have h1 : ((2 ^ i : ℕ) : ℝ) ^ (-(3 : ℤ)) * (u : ℝ) ^ 3 = (2 : ℝ) ^ (3 * ((k - i : ℕ) : ℝ)) := by
              dsimp [u]; rw [hk_eq, Nat.cast_mul, mul_pow, zpow_neg,
                show ((2 ^ i : ℕ) : ℝ) ^ (3 : ℤ) = ((2 ^ i : ℕ) : ℝ) ^ 3 from rfl]
              have hne : ((2 ^ i : ℕ) : ℝ) ^ 3 ≠ 0 := by positivity
              rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
              push_cast
              rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
              congr 1; push_cast; ring
            rw [h1]
            exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
          calc ((2 ^ i : ℕ) : ℝ) ^ (-(3 : ℤ)) * ∑ y ∈ B_sc i, L y
              ≤ ((2 ^ i : ℕ) : ℝ) ^ (-(3 : ℤ)) * ∑ y ∈ B_k, L y :=
                mul_le_mul_of_nonneg_left hsub_sum (by positivity)
            _ = (((2 ^ i : ℕ) : ℝ) ^ (-(3 : ℤ)) * (u : ℝ) ^ 3) * ((u : ℝ) ^ (-(3 : ℤ)) * ∑ y ∈ B_k, L y) := by
                have hu3 : (u : ℝ) ^ 3 * (u : ℝ) ^ (-(3 : ℤ)) = 1 := by
                  rw [zpow_neg, show (u : ℝ) ^ (3 : ℤ) = (u : ℝ) ^ 3 from rfl,
                    mul_inv_cancel₀ (pow_pos hu_pos 3).ne']
                calc _ = ((2 ^ i : ℕ) : ℝ) ^ (-(3 : ℤ)) * (((u : ℝ) ^ 3 * (u : ℝ) ^ (-(3 : ℤ))) * ∑ y ∈ B_k, L y) := by
                      rw [hu3, one_mul]
                  _ = _ := by ring
            _ ≤ (2 : ℝ) ^ (3 * b₀ * (j : ℝ)) * ((2 : ℝ) ^ (-(ν₀ * (j : ℝ))) * criticalA u) :=
                mul_le_mul hrat_cube havg_k (mul_nonneg (by positivity) (Finset.sum_nonneg hrow_loss_nn)) (by positivity)
            _ = (2 : ℝ) ^ (-(3 * ν₀ / 4 * (j : ℝ))) * criticalA u := by
                rw [← mul_assoc, ← Real.rpow_add zero_lt_two]; congr 2; dsimp [b₀]; ring
        -- Cauchy–Schwarz on `∑_{y ∈ B_sc i} J.pair vp (embSite y) * L y`
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (B_sc i)
          (fun y => F.pair vp (embSite y)) (fun y => L y)
        have hsum_le : ∑ y ∈ B_sc i, J.pair vp (embSite y) * L y ≤
            ∑ y ∈ B_sc i, F.pair vp (embSite y) * L y :=
          Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_right (fg_pair_mono hJF _ _) (hL_nn y hy)
        have hsq1 : ((2 ^ i : ℕ) : ℝ) ^ (-(3 : ℤ)) * ∑ y ∈ B_sc i, F.pair vp (embSite y) ^ 2 ≤
            C_sq * criticalA (2 ^ i) ^ 2 := by
          simpa only [hemb_p] using hsq_row_Bi i hi p hp_in_Bi
        have hsq2 : ((2 ^ i : ℕ) : ℝ) ^ (-(3 : ℤ)) * ∑ y ∈ B_sc i, L y ^ 2 ≤
            (C_F * criticalA u) * ((2 : ℝ) ^ (-(3 * ν₀ / 4 * (j : ℝ))) * criticalA u) := by
          calc ((2 ^ i : ℕ) : ℝ) ^ (-(3 : ℤ)) * ∑ y ∈ B_sc i, L y ^ 2
              ≤ ((2 ^ i : ℕ) : ℝ) ^ (-(3 : ℤ)) * ∑ y ∈ B_sc i, (C_F * criticalA u) * L y :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y hy => by
                  rw [sq]; exact mul_le_mul_of_nonneg_right (hL_pw y hy) (hL_nn y hy)) (by positivity)
            _ = (C_F * criticalA u) * (((2 ^ i : ℕ) : ℝ) ^ (-(3 : ℤ)) * ∑ y ∈ B_sc i, L y) := by
                rw [← Finset.mul_sum]; ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hL_avg (by positivity)
        have hprod_sq : (((2 ^ i : ℕ) : ℝ) ^ (-(3 : ℤ)) * ∑ y ∈ B_sc i, F.pair vp (embSite y) * L y) ^ 2 ≤
            (C_sq * criticalA (2 ^ i) ^ 2) *
            ((C_F * criticalA u) * ((2 : ℝ) ^ (-(3 * ν₀ / 4 * (j : ℝ))) * criticalA u)) := by
          calc (((2 ^ i : ℕ) : ℝ) ^ (-(3 : ℤ)) * ∑ y ∈ B_sc i, F.pair vp (embSite y) * L y) ^ 2
              = ((2 ^ i : ℕ) : ℝ) ^ (-(3 : ℤ)) * ((2 ^ i : ℕ) : ℝ) ^ (-(3 : ℤ)) *
                  (∑ y ∈ B_sc i, F.pair vp (embSite y) * L y) ^ 2 := by ring
            _ ≤ ((2 ^ i : ℕ) : ℝ) ^ (-(3 : ℤ)) * ((2 ^ i : ℕ) : ℝ) ^ (-(3 : ℤ)) *
                  ((∑ y ∈ B_sc i, F.pair vp (embSite y) ^ 2) * (∑ y ∈ B_sc i, L y ^ 2)) :=
                mul_le_mul_of_nonneg_left hcs (by positivity)
            _ = (((2 ^ i : ℕ) : ℝ) ^ (-(3 : ℤ)) * ∑ y ∈ B_sc i, F.pair vp (embSite y) ^ 2) *
                (((2 ^ i : ℕ) : ℝ) ^ (-(3 : ℤ)) * ∑ y ∈ B_sc i, L y ^ 2) := by ring
            _ ≤ _ := mul_le_mul hsq1 hsq2
                (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (by positivity)
        have hsqrt_p := Real.le_sqrt_of_sq_le hprod_sq
        have hrhs_rew : √((C_sq * criticalA (2 ^ i) ^ 2) *
              ((C_F * criticalA u) * ((2 : ℝ) ^ (-(3 * ν₀ / 4 * (j : ℝ))) * criticalA u))) =
            √C_sq * criticalA (2 ^ i) * √C_F * criticalA u *
              (2 : ℝ) ^ (-(3 * ν₀ / 8 * (j : ℝ))) := by
          have h2eq : √((2 : ℝ) ^ (-(3 * ν₀ / 4 * (j : ℝ)))) = (2 : ℝ) ^ (-(3 * ν₀ / 8 * (j : ℝ))) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul zero_le_two]; congr 1; ring
          have hrew : (C_sq * criticalA (2 ^ i) ^ 2) *
                ((C_F * criticalA u) * ((2 : ℝ) ^ (-(3 * ν₀ / 4 * (j : ℝ))) * criticalA u)) =
              (C_sq * C_F) * (criticalA (2 ^ i) * criticalA u) ^ 2 *
                (2 : ℝ) ^ (-(3 * ν₀ / 4 * (j : ℝ))) := by ring
          rw [hrew, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
              Real.sqrt_mul hCsq_pos.le, Real.sqrt_sq (mul_nonneg (hA_pos _).le hAu_pos.le), h2eq]
          ring
        rw [hrhs_rew] at hsqrt_p
        have hAi_ai : criticalA (2 ^ i) / a_sc i ≤ c_F⁻¹ := by
          rw [div_le_iff₀ hai_pos, inv_mul_eq_div, le_div_iff₀ hc_F]; linarith [hci.1]
        have hAu_ak : criticalA u / a_k ≤ c_F⁻¹ := by
          rw [div_le_iff₀ ha_pos, inv_mul_eq_div, le_div_iff₀ hc_F]; linarith
        have hdec_38 : (2 : ℝ) ^ (-(3 * ν₀ / 8 * (j : ℝ))) ≤ (2 : ℝ) ^ (-(c_dec * (j : ℝ))) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two
            (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) hj_pos.le))
        calc (a_sc i)⁻¹ * ((2 ^ i : ℕ) : ℝ) ^ (-(3 : ℤ)) *
              ∑ y ∈ B_sc i, J.pair vp (embSite y) * (a_k⁻¹ * L y)
            = (a_sc i)⁻¹ * a_k⁻¹ * (((2 ^ i : ℕ) : ℝ) ^ (-(3 : ℤ)) * ∑ y ∈ B_sc i, J.pair vp (embSite y) * L y) := by
                have hpull : ∑ y ∈ B_sc i, J.pair vp (embSite y) * (a_k⁻¹ * L y) =
                    a_k⁻¹ * ∑ y ∈ B_sc i, J.pair vp (embSite y) * L y := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
                rw [hpull]; ring
          _ ≤ (a_sc i)⁻¹ * a_k⁻¹ * (((2 ^ i : ℕ) : ℝ) ^ (-(3 : ℤ)) * ∑ y ∈ B_sc i, F.pair vp (embSite y) * L y) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_le (by positivity)) (by positivity)
          _ ≤ (a_sc i)⁻¹ * a_k⁻¹ * (√C_sq * criticalA (2 ^ i) * √C_F * criticalA u *
                (2 : ℝ) ^ (-(3 * ν₀ / 8 * (j : ℝ)))) :=
                mul_le_mul_of_nonneg_left hsqrt_p (by positivity)
          _ = (√C_sq * (criticalA (2 ^ i) / a_sc i)) * (√C_F * (criticalA u / a_k)) *
                (2 : ℝ) ^ (-(3 * ν₀ / 8 * (j : ℝ))) := by ring
          _ ≤ (√C_sq * c_F⁻¹) * (√C_F * c_F⁻¹) * (2 : ℝ) ^ (-(c_dec * (j : ℝ))) := by
                have h1 : √C_sq * (criticalA (2 ^ i) / a_sc i) ≤ √C_sq * c_F⁻¹ :=
                  mul_le_mul_of_nonneg_left hAi_ai (Real.sqrt_nonneg _)
                have h2 : √C_F * (criticalA u / a_k) ≤ √C_F * c_F⁻¹ :=
                  mul_le_mul_of_nonneg_left hAu_ak (Real.sqrt_nonneg _)
                exact mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) hdec_38
                  (by positivity) (by positivity)
          _ = (√C_sq / c_F) * (√C_F / c_F) * (2 : ℝ) ^ (-(c_dec * (j : ℝ))) := by ring
      have h1 := (abs_le.mp hTsh).1
      dsimp [C_1]
      linarith
    -- **Moment 2 helper: ordered cross-visit upper bound via `passing_cube_mom2_split_aux`**
    have hmom2_split : ∀ i ∈ S_idx, ∀ l ∈ S_idx,
        ∑ C : Finset V, w C * (Z_sc i C * Z_sc l C) ≤
          (a_sc i)⁻¹ * (a_sc l)⁻¹ * a_k⁻¹ *
            ((2 ^ i : ℕ) : ℝ) ^ (-(3 : ℤ)) * ((2 ^ l : ℕ) : ℝ) ^ (-(3 : ℤ)) *
            (∑ y ∈ B_sc i, ∑ q ∈ B_sc l,
              J.pair vp (embSite y) * J.pair (embSite y) (embSite q) *
                J.pairMeasure (fun v => if v = embSite q then 1 else 0) α_k +
             ∑ q ∈ B_sc l, ∑ y ∈ B_sc i,
              J.pair vp (embSite q) * J.pair (embSite q) (embSite y) *
                J.pairMeasure (fun v => if v = embSite y then 1 else 0) α_k) := fun i hi l hl =>
      passing_cube_mom2_split_aux J vp embSite α_k a_k w (B_sc i) (B_sc l) (2 ^ i) (2 ^ l)
        (a_sc i) (a_sc l) (ha_sc_pos i hi) (ha_sc_pos l hl) ha_pos hw_two
    -- Reverse-order Cauchy–Schwarz helper via `passing_cube_rev_bd_aux`
    have hrev_bd : ∀ i ∈ S_idx, ∀ l ∈ S_idx, i ≤ l →
        (a_sc i)⁻¹ * (a_sc l)⁻¹ * a_k⁻¹ *
          ((2 ^ i : ℕ) : ℝ) ^ (-(3 : ℤ)) * ((2 ^ l : ℕ) : ℝ) ^ (-(3 : ℤ)) *
          ∑ q ∈ B_sc l, ∑ y ∈ B_sc i,
            J.pair vp (embSite q) * J.pair (embSite q) (embSite y) *
              J.pairMeasure (fun v => if v = embSite y then 1 else 0) α_k ≤
          (C_F / c_F) * (C_sq / c_F ^ 2) * (criticalA (2 ^ l) / criticalA (2 ^ i)) := by
      intro i hi l hl hil
      have hik := (hidx_props i hi).1
      have hBi_Bl : B_sc i ⊆ B_sc l := bandCell_nested hil
      have hBi_Bk : B_sc i ⊆ B_k := bandCell_nested hik.le
      have hp_Bl : p ∈ B_sc l := mem_bandCell_dyadicCorner z p (Nat.one_le_pow l 2 (by norm_num))
      have hcard_i : ((B_sc i).card : ℝ) * ((2 ^ i : ℕ) : ℝ) ^ (-(3 : ℤ)) = 1 := by
        dsimp [B_sc]; rw [card_bandCell, zpow_neg,
          show ((2 ^ i : ℕ) : ℝ) ^ (3 : ℤ) = ((2 ^ i : ℕ) : ℝ) ^ 3 from rfl]
        push_cast; exact mul_inv_cancel₀ (by positivity)
      exact passing_cube_rev_bd_aux F J hJF vp embSite α_k (B_sc i) (B_sc l) (2 ^ i) (2 ^ l)
        (a_sc i) (a_sc l) a_k (criticalA (2 ^ i)) (criticalA (2 ^ l)) (criticalA u) c_F C_F C_sq
        hc_F hC_F hCsq_pos (hA_pos _) (hA_pos _) hAu_pos (ha_sc_pos i hi) (ha_sc_pos l hl) ha_pos
        (hcell i (hidx_props i hi).2.1).1 (hcell l (hidx_props l hl).2.1).1 ha_lo hcard_i
        (by simpa only [hemb_p] using hsq_row_Bi l hl p hp_Bl)
        (fun y hy => hsq_row_Bi l hl y (hBi_Bl hy))
        (fun y _ => by
          rw [hpm_row J _ k hk_top]
          exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => fg_pair_nonneg J _ _))
        (fun y hy => by
          have hmono : J.pairMeasure (fun v => if v = embSite y then 1 else 0) α_k ≤
              F.pairMeasure (fun v => if v = embSite y then 1 else 0) α_k := by
            rw [hpm_row J _ k hk_top, hpm_row F _ k hk_top]
            exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => fg_pair_mono hJF _ _) (by positivity)
          exact hmono.trans (hck.2.2.1 y (hBi_Bk hy) (embSite y) (hemb_eq y (bandCell_nested (hidx_props i hi).2.1 hy))))
    -- **Moment 2a (diagonal): `∑_C w C * Z_sc i C ^ 2 ≤ C_3`**
    have hmom2_diag : ∀ i ∈ S_idx, ∑ C : Finset V, w C * Z_sc i C ^ 2 ≤ C_3 := by
      intro i hi
      have h1 := hmom2_split i hi i hi
      have h2 := hrev_bd i hi i hi le_rfl
      rw [div_self (hA_pos (2 ^ i)).ne', mul_one] at h2
      have hsq_rew : ∀ C, Z_sc i C ^ 2 = Z_sc i C * Z_sc i C := fun C => sq _
      simp_rw [hsq_rew]
      refine h1.trans ?_
      rw [mul_add]
      have hsym : (a_sc i)⁻¹ * (a_sc i)⁻¹ * a_k⁻¹ * ((2 ^ i : ℕ) : ℝ) ^ (-(3 : ℤ)) *
          ((2 ^ i : ℕ) : ℝ) ^ (-(3 : ℤ)) *
          ∑ y ∈ B_sc i, ∑ q ∈ B_sc i,
            J.pair vp (embSite y) * J.pair (embSite y) (embSite q) *
              J.pairMeasure (fun v => if v = embSite q then 1 else 0) α_k ≤
          (C_F / c_F) * (C_sq / c_F ^ 2) := h2
      dsimp [C_3]; linarith
    -- **Moment 2b (off-diagonal `i < l`): `∑_C w C * Z_sc i C * Z_sc l C ≤ r_sc i / a_sc i + C_2 * (2^{i - l} + 2^{-c_dec * j})`**
    have hmom2_off : ∀ i ∈ S_idx, ∀ l ∈ S_idx, i < l →
        ∑ C : Finset V, w C * (Z_sc i C * Z_sc l C) ≤
          r_sc i / a_sc i +
            C_2 * ((2 : ℝ) ^ (-((l - i : ℕ) : ℝ)) + (2 : ℝ) ^ (-(c_dec * (j : ℝ)))) := by
      intro i hi l hl hil
      obtain ⟨hik, hik_top, _, _, _, _⟩ := hidx_props i hi
      obtain ⟨hlk, hlk_top, _, hkl_lo, _, _⟩ := hidx_props l hl
      have hai_pos := ha_sc_pos i hi
      have hal_pos := ha_sc_pos l hl
      have hBi_Bl : B_sc i ⊆ B_sc l := bandCell_nested hil.le
      have hBl_Bk : B_sc l ⊆ B_k := bandCell_nested hlk.le
      have hp_Bi : p ∈ B_sc i := mem_bandCell_dyadicCorner z p (Nat.one_le_pow i 2 (by norm_num))
      have hp_Bl : p ∈ B_sc l := mem_bandCell_dyadicCorner z p (Nat.one_le_pow l 2 (by norm_num))
      have h1 := hmom2_split i hi l hl
      rw [mul_add] at h1
      -- Region 2 (reverse order): `≤ (C_F / c_F) * (C_sq / (c_F^2 * c_A)) * 2^{-(l - i)}`
      have hP2 : (a_sc i)⁻¹ * (a_sc l)⁻¹ * a_k⁻¹ * ((2 ^ i : ℕ) : ℝ) ^ (-(3 : ℤ)) *
            ((2 ^ l : ℕ) : ℝ) ^ (-(3 : ℤ)) *
            ∑ q ∈ B_sc l, ∑ y ∈ B_sc i,
              J.pair vp (embSite q) * J.pair (embSite q) (embSite y) *
                J.pairMeasure (fun v => if v = embSite y then 1 else 0) α_k ≤
          (C_F / c_F) * (C_sq / (c_F ^ 2 * c_A)) * (2 : ℝ) ^ (-((l - i : ℕ) : ℝ)) := by
        have hrb := hrev_bd i hi l hl hil.le
        have hArat : criticalA (2 ^ l) / criticalA (2 ^ i) ≤ c_A⁻¹ * (2 : ℝ) ^ (-((l - i : ℕ) : ℝ)) := by
          have hlo := (hA_ratio (2 ^ i) (2 ^ l) (Nat.one_le_pow i 2 (by norm_num))
            (Nat.pow_le_pow_right (by norm_num) hil.le)).1
          have hdiv_pow : ((2 ^ l : ℕ) : ℝ) / ((2 ^ i : ℕ) : ℝ) = (2 : ℝ) ^ ((l - i : ℕ) : ℝ) := by
            have hl_eq : 2 ^ l = 2 ^ i * 2 ^ (l - i) := by rw [← pow_add, Nat.add_sub_of_le hil.le]
            rw [hl_eq, Nat.cast_mul, Real.rpow_natCast]; push_cast; field_simp
          rw [hdiv_pow] at hlo
          have hge1 : (2 : ℝ) ^ ((l - i : ℕ) : ℝ) ≤ ((2 : ℝ) ^ ((l - i : ℕ) : ℝ)) ^ pMinus := by
            have hbase : (1 : ℝ) ≤ (2 : ℝ) ^ ((l - i : ℕ) : ℝ) :=
              Real.one_le_rpow one_le_two (Nat.cast_nonneg _)
            simpa using Real.rpow_le_rpow_of_exponent_le hbase hpM1.le
          have hlo1 : c_A * (2 : ℝ) ^ ((l - i : ℕ) : ℝ) ≤ criticalA (2 ^ i) / criticalA (2 ^ l) :=
            (mul_le_mul_of_nonneg_left hge1 hc_A.le).trans hlo
          have hinv := inv_anti₀ (mul_pos hc_A (Real.rpow_pos_of_pos zero_lt_two _)) hlo1
          rw [inv_div, mul_inv, ← Real.rpow_neg zero_le_two] at hinv
          exact hinv
        calc _ ≤ (C_F / c_F) * (C_sq / c_F ^ 2) * (criticalA (2 ^ l) / criticalA (2 ^ i)) := hrb
          _ ≤ (C_F / c_F) * (C_sq / c_F ^ 2) * (c_A⁻¹ * (2 : ℝ) ^ (-((l - i : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_left hArat (by positivity)
          _ = _ := by ring
      -- Region 1 (forward order `y ∈ B_sc i`, `q ∈ B_sc l`): use shift bounds on `α_k` and `α_sc l`
      have hP1 : (a_sc i)⁻¹ * (a_sc l)⁻¹ * a_k⁻¹ * ((2 ^ i : ℕ) : ℝ) ^ (-(3 : ℤ)) *
            ((2 ^ l : ℕ) : ℝ) ^ (-(3 : ℤ)) *
            ∑ y ∈ B_sc i, ∑ q ∈ B_sc l,
              J.pair vp (embSite y) * J.pair (embSite y) (embSite q) *
                J.pairMeasure (fun v => if v = embSite q then 1 else 0) α_k ≤
          r_sc i / a_sc i +
            ((C_sh / c_F) * (4 + (2 : ℝ) ^ pMinus) +
              2 * (C_sh / c_F) ^ 2 * (1 + (2 : ℝ) ^ pMinus) ^ 2) *
            ((2 : ℝ) ^ (-((l - i : ℕ) : ℝ)) + (2 : ℝ) ^ (-(c_dec * (j : ℝ)))) := by
        -- For every `q ∈ B_sc l`, `J.row_k(q) / a_k ≤ 1 + ε_k` where `ε_k = (C_sh / c_F) * (1 + 2^pMinus) * 2^{-c_dec j}`
        set ε_k : ℝ := (C_sh / c_F) * (1 + (2 : ℝ) ^ pMinus) * (2 : ℝ) ^ (-(c_dec * (j : ℝ)))
        set ε_l : ℝ := (C_sh / c_F) * ((2 : ℝ) ^ (-((l - i : ℕ) : ℝ)) + (2 : ℝ) ^ (-(c_dec * (j : ℝ))))
        have hεk_nn : 0 ≤ ε_k := by positivity
        have hεl_nn : 0 ≤ ε_l := by positivity
        have hq_bd : ∀ q ∈ B_sc l,
            a_k⁻¹ * J.pairMeasure (fun v => if v = embSite q then 1 else 0) α_k ≤ 1 + ε_k := by
          intro q hq
          have hmono : J.pairMeasure (fun v => if v = embSite q then 1 else 0) α_k ≤
              F.pairMeasure (fun v => if v = embSite q then 1 else 0) α_k := by
            rw [hpm_row J _ k hk_top, hpm_row F _ k hk_top]
            exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => fg_pair_mono hJF _ _) (by positivity)
          have hdist : supDist q p ≤ 2 ^ l := (bandCell_supDist_lt hq hp_Bl).le
          have hsh := hck.2.2.2.1 q (hBl_Bk hq) p hp_in_Bk (2 ^ l) (embSite q) vp
            hdist (hemb_eq q (bandCell_nested hlk_top hq)) hιp
          have hrat_lk : ((2 ^ l : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ) ≤ (2 : ℝ) ^ (-(c_dec * (j : ℝ))) := by
            have heq : ((2 ^ l : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ (-((k - l : ℕ) : ℝ)) := by
              rw [Real.rpow_neg zero_le_two, Real.rpow_natCast]
              have hk_eq : 2 ^ k = 2 ^ l * 2 ^ (k - l) := by rw [← pow_add, Nat.add_sub_of_le hlk.le]
              rw [hk_eq, Nat.cast_mul]; push_cast; field_simp
            rw [heq]
            exact Real.rpow_le_rpow_of_exponent_le one_le_two
              (neg_le_neg ((mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (by linarith : b₀ / 4 ≤ b₀ / 2)) hj_pos.le).trans hkl_lo))
          have hum_p : (((2 ^ k : ℕ) : ℝ) / (m : ℝ)) ^ pMinus ≤ (2 : ℝ) ^ (-(c_dec * (j : ℝ))) := by
            calc (((2 ^ k : ℕ) : ℝ) / (m : ℝ)) ^ pMinus
                ≤ ((2 : ℝ) ^ (-(j : ℝ))) ^ pMinus := Real.rpow_le_rpow (by positivity) hu_div_m (by linarith)
              _ = (2 : ℝ) ^ (-(pMinus * (j : ℝ))) := by rw [← Real.rpow_mul zero_le_two]; congr 1; ring
              _ ≤ (2 : ℝ) ^ (-(c_dec * (j : ℝ))) := Real.rpow_le_rpow_of_exponent_le one_le_two
                  (neg_le_neg (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (by dsimp [b₀, ν₀]; linarith)) hj_pos.le))
          have h2p_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ pMinus := Real.one_le_rpow one_le_two (by linarith)
          have hF_le : F.pairMeasure (fun v => if v = embSite q then 1 else 0) α_k ≤
              a_k + C_sh * ((1 + (2 : ℝ) ^ pMinus) * (2 : ℝ) ^ (-(c_dec * (j : ℝ)))) * criticalA u := by
            have h1 := (abs_le.mp hsh).2
            have h2 : ((2 ^ l : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ) + (((2 ^ k : ℕ) : ℝ) / (m : ℝ)) ^ pMinus ≤
                (1 + (2 : ℝ) ^ pMinus) * (2 : ℝ) ^ (-(c_dec * (j : ℝ))) := by
              have h2j_nn : 0 ≤ (2 : ℝ) ^ (-(c_dec * (j : ℝ))) := by positivity
              have h2p : (2 : ℝ) ^ (-(c_dec * (j : ℝ))) ≤ (2 : ℝ) ^ pMinus * (2 : ℝ) ^ (-(c_dec * (j : ℝ))) := by
                simpa using mul_le_mul_of_nonneg_right h2p_ge1 h2j_nn
              linarith
            have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hC_sh.le) hAu_pos.le
            linarith
          have hAu_ak : a_k⁻¹ * criticalA u ≤ c_F⁻¹ := by
            rw [← div_eq_inv_mul, div_le_iff₀ ha_pos, inv_mul_eq_div, le_div_iff₀ hc_F]; linarith
          calc a_k⁻¹ * J.pairMeasure (fun v => if v = embSite q then 1 else 0) α_k
              ≤ a_k⁻¹ * F.pairMeasure (fun v => if v = embSite q then 1 else 0) α_k :=
                mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr ha_pos.le)
            _ ≤ a_k⁻¹ * (a_k + C_sh * ((1 + (2 : ℝ) ^ pMinus) * (2 : ℝ) ^ (-(c_dec * (j : ℝ)))) * criticalA u) :=
                mul_le_mul_of_nonneg_left hF_le (inv_nonneg.mpr ha_pos.le)
            _ = 1 + (a_k⁻¹ * criticalA u) * (C_sh * (1 + (2 : ℝ) ^ pMinus) * (2 : ℝ) ^ (-(c_dec * (j : ℝ)))) := by
                field_simp [ha_pos.ne']
            _ ≤ 1 + c_F⁻¹ * (C_sh * (1 + (2 : ℝ) ^ pMinus) * (2 : ℝ) ^ (-(c_dec * (j : ℝ)))) :=
                add_le_add le_rfl (mul_le_mul_of_nonneg_right hAu_ak (by positivity))
            _ = 1 + ε_k := by dsimp [ε_k]; ring
        -- For every `y ∈ B_sc i`, `a_l⁻¹ * J.row_l(y) ≤ 1 + ε_l`
        have hy_bd : ∀ y ∈ B_sc i,
            (a_sc l)⁻¹ * (((2 ^ l : ℕ) : ℝ) ^ (-(3 : ℤ)) * ∑ q ∈ B_sc l, J.pair (embSite y) (embSite q)) ≤
              1 + ε_l := by
          intro y hy
          rw [← hpm_row J (embSite y) l hlk_top]
          have hmono : J.pairMeasure (fun v => if v = embSite y then 1 else 0) (α_sc l) ≤
              F.pairMeasure (fun v => if v = embSite y then 1 else 0) (α_sc l) := by
            rw [hpm_row J _ l hlk_top, hpm_row F _ l hlk_top]
            exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => fg_pair_mono hJF _ _) (by positivity)
          have hdist : supDist y p ≤ 2 ^ i := (bandCell_supDist_lt hy hp_Bi).le
          have hsh := (hcell l hlk_top).2.2.2.1 y (hBi_Bl hy) p hp_Bl (2 ^ i) (embSite y) vp
            hdist (hemb_eq y (bandCell_nested hlk_top (hBi_Bl hy))) hιp
          have hrat_il : ((2 ^ i : ℕ) : ℝ) / ((2 ^ l : ℕ) : ℝ) = (2 : ℝ) ^ (-((l - i : ℕ) : ℝ)) := by
            rw [Real.rpow_neg zero_le_two, Real.rpow_natCast]
            have hl_eq : 2 ^ l = 2 ^ i * 2 ^ (l - i) := by rw [← pow_add, Nat.add_sub_of_le hil.le]
            rw [hl_eq, Nat.cast_mul]; push_cast; field_simp
          have hlm_p : (((2 ^ l : ℕ) : ℝ) / (m : ℝ)) ^ pMinus ≤ (2 : ℝ) ^ (-(c_dec * (j : ℝ))) := by
            have hle_u : ((2 ^ l : ℕ) : ℝ) / (m : ℝ) ≤ (u : ℝ) / (m : ℝ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hlk.le)
                (Nat.cast_nonneg m)
            calc (((2 ^ l : ℕ) : ℝ) / (m : ℝ)) ^ pMinus
                ≤ ((2 : ℝ) ^ (-(j : ℝ))) ^ pMinus := Real.rpow_le_rpow (by positivity) (hle_u.trans hu_div_m) (by linarith)
              _ = (2 : ℝ) ^ (-(pMinus * (j : ℝ))) := by rw [← Real.rpow_mul zero_le_two]; congr 1; ring
              _ ≤ (2 : ℝ) ^ (-(c_dec * (j : ℝ))) := Real.rpow_le_rpow_of_exponent_le one_le_two
                  (neg_le_neg (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (by dsimp [b₀, ν₀]; linarith)) hj_pos.le))
          have hF_le : F.pairMeasure (fun v => if v = embSite y then 1 else 0) (α_sc l) ≤
              a_sc l + C_sh * ((2 : ℝ) ^ (-((l - i : ℕ) : ℝ)) + (2 : ℝ) ^ (-(c_dec * (j : ℝ)))) * criticalA (2 ^ l) := by
            have h1 := (abs_le.mp hsh).2
            rw [hrat_il] at h1
            have h2 : C_sh * ((2 : ℝ) ^ (-((l - i : ℕ) : ℝ)) + (((2 ^ l : ℕ) : ℝ) / (m : ℝ)) ^ pMinus) * criticalA (2 ^ l) ≤
                C_sh * ((2 : ℝ) ^ (-((l - i : ℕ) : ℝ)) + (2 : ℝ) ^ (-(c_dec * (j : ℝ)))) * criticalA (2 ^ l) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (add_le_add le_rfl hlm_p) hC_sh.le) (hA_pos (2 ^ l)).le
            linarith
          have hAl_al : (a_sc l)⁻¹ * criticalA (2 ^ l) ≤ c_F⁻¹ := by
            rw [← div_eq_inv_mul, div_le_iff₀ hal_pos, inv_mul_eq_div, le_div_iff₀ hc_F]
            linarith [(hcell l hlk_top).1]
          calc (a_sc l)⁻¹ * J.pairMeasure (fun v => if v = embSite y then 1 else 0) (α_sc l)
              ≤ (a_sc l)⁻¹ * F.pairMeasure (fun v => if v = embSite y then 1 else 0) (α_sc l) :=
                mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hal_pos.le)
            _ ≤ (a_sc l)⁻¹ * (a_sc l + C_sh * ((2 : ℝ) ^ (-((l - i : ℕ) : ℝ)) +
                  (2 : ℝ) ^ (-(c_dec * (j : ℝ)))) * criticalA (2 ^ l)) :=
                mul_le_mul_of_nonneg_left hF_le (inv_nonneg.mpr hal_pos.le)
            _ = 1 + ((a_sc l)⁻¹ * criticalA (2 ^ l)) *
                  (C_sh * ((2 : ℝ) ^ (-((l - i : ℕ) : ℝ)) + (2 : ℝ) ^ (-(c_dec * (j : ℝ))))) := by
                field_simp [hal_pos.ne']
            _ ≤ 1 + c_F⁻¹ * (C_sh * ((2 : ℝ) ^ (-((l - i : ℕ) : ℝ)) + (2 : ℝ) ^ (-(c_dec * (j : ℝ))))) :=
                add_le_add le_rfl (mul_le_mul_of_nonneg_right hAl_al (by positivity))
            _ = 1 + ε_l := by dsimp [ε_l]; ring
        -- Combine `hq_bd` and `hy_bd` via `passing_cube_fwd_bd_aux`
        have hri_le1 : r_sc i / a_sc i ≤ 1 := by
          rw [div_le_one hai_pos]; dsimp [r_sc, a_sc]
          rw [hpm_row J vp i hik_top, hpm_row F vp i hik_top]
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => fg_pair_mono hJF _ _) (by positivity)
        have hfwd := passing_cube_fwd_bd_aux J vp embSite α_k (B_sc i) (B_sc l) (2 ^ i) (2 ^ l)
          (a_sc i) (a_sc l) a_k (r_sc i) ε_k ε_l hai_pos hal_pos ha_pos hεk_nn hεl_nn
          (hpm_row J vp i hik_top) hri_le1 hq_bd hy_bd
        -- Bound `ε_l + ε_k + ε_l * ε_k` using `2^{-(l-i)} ≤ 1` and `2^{-c_dec j} ≤ 1`
        set s_err : ℝ := (2 : ℝ) ^ (-((l - i : ℕ) : ℝ)) + (2 : ℝ) ^ (-(c_dec * (j : ℝ)))
        have h2li_le1 : (2 : ℝ) ^ (-((l - i : ℕ) : ℝ)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith [Nat.cast_nonneg (α := ℝ) (l - i)])
        have h2j_le1 : (2 : ℝ) ^ (-(c_dec * (j : ℝ))) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.mpr (mul_nonneg hcdec_pos.le hj_pos.le))
        have hs_le2 : s_err ≤ 2 := by dsimp [s_err]; linarith
        have hεl_eq : ε_l = (C_sh / c_F) * s_err := rfl
        have hεk_le : ε_k ≤ (C_sh / c_F) * (1 + (2 : ℝ) ^ pMinus) * s_err := by
          dsimp [ε_k, s_err]
          exact mul_le_mul_of_nonneg_left (by linarith [Real.rpow_pos_of_pos zero_lt_two (-((l - i : ℕ) : ℝ))])
            (by positivity)
        have hεlk_le : ε_l * ε_k ≤ 2 * (C_sh / c_F) ^ 2 * (1 + (2 : ℝ) ^ pMinus) ^ 2 * s_err := by
          have h2p1 : (1 : ℝ) ≤ 1 + (2 : ℝ) ^ pMinus := by linarith [Real.rpow_pos_of_pos zero_lt_two pMinus]
          have hεl_le2 : ε_l ≤ 2 * (C_sh / c_F) * (1 + (2 : ℝ) ^ pMinus) := by
            calc ε_l = (C_sh / c_F) * s_err := hεl_eq
              _ ≤ (C_sh / c_F) * 2 := mul_le_mul_of_nonneg_left hs_le2 (div_nonneg hC_sh.le hc_F.le)
              _ = 2 * (C_sh / c_F) * 1 := by ring
              _ ≤ 2 * (C_sh / c_F) * (1 + (2 : ℝ) ^ pMinus) :=
                  mul_le_mul_of_nonneg_left h2p1 (by positivity)
          calc ε_l * ε_k
              ≤ (2 * (C_sh / c_F) * (1 + (2 : ℝ) ^ pMinus)) *
                  ((C_sh / c_F) * (1 + (2 : ℝ) ^ pMinus) * s_err) :=
                mul_le_mul hεl_le2 hεk_le hεk_nn (by positivity)
            _ = 2 * (C_sh / c_F) ^ 2 * (1 + (2 : ℝ) ^ pMinus) ^ 2 * s_err := by ring
        have hlin_sum : ε_l + ε_k + ε_l * ε_k ≤
            ((C_sh / c_F) * (4 + (2 : ℝ) ^ pMinus) +
              2 * (C_sh / c_F) ^ 2 * (1 + (2 : ℝ) ^ pMinus) ^ 2) * s_err := by
          have hs_nn : 0 ≤ s_err := by dsimp [s_err]; positivity
          have hCsh_nn : 0 ≤ C_sh / c_F := div_nonneg hC_sh.le hc_F.le
          have h2_extra : 0 ≤ 2 * (C_sh / c_F) * s_err := by positivity
          linarith
        exact hfwd.trans (add_le_add le_rfl hlin_sum)
      have htot := h1.trans (add_le_add hP1 hP2)
      dsimp [C_2]
      have h2j_nn : 0 ≤ (2 : ℝ) ^ (-(c_dec * (j : ℝ))) := by positivity
      have hterm_nn : 0 ≤ (C_F / c_F) * (C_sq / (c_F ^ 2 * c_A)) := by positivity
      have h2_extra : 0 ≤ (C_F / c_F) * (C_sq / (c_F ^ 2 * c_A)) * (2 : ℝ) ^ (-(c_dec * (j : ℝ))) :=
        mul_nonneg hterm_nn h2j_nn
      linarith
    -- **Variance expansion via standalone `variance_drop_algebra`**
    have hα_nn : 0 ≤ α_min := by
      have hj_gt : 2 * M < (j : ℝ) := by
        have h1 : (⌈2 * M⌉₊ + 1 : ℕ) ≤ j := ((le_max_left _ _).trans (le_max_right _ _)).trans hj_ge
        have h2 : 2 * M ≤ (⌈2 * M⌉₊ : ℝ) := Nat.le_ceil _
        have h3 : ((⌈2 * M⌉₊ : ℝ) + 1) ≤ (j : ℝ) := by exact_mod_cast h1
        linarith
      have : M / ((1 + b₀ / 2) * (j : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have hj1 : (j : ℝ) ≤ (1 + b₀ / 2) * (j : ℝ) := by
          simpa using mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ 1 + b₀ / 2) hj_pos.le
        linarith
      dsimp [α_min]; linarith
    have hS_ne : S_idx.Nonempty := Finset.card_pos.mp (by dsimp [n] at hn_eq; omega)
    have hmain_drop : α_min ≤ r_k / a_k +
        ((2 * C_1 + C_2) * (2 : ℝ) ^ (-(c_dec * (j : ℝ))) + (C_3 + 2 * C_2) * (n : ℝ)⁻¹) :=
      variance_drop_algebra S_idx w Z_sc (fun i => r_sc i / a_sc i) r_k a_k α_min C_1 C_2 C_3
        ((2 : ℝ) ^ (-(c_dec * (j : ℝ)))) k hS_ne (fun i hi => (hidx_props i hi).1)
        hw_nn hw_tot hα_nn (fun i hi => (hidx_props i hi).2.2.2.2.2)
        hC1_pos.le hC2_pos.le hC3_pos.le (by positivity) hmom1 hmom2_diag hmom2_off
    -- Finally bound `(2 C_1 + C_2) 2^{-c_dec j} + (C_3 + 2 C_2) / n ≤ C_err / j`
    have herr_le : (2 * C_1 + C_2) * (2 : ℝ) ^ (-(c_dec * (j : ℝ))) + (C_3 + 2 * C_2) * (n : ℝ)⁻¹ ≤
        C_err / (j : ℝ) := by
      have h1 : (2 : ℝ) ^ (-(c_dec * (j : ℝ))) ≤ C_exp / (j : ℝ) := by
        have := hpow_le_inv c_dec hcdec_pos
        dsimp [C_exp]
        have h12 : (1 : ℝ) / (Real.log 2 * c_dec) ≤ 2 / (Real.log 2 * c_dec) :=
          div_le_div_of_nonneg_right (by norm_num) (mul_pos (Real.log_pos one_lt_two) hcdec_pos).le
        exact this.trans (div_le_div_of_nonneg_right h12 hj_pos.le)
      have h2 : (n : ℝ)⁻¹ ≤ (4 / b₀) / (j : ℝ) := by
        rw [inv_le_iff_one_le_mul₀ hn_pos]
        calc (1 : ℝ) = ((4 / b₀) / (j : ℝ)) * ((b₀ / 4) * (j : ℝ)) := by
              field_simp [hb₀_pos.ne', hj_pos.ne']
          _ ≤ ((4 / b₀) / (j : ℝ)) * (n : ℝ) :=
              mul_le_mul_of_nonneg_left hn_ge_bj4 (by positivity)
      have hCerr_ge : (2 * C_1 + 2 * C_2) * C_exp + (C_3 + 4 * C_2) * (4 / b₀) ≤ C_err :=
        le_max_right _ _
      have hsum_le : (2 * C_1 + C_2) * (C_exp / (j : ℝ)) + (C_3 + 2 * C_2) * ((4 / b₀) / (j : ℝ)) ≤
          C_err / (j : ℝ) := by
        have hrew : (2 * C_1 + C_2) * (C_exp / (j : ℝ)) + (C_3 + 2 * C_2) * ((4 / b₀) / (j : ℝ)) =
            ((2 * C_1 + C_2) * C_exp + (C_3 + 2 * C_2) * (4 / b₀)) / (j : ℝ) := by ring
        rw [hrew]
        refine div_le_div_of_nonneg_right ?_ hj_pos.le
        have h1e : (2 * C_1 + C_2) * C_exp ≤ (2 * C_1 + 2 * C_2) * C_exp :=
          mul_le_mul_of_nonneg_right (by linarith) hCexp_pos.le
        have h2e : (C_3 + 2 * C_2) * (4 / b₀) ≤ (C_3 + 4 * C_2) * (4 / b₀) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        linarith
      calc (2 * C_1 + C_2) * (2 : ℝ) ^ (-(c_dec * (j : ℝ))) + (C_3 + 2 * C_2) * (n : ℝ)⁻¹
          ≤ (2 * C_1 + C_2) * (C_exp / (j : ℝ)) + (C_3 + 2 * C_2) * ((4 / b₀) / (j : ℝ)) :=
            add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
              (mul_le_mul_of_nonneg_left h2 (by positivity))
        _ ≤ C_err / (j : ℝ) := hsum_le
    -- One-line strong induction closure: `M / (1 + b₀ / 2) + C_err ≤ M`!
    have hind_close : M / ((1 + b₀ / 2) * (j : ℝ)) + C_err / (j : ℝ) ≤ M / (j : ℝ) := by
      have hM_ge : C_err * (1 + 2 / b₀) ≤ M := le_max_right _ _
      have h1 : M / (1 + b₀ / 2) + C_err ≤ M := by
        have hden : 0 < 1 + b₀ / 2 := by positivity
        have hstep : C_err ≤ M * ((b₀ / 2) / (1 + b₀ / 2)) := by
          have heq : ((b₀ / 2) / (1 + b₀ / 2))⁻¹ = 1 + 2 / b₀ := by field_simp [hb₀_pos.ne']; ring
          rw [← div_le_iff₀ (by positivity), div_eq_mul_inv, heq]
          exact hM_ge
        have hrew : M - M / (1 + b₀ / 2) = M * ((b₀ / 2) / (1 + b₀ / 2)) := by
          field_simp [hden.ne']; ring
        linarith
      calc M / ((1 + b₀ / 2) * (j : ℝ)) + C_err / (j : ℝ)
          = (M / (1 + b₀ / 2) + C_err) / (j : ℝ) := by field_simp [hj_pos.ne']
        _ ≤ M / (j : ℝ) := div_le_div_of_nonneg_right h1 hj_pos.le
    dsimp [α_min] at hmain_drop
    linarith
  intro k hk_top hj_ge
  have h1 := hind k hk_top hj_ge
  set j := Nat.log 2 m - k
  have hj_gt : 2 * M < (j : ℝ) := by
    have h1 : (⌈2 * M⌉₊ + 1 : ℕ) ≤ j := ((le_max_left _ _).trans (le_max_right _ _)).trans hj_ge
    have h2 : 2 * M ≤ (⌈2 * M⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : ((⌈2 * M⌉₊ : ℝ) + 1) ≤ (j : ℝ) := by exact_mod_cast h1
    linarith
  have hj_pos : (0 : ℝ) < (j : ℝ) := lt_of_lt_of_le (by positivity) hj_gt.le
  have hhalf : (1 / 2 : ℝ) ≤ 1 - M / (j : ℝ) := by
    have : M / (j : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hj_pos]; linarith
    linarith
  have ha_pos : 0 < F.pairMeasure (fun v => if v = vp then 1 else 0)
      (embeddedUniform ι (bandCell (dyadicCorner z p (2 ^ k)) (2 ^ k))) :=
    lt_of_lt_of_le (mul_pos hc_F (hA_pos (2 ^ k))) (hcell k hk_top).1
  exact (le_div_iff₀ ha_pos).mp (hhalf.trans h1)

end IsingOrderedGap.AppAFull
