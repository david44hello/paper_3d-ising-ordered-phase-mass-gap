-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Earlier material and modification notices are listed in NOTICE.
module

public import IsingOrderedGap.Proofs.AppA_LossMatrix
import all IsingOrderedGap.Proofs.AppA_LossMatrix

/-!
# Discharge of Lemma A.5 Two-Copy Exponential Loss Moment (`Ordered` Lemma 5.2(iv) + `(J1)`)

Version 3 Lemma A.5 (`paper.tex:603–605`) deduces the two-copy quadratic exponential moment
bound `E[Φ_v²] ≤ C_loss exp (C_loss |I_bands|)` on an arbitrary-exterior graph `F` homogeneous in
`Q_{20 R}(z)` from:
1. the generic finite-graph two-copy quadratic exponential bound of `Ordered` Appendix C /
   `Huang` Lemma 12.1 (`OrderedExpQuadMoment`, stated purely for an arbitrary finite zero-field
   ferromagnetic graph `F` and arbitrary symmetric entrywise nonnegative PSD matrix `B` with
   trace bound `Tr(B G_F B G_F) ≤ L²` and operator-norm bound `‖G_F^{1/2} B G_F^{1/2}‖_op ≤ λ`),
2. the homogeneous-cube upper bound `(J1)`: `F.pair vx vy ≤ C_J1 * criticalA (max (supDist x y) 1)`,
3. the band-loss trace bound `Tr(B G_F B G_F) ≤ C_tr * |I_bands|`, and
4. the block Cauchy–Schwarz / Schur operator-norm bound `‖G_F^{1/2} B G_F^{1/2}‖_op ≤ C_op`.

This module proves steps (2)–(4) unconditionally from `Stage1PublishedInputs Δ E δ` and combines
them with `OrderedExpQuadMoment` to discharge the two-copy loss estimate.
-/

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators ENNReal

namespace IsingOrderedGap.AppAFull

/-! ### 1. Generic Finite-Graph Two-Copy Quadratic Bound (`Ordered` App. C / `Huang` Lem. 12.1) -/

/-- **`Ordered` Lemma 5.2(iv) (`v5` Appendix C, adapting `Huang` Lemma 12.1):**
For ANY finite zero-field ferromagnetic graph `F : FiniteGraph V` and ANY symmetric entrywise
nonnegative positive-semidefinite matrix `B : V → V → ℝ`, writing `L2 ≥ Tr(B G_F B G_F)` and
`lam ≥ ‖G_F^{1/2} B G_F^{1/2}‖_op` (expressed without matrix square roots via
`∀ x, xᵀ B G_F B x ≤ lam * xᵀ B x`), for every `0 ≤ v` with `v * lam ≤ c_ord`:
`twoCopyMean F.J 0 (fun p => exp (v * ∑ u w, B u w * (F.pair u w - 2 * pqP p.1 p.2 u * pqP p.1 p.2 w)) ^ 2) ≤ C_ord * exp (C_ord * v^2 * L2)`. -/
def OrderedExpQuadMoment : Prop :=
  ∃ c_ord C_ord : ℝ, 0 < c_ord ∧ 1 ≤ C_ord ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] (F : FiniteGraph V)
      (B : V → V → ℝ) (L2 lam v : ℝ),
      (∀ u w, 0 ≤ B u w) →
      (∀ u w, B u w = B w u) →
      (∀ x : V → ℝ, 0 ≤ ∑ u : V, ∑ w : V, x u * B u w * x w) →
      0 ≤ L2 → 0 ≤ lam → 0 ≤ v → v * lam ≤ c_ord →
      (∑ u : V, ∑ v₁ : V, ∑ w : V, ∑ q : V,
        B u v₁ * F.pair v₁ w * B w q * F.pair q u) ≤ L2 →
      (∀ x : V → ℝ,
        ∑ u : V, ∑ v₁ : V, ∑ w : V, ∑ q : V,
          x u * B u v₁ * F.pair v₁ w * B w q * x q ≤
          lam * ∑ u : V, ∑ w : V, x u * B u w * x w) →
      twoCopyMean F.J (fun _ => 0)
        (fun p => Real.exp (v * ∑ u : V, ∑ w : V,
          B u w * (F.pair u w - 2 * pqP p.1 p.2 u * pqP p.1 p.2 w)) ^ 2) ≤
        C_ord * Real.exp (C_ord * v ^ 2 * L2)

/-! ### 2. Basic Lattice & Finset Helpers -/

private lemma supDist_symm_a5 (x y : Site) : supDist x y = supDist y x := by
  unfold supDist supNorm
  refine Finset.sup_congr rfl fun i _ => ?_
  have h : (x - y) i = -((y - x) i) := by simp [Pi.sub_apply]
  rw [h, Int.natAbs_neg]

private lemma supDist_triangle_a5 (x y z : Site) : supDist x z ≤ supDist x y + supDist y z := by
  unfold supDist supNorm
  refine Finset.sup_le fun i _ => ?_
  have h1 : ((x - y) i).natAbs ≤ Finset.univ.sup fun j : Fin 3 => ((x - y) j).natAbs :=
    Finset.le_sup (f := fun j : Fin 3 => ((x - y) j).natAbs) (Finset.mem_univ i)
  have h2 : ((y - z) i).natAbs ≤ Finset.univ.sup fun j : Fin 3 => ((y - z) j).natAbs :=
    Finset.le_sup (f := fun j : Fin 3 => ((y - z) j).natAbs) (Finset.mem_univ i)
  have hadd : (x - z) i = (x - y) i + (y - z) i := by simp [Pi.sub_apply]
  have h3 : ((x - z) i).natAbs ≤ ((x - y) i).natAbs + ((y - z) i).natAbs := by
    rw [hadd]; exact Int.natAbs_add_le _ _
  omega

private lemma supDist_pos_of_ne_a5 {x y : Site} (hxy : x ≠ y) : 1 ≤ supDist x y := by
  by_contra h0; push Not at h0
  apply hxy; funext i
  have hi : ((x - y) i).natAbs ≤ 0 :=
    (Finset.le_sup (f := fun j : Fin 3 => ((x - y) j).natAbs) (Finset.mem_univ i)).trans (Nat.le_of_lt_succ h0)
  have hsub : x i - y i = 0 := Int.natAbs_eq_zero.mp (Nat.le_zero.mp hi)
  omega

private lemma sum_union_le_a5 {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℝ)
    (hf : ∀ a, 0 ≤ f a) :
    (∑ a ∈ s ∪ t, f a) ≤ (∑ a ∈ s, f a) + (∑ a ∈ t, f a) := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hnn : 0 ≤ ∑ a ∈ s ∩ t, f a := Finset.sum_nonneg fun a _ => hf a
  linarith

private lemma sum_biUnion_le_a5 {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (t : ι → Finset α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    (∑ a ∈ s.biUnion t, f a) ≤ ∑ i ∈ s, ∑ a ∈ t i, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert hi]
      exact (sum_union_le_a5 (t i) (s.biUnion t) f hf).trans (add_le_add le_rfl ih)

private lemma sq_sum_le_card_mul_sum_sq_a5 {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ a ∈ s, f a) ^ 2 ≤ (s.card : ℝ) * ∑ a ∈ s, f a ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) f
  simpa using h

private lemma finiteGraph_pair_symm_a5 {V : Type*} [Fintype V] [DecidableEq V]
    (F : FiniteGraph V) (u w : V) : F.pair u w = F.pair w u := by
  unfold FiniteGraph.pair FiniteGraph.expect gibbsMean
  congr 1; exact Finset.sum_congr rfl fun σ _ => by ring

private lemma finiteGraph_pair_self_a5 {V : Type*} [Fintype V] [DecidableEq V]
    (F : FiniteGraph V) (u : V) : F.pair u u = 1 := by
  unfold FiniteGraph.pair FiniteGraph.expect
  have h1 : (fun σ : V → Bool => spin (σ u) * spin (σ u)) = fun _ => 1 := by
    funext σ; exact spin_mul_self _
  rw [h1, gibbsMean_const]

/-! ### 3. Single-Band Loss Matrix and Elementary Geometry of `bandCell` / `bandGridCorners` -/

/-- Single-band component `B_m` of `bandLossMat ι z ν₀ I_bands`. -/
noncomputable def bandLossMatOne {V : Type*} [Fintype V] [DecidableEq V]
    (ι : Site → Option V) (z : Site) (ν₀ : ℝ) (m : ℕ) : V → V → ℝ :=
  fun u w =>
    ∑ j ∈ Finset.range (Nat.log 2 m + 1),
      let s : ℕ := 2 ^ j
      (((s : ℝ) / (m : ℝ)) ^ (3 + ν₀) / criticalA m) *
        ∑ x ∈ bandGridCorners z m s,
          let B := bandCell x s
          let α : V → ℝ := fun v =>
            ∑ y ∈ B, if ι y = some v then uniformWeight B y else 0
          α u * α w

private lemma bandLossMat_eq_sum_one {V : Type*} [Fintype V] [DecidableEq V]
    (ι : Site → Option V) (z : Site) (ν₀ : ℝ) (I_bands : Finset ℕ) (u w : V) :
    bandLossMat ι z ν₀ I_bands u w = ∑ m ∈ I_bands, bandLossMatOne ι z ν₀ m u w := rfl

private lemma bandLossMatOne_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (ι : Site → Option V) (z : Site) (ν₀ : ℝ) (m : ℕ) (hAm : 0 < criticalA m) (u w : V) :
    0 ≤ bandLossMatOne ι z ν₀ m u w := by
  unfold bandLossMatOne
  refine Finset.sum_nonneg fun j _ =>
    mul_nonneg (div_nonneg (Real.rpow_nonneg (by positivity) _) hAm.le)
      (Finset.sum_nonneg fun c _ => mul_nonneg
        (Finset.sum_nonneg fun y _ => by unfold uniformWeight; split_ifs <;> positivity)
        (Finset.sum_nonneg fun y _ => by unfold uniformWeight; split_ifs <;> positivity))

private lemma bandLossMatOne_symm {V : Type*} [Fintype V] [DecidableEq V]
    (ι : Site → Option V) (z : Site) (ν₀ : ℝ) (m : ℕ) (u w : V) :
    bandLossMatOne ι z ν₀ m u w = bandLossMatOne ι z ν₀ m w u := by
  unfold bandLossMatOne
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only
  congr 1
  exact Finset.sum_congr rfl fun x _ => mul_comm (_ : ℝ) _

private lemma bandLossMat_symm {V : Type*} [Fintype V] [DecidableEq V]
    (ι : Site → Option V) (z : Site) (ν₀ : ℝ) (I_bands : Finset ℕ) (u w : V) :
    bandLossMat ι z ν₀ I_bands u w = bandLossMat ι z ν₀ I_bands w u := by
  simp_rw [bandLossMat_eq_sum_one]
  exact Finset.sum_congr rfl fun m _ => bandLossMatOne_symm ι z ν₀ m u w

private lemma bandLossMatOne_quad_eq {V : Type*} [Fintype V] [DecidableEq V]
    (ι : Site → Option V) (z : Site) (ν₀ : ℝ) (m : ℕ) (x : V → ℝ) :
    (∑ u : V, ∑ w : V, x u * bandLossMatOne ι z ν₀ m u w * x w) =
    ∑ j ∈ Finset.range (Nat.log 2 m + 1),
      (((2 ^ j : ℕ) : ℝ) / (m : ℝ)) ^ (3 + ν₀) / criticalA m *
        ∑ c ∈ bandGridCorners z m (2 ^ j),
          (∑ u : V, x u *
            ∑ y ∈ bandCell c (2 ^ j), if ι y = some u then uniformWeight (bandCell c (2 ^ j)) y else 0) ^ 2 := by
  let coeff (j : ℕ) : ℝ := (((2 ^ j : ℕ) : ℝ) / (m : ℝ)) ^ (3 + ν₀) / criticalA m
  let α (j : ℕ) (c : Site) (u : V) : ℝ :=
    ∑ y ∈ bandCell c (2 ^ j), if ι y = some u then uniformWeight (bandCell c (2 ^ j)) y else 0
  change (∑ u : V, ∑ w : V, x u * (∑ j ∈ Finset.range (Nat.log 2 m + 1), coeff j *
      ∑ c ∈ bandGridCorners z m (2 ^ j), α j c u * α j c w) * x w) =
    ∑ j ∈ Finset.range (Nat.log 2 m + 1), coeff j *
      ∑ c ∈ bandGridCorners z m (2 ^ j), (∑ u : V, x u * α j c u) ^ 2
  symm
  have hsq : ∀ j c, (∑ u : V, x u * α j c u) ^ 2 =
      ∑ u : V, ∑ w : V, x u * (α j c u * α j c w) * x w := by
    intro j c
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => by ring
  simp_rw [hsq]
  have hstep1 : ∀ j,
      coeff j * (∑ c ∈ bandGridCorners z m (2 ^ j), ∑ u : V, ∑ w : V, x u * (α j c u * α j c w) * x w) =
      ∑ u : V, ∑ w : V, coeff j * ∑ c ∈ bandGridCorners z m (2 ^ j), x u * (α j c u * α j c w) * x w := by
    intro j
    rw [Finset.sum_comm]
    have h2 : ∀ u : V, (∑ c ∈ bandGridCorners z m (2 ^ j), ∑ w : V, x u * (α j c u * α j c w) * x w) =
        ∑ w : V, ∑ c ∈ bandGridCorners z m (2 ^ j), x u * (α j c u * α j c w) * x w := fun _ => Finset.sum_comm
    simp_rw [h2, Finset.mul_sum]
  simp_rw [hstep1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  calc coeff j * ∑ c ∈ bandGridCorners z m (2 ^ j), x u * (α j c u * α j c w) * x w
      = ∑ c ∈ bandGridCorners z m (2 ^ j), coeff j * (x u * (α j c u * α j c w) * x w) :=
        Finset.mul_sum _ _ _
    _ = ∑ c ∈ bandGridCorners z m (2 ^ j), (x u * coeff j * x w) * (α j c u * α j c w) :=
        Finset.sum_congr rfl fun c _ => by ring
    _ = (x u * coeff j * x w) * ∑ c ∈ bandGridCorners z m (2 ^ j), α j c u * α j c w :=
        (Finset.mul_sum _ _ _).symm
    _ = x u * (coeff j * ∑ c ∈ bandGridCorners z m (2 ^ j), α j c u * α j c w) * x w := by ring

private lemma bandLossMatOne_quad_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (ι : Site → Option V) (z : Site) (ν₀ : ℝ) (m : ℕ) (hAm : 0 < criticalA m) (x : V → ℝ) :
    0 ≤ ∑ u : V, ∑ w : V, x u * bandLossMatOne ι z ν₀ m u w * x w := by
  rw [bandLossMatOne_quad_eq]
  refine Finset.sum_nonneg fun j _ =>
    mul_nonneg (div_nonneg (Real.rpow_nonneg (by positivity) _) hAm.le)
      (Finset.sum_nonneg fun c _ => sq_nonneg _)

private lemma bandCell_card (c : Site) (s : ℕ) : (bandCell c s).card = s ^ 3 := by
  unfold bandCell
  rw [Fintype.card_piFinset]
  have h1 : ∀ i : Fin 3, (Finset.Ico (c i) (c i + (s : ℤ))).card = s := fun i => by
    rw [Int.card_Ico]; omega
  simp_rw [h1]
  simp

private lemma bandCell_disjoint_of_corners {z c₁ c₂ : Site} {m s : ℕ}
    (h₁ : c₁ ∈ bandGridCorners z m s) (h₂ : c₂ ∈ bandGridCorners z m s) (hne : c₁ ≠ c₂) :
    Disjoint (bandCell c₁ s) (bandCell c₂ s) := by
  rw [Finset.disjoint_left]
  intro y hy₁ hy₂
  apply hne
  funext i
  have hd₁ : (s : ℤ) ∣ c₁ i - z i := (Finset.mem_filter.mp h₁).2.1 i
  have hd₂ : (s : ℤ) ∣ c₂ i - z i := (Finset.mem_filter.mp h₂).2.1 i
  have hd : (s : ℤ) ∣ c₁ i - c₂ i := by
    have hsub : c₁ i - c₂ i = (c₁ i - z i) - (c₂ i - z i) := by ring
    rw [hsub]
    exact dvd_sub hd₁ hd₂
  obtain ⟨k, hk⟩ := hd
  have h1 := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hy₁ i)
  have h2 := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hy₂ i)
  have hlt : -(s : ℤ) < c₁ i - c₂ i ∧ c₁ i - c₂ i < (s : ℤ) := ⟨by omega, by omega⟩
  rw [hk] at hlt
  have hk0 : k = 0 := by nlinarith
  rw [hk0, mul_zero] at hk
  omega

private lemma card_closedCube_eq (z : Site) (k : ℕ) :
    (closedCube z k).card = (2 * k + 1) ^ 3 := by
  unfold closedCube
  rw [Fintype.card_piFinset]
  have h1 : ∀ i : Fin 3, (Finset.Icc (z i - (k : ℤ)) (z i + (k : ℤ))).card = 2 * k + 1 := fun i => by
    rw [Int.card_Icc]; omega
  simp_rw [h1]
  simp

private lemma bandGridCorners_card_mul_le (z : Site) {m s : ℕ} (hm : 1 ≤ m) :
    ((bandGridCorners z m s).card : ℝ) * (s : ℝ) ^ 3 ≤ (13 * (m : ℝ)) ^ 3 := by
  have hdisj : Set.PairwiseDisjoint (bandGridCorners z m s : Set Site) (fun c => bandCell c s) :=
    fun c₁ h₁ c₂ h₂ hne => bandCell_disjoint_of_corners h₁ h₂ hne
  have hsub : (bandGridCorners z m s).biUnion (fun c => bandCell c s) ⊆ closedCube z (6 * m) := by
    intro y hy
    obtain ⟨c, hc, hyc⟩ := Finset.mem_biUnion.mp hy
    exact (Finset.mem_sdiff.mp ((Finset.mem_filter.mp hc).2.2 hyc)).1
  have hcard_le : ((bandGridCorners z m s).biUnion (fun c => bandCell c s)).card ≤
      (closedCube z (6 * m)).card := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj] at hcard_le
  simp_rw [bandCell_card, Finset.sum_const, smul_eq_mul] at hcard_le
  rw [card_closedCube_eq] at hcard_le
  have hcast : ((bandGridCorners z m s).card : ℝ) * (s : ℝ) ^ 3 ≤ ((2 * (6 * m) + 1 : ℕ) : ℝ) ^ 3 := by
    exact_mod_cast hcard_le
  have hm_ge : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have h13 : ((2 * (6 * m) + 1 : ℕ) : ℝ) ≤ 13 * (m : ℝ) := by push_cast; linarith
  exact hcast.trans (pow_le_pow_left₀ (by positivity) h13 3)

private lemma dyadic_rpow_sum_le {ν₀ : ℝ} (hν₀ : 0 < ν₀) {m : ℕ} (hm : 1 ≤ m) :
    (∑ j ∈ Finset.range (Nat.log 2 m + 1), (((2 ^ j : ℕ) : ℝ) / (m : ℝ)) ^ ν₀) ≤
      (2 : ℝ) ^ ν₀ / ((2 : ℝ) ^ ν₀ - 1) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  set K := Nat.log 2 m
  have h2K_le : ((2 ^ K : ℕ) : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : m ≠ 0)
  have h2K_pos : (0 : ℝ) < ((2 ^ K : ℕ) : ℝ) := by positivity
  let q : ℝ := (2 : ℝ) ^ (-ν₀)
  have hq_pos : 0 < q := Real.rpow_pos_of_pos two_pos _
  have hq_lt1 : q < 1 := by
    dsimp [q]; simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two (neg_lt_zero.mpr hν₀)
  have hterm : ∀ j ∈ Finset.range (K + 1),
      (((2 ^ j : ℕ) : ℝ) / (m : ℝ)) ^ ν₀ ≤ q ^ (K - j) := by
    intro j hj
    have hjK : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hrat : ((2 ^ j : ℕ) : ℝ) / (m : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) / ((2 ^ K : ℕ) : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) h2K_pos h2K_le
    have hpow_rat : ((2 ^ j : ℕ) : ℝ) / ((2 ^ K : ℕ) : ℝ) = ((2 : ℝ) ^ (K - j))⁻¹ := by
      push_cast
      have hsplit : (2 : ℝ) ^ K = (2 : ℝ) ^ j * (2 : ℝ) ^ (K - j) := by
        rw [← pow_add, Nat.add_sub_of_le hjK]
      rw [hsplit]; field_simp
    calc (((2 ^ j : ℕ) : ℝ) / (m : ℝ)) ^ ν₀
        ≤ (((2 ^ j : ℕ) : ℝ) / ((2 ^ K : ℕ) : ℝ)) ^ ν₀ :=
          Real.rpow_le_rpow (by positivity) hrat hν₀.le
      _ = (((2 : ℝ) ^ (K - j))⁻¹) ^ ν₀ := by rw [hpow_rat]
      _ = q ^ (K - j) := by
          dsimp [q]
          rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
            ← Real.rpow_natCast (2 : ℝ) (K - j), ← Real.rpow_mul two_pos.le,
            ← Real.rpow_natCast ((2 : ℝ) ^ (-ν₀)) (K - j), ← Real.rpow_mul two_pos.le]
          congr 1; ring
  have hsum_le : (∑ j ∈ Finset.range (K + 1), (((2 ^ j : ℕ) : ℝ) / (m : ℝ)) ^ ν₀) ≤
      ∑ t ∈ Finset.range (K + 1), q ^ t := by
    calc _ ≤ ∑ j ∈ Finset.range (K + 1), q ^ (K - j) := Finset.sum_le_sum hterm
      _ = ∑ t ∈ Finset.range (K + 1), q ^ t := by
          refine Finset.sum_bij (fun j _ => K - j) ?_ ?_ ?_ ?_
          · intro j hj; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
          · intro j₁ h₁ j₂ h₂ heq
            have := Finset.mem_range.mp h₁; have := Finset.mem_range.mp h₂; omega
          · intro t ht
            exact ⟨K - t, Finset.mem_range.mpr (by have := Finset.mem_range.mp ht; omega),
              by have := Finset.mem_range.mp ht; omega⟩
          · intro _ _; rfl
  have hgeom : (∑ t ∈ Finset.range (K + 1), q ^ t) ≤ (1 - q)⁻¹ := by
    rw [geom_sum_eq hq_lt1.ne]
    have h1q : 0 < 1 - q := sub_pos.mpr hq_lt1
    have hnum : 1 - q ^ (K + 1) ≤ 1 := by linarith [pow_nonneg hq_pos.le (K + 1)]
    have hrew : (q ^ (K + 1) - 1) / (q - 1) = (1 - q ^ (K + 1)) / (1 - q) := by
      field_simp [h1q.ne', (sub_ne_zero.mpr hq_lt1.ne)]; ring
    rw [hrew, inv_eq_one_div]
    exact div_le_div_of_nonneg_right hnum h1q.le
  have h1q_eq : (1 - q)⁻¹ = (2 : ℝ) ^ ν₀ / ((2 : ℝ) ^ ν₀ - 1) := by
    dsimp [q]
    have h2ν : 0 < (2 : ℝ) ^ ν₀ := Real.rpow_pos_of_pos two_pos ν₀
    have h2ν_gt1 : 1 < (2 : ℝ) ^ ν₀ := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hν₀
    rw [Real.rpow_neg two_pos.le]
    field_simp [h2ν.ne', (sub_pos.mpr h2ν_gt1).ne']
  exact (hsum_le.trans hgeom).trans_eq h1q_eq

private lemma bandLossMatOne_entry_sum_le {V : Type*} [Fintype V] [DecidableEq V]
    (ι : Site → Option V) (z : Site) {ν₀ : ℝ} (hν₀ : 0 < ν₀) {m : ℕ} (hm : 1 ≤ m)
    (hAm : 0 < criticalA m) :
    (∑ u : V, ∑ w : V, bandLossMatOne ι z ν₀ m u w) ≤
      (13 ^ 3 * ((2 : ℝ) ^ ν₀ / ((2 : ℝ) ^ ν₀ - 1))) / criticalA m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hα_sum : ∀ (B : Finset Site) (hB : B.Nonempty),
      (∑ u : V, ∑ y ∈ B, if ι y = some u then uniformWeight B y else 0) ≤ 1 := by
    intro B hB
    rw [Finset.sum_comm]
    calc ∑ y ∈ B, ∑ u : V, (if ι y = some u then uniformWeight B y else 0)
        ≤ ∑ y ∈ B, uniformWeight B y := by
          refine Finset.sum_le_sum fun y _ => ?_
          cases hιy : ι y with
          | none =>
              have : (∑ u : V, if (none : Option V) = some u then uniformWeight B y else 0) = 0 := by simp
              rw [this]; unfold uniformWeight; positivity
          | some vy =>
              rw [Finset.sum_eq_single vy
                (fun u _ hu => by
                  have hne : (some vy : Option V) ≠ some u := fun h => hu (Option.some.inj h).symm
                  simp [hne])
                (fun h => absurd (Finset.mem_univ _) h)]
              simp
      _ = 1 := by
          have h1 : (∑ y ∈ B, uniformWeight B y) = ∑ _y ∈ B, ((B.card : ℝ)⁻¹) :=
            Finset.sum_congr rfl fun y hy => by unfold uniformWeight; simp [hy]
          rw [h1, Finset.sum_const, nsmul_eq_mul,
            mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hB.card_pos.ne')]
  unfold bandLossMatOne
  have hswap :
      (∑ u : V, ∑ w : V, ∑ j ∈ Finset.range (Nat.log 2 m + 1),
        (((2 ^ j : ℕ) : ℝ) / (m : ℝ)) ^ (3 + ν₀) / criticalA m *
          ∑ c ∈ bandGridCorners z m (2 ^ j),
            (∑ y ∈ bandCell c (2 ^ j), if ι y = some u then uniformWeight (bandCell c (2 ^ j)) y else 0) *
            (∑ y ∈ bandCell c (2 ^ j), if ι y = some w then uniformWeight (bandCell c (2 ^ j)) y else 0)) =
      ∑ j ∈ Finset.range (Nat.log 2 m + 1),
        (((2 ^ j : ℕ) : ℝ) / (m : ℝ)) ^ (3 + ν₀) / criticalA m *
          ∑ c ∈ bandGridCorners z m (2 ^ j),
            (∑ u : V, ∑ y ∈ bandCell c (2 ^ j), if ι y = some u then uniformWeight (bandCell c (2 ^ j)) y else 0) *
            (∑ w : V, ∑ y ∈ bandCell c (2 ^ j), if ι y = some w then uniformWeight (bandCell c (2 ^ j)) y else 0) := by
    have h1 : ∀ u : V,
        (∑ w : V, ∑ j ∈ Finset.range (Nat.log 2 m + 1),
          (((2 ^ j : ℕ) : ℝ) / (m : ℝ)) ^ (3 + ν₀) / criticalA m *
            ∑ c ∈ bandGridCorners z m (2 ^ j),
              (∑ y ∈ bandCell c (2 ^ j), if ι y = some u then uniformWeight (bandCell c (2 ^ j)) y else 0) *
              (∑ y ∈ bandCell c (2 ^ j), if ι y = some w then uniformWeight (bandCell c (2 ^ j)) y else 0)) =
        ∑ j ∈ Finset.range (Nat.log 2 m + 1),
          (((2 ^ j : ℕ) : ℝ) / (m : ℝ)) ^ (3 + ν₀) / criticalA m *
            ∑ c ∈ bandGridCorners z m (2 ^ j),
              (∑ y ∈ bandCell c (2 ^ j), if ι y = some u then uniformWeight (bandCell c (2 ^ j)) y else 0) *
              (∑ w : V, ∑ y ∈ bandCell c (2 ^ j), if ι y = some w then uniformWeight (bandCell c (2 ^ j)) y else 0) := by
      intro u
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun c _ => (Finset.mul_sum _ _ _).symm
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun c _ => (Finset.sum_mul _ _ _).symm
  rw [hswap]
  have hstep : ∀ j ∈ Finset.range (Nat.log 2 m + 1),
      (((2 ^ j : ℕ) : ℝ) / (m : ℝ)) ^ (3 + ν₀) / criticalA m *
        (∑ c ∈ bandGridCorners z m (2 ^ j),
          (∑ u : V, ∑ y ∈ bandCell c (2 ^ j), if ι y = some u then uniformWeight (bandCell c (2 ^ j)) y else 0) *
          (∑ w : V, ∑ y ∈ bandCell c (2 ^ j), if ι y = some w then uniformWeight (bandCell c (2 ^ j)) y else 0)) ≤
      (13 ^ 3 / criticalA m) * (((2 ^ j : ℕ) : ℝ) / (m : ℝ)) ^ ν₀ := by
    intro j _
    set s : ℕ := 2 ^ j
    have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
    have hcell_ne : ∀ c : Site, (bandCell c s).Nonempty := fun c =>
      Finset.card_pos.mp (by rw [bandCell_card]; positivity)
    have hinner : (∑ c ∈ bandGridCorners z m s,
        (∑ u : V, ∑ y ∈ bandCell c s, if ι y = some u then uniformWeight (bandCell c s) y else 0) *
        (∑ w : V, ∑ y ∈ bandCell c s, if ι y = some w then uniformWeight (bandCell c s) y else 0)) ≤
        ((bandGridCorners z m s).card : ℝ) := by
      calc _ ≤ ∑ _c ∈ bandGridCorners z m s, (1 : ℝ) := by
            refine Finset.sum_le_sum fun c _ => ?_
            have h1 := hα_sum (bandCell c s) (hcell_ne c)
            have hnn : 0 ≤ ∑ u : V, ∑ y ∈ bandCell c s,
                if ι y = some u then uniformWeight (bandCell c s) y else 0 :=
              Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
                unfold uniformWeight; split_ifs <;> positivity
            nlinarith
        _ = ((bandGridCorners z m s).card : ℝ) := by simp
    have hcard_bound : (((s : ℝ) / (m : ℝ)) ^ (3 : ℝ)) * ((bandGridCorners z m s).card : ℝ) ≤ 13 ^ 3 := by
      have hcb := bandGridCorners_card_mul_le z (s := s) hm
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow,
        div_mul_eq_mul_div, div_le_iff₀ (pow_pos hm_pos 3)]
      linarith [show (13 * (m : ℝ)) ^ 3 = 13 ^ 3 * (m : ℝ) ^ 3 by ring]
    have hsplit_rpow : ((s : ℝ) / (m : ℝ)) ^ (3 + ν₀) =
        ((s : ℝ) / (m : ℝ)) ^ (3 : ℝ) * ((s : ℝ) / (m : ℝ)) ^ ν₀ :=
      Real.rpow_add (div_pos hs_pos hm_pos) 3 ν₀
    calc (((s : ℝ) / (m : ℝ)) ^ (3 + ν₀) / criticalA m) * _
        ≤ (((s : ℝ) / (m : ℝ)) ^ (3 + ν₀) / criticalA m) * ((bandGridCorners z m s).card : ℝ) :=
          mul_le_mul_of_nonneg_left hinner (div_nonneg (Real.rpow_nonneg (by positivity) _) hAm.le)
      _ = ((((s : ℝ) / (m : ℝ)) ^ (3 : ℝ) * ((bandGridCorners z m s).card : ℝ)) / criticalA m) *
            ((s : ℝ) / (m : ℝ)) ^ ν₀ := by rw [hsplit_rpow]; ring
      _ ≤ (13 ^ 3 / criticalA m) * ((s : ℝ) / (m : ℝ)) ^ ν₀ :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcard_bound hAm.le)
            (Real.rpow_nonneg (by positivity) _)
  calc _ ≤ ∑ j ∈ Finset.range (Nat.log 2 m + 1),
          (13 ^ 3 / criticalA m) * (((2 ^ j : ℕ) : ℝ) / (m : ℝ)) ^ ν₀ := Finset.sum_le_sum hstep
    _ = (13 ^ 3 / criticalA m) *
          ∑ j ∈ Finset.range (Nat.log 2 m + 1), (((2 ^ j : ℕ) : ℝ) / (m : ℝ)) ^ ν₀ :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (13 ^ 3 / criticalA m) * ((2 : ℝ) ^ ν₀ / ((2 : ℝ) ^ ν₀ - 1)) :=
        mul_le_mul_of_nonneg_left (dyadic_rpow_sum_le hν₀ hm) (by positivity)
    _ = (13 ^ 3 * ((2 : ℝ) ^ ν₀ / ((2 : ℝ) ^ ν₀ - 1))) / criticalA m := by ring

/-! ### 4. Dyadic Shell Sum -/

private lemma card_closedCube_shell_le (y₁ : Site) {k : ℕ} (hk : 1 ≤ k) :
    ((closedCube y₁ k \ closedCube y₁ (k - 1)).card : ℝ) ≤ 26 * (k : ℝ) ^ 2 := by
  have hsub : closedCube y₁ (k - 1) ⊆ closedCube y₁ k :=
    AppA1Local261GProof.closedCube_mono y₁ (by omega)
  rw [Finset.card_sdiff_of_subset hsub, card_closedCube_eq, card_closedCube_eq]
  have hle_nat : (2 * (k - 1) + 1) ^ 3 ≤ (2 * k + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  rw [Nat.cast_sub hle_nat]
  push_cast
  have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hk
  rw [hk1]
  have hk_ge : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  nlinarith

private lemma sum_rpow_neg_le_dyadic {α : ℝ} (hα_lt : α < 0) (hα_gt : -1 < α)
    {M : ℕ} (hM : 1 ≤ M) :
    (∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ α) ≤
      ((2 : ℝ) ^ (1 + α) / ((2 : ℝ) ^ (1 + α) - 1)) * (M : ℝ) ^ (1 + α) := by
  have h1α : 0 < 1 + α := by linarith
  have h2_gt1 : 1 < (2 : ℝ) ^ (1 + α) := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two h1α
  set T := Nat.log 2 M
  let blk (t : ℕ) : Finset ℕ := Finset.Ico (2 ^ t) (2 ^ (t + 1))
  have hcov : Finset.Icc 1 M ⊆ (Finset.range (T + 1)).biUnion blk := by
    intro k hk
    have hk1 := (Finset.mem_Icc.mp hk).1
    have hkM := (Finset.mem_Icc.mp hk).2
    refine Finset.mem_biUnion.mpr ⟨Nat.log 2 k, Finset.mem_range.mpr ?_, Finset.mem_Ico.mpr ?_⟩
    · exact Nat.lt_succ_of_le (Nat.log_mono_right hkM)
    · exact ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self one_lt_two k⟩
  have hsum_le : (∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ α) ≤
      ∑ t ∈ Finset.range (T + 1), ∑ k ∈ blk t, (k : ℝ) ^ α :=
    (Finset.sum_le_sum_of_subset_of_nonneg hcov fun k _ _ => Real.rpow_nonneg (Nat.cast_nonneg k) _).trans
      (sum_biUnion_le_a5 (Finset.range (T + 1)) blk (fun k => (k : ℝ) ^ α) fun k =>
        Real.rpow_nonneg (Nat.cast_nonneg k) _)
  have hblock : ∀ t : ℕ, (∑ k ∈ blk t, (k : ℝ) ^ α) ≤ ((2 : ℝ) ^ (1 + α)) ^ t := by
    intro t
    have h2t_pos : (0 : ℝ) < ((2 ^ t : ℕ) : ℝ) := by positivity
    have hpt : ∀ k ∈ blk t, (k : ℝ) ^ α ≤ ((2 ^ t : ℕ) : ℝ) ^ α := fun k hk =>
      Real.rpow_le_rpow_of_nonpos h2t_pos (by exact_mod_cast (Finset.mem_Ico.mp hk).1) hα_lt.le
    calc (∑ k ∈ blk t, (k : ℝ) ^ α)
        ≤ ∑ _k ∈ blk t, ((2 ^ t : ℕ) : ℝ) ^ α := Finset.sum_le_sum hpt
      _ = ((blk t).card : ℝ) * ((2 ^ t : ℕ) : ℝ) ^ α := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((2 ^ t : ℕ) : ℝ) * ((2 ^ t : ℕ) : ℝ) ^ α := by
          congr 1; dsimp [blk]; rw [Nat.card_Ico]
          exact_mod_cast (show 2 ^ (t + 1) - 2 ^ t = 2 ^ t by rw [pow_succ]; omega)
      _ = ((2 : ℝ) ^ (1 + α)) ^ t := by
          push_cast
          rw [← Real.rpow_natCast (2 : ℝ) t, ← Real.rpow_mul two_pos.le,
            ← Real.rpow_add two_pos, ← Real.rpow_natCast ((2 : ℝ) ^ (1 + α)) t,
            ← Real.rpow_mul two_pos.le]
          congr 1; ring
  have hgeom : (∑ t ∈ Finset.range (T + 1), ((2 : ℝ) ^ (1 + α)) ^ t) ≤
      ((2 : ℝ) ^ (1 + α) / ((2 : ℝ) ^ (1 + α) - 1)) * (M : ℝ) ^ (1 + α) := by
    rw [geom_sum_eq h2_gt1.ne']
    have hden : 0 < (2 : ℝ) ^ (1 + α) - 1 := sub_pos.mpr h2_gt1
    have h2T_le : ((2 ^ T : ℕ) : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : M ≠ 0)
    have hpow_le : ((2 : ℝ) ^ (1 + α)) ^ T ≤ (M : ℝ) ^ (1 + α) := by
      have heq : ((2 : ℝ) ^ (1 + α)) ^ T = ((2 ^ T : ℕ) : ℝ) ^ (1 + α) := by
        push_cast
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 + α)) T, ← Real.rpow_mul two_pos.le,
          ← Real.rpow_natCast (2 : ℝ) T, ← Real.rpow_mul two_pos.le]
        congr 1; ring
      rw [heq]; exact Real.rpow_le_rpow (by positivity) h2T_le h1α.le
    calc (((2 : ℝ) ^ (1 + α)) ^ (T + 1) - 1) / ((2 : ℝ) ^ (1 + α) - 1)
        ≤ ((2 : ℝ) ^ (1 + α)) ^ (T + 1) / ((2 : ℝ) ^ (1 + α) - 1) :=
          div_le_div_of_nonneg_right (by linarith) hden.le
      _ = ((2 : ℝ) ^ (1 + α) / ((2 : ℝ) ^ (1 + α) - 1)) * ((2 : ℝ) ^ (1 + α)) ^ T := by
          rw [pow_succ]; ring
      _ ≤ ((2 : ℝ) ^ (1 + α) / ((2 : ℝ) ^ (1 + α) - 1)) * (M : ℝ) ^ (1 + α) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
  exact (hsum_le.trans (Finset.sum_le_sum fun t _ => hblock t)).trans hgeom

/-! ### 5. Generic Bilinear Trace & Block Cauchy–Schwarz Identities -/

/-- Exact trace expansion for any two rank-one sums `A = ∑_{p ∈ I₁} c₁(p) α₁(p) ⊗ α₁(p)` and
`B = ∑_{q ∈ I₂} c₂(q) α₂(q) ⊗ α₂(q)`. -/
private lemma rankOne_trace_eq {V ι₁ ι₂ : Type*} [Fintype V] [DecidableEq V]
    (F : FiniteGraph V) (I₁ : Finset ι₁) (I₂ : Finset ι₂)
    (c₁ : ι₁ → ℝ) (c₂ : ι₂ → ℝ) (α₁ : ι₁ → V → ℝ) (α₂ : ι₂ → V → ℝ) :
    (∑ u : V, ∑ v₁ : V, ∑ w : V, ∑ q : V,
      (∑ p₁ ∈ I₁, c₁ p₁ * (α₁ p₁ u * α₁ p₁ v₁)) * F.pair v₁ w *
      (∑ p₂ ∈ I₂, c₂ p₂ * (α₂ p₂ w * α₂ p₂ q)) * F.pair q u) =
    ∑ p₁ ∈ I₁, ∑ p₂ ∈ I₂, c₁ p₁ * c₂ p₂ * (F.pairMeasure (α₁ p₁) (α₂ p₂)) ^ 2 := by
  symm
  have hterm : ∀ p₁ p₂,
      c₁ p₁ * c₂ p₂ * (F.pairMeasure (α₁ p₁) (α₂ p₂)) ^ 2 =
      ∑ u : V, ∑ v₁ : V, ∑ w : V, ∑ q : V,
        (c₁ p₁ * (α₁ p₁ u * α₁ p₁ v₁)) * F.pair v₁ w * (c₂ p₂ * (α₂ p₂ w * α₂ p₂ q)) * F.pair q u := by
    intro p₁ p₂
    unfold FiniteGraph.pairMeasure
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    have hpull_u : ∀ v₁ : V,
        c₁ p₁ * c₂ p₂ * ((∑ w : V, α₁ p₁ v₁ * α₂ p₂ w * F.pair v₁ w) *
          ∑ u : V, ∑ q : V, α₁ p₁ u * α₂ p₂ q * F.pair u q) =
        ∑ u : V, c₁ p₁ * c₂ p₂ * ((∑ w : V, α₁ p₁ v₁ * α₂ p₂ w * F.pair v₁ w) *
          ∑ q : V, α₁ p₁ u * α₂ p₂ q * F.pair u q) := by
      intro v₁
      rw [Finset.mul_sum, Finset.mul_sum]
    simp_rw [hpull_u]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v₁ _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [finiteGraph_pair_symm_a5 F q u]; ring
  simp_rw [hterm]
  have hswap : ∀ (g : ι₁ → ι₂ → V → ℝ),
      (∑ p₁ ∈ I₁, ∑ p₂ ∈ I₂, ∑ a : V, g p₁ p₂ a) =
      ∑ a : V, ∑ p₁ ∈ I₁, ∑ p₂ ∈ I₂, g p₁ p₂ a := fun g => by
    have h1 : ∀ p₁, (∑ p₂ ∈ I₂, ∑ a : V, g p₁ p₂ a) = ∑ a : V, ∑ p₂ ∈ I₂, g p₁ p₂ a :=
      fun _ => Finset.sum_comm
    simp_rw [h1]; exact Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [hswap]
  refine Finset.sum_congr rfl fun v₁ _ => ?_
  rw [hswap]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [hswap]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p₁ _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]

/-- Exact bilinear expansion `xᵀ A G_F B x = ∑_{p₁, p₂} y₁(p₁) y₂(p₂) K(p₁, p₂)` for two
nonnegative rank-one sums. -/
private lemma rankOne_block_cs {V ι₁ ι₂ : Type*} [Fintype V] [DecidableEq V]
    (F : FiniteGraph V) (I₁ : Finset ι₁) (I₂ : Finset ι₂)
    (c₁ : ι₁ → ℝ) (c₂ : ι₂ → ℝ) (hc₁ : ∀ p ∈ I₁, 0 ≤ c₁ p) (hc₂ : ∀ p ∈ I₂, 0 ≤ c₂ p)
    (α₁ : ι₁ → V → ℝ) (α₂ : ι₂ → V → ℝ) (x : V → ℝ) :
    let A (u w : V) : ℝ := ∑ p₁ ∈ I₁, c₁ p₁ * (α₁ p₁ u * α₁ p₁ w)
    let B (u w : V) : ℝ := ∑ p₂ ∈ I₂, c₂ p₂ * (α₂ p₂ u * α₂ p₂ w)
    (∑ u : V, ∑ v₁ : V, ∑ w : V, ∑ q : V, x u * A u v₁ * F.pair v₁ w * B w q * x q) ≤
    √(∑ u : V, ∑ v₁ : V, ∑ w : V, ∑ q : V, A u v₁ * F.pair v₁ w * B w q * F.pair q u) *
      √(∑ u : V, ∑ w : V, x u * A u w * x w) *
      √(∑ u : V, ∑ w : V, x u * B u w * x w) := by
  intro A B
  let y₁ (p₁ : ι₁) : ℝ := √(c₁ p₁) * ∑ u : V, α₁ p₁ u * x u
  let y₂ (p₂ : ι₂) : ℝ := √(c₂ p₂) * ∑ q : V, α₂ p₂ q * x q
  let K (p₁ : ι₁) (p₂ : ι₂) : ℝ := √(c₁ p₁) * √(c₂ p₂) * F.pairMeasure (α₁ p₁) (α₂ p₂)
  have hE1 : (∑ u : V, ∑ w : V, x u * A u w * x w) = ∑ p₁ ∈ I₁, y₁ p₁ ^ 2 := by
    symm
    have h1 : ∀ p₁ ∈ I₁, y₁ p₁ ^ 2 = ∑ u : V, ∑ w : V, x u * (c₁ p₁ * (α₁ p₁ u * α₁ p₁ w)) * x w := by
      intro p₁ hp₁
      dsimp [y₁]; rw [mul_pow, Real.sq_sqrt (hc₁ p₁ hp₁), sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    dsimp [A]; rw [Finset.mul_sum, Finset.sum_mul]
  have hE2 : (∑ u : V, ∑ w : V, x u * B u w * x w) = ∑ p₂ ∈ I₂, y₂ p₂ ^ 2 := by
    symm
    have h1 : ∀ p₂ ∈ I₂, y₂ p₂ ^ 2 = ∑ u : V, ∑ w : V, x u * (c₂ p₂ * (α₂ p₂ u * α₂ p₂ w)) * x w := by
      intro p₂ hp₂
      dsimp [y₂]; rw [mul_pow, Real.sq_sqrt (hc₂ p₂ hp₂), sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    dsimp [B]; rw [Finset.mul_sum, Finset.sum_mul]
  have hTr : (∑ u : V, ∑ v₁ : V, ∑ w : V, ∑ q : V, A u v₁ * F.pair v₁ w * B w q * F.pair q u) =
      ∑ p₁ ∈ I₁, ∑ p₂ ∈ I₂, K p₁ p₂ ^ 2 := by
    rw [rankOne_trace_eq F I₁ I₂ c₁ c₂ α₁ α₂]
    refine Finset.sum_congr rfl fun p₁ hp₁ => Finset.sum_congr rfl fun p₂ hp₂ => ?_
    dsimp [K]; rw [mul_pow, mul_pow, Real.sq_sqrt (hc₁ p₁ hp₁), Real.sq_sqrt (hc₂ p₂ hp₂)]
  have hLHS : (∑ u : V, ∑ v₁ : V, ∑ w : V, ∑ q : V, x u * A u v₁ * F.pair v₁ w * B w q * x q) =
      ∑ p₁ ∈ I₁, ∑ p₂ ∈ I₂, K p₁ p₂ * (y₁ p₁ * y₂ p₂) := by
    symm
    have h1 : ∀ p₁ ∈ I₁, ∀ p₂ ∈ I₂,
        K p₁ p₂ * (y₁ p₁ * y₂ p₂) =
        ∑ u : V, ∑ v₁ : V, ∑ w : V, ∑ q : V,
          x u * (c₁ p₁ * (α₁ p₁ u * α₁ p₁ v₁)) * F.pair v₁ w * (c₂ p₂ * (α₂ p₂ w * α₂ p₂ q)) * x q := by
      intro p₁ hp₁ p₂ hp₂
      dsimp [K, y₁, y₂, FiniteGraph.pairMeasure]
      have hsq1 : √(c₁ p₁) * √(c₁ p₁) = c₁ p₁ := Real.mul_self_sqrt (hc₁ p₁ hp₁)
      have hsq2 : √(c₂ p₂) * √(c₂ p₂) = c₂ p₂ := Real.mul_self_sqrt (hc₂ p₂ hp₂)
      calc (√(c₁ p₁) * √(c₂ p₂) * ∑ v₁ : V, ∑ w : V, α₁ p₁ v₁ * α₂ p₂ w * F.pair v₁ w) *
            (√(c₁ p₁) * (∑ u : V, α₁ p₁ u * x u) * (√(c₂ p₂) * ∑ q : V, α₂ p₂ q * x q))
          = (√(c₁ p₁) * √(c₁ p₁)) * (√(c₂ p₂) * √(c₂ p₂)) *
            ((∑ u : V, α₁ p₁ u * x u) * ((∑ v₁ : V, ∑ w : V, α₁ p₁ v₁ * α₂ p₂ w * F.pair v₁ w) *
              (∑ q : V, α₂ p₂ q * x q))) := by ring
        _ = c₁ p₁ * c₂ p₂ *
            ((∑ u : V, α₁ p₁ u * x u) * ((∑ v₁ : V, ∑ w : V, α₁ p₁ v₁ * α₂ p₂ w * F.pair v₁ w) *
              (∑ q : V, α₂ p₂ q * x q))) := by rw [hsq1, hsq2]
        _ = _ := by
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun v₁ _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => by ring
    rw [Finset.sum_congr rfl fun p₁ hp₁ => Finset.sum_congr rfl fun p₂ hp₂ => h1 p₁ hp₁ p₂ hp₂]
    have hswap : ∀ (g : ι₁ → ι₂ → V → ℝ),
        (∑ p₁ ∈ I₁, ∑ p₂ ∈ I₂, ∑ a : V, g p₁ p₂ a) =
        ∑ a : V, ∑ p₁ ∈ I₁, ∑ p₂ ∈ I₂, g p₁ p₂ a := fun g => by
      have h' : ∀ p₁, (∑ p₂ ∈ I₂, ∑ a : V, g p₁ p₂ a) = ∑ a : V, ∑ p₂ ∈ I₂, g p₁ p₂ a :=
        fun _ => Finset.sum_comm
      simp_rw [h']; exact Finset.sum_comm
    rw [hswap]; refine Finset.sum_congr rfl fun u _ => ?_
    rw [hswap]; refine Finset.sum_congr rfl fun v₁ _ => ?_
    rw [hswap]; refine Finset.sum_congr rfl fun w _ => ?_
    rw [hswap]; refine Finset.sum_congr rfl fun q _ => ?_
    dsimp [A, B]
    rw [Finset.mul_sum (a := x u), Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p₁ _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
  rw [hLHS, hTr, hE1, hE2]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (I₁ ×ˢ I₂)
    (fun p => K p.1 p.2) (fun p => y₁ p.1 * y₂ p.2)
  rw [Finset.sum_product, Finset.sum_product, Finset.sum_product] at hcs
  have hprod_sq :
      (∑ p₁ ∈ I₁, ∑ p₂ ∈ I₂, (y₁ p₁ * y₂ p₂) ^ 2) =
      (∑ p₁ ∈ I₁, y₁ p₁ ^ 2) * (∑ p₂ ∈ I₂, y₂ p₂ ^ 2) := by
    simp_rw [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [hprod_sq] at hcs
  have hA_nn : 0 ≤ ∑ p₁ ∈ I₁, ∑ p₂ ∈ I₂, K p₁ p₂ ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB1_nn : 0 ≤ ∑ p₁ ∈ I₁, y₁ p₁ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsqrt := Real.sqrt_le_sqrt hcs
  rw [Real.sqrt_mul hA_nn, Real.sqrt_mul hB1_nn, ← mul_assoc] at hsqrt
  exact (le_abs_self _).trans (by rwa [Real.sqrt_sq_eq_abs] at hsqrt)

/-- Express `bandLossMatOne` as a single rank-one sum over `(j, c) ∈ I(m)`. -/
private def bandIdx (z : Site) (m : ℕ) : Finset (Σ _ : ℕ, Site) :=
  (Finset.range (Nat.log 2 m + 1)).sigma (fun j => bandGridCorners z m (2 ^ j))

private lemma bandLossMatOne_eq_rankOne {V : Type*} [Fintype V] [DecidableEq V]
    (ι : Site → Option V) (z : Site) (ν₀ : ℝ) (m : ℕ) (u w : V) :
    bandLossMatOne ι z ν₀ m u w =
    ∑ p ∈ bandIdx z m,
      ((((2 ^ p.1 : ℕ) : ℝ) / (m : ℝ)) ^ (3 + ν₀) / criticalA m) *
        ((∑ y ∈ bandCell p.2 (2 ^ p.1), if ι y = some u then uniformWeight (bandCell p.2 (2 ^ p.1)) y else 0) *
         (∑ y ∈ bandCell p.2 (2 ^ p.1), if ι y = some w then uniformWeight (bandCell p.2 (2 ^ p.1)) y else 0)) := by
  unfold bandLossMatOne bandIdx
  rw [Finset.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _

private lemma bandLossMatOne_block_cs {V : Type*} [Fintype V] [DecidableEq V]
    (F : FiniteGraph V) (ι : Site → Option V) (z : Site) (ν₀ : ℝ)
    (m₁ m₂ : ℕ) (hAm₁ : 0 < criticalA m₁) (hAm₂ : 0 < criticalA m₂) (x : V → ℝ) :
    (∑ u : V, ∑ v₁ : V, ∑ w : V, ∑ q : V,
      x u * bandLossMatOne ι z ν₀ m₁ u v₁ * F.pair v₁ w * bandLossMatOne ι z ν₀ m₂ w q * x q) ≤
    √(∑ u : V, ∑ v₁ : V, ∑ w : V, ∑ q : V,
        bandLossMatOne ι z ν₀ m₁ u v₁ * F.pair v₁ w * bandLossMatOne ι z ν₀ m₂ w q * F.pair q u) *
      √(∑ u : V, ∑ w : V, x u * bandLossMatOne ι z ν₀ m₁ u w * x w) *
      √(∑ u : V, ∑ w : V, x u * bandLossMatOne ι z ν₀ m₂ u w * x w) := by
  have h1 := rankOne_block_cs F (bandIdx z m₁) (bandIdx z m₂)
    (fun p => (((2 ^ p.1 : ℕ) : ℝ) / (m₁ : ℝ)) ^ (3 + ν₀) / criticalA m₁)
    (fun p => (((2 ^ p.1 : ℕ) : ℝ) / (m₂ : ℝ)) ^ (3 + ν₀) / criticalA m₂)
    (fun _ _ => div_nonneg (Real.rpow_nonneg (by positivity) _) hAm₁.le)
    (fun _ _ => div_nonneg (Real.rpow_nonneg (by positivity) _) hAm₂.le)
    (fun p u => ∑ y ∈ bandCell p.2 (2 ^ p.1), if ι y = some u then uniformWeight (bandCell p.2 (2 ^ p.1)) y else 0)
    (fun p u => ∑ y ∈ bandCell p.2 (2 ^ p.1), if ι y = some u then uniformWeight (bandCell p.2 (2 ^ p.1)) y else 0)
    x
  simpa only [← bandLossMatOne_eq_rankOne] using h1

set_option maxHeartbeats 600000 in
private lemma bandLossMatOne_self_trace_le {V : Type*} [Fintype V] [DecidableEq V]
    (F : FiniteGraph V) (ι : Site → Option V) (z : Site) {ν₀ : ℝ} (hν₀ : 0 < ν₀)
    {m : ℕ} (hm : 1 ≤ m) (hAm : 0 < criticalA m)
    {M_sq : ℝ} (hM_sq : 0 ≤ M_sq)
    (hsq_sum : ∑ y₁ ∈ closedCube z (6 * m), ∑ y₂ ∈ closedCube z (6 * m),
      (match ι y₁, ι y₂ with | some u, some w => F.pair u w | _, _ => 0) ^ 2 ≤
        M_sq * (m : ℝ) ^ 6 * criticalA m ^ 2) :
    (∑ u : V, ∑ v₁ : V, ∑ w : V, ∑ q : V,
      bandLossMatOne ι z ν₀ m u v₁ * F.pair v₁ w * bandLossMatOne ι z ν₀ m w q * F.pair q u) ≤
      (((2 : ℝ) ^ ν₀ / ((2 : ℝ) ^ ν₀ - 1)) ^ 2) * M_sq := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let coeff (j : ℕ) : ℝ := (((2 ^ j : ℕ) : ℝ) / (m : ℝ)) ^ (3 + ν₀) / criticalA m
  let α (j : ℕ) (c : Site) (u : V) : ℝ :=
    ∑ y ∈ bandCell c (2 ^ j), if ι y = some u then uniformWeight (bandCell c (2 ^ j)) y else 0
  have htr_eq :
      (∑ u : V, ∑ v₁ : V, ∑ w : V, ∑ q : V,
        bandLossMatOne ι z ν₀ m u v₁ * F.pair v₁ w * bandLossMatOne ι z ν₀ m w q * F.pair q u) =
      ∑ j₁ ∈ Finset.range (Nat.log 2 m + 1), ∑ j₂ ∈ Finset.range (Nat.log 2 m + 1),
        coeff j₁ * coeff j₂ *
          ∑ c₁ ∈ bandGridCorners z m (2 ^ j₁), ∑ c₂ ∈ bandGridCorners z m (2 ^ j₂),
            (F.pairMeasure (α j₁ c₁) (α j₂ c₂)) ^ 2 := by
    have hr := rankOne_trace_eq F (bandIdx z m) (bandIdx z m)
      (fun p => coeff p.1) (fun p => coeff p.1)
      (fun p => α p.1 p.2) (fun p => α p.1 p.2)
    have hbm : ∀ u w : V, bandLossMatOne ι z ν₀ m u w =
        ∑ p ∈ bandIdx z m, coeff p.1 * (α p.1 p.2 u * α p.1 p.2 w) :=
      fun u w => bandLossMatOne_eq_rankOne ι z ν₀ m u w
    simp_rw [hbm]
    rw [hr]
    unfold bandIdx
    rw [Finset.sum_sigma]
    simp_rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j₂ _ => ?_
    simp_rw [← Finset.mul_sum]
  rw [htr_eq]
  have hj12 : ∀ j₁ ∈ Finset.range (Nat.log 2 m + 1), ∀ j₂ ∈ Finset.range (Nat.log 2 m + 1),
      coeff j₁ * coeff j₂ *
        (∑ c₁ ∈ bandGridCorners z m (2 ^ j₁), ∑ c₂ ∈ bandGridCorners z m (2 ^ j₂),
          (F.pairMeasure (α j₁ c₁) (α j₂ c₂)) ^ 2) ≤
      ((((2 ^ j₁ : ℕ) : ℝ) / (m : ℝ)) ^ ν₀ * (((2 ^ j₂ : ℕ) : ℝ) / (m : ℝ)) ^ ν₀) * M_sq := by
    intro j₁ _ j₂ _
    set s₁ : ℕ := 2 ^ j₁
    set s₂ : ℕ := 2 ^ j₂
    have hs₁_pos : (0 : ℝ) < (s₁ : ℝ) := by positivity
    have hs₂_pos : (0 : ℝ) < (s₂ : ℝ) := by positivity
    have hcell_cs : ∀ c₁ ∈ bandGridCorners z m s₁, ∀ c₂ ∈ bandGridCorners z m s₂,
        (F.pairMeasure (α j₁ c₁) (α j₂ c₂)) ^ 2 ≤
          ((s₁ : ℝ) ^ 3 * (s₂ : ℝ) ^ 3)⁻¹ *
            ∑ y₁ ∈ bandCell c₁ s₁, ∑ y₂ ∈ bandCell c₂ s₂,
              (match ι y₁, ι y₂ with | some u, some w => F.pair u w | _, _ => 0) ^ 2 := by
      intro c₁ _ c₂ _
      have hpm_eq : F.pairMeasure (α j₁ c₁) (α j₂ c₂) =
          ((s₁ : ℝ) ^ 3 * (s₂ : ℝ) ^ 3)⁻¹ *
            ∑ y₁ ∈ bandCell c₁ s₁, ∑ y₂ ∈ bandCell c₂ s₂,
              (match ι y₁, ι y₂ with | some u, some w => F.pair u w | _, _ => 0) := by
        unfold FiniteGraph.pairMeasure
        change (∑ u : V, ∑ w : V,
          (∑ y₁ ∈ bandCell c₁ s₁, if ι y₁ = some u then uniformWeight (bandCell c₁ s₁) y₁ else 0) *
          (∑ y₂ ∈ bandCell c₂ s₂, if ι y₂ = some w then uniformWeight (bandCell c₂ s₂) y₂ else 0) *
          F.pair u w) = _
        have h1 : ∀ u w : V,
            (∑ y₁ ∈ bandCell c₁ s₁, if ι y₁ = some u then uniformWeight (bandCell c₁ s₁) y₁ else 0) *
            (∑ y₂ ∈ bandCell c₂ s₂, if ι y₂ = some w then uniformWeight (bandCell c₂ s₂) y₂ else 0) *
            F.pair u w =
            ∑ y₁ ∈ bandCell c₁ s₁, ∑ y₂ ∈ bandCell c₂ s₂,
              (if ι y₁ = some u then uniformWeight (bandCell c₁ s₁) y₁ else 0) *
              (if ι y₂ = some w then uniformWeight (bandCell c₂ s₂) y₂ else 0) * F.pair u w := by
          intro u w; rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun y₁ _ => by rw [Finset.mul_sum, Finset.sum_mul]
        simp_rw [h1]
        have hpush : ∀ (f : V → V → Site → Site → ℝ),
            (∑ u : V, ∑ w : V, ∑ y₁ ∈ bandCell c₁ s₁, ∑ y₂ ∈ bandCell c₂ s₂, f u w y₁ y₂) =
            ∑ y₁ ∈ bandCell c₁ s₁, ∑ y₂ ∈ bandCell c₂ s₂, ∑ u : V, ∑ w : V, f u w y₁ y₂ := by
          intro f
          have hA : ∀ u : V, (∑ w : V, ∑ y₁ ∈ bandCell c₁ s₁, ∑ y₂ ∈ bandCell c₂ s₂, f u w y₁ y₂) =
              ∑ y₁ ∈ bandCell c₁ s₁, ∑ y₂ ∈ bandCell c₂ s₂, ∑ w : V, f u w y₁ y₂ := fun u => by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          simp_rw [hA]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        rw [hpush, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y₁ hy₁ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y₂ hy₂ => ?_
        have huw1 : uniformWeight (bandCell c₁ s₁) y₁ = ((s₁ : ℝ) ^ 3)⁻¹ := by
          unfold uniformWeight; rw [if_pos hy₁, bandCell_card]; push_cast; rfl
        have huw2 : uniformWeight (bandCell c₂ s₂) y₂ = ((s₂ : ℝ) ^ 3)⁻¹ := by
          unfold uniformWeight; rw [if_pos hy₂, bandCell_card]; push_cast; rfl
        cases hι₁ : ι y₁ with
        | none => simp
        | some u₁ =>
            rw [Finset.sum_eq_single u₁
              (fun u _ hu => by
                have hne : (some u₁ : Option V) ≠ some u := fun h => hu (Option.some.inj h).symm
                simp [hne])
              (fun h => absurd (Finset.mem_univ _) h)]
            cases hι₂ : ι y₂ with
            | none => simp
            | some u₂ =>
                rw [Finset.sum_eq_single u₂
                  (fun w _ hw => by
                    have hne : (some u₂ : Option V) ≠ some w := fun h => hw (Option.some.inj h).symm
                    simp [hne])
                  (fun h => absurd (Finset.mem_univ _) h)]
                simp only [↓reduceIte, huw1, huw2]; ring
      rw [hpm_eq, mul_pow]
      have hcs := sq_sum_le_card_mul_sum_sq_a5 (bandCell c₁ s₁ ×ˢ bandCell c₂ s₂)
        (fun p : Site × Site => match ι p.1, ι p.2 with | some u, some w => F.pair u w | _, _ => 0)
      rw [Finset.sum_product, Finset.sum_product, Finset.card_product, bandCell_card, bandCell_card] at hcs
      have hcard_eq : (((s₁ ^ 3 * s₂ ^ 3 : ℕ) : ℝ)) = (s₁ : ℝ) ^ 3 * (s₂ : ℝ) ^ 3 := by push_cast; ring
      rw [hcard_eq] at hcs
      have hpos : 0 < (s₁ : ℝ) ^ 3 * (s₂ : ℝ) ^ 3 := by positivity
      calc (((s₁ : ℝ) ^ 3 * (s₂ : ℝ) ^ 3)⁻¹) ^ 2 * _
          ≤ (((s₁ : ℝ) ^ 3 * (s₂ : ℝ) ^ 3)⁻¹) ^ 2 * (((s₁ : ℝ) ^ 3 * (s₂ : ℝ) ^ 3) * _) :=
            mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
        _ = ((s₁ : ℝ) ^ 3 * (s₂ : ℝ) ^ 3)⁻¹ * _ := by field_simp [hpos.ne']
    have hdisj₁ : Set.PairwiseDisjoint (bandGridCorners z m s₁ : Set Site) (fun c => bandCell c s₁) :=
      fun c₁ h₁ c₂ h₂ hne => bandCell_disjoint_of_corners h₁ h₂ hne
    have hdisj₂ : Set.PairwiseDisjoint (bandGridCorners z m s₂ : Set Site) (fun c => bandCell c s₂) :=
      fun c₁ h₁ c₂ h₂ hne => bandCell_disjoint_of_corners h₁ h₂ hne
    have hsub₁ : (bandGridCorners z m s₁).biUnion (fun c => bandCell c s₁) ⊆ closedCube z (6 * m) := by
      intro y hy; obtain ⟨c, hc, hyc⟩ := Finset.mem_biUnion.mp hy
      exact (Finset.mem_sdiff.mp ((Finset.mem_filter.mp hc).2.2 hyc)).1
    have hsub₂ : (bandGridCorners z m s₂).biUnion (fun c => bandCell c s₂) ⊆ closedCube z (6 * m) := by
      intro y hy; obtain ⟨c, hc, hyc⟩ := Finset.mem_biUnion.mp hy
      exact (Finset.mem_sdiff.mp ((Finset.mem_filter.mp hc).2.2 hyc)).1
    have hbi_le :
        (∑ c₁ ∈ bandGridCorners z m s₁, ∑ c₂ ∈ bandGridCorners z m s₂,
          ∑ y₁ ∈ bandCell c₁ s₁, ∑ y₂ ∈ bandCell c₂ s₂,
            (match ι y₁, ι y₂ with | some u, some w => F.pair u w | _, _ => 0) ^ 2) ≤
        M_sq * (m : ℝ) ^ 6 * criticalA m ^ 2 := by
      have hrew :
          (∑ c₁ ∈ bandGridCorners z m s₁, ∑ c₂ ∈ bandGridCorners z m s₂,
            ∑ y₁ ∈ bandCell c₁ s₁, ∑ y₂ ∈ bandCell c₂ s₂,
              (match ι y₁, ι y₂ with | some u, some w => F.pair u w | _, _ => 0) ^ 2) =
          ∑ y₁ ∈ (bandGridCorners z m s₁).biUnion (fun c => bandCell c s₁),
            ∑ y₂ ∈ (bandGridCorners z m s₂).biUnion (fun c => bandCell c s₂),
              (match ι y₁, ι y₂ with | some u, some w => F.pair u w | _, _ => 0) ^ 2 := by
        rw [Finset.sum_biUnion hdisj₁]
        refine Finset.sum_congr rfl fun c₁ _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => (Finset.sum_biUnion hdisj₂).symm
      rw [hrew]
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub₁ fun _ _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _).trans ?_
      exact (Finset.sum_le_sum fun _ _ =>
        Finset.sum_le_sum_of_subset_of_nonneg hsub₂ fun _ _ _ => sq_nonneg _).trans hsq_sum
    have hsum_cells :
        (∑ c₁ ∈ bandGridCorners z m s₁, ∑ c₂ ∈ bandGridCorners z m s₂,
          (F.pairMeasure (α j₁ c₁) (α j₂ c₂)) ^ 2) ≤
        ((s₁ : ℝ) ^ 3 * (s₂ : ℝ) ^ 3)⁻¹ * (M_sq * (m : ℝ) ^ 6 * criticalA m ^ 2) := by
      have h1 :
          (∑ c₁ ∈ bandGridCorners z m s₁, ∑ c₂ ∈ bandGridCorners z m s₂,
            (F.pairMeasure (α j₁ c₁) (α j₂ c₂)) ^ 2) ≤
          ∑ c₁ ∈ bandGridCorners z m s₁, ∑ c₂ ∈ bandGridCorners z m s₂,
            ((s₁ : ℝ) ^ 3 * (s₂ : ℝ) ^ 3)⁻¹ *
              ∑ y₁ ∈ bandCell c₁ s₁, ∑ y₂ ∈ bandCell c₂ s₂,
                (match ι y₁, ι y₂ with | some u, some w => F.pair u w | _, _ => 0) ^ 2 :=
        Finset.sum_le_sum fun c₁ hc₁ => Finset.sum_le_sum fun c₂ hc₂ => hcell_cs c₁ hc₁ c₂ hc₂
      have h2 :
          (∑ c₁ ∈ bandGridCorners z m s₁, ∑ c₂ ∈ bandGridCorners z m s₂,
            ((s₁ : ℝ) ^ 3 * (s₂ : ℝ) ^ 3)⁻¹ *
              ∑ y₁ ∈ bandCell c₁ s₁, ∑ y₂ ∈ bandCell c₂ s₂,
                (match ι y₁, ι y₂ with | some u, some w => F.pair u w | _, _ => 0) ^ 2) =
          ((s₁ : ℝ) ^ 3 * (s₂ : ℝ) ^ 3)⁻¹ *
            ∑ c₁ ∈ bandGridCorners z m s₁, ∑ c₂ ∈ bandGridCorners z m s₂,
              ∑ y₁ ∈ bandCell c₁ s₁, ∑ y₂ ∈ bandCell c₂ s₂,
                (match ι y₁, ι y₂ with | some u, some w => F.pair u w | _, _ => 0) ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun c₁ _ => (Finset.mul_sum _ _ _).symm
      exact (h1.trans_eq h2).trans (mul_le_mul_of_nonneg_left hbi_le (by positivity))
    have hcoeff_nn : 0 ≤ coeff j₁ * coeff j₂ := by dsimp [coeff]; positivity
    have hsplit1 : ((s₁ : ℝ) / (m : ℝ)) ^ (3 + ν₀) =
        ((s₁ : ℝ) / (m : ℝ)) ^ (3 : ℝ) * ((s₁ : ℝ) / (m : ℝ)) ^ ν₀ :=
      Real.rpow_add (div_pos hs₁_pos hm_pos) 3 ν₀
    have hsplit2 : ((s₂ : ℝ) / (m : ℝ)) ^ (3 + ν₀) =
        ((s₂ : ℝ) / (m : ℝ)) ^ (3 : ℝ) * ((s₂ : ℝ) / (m : ℝ)) ^ ν₀ :=
      Real.rpow_add (div_pos hs₂_pos hm_pos) 3 ν₀
    calc coeff j₁ * coeff j₂ * _
        ≤ coeff j₁ * coeff j₂ *
            (((s₁ : ℝ) ^ 3 * (s₂ : ℝ) ^ 3)⁻¹ * (M_sq * (m : ℝ) ^ 6 * criticalA m ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum_cells hcoeff_nn
      _ = ((((s₁ : ℝ) / (m : ℝ)) ^ ν₀ * ((s₂ : ℝ) / (m : ℝ)) ^ ν₀)) * M_sq := by
          change ((((s₁ : ℝ) / (m : ℝ)) ^ (3 + ν₀) / criticalA m) *
            (((s₂ : ℝ) / (m : ℝ)) ^ (3 + ν₀) / criticalA m)) *
            (((s₁ : ℝ) ^ 3 * (s₂ : ℝ) ^ 3)⁻¹ * (M_sq * (m : ℝ) ^ 6 * criticalA m ^ 2)) = _
          rw [hsplit1, hsplit2, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
            Real.rpow_natCast, div_pow, div_pow]
          have h1 : (s₁ : ℝ) ^ 3 ≠ 0 := pow_ne_zero 3 hs₁_pos.ne'
          have h2 : (s₂ : ℝ) ^ 3 ≠ 0 := pow_ne_zero 3 hs₂_pos.ne'
          have hm3 : (m : ℝ) ^ 3 ≠ 0 := pow_ne_zero 3 hm_pos.ne'
          have hA : criticalA m ≠ 0 := hAm.ne'
          have hcancel :
              ((s₁ : ℝ) ^ 3 / (m : ℝ) ^ 3 / criticalA m) * ((s₂ : ℝ) ^ 3 / (m : ℝ) ^ 3 / criticalA m) *
              (((s₁ : ℝ) ^ 3 * (s₂ : ℝ) ^ 3)⁻¹ * ((m : ℝ) ^ 6 * criticalA m ^ 2)) = 1 := by
            have hm6 : (m : ℝ) ^ 6 = (m : ℝ) ^ 3 * (m : ℝ) ^ 3 := by ring
            rw [hm6, sq]
            field_simp [h1, h2, hm3, hA]
          calc (((s₁ : ℝ) ^ 3 / (m : ℝ) ^ 3 * ((s₁ : ℝ) / (m : ℝ)) ^ ν₀) / criticalA m *
                (((s₂ : ℝ) ^ 3 / (m : ℝ) ^ 3 * ((s₂ : ℝ) / (m : ℝ)) ^ ν₀) / criticalA m)) *
                (((s₁ : ℝ) ^ 3 * (s₂ : ℝ) ^ 3)⁻¹ * (M_sq * (m : ℝ) ^ 6 * criticalA m ^ 2))
              = (((s₁ : ℝ) ^ 3 / (m : ℝ) ^ 3 / criticalA m) * ((s₂ : ℝ) ^ 3 / (m : ℝ) ^ 3 / criticalA m) *
                (((s₁ : ℝ) ^ 3 * (s₂ : ℝ) ^ 3)⁻¹ * ((m : ℝ) ^ 6 * criticalA m ^ 2))) *
                ((((s₁ : ℝ) / (m : ℝ)) ^ ν₀ * ((s₂ : ℝ) / (m : ℝ)) ^ ν₀) * M_sq) := by ring
            _ = (((s₁ : ℝ) / (m : ℝ)) ^ ν₀ * ((s₂ : ℝ) / (m : ℝ)) ^ ν₀) * M_sq := by rw [hcancel, one_mul]
  calc _ ≤ ∑ j₁ ∈ Finset.range (Nat.log 2 m + 1), ∑ j₂ ∈ Finset.range (Nat.log 2 m + 1),
          ((((2 ^ j₁ : ℕ) : ℝ) / (m : ℝ)) ^ ν₀ * (((2 ^ j₂ : ℕ) : ℝ) / (m : ℝ)) ^ ν₀) * M_sq :=
        Finset.sum_le_sum fun j₁ h₁ => Finset.sum_le_sum fun j₂ h₂ => hj12 j₁ h₁ j₂ h₂
    _ = ((∑ j ∈ Finset.range (Nat.log 2 m + 1), (((2 ^ j : ℕ) : ℝ) / (m : ℝ)) ^ ν₀) ^ 2) * M_sq := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul, sq]
    _ ≤ (((2 : ℝ) ^ ν₀ / ((2 : ℝ) ^ ν₀ - 1)) ^ 2) * M_sq :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (by positivity) _)
            (dyadic_rpow_sum_le hν₀ hm) 2)
          hM_sq

/-! ### 6. Helper Lemma: Lacunary Band Geometric Sum (`2^{18} * m₁ ≤ m₂`) -/

private lemma lacunary_band_sums {pMinus : ℝ} (hpM : 1 < pMinus) {I_bands : Finset ℕ}
    (hI_pos : ∀ m ∈ I_bands, 1 ≤ m)
    (hI_sep : ∀ m₁ ∈ I_bands, ∀ m₂ ∈ I_bands, m₁ < m₂ → 2 ^ 18 * m₁ ≤ m₂)
    {m₁ : ℕ} (hm₁ : m₁ ∈ I_bands) :
    (∑ m₂ ∈ I_bands.filter (fun m => m₁ < m), ((m₁ : ℝ) / (m₂ : ℝ)) ^ (pMinus / 2)) ≤ 1 ∧
    (∑ m₂ ∈ I_bands.filter (fun m => m < m₁), ((m₂ : ℝ) / (m₁ : ℝ)) ^ (pMinus / 2)) ≤ 1 := by
  have hsort_pow : ∀ (S : Finset ℕ), S ⊆ I_bands → ∀ (k : ℕ) (hk : k < S.card),
      ∀ (m_lo : ℕ), (∀ a ∈ S, 2 ^ 18 * m_lo ≤ a) →
      (2 ^ 18) ^ (k + 1) * m_lo ≤ (S.orderEmbOfFin rfl ⟨k, hk⟩) := by
    intro S hS k
    induction k with
    | zero => intro hk m_lo hlo; simpa using hlo _ (Finset.orderEmbOfFin_mem S rfl ⟨0, hk⟩)
    | succ k ih =>
        intro hk m_lo hlo
        have hk' : k < S.card := Nat.lt_of_succ_lt hk
        have hprev := ih hk' m_lo hlo
        have hsep := hI_sep _ (hS (Finset.orderEmbOfFin_mem S rfl ⟨k, hk'⟩))
          _ (hS (Finset.orderEmbOfFin_mem S rfl ⟨k + 1, hk⟩))
          ((S.orderEmbOfFin rfl).strictMono (Nat.lt_succ_self k))
        calc (2 ^ 18) ^ (k + 1 + 1) * m_lo
            = 2 ^ 18 * ((2 ^ 18) ^ (k + 1) * m_lo) := by rw [pow_succ']; ring
          _ ≤ 2 ^ 18 * S.orderEmbOfFin rfl ⟨k, hk'⟩ := Nat.mul_le_mul_left _ hprev
          _ ≤ S.orderEmbOfFin rfl ⟨k + 1, hk⟩ := hsep
  have hsort_down : ∀ (S : Finset ℕ), S ⊆ I_bands → ∀ (k : ℕ) (hk : k < S.card),
      ∀ (m_hi : ℕ), (∀ a ∈ S, 2 ^ 18 * a ≤ m_hi) →
      (2 ^ 18) ^ (S.card - k) * (S.orderEmbOfFin rfl ⟨k, hk⟩) ≤ m_hi := by
    intro S hS k hk m_hi hhi
    suffices hgen : ∀ (d k : ℕ) (hk : k < S.card), S.card - 1 - k = d →
        (2 ^ 18) ^ (d + 1) * (S.orderEmbOfFin rfl ⟨k, hk⟩) ≤ m_hi by
      rw [show S.card - k = (S.card - 1 - k) + 1 by omega]
      exact hgen (S.card - 1 - k) k hk rfl
    intro d
    induction d with
    | zero => intro k hk _; simpa using hhi _ (Finset.orderEmbOfFin_mem S rfl ⟨k, hk⟩)
    | succ d ih =>
        intro k hk hd
        have hk1 : k + 1 < S.card := by omega
        have hnext := ih (k + 1) hk1 (by omega)
        have hsep := hI_sep _ (hS (Finset.orderEmbOfFin_mem S rfl ⟨k, hk⟩))
          _ (hS (Finset.orderEmbOfFin_mem S rfl ⟨k + 1, hk1⟩))
          ((S.orderEmbOfFin rfl).strictMono (Nat.lt_succ_self k))
        calc (2 ^ 18) ^ (d + 1 + 1) * S.orderEmbOfFin rfl ⟨k, hk⟩
            = (2 ^ 18) ^ (d + 1) * (2 ^ 18 * S.orderEmbOfFin rfl ⟨k, hk⟩) := by rw [pow_succ]; ring
          _ ≤ (2 ^ 18) ^ (d + 1) * S.orderEmbOfFin rfl ⟨k + 1, hk1⟩ := Nat.mul_le_mul_left _ hsep
          _ ≤ m_hi := hnext
  have hgeom_half : ∀ n : ℕ, (∑ k ∈ Finset.range n, ((1 / 2 : ℝ) ^ (k + 1))) ≤ 1 := by
    intro n
    have h1 : (∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ (k + 1)) =
        (1 / 2 : ℝ) * ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by rw [pow_succ']
    rw [h1, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    have hEq : (1 / 2 : ℝ) * (((1 / 2 : ℝ) ^ n - 1) / ((1 / 2 : ℝ) - 1)) = 1 - (1 / 2 : ℝ) ^ n := by ring
    rw [hEq]
    have hnn : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
    linarith
  have h18_half : ∀ t : ℕ, (((2 ^ 18 : ℝ) ^ t)⁻¹) ^ (pMinus / 2) ≤ (1 / 2 : ℝ) ^ t := by
    intro t
    have h2_ge : (2 : ℝ) ≤ (2 ^ 18 : ℝ) ^ (pMinus / 2) := by
      have h1 : (2 : ℝ) ≤ (2 : ℝ) ^ (9 : ℝ) := by norm_num
      have h2 : (2 : ℝ) ^ (9 : ℝ) ≤ (2 : ℝ) ^ ((18 : ℝ) * (pMinus / 2)) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      have h3 : (2 ^ 18 : ℝ) ^ (pMinus / 2) = (2 : ℝ) ^ ((18 : ℝ) * (pMinus / 2)) := by
        have h18 : (2 ^ 18 : ℝ) = (2 : ℝ) ^ (18 : ℕ) := by norm_num
        rw [h18, ← Real.rpow_natCast (2 : ℝ) 18, ← Real.rpow_mul two_pos.le]; norm_cast
      linarith
    have hinv : ((2 ^ 18 : ℝ) ^ (pMinus / 2))⁻¹ ≤ (1 / 2 : ℝ) := by
      rw [one_div]; exact inv_anti₀ two_pos h2_ge
    have hrew : (((2 ^ 18 : ℝ) ^ t)⁻¹) ^ (pMinus / 2) = (((2 ^ 18 : ℝ) ^ (pMinus / 2))⁻¹) ^ t := by
      rw [Real.inv_rpow (by positivity), inv_pow, ← Real.rpow_natCast (2 ^ 18 : ℝ) t,
        ← Real.rpow_mul (by positivity), ← Real.rpow_natCast ((2 ^ 18 : ℝ) ^ (pMinus / 2)) t,
        ← Real.rpow_mul (by positivity)]
      congr 2; ring
    rw [hrew]
    exact pow_le_pow_left₀ (by positivity) hinv t
  have hm₁_pos : (0 : ℝ) < (m₁ : ℝ) := Nat.cast_pos.mpr (hI_pos m₁ hm₁)
  constructor
  · let S := I_bands.filter (fun m => m₁ < m)
    have hS_sum : (∑ m₂ ∈ S, ((m₁ : ℝ) / (m₂ : ℝ)) ^ (pMinus / 2)) =
        ∑ k : Fin S.card, ((m₁ : ℝ) / ((S.orderEmbOfFin rfl k : ℕ) : ℝ)) ^ (pMinus / 2) := by
      symm
      refine Finset.sum_bij (fun (k : Fin S.card) _ => S.orderEmbOfFin rfl k)
        (fun k _ => Finset.orderEmbOfFin_mem S rfl k)
        (fun _ _ _ _ h => (S.orderEmbOfFin rfl).injective h)
        (fun x hx => by
          have hmem : x ∈ Set.range (S.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hx
          obtain ⟨k, hk⟩ := hmem; exact ⟨k, Finset.mem_univ k, hk⟩)
        (fun _ _ => rfl)
    rw [hS_sum]
    have hle_fin : (∑ k : Fin S.card, ((m₁ : ℝ) / ((S.orderEmbOfFin rfl k : ℕ) : ℝ)) ^ (pMinus / 2)) ≤
        ∑ k : Fin S.card, (1 / 2 : ℝ) ^ (k.1 + 1) := by
      refine Finset.sum_le_sum fun k _ => ?_
      have hlo := hsort_pow S (Finset.filter_subset _ _) k.1 k.2 m₁ (fun a ha =>
        hI_sep m₁ hm₁ a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2)
      have hcast : ((2 ^ 18 : ℝ) ^ (k.1 + 1)) * (m₁ : ℝ) ≤ ((S.orderEmbOfFin rfl k : ℕ) : ℝ) := by
        exact_mod_cast hlo
      have hden_pos : (0 : ℝ) < ((S.orderEmbOfFin rfl k : ℕ) : ℝ) :=
        lt_of_lt_of_le (by positivity) hcast
      have hrat : (m₁ : ℝ) / ((S.orderEmbOfFin rfl k : ℕ) : ℝ) ≤ ((2 ^ 18 : ℝ) ^ (k.1 + 1))⁻¹ := by
        rw [div_le_iff₀ hden_pos]
        have hpos : (0 : ℝ) < (2 ^ 18 : ℝ) ^ (k.1 + 1) := by positivity
        have h1 := mul_le_mul_of_nonneg_left hcast (inv_nonneg.mpr hpos.le)
        rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul] at h1
        linarith
      exact (Real.rpow_le_rpow (by positivity) hrat (by linarith)).trans (h18_half (k.1 + 1))
    have hreindex : (∑ k : Fin S.card, (1 / 2 : ℝ) ^ (k.1 + 1)) =
        ∑ t ∈ Finset.range S.card, (1 / 2 : ℝ) ^ (t + 1) :=
      Fin.sum_univ_eq_sum_range (fun t => (1 / 2 : ℝ) ^ (t + 1)) S.card
    exact (hle_fin.trans_eq hreindex).trans (hgeom_half S.card)
  · let S := I_bands.filter (fun m => m < m₁)
    have hS_sum : (∑ m₂ ∈ S, ((m₂ : ℝ) / (m₁ : ℝ)) ^ (pMinus / 2)) =
        ∑ k : Fin S.card, (((S.orderEmbOfFin rfl k : ℕ) : ℝ) / (m₁ : ℝ)) ^ (pMinus / 2) := by
      symm
      refine Finset.sum_bij (fun (k : Fin S.card) _ => S.orderEmbOfFin rfl k)
        (fun k _ => Finset.orderEmbOfFin_mem S rfl k)
        (fun _ _ _ _ h => (S.orderEmbOfFin rfl).injective h)
        (fun x hx => by
          have hmem : x ∈ Set.range (S.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hx
          obtain ⟨k, hk⟩ := hmem; exact ⟨k, Finset.mem_univ k, hk⟩)
        (fun _ _ => rfl)
    rw [hS_sum]
    have hrev : (∑ k : Fin S.card, (((S.orderEmbOfFin rfl k : ℕ) : ℝ) / (m₁ : ℝ)) ^ (pMinus / 2)) ≤
        ∑ k : Fin S.card, (1 / 2 : ℝ) ^ (S.card - k.1) := by
      refine Finset.sum_le_sum fun k _ => ?_
      have hhi := hsort_down S (Finset.filter_subset _ _) k.1 k.2 m₁ (fun a ha =>
        hI_sep a (Finset.mem_filter.mp ha).1 m₁ hm₁ (Finset.mem_filter.mp ha).2)
      have hcast : ((2 ^ 18 : ℝ) ^ (S.card - k.1)) * ((S.orderEmbOfFin rfl k : ℕ) : ℝ) ≤ (m₁ : ℝ) := by
        exact_mod_cast hhi
      have hpos : (0 : ℝ) < (2 ^ 18 : ℝ) ^ (S.card - k.1) := by positivity
      have hrat : ((S.orderEmbOfFin rfl k : ℕ) : ℝ) / (m₁ : ℝ) ≤ ((2 ^ 18 : ℝ) ^ (S.card - k.1))⁻¹ := by
        rw [div_le_iff₀ hm₁_pos]
        have h1 := mul_le_mul_of_nonneg_left hcast (inv_nonneg.mpr hpos.le)
        rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul] at h1
        linarith
      exact (Real.rpow_le_rpow (by positivity) hrat (by linarith)).trans (h18_half (S.card - k.1))
    have hreindex : (∑ k : Fin S.card, (1 / 2 : ℝ) ^ (S.card - k.1)) =
        ∑ t ∈ Finset.range S.card, (1 / 2 : ℝ) ^ (t + 1) := by
      refine Finset.sum_bij (fun (k : Fin S.card) _ => S.card - 1 - k.1)
        (fun k _ => Finset.mem_range.mpr (by omega))
        (fun a _ b _ h => Fin.ext (by omega))
        (fun t ht => ⟨⟨S.card - 1 - t, by have := Finset.mem_range.mp ht; omega⟩, Finset.mem_univ _,
          by dsimp only; have := Finset.mem_range.mp ht; omega⟩)
        (fun k _ => by congr 1; omega)
    exact (hrev.trans_eq hreindex).trans (hgeom_half S.card)

/-! ### 7. Helper Lemma: `(J1)` Homogeneous-Cube Pair Upper Bound on `closedCube z (8 * R)` -/

private lemma freeBox_pair_mono_a5 {β : ℝ} (hβ : 0 ≤ β) {Λ₁ Λ₂ : Finset Site}
    (hsub : Λ₁ ⊆ Λ₂) {x y : Site} (hx : x ∈ Λ₁) (hy : y ∈ Λ₁) :
    boxExpect β Λ₁ 0 (fun σ => spin (σ x) * spin (σ y)) ≤
      boxExpect β Λ₂ 0 (fun σ => spin (σ x) * spin (σ y)) := by
  classical
  let J₁ : Λ₂ → Λ₂ → ℝ := fun u v =>
    if u.1 ∈ Λ₁ ∧ v.1 ∈ Λ₁ then coupling β u.1 v.1 else 0
  let J₂ : Λ₂ → Λ₂ → ℝ := fun u v => coupling β u.1 v.1
  have hmono := gibbsMean_spinProd_mono J₁ J₂
    (fun u v => by dsimp [J₁]; split_ifs; unfold coupling; split_ifs; exact hβ; exact le_rfl; exact le_rfl)
    (fun u v => by dsimp [J₁, J₂]; split_ifs; exact le_rfl; unfold coupling; split_ifs; exact hβ; exact le_rfl)
    (fun _ => 0) (fun _ => 0) (fun _ => le_rfl) (fun _ => le_rfl)
    (Pi.single ⟨x, hsub hx⟩ 1 + Pi.single ⟨y, hsub hy⟩ 1)
  let rest : Finset Site := Λ₂ \ Λ₁
  let eqv : (Λ₂ → Bool) ≃ (Λ₁ → Bool) × (rest → Bool) :=
    { toFun := fun σ => (fun u => σ ⟨u.1, hsub u.2⟩, fun u => σ ⟨u.1, (Finset.mem_sdiff.mp u.2).1⟩)
      invFun := fun p u =>
        if h : u.1 ∈ Λ₁ then p.1 ⟨u.1, h⟩ else p.2 ⟨u.1, Finset.mem_sdiff.mpr ⟨u.2, h⟩⟩
      left_inv := fun σ => by funext u; by_cases h : u.1 ∈ Λ₁ <;> simp [h]
      right_inv := fun ⟨σ₁, σ₂⟩ => by
        ext u
        · simp [u.2]
        · have hu : u.1 ∉ Λ₁ := (Finset.mem_sdiff.mp u.2).2; simp [hu] }
  have hw1 : ∀ σ : Λ₂ → Bool,
      weight J₁ (fun _ => 0) σ = weight (fun u v : Λ₁ => coupling β u.1 v.1) (fun _ => 0) (eqv σ).1 := by
    intro σ; unfold weight interaction; congr 1
    simp only [zero_mul, Finset.sum_const_zero, add_zero]; congr 1
    have hi : ∀ u : Λ₂,
        (∑ v : Λ₂, J₁ u v * (spin (σ u) * spin (σ v))) =
        if u.1 ∈ Λ₁ then ∑ v : Λ₁, coupling β u.1 v.1 * (spin (σ u) * spin (σ ⟨v.1, hsub v.2⟩)) else 0 := by
      intro u; by_cases hu : u.1 ∈ Λ₁
      · rw [if_pos hu]
        rw [show (∑ v : Λ₂, J₁ u v * (spin (σ u) * spin (σ v))) =
            ∑ v ∈ Finset.univ.filter (fun v : Λ₂ => v.1 ∈ Λ₁), J₁ u v * (spin (σ u) * spin (σ v)) from by
          symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun v _ hv => by
            have hv' : v.1 ∉ Λ₁ := by simpa using hv
            simp [J₁, hu, hv']]
        refine Finset.sum_bij (fun v hv => (⟨v.1, (Finset.mem_filter.mp hv).2⟩ : Λ₁))
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
          (fun v _ => ⟨⟨v.1, hsub v.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩, rfl⟩)
          (fun v hv => by simp [J₁, hu, (Finset.mem_filter.mp hv).2])
      · rw [if_neg hu]; exact Finset.sum_eq_zero fun v _ => by simp [J₁, hu]
    simp_rw [hi]
    rw [← Finset.sum_filter (p := fun u : Λ₂ => u.1 ∈ Λ₁)]
    refine Finset.sum_bij (fun u hu => (⟨u.1, (Finset.mem_filter.mp hu).2⟩ : Λ₁))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
      (fun u _ => ⟨⟨u.1, hsub u.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩, rfl⟩)
      (fun u hu => by simp [eqv, (Finset.mem_filter.mp hu).2])
  have hZ1 : partitionFn J₁ (fun _ => 0) =
      (Fintype.card (rest → Bool) : ℝ) * partitionFn (fun u v : Λ₁ => coupling β u.1 v.1) (fun _ => 0) := by
    unfold partitionFn; rw [← Equiv.sum_comp eqv.symm, Fintype.sum_prod_type]
    have hrew : ∀ p₁ p₂, weight J₁ (fun _ => 0) (eqv.symm (p₁, p₂)) =
        weight (fun u v : Λ₁ => coupling β u.1 v.1) (fun _ => 0) p₁ := fun p₁ p₂ => by
      simpa using hw1 (eqv.symm (p₁, p₂))
    simp_rw [hrew, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  have hN1 : (∑ σ : Λ₂ → Bool, weight J₁ (fun _ => 0) σ *
        spinProd (Pi.single ⟨x, hsub hx⟩ 1 + Pi.single ⟨y, hsub hy⟩ 1) σ) =
      (Fintype.card (rest → Bool) : ℝ) *
        (∑ σ₁ : Λ₁ → Bool, weight (fun u v : Λ₁ => coupling β u.1 v.1) (fun _ => 0) σ₁ *
          (spin (σ₁ ⟨x, hx⟩) * spin (σ₁ ⟨y, hy⟩))) := by
    rw [← Equiv.sum_comp eqv.symm, Fintype.sum_prod_type]
    have hrew : ∀ p₁ p₂,
        weight J₁ (fun _ => 0) (eqv.symm (p₁, p₂)) *
          spinProd (Pi.single ⟨x, hsub hx⟩ 1 + Pi.single ⟨y, hsub hy⟩ 1) (eqv.symm (p₁, p₂)) =
        weight (fun u v : Λ₁ => coupling β u.1 v.1) (fun _ => 0) p₁ *
          (spin (p₁ ⟨x, hx⟩) * spin (p₁ ⟨y, hy⟩)) := by
      intro p₁ p₂
      have hw' : weight J₁ (fun _ => 0) (eqv.symm (p₁, p₂)) =
          weight (fun u v : Λ₁ => coupling β u.1 v.1) (fun _ => 0) p₁ := by
        simpa using hw1 (eqv.symm (p₁, p₂))
      rw [hw', spinProd_add, spinProd_single, spinProd_single]
      simp [eqv, hx, hy]
    simp_rw [hrew, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  have hcard_pos : (0 : ℝ) < (Fintype.card (rest → Bool) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := rest → Bool)
  have hlhs : gibbsMean J₁ (fun _ => 0) (spinProd (Pi.single ⟨x, hsub hx⟩ 1 + Pi.single ⟨y, hsub hy⟩ 1)) =
      boxExpect β Λ₁ 0 (fun σ => spin (σ x) * spin (σ y)) := by
    unfold gibbsMean boxExpect; rw [hN1, hZ1, mul_div_mul_left _ _ hcard_pos.ne']
    congr 1; refine Finset.sum_congr rfl fun σ₁ _ => by simp [extend, hx, hy]
  have hrhs : gibbsMean J₂ (fun _ => 0) (spinProd (Pi.single ⟨x, hsub hx⟩ 1 + Pi.single ⟨y, hsub hy⟩ 1)) =
      boxExpect β Λ₂ 0 (fun σ => spin (σ x) * spin (σ y)) := by
    unfold gibbsMean boxExpect; congr 1
    refine Finset.sum_congr rfl fun σ₂ _ => ?_
    rw [spinProd_add, spinProd_single, spinProd_single]
    simp [J₂, extend, hsub hx, hsub hy]
  linarith

set_option maxHeartbeats 400000 in
private lemma j1_pair_upper_bound {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ) :
    ∃ cstar C_J1 : ℝ, 0 < cstar ∧ 0 < C_J1 ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        let N := firstExcessScale β δ
        ∀ {V : Type} [Fintype V] [DecidableEq V] (F : FiniteGraph V) (ι : Site → Option V)
          (z : Site) (R : ℕ),
          1 ≤ R → ((20 * R : ℕ) : ℝ) ≤ cstar * (N : ℝ) →
          IsHomogeneousInCube F ι β z (20 * R) →
          ∀ (x y : Site) (vx vy : V),
            x ∈ closedCube z (8 * R) → y ∈ closedCube z (8 * R) →
            ι x = some vx → ι y = some vy →
            0 ≤ F.pair vx vy ∧ F.pair vx vy ≤ C_J1 * criticalA (max (supDist x y) 1) := by
  classical
  let pMinus : ℝ := (1 + 2 * Δ) / 2
  let pPlus : ℝ := (2 * Δ + 3 / 2) / 2
  obtain ⟨c_A, C_A, hc_A, hC_A, -, hA_ratio⟩ :=
    h.critical.critical_pair_bounds pMinus pPlus
      (by dsimp [pMinus]; linarith [h.critical.delta_gt])
      (by dsimp [pMinus]; linarith [h.critical.delta_gt])
      (by dsimp [pPlus]; linarith [h.critical.delta_lt])
      (by dsimp [pPlus]; linarith [h.critical.delta_lt])
  obtain ⟨_, C_G, _, hC_G, hG_near⟩ := h.upstream.pair_near_critical
  obtain ⟨cstar_loc, _, C_loc, hcstar_loc, _, hC_loc, hloc_ev⟩ := h.upstream.local_est.exists_cstar
  have hA1_pos : 0 < criticalA 1 := h.critical.criticalA_pos 1
  let C_A10 : ℝ := max (c_A⁻¹) (C_A * (2 : ℝ) ^ pPlus)
  let C_J1 : ℝ := max (1 / criticalA 1) (C_G + C_loc ^ 2 * C_A10)
  have hC_A10 : 0 < C_A10 := lt_of_lt_of_le (inv_pos.mpr hc_A) (le_max_left _ _)
  have hC_J1 : 0 < C_J1 := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨min 1 cstar_loc, C_J1, lt_min zero_lt_one hcstar_loc, hC_J1, ?_⟩
  have hβ_pos_ev : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling, 0 ≤ β :=
    eventually_mem_nhdsWithin.mono fun _ hβ => criticalCoupling_nonneg.trans hβ.le
  filter_upwards [hβ_pos_ev, hG_near, hloc_ev, h.upstream.free_state_exists,
    h.upstream.pair_eq_free, h.upstream.plus_trans_inv] with
    β hβ_nn hGβ hlocβ hfree_lim hpair_free htrans
  intro N V _ _ F ι z R hR1 h20R_N hHom x y vx vy hx8 hy8 hιx hιy
  have h8_le : 8 * R ≤ 20 * R - 1 := by omega
  have hxΛ : x ∈ closedCube z (20 * R - 1) := AppA1Local261GProof.closedCube_mono z h8_le hx8
  have hyΛ : y ∈ closedCube z (20 * R - 1) := AppA1Local261GProof.closedCube_mono z h8_le hy8
  obtain ⟨_, hF_hi, hF_diff, hF_sub⟩ :=
    j1_homogeneous_pair_sandwich F ι β z (20 * R) hβ_nn (by omega) hHom
      (closedCube z (20 * R - 1)) Finset.Subset.rfl x y hxΛ hyΛ vx vy hιx hιy
  have hF_nn : 0 ≤ F.pair vx vy := (hF_sub F (fun _ _ => le_rfl)).1
  refine ⟨hF_nn, ?_⟩
  by_cases hxy : x = y
  · subst hxy
    have hmax1 : max (supDist x x) 1 = 1 := by simp [supDist, supNorm]
    rw [hmax1]
    have hEq : vx = vy := Option.some.inj (hιx.symm.trans hιy)
    subst hEq
    rw [finiteGraph_pair_self_a5 F vx]
    calc (1 : ℝ) = (1 / criticalA 1) * criticalA 1 := by field_simp [hA1_pos.ne']
      _ ≤ C_J1 * criticalA 1 := mul_le_mul_of_nonneg_right (le_max_left _ _) hA1_pos.le
  · have hd_pos : 1 ≤ supDist x y := supDist_pos_of_ne_a5 hxy
    rw [max_eq_left hd_pos]
    have hd_le_16R : supDist x y ≤ 16 * R := by
      have htri := supDist_triangle_a5 x z y
      have hxz := (mem_closedCube_iff_supDist z x (8 * R)).mp hx8
      have hyz := (mem_closedCube_iff_supDist z y (8 * R)).mp hy8
      rw [supDist_symm_a5 z y] at htri
      omega
    -- Free-boundary monotonicity `boxExpect β Λ 0 ≤ plusPair β x y`
    have hfree_le : boxExpect β (closedCube z (20 * R - 1)) 0 (fun τ => spin (τ x) * spin (τ y)) ≤
        plusPair β x y := by
      let obs : (Site → Bool) → ℝ := fun τ => spin (τ x) * spin (τ y)
      have hs : Continuous spin := continuous_of_discreteTopology
      have hobs_cont : Continuous obs :=
        (hs.comp (continuous_apply x)).mul (hs.comp (continuous_apply y))
      have hobs_bdd : ∀ τ : Site → Bool, |obs τ| ≤ 1 := fun τ => by
        dsimp [obs]; cases τ x <;> cases τ y <;> norm_num [spin]
      have hlim : Tendsto (fun M : ℕ => boxExpect β (cube M) 0 obs) atTop (𝓝 (plusPair β x y)) := by
        have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hfree_lim
          (BoundedContinuousFunction.ofNormedAddCommGroup obs hobs_cont 1 fun τ => by
            simpa [Real.norm_eq_abs] using hobs_bdd τ)
        have heq : (fun M : ℕ => ∫ τ, obs τ ∂(boxLaw β (cube M) 0 : Measure (Site → Bool))) =
            (fun M : ℕ => boxExpect β (cube M) 0 obs) :=
          funext fun M => integral_boxLaw_eq_boxExpect β (cube M) 0 obs hobs_cont hobs_bdd
        change Tendsto (fun M : ℕ => ∫ τ, obs τ ∂(boxLaw β (cube M) 0 : Measure (Site → Bool))) atTop
          (𝓝 (∫ τ, obs τ ∂(fieldState β 0 : Measure (Site → Bool)))) at ht
        rw [heq] at ht
        have hpp : plusPair β x y = ∫ τ, obs τ ∂(fieldState β 0 : Measure (Site → Bool)) := by
          rw [hpair_free x y]; unfold stateCorr
          have hprod : (fun σ : Site → Bool => ∏ i : Fin 2, spin (σ (![x, y] i))) = obs := by
            funext σ; simp [obs, Fin.prod_univ_two]
          simp_rw [hprod]; exact ht.limUnder_eq
        rwa [hpp]
      refine ge_of_tendsto hlim ?_
      refine Filter.eventually_atTop.mpr ⟨supNorm z + 20 * R + 2, fun M hM => ?_⟩
      have hsubM : closedCube z (20 * R - 1) ⊆ cube M := by
        intro w hw
        have hdw := (mem_closedCube_iff_supDist z w (20 * R - 1)).mp hw
        simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc]
        intro i
        have h1 : ((w - z) i).natAbs ≤ 20 * R - 1 :=
          (Finset.le_sup (f := fun j : Fin 3 => ((w - z) j).natAbs) (Finset.mem_univ i)).trans hdw
        have h2 : (z i).natAbs ≤ supNorm z :=
          Finset.le_sup (f := fun j : Fin 3 => (z j).natAbs) (Finset.mem_univ i)
        have hw_i : (w i).natAbs ≤ ((w - z) i).natAbs + (z i).natAbs := by
          have : w i = (w - z) i + z i := by simp
          rw [this]; exact Int.natAbs_add_le _ _
        exact abs_le.mp ((Int.abs_eq_natAbs _).trans_le (Int.ofNat_le.mpr (by omega)))
      exact freeBox_pair_mono_a5 hβ_nn hsubM hxΛ hyΛ
    have hpp_ub : plusPair β x y ≤ C_G * criticalA (supDist x y) := by
      have htr : plusPair β x y = plusPair β 0 (y - x) := by
        have := (htrans x y (-x)).1
        simpa [add_neg_cancel, sub_eq_add_neg, add_comm] using this.symm
      rw [htr]
      have hyx_ne : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
      have hmin_eq : min (supNorm (y - x)) N = supDist x y := by
        have hsn : supNorm (y - x) = supDist x y := by rw [supDist_symm_a5]; rfl
        rw [hsn, min_eq_left]
        have h20_N : ((20 * R : ℕ) : ℝ) ≤ (N : ℝ) := by
          have h1 := h20R_N.trans (mul_le_mul_of_nonneg_right (min_le_left 1 cstar_loc) (Nat.cast_nonneg N))
          simpa using h1
        have h20_nat : 20 * R ≤ N := Nat.cast_le.mp h20_N
        omega
      have := (hGβ (y - x) hyx_ne).2
      rwa [hmin_eq] at this
    have hm_ub : ∀ w : Site, w ∈ closedCube z (8 * R) →
        0 ≤ boxMean β (closedCube z (20 * R - 1)) (boundaryField β (closedCube z (20 * R - 1)) (fun _ => 1)) w ∧
        boxMean β (closedCube z (20 * R - 1)) (boundaryField β (closedCube z (20 * R - 1)) (fun _ => 1)) w ≤
          C_loc * √(criticalA (10 * R)) := by
      intro w hw8
      have hsub10 : closedCube w (10 * R) ⊆ closedCube z (20 * R - 1) := by
        intro q hq
        have hqw := (mem_closedCube_iff_supDist w q (10 * R)).mp hq
        have hwz := (mem_closedCube_iff_supDist z w (8 * R)).mp hw8
        have htri := supDist_triangle_a5 q w z
        exact (mem_closedCube_iff_supDist z q (20 * R - 1)).mpr (by omega)
      have hnb10 : ∀ q ∈ closedCube w (10 * R), neighbours q ⊆ closedCube z (20 * R - 1) := by
        intro q hq q' hq'
        have hqw := (mem_closedCube_iff_supDist w q (10 * R)).mp hq
        have hwz := (mem_closedCube_iff_supDist z w (8 * R)).mp hw8
        have hadj : Adjacent q q' := (Finset.mem_filter.mp hq').2
        have hq'q : supDist q' q ≤ 1 := by
          unfold supDist supNorm
          refine Finset.sup_le fun i _ => ?_
          have hsum1 : ∑ j : Fin 3, |q j - q' j| = 1 := hadj
          have hle1 : |q i - q' i| ≤ 1 := by
            have := Finset.single_le_sum (f := fun j : Fin 3 => |q j - q' j|)
              (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
            omega
          have habs : ((q' - q) i).natAbs = (q i - q' i).natAbs := by
            have : (q' - q) i = -(q i - q' i) := by simp [Pi.sub_apply]
            rw [this, Int.natAbs_neg]
          rw [habs]
          exact Int.ofNat_le.mp ((Int.abs_eq_natAbs _).symm.trans_le hle1)
        have htri1 := supDist_triangle_a5 q' q w
        have htri2 := supDist_triangle_a5 q' w z
        exact (mem_closedCube_iff_supDist z q' (20 * R - 1)).mpr (by omega)
      have hw_in10 : w ∈ closedCube w (10 * R) :=
        (mem_closedCube_iff_supDist w w (10 * R)).mpr (by simp [supDist, supNorm])
      obtain ⟨hnn_w, hanti⟩ := (plusBox_pair_and_mean_antitone hβ_nn hsub10 hnb10).2 w hw_in10
      have h10_N : ((10 * R : ℕ) : ℝ) ≤ cstar_loc * (N : ℝ) :=
        (Nat.cast_le.mpr (by omega : 10 * R ≤ 20 * R)).trans
          (h20R_N.trans (mul_le_mul_of_nonneg_right (min_le_right 1 cstar_loc) (Nat.cast_nonneg N)))
      exact ⟨hnn_w, hanti.trans (hlocβ.1 w (10 * R) (by omega) h10_N).2⟩
    have hA10_le : criticalA (10 * R) ≤ C_A10 * criticalA (supDist x y) := by
      by_cases hle : supDist x y ≤ 10 * R
      · have hlo := (hA_ratio (supDist x y) (10 * R) hd_pos hle).1
        have h1 : c_A ≤ criticalA (supDist x y) / criticalA (10 * R) :=
          (le_mul_of_one_le_right hc_A.le
            (Real.one_le_rpow (by rw [one_le_div (Nat.cast_pos.mpr hd_pos)]; exact_mod_cast hle)
              (by dsimp [pMinus]; linarith [h.critical.delta_gt]))).trans hlo
        have h2 : c_A * criticalA (10 * R) ≤ criticalA (supDist x y) :=
          (le_div_iff₀ (h.critical.criticalA_pos (10 * R))).mp h1
        have h3 : criticalA (10 * R) ≤ c_A⁻¹ * criticalA (supDist x y) := by
          have := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hc_A.le)
          rwa [← mul_assoc, inv_mul_cancel₀ hc_A.ne', one_mul] at this
        exact h3.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (h.critical.criticalA_pos _).le)
      · push Not at hle
        have hhi := (hA_ratio (10 * R) (supDist x y) (by omega) hle.le).2
        have hrat : ((supDist x y : ℝ) / ((10 * R : ℕ) : ℝ)) ≤ 2 := by
          rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega))]
          have : (supDist x y : ℝ) ≤ (16 * R : ℕ) := by exact_mod_cast hd_le_16R
          push_cast at this ⊢; linarith
        have hpow : ((supDist x y : ℝ) / ((10 * R : ℕ) : ℝ)) ^ pPlus ≤ (2 : ℝ) ^ pPlus :=
          Real.rpow_le_rpow (by positivity) hrat (by dsimp [pPlus]; linarith [h.critical.delta_gt])
        have h1 : criticalA (10 * R) / criticalA (supDist x y) ≤ C_A * (2 : ℝ) ^ pPlus :=
          hhi.trans (mul_le_mul_of_nonneg_left hpow hC_A.le)
        exact ((div_le_iff₀ (h.critical.criticalA_pos _)).mp h1).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (h.critical.criticalA_pos _).le)
    have hprod_m :
        boxMean β (closedCube z (20 * R - 1)) (boundaryField β (closedCube z (20 * R - 1)) (fun _ => 1)) x *
        boxMean β (closedCube z (20 * R - 1)) (boundaryField β (closedCube z (20 * R - 1)) (fun _ => 1)) y ≤
        C_loc ^ 2 * C_A10 * criticalA (supDist x y) := by
      calc _ ≤ (C_loc * √(criticalA (10 * R))) * (C_loc * √(criticalA (10 * R))) :=
            mul_le_mul (hm_ub x hx8).2 (hm_ub y hy8).2 (hm_ub y hy8).1 (by positivity)
        _ = C_loc ^ 2 * criticalA (10 * R) := by
            rw [mul_mul_mul_comm, Real.mul_self_sqrt (h.critical.criticalA_pos _).le]; ring
        _ ≤ C_loc ^ 2 * (C_A10 * criticalA (supDist x y)) :=
            mul_le_mul_of_nonneg_left hA10_le (sq_nonneg _)
        _ = C_loc ^ 2 * C_A10 * criticalA (supDist x y) := by ring
    calc F.pair vx vy
        ≤ boxExpect β (closedCube z (20 * R - 1)) 0 (fun τ => spin (τ x) * spin (τ y)) +
          boxMean β (closedCube z (20 * R - 1)) (boundaryField β (closedCube z (20 * R - 1)) (fun _ => 1)) x *
          boxMean β (closedCube z (20 * R - 1)) (boundaryField β (closedCube z (20 * R - 1)) (fun _ => 1)) y := by
          linarith
      _ ≤ C_G * criticalA (supDist x y) + C_loc ^ 2 * C_A10 * criticalA (supDist x y) :=
          add_le_add (hfree_le.trans hpp_ub) hprod_m
      _ = (C_G + C_loc ^ 2 * C_A10) * criticalA (supDist x y) := by ring
      _ ≤ C_J1 * criticalA (supDist x y) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (h.critical.criticalA_pos _).le

/-! ### 8. Helper Lemma: `closedCube z (6 * m)` Pair-Square Sum -/

private lemma cube_pair_sq_sum_le {V : Type*} [Fintype V] [DecidableEq V]
    (F : FiniteGraph V) (ι : Site → Option V) (z : Site) {R m : ℕ}
    {pMinus pPlus c_A C_A C_J1 : ℝ}
    (hpM1 : 1 < pMinus) (hpP_gt1 : 1 < pPlus) (hpP_lt : pPlus < 3 / 2)
    (hc_A : 0 < c_A) (hC_A : 0 < C_A) (hC_J1 : 0 < C_J1)
    (hA_pos : ∀ r : ℕ, 0 < criticalA r)
    (hA_ratio : ∀ r r' : ℕ, 1 ≤ r → r ≤ r' →
      c_A * ((r' : ℝ) / (r : ℝ)) ^ pMinus ≤ criticalA r / criticalA r' ∧
      criticalA r / criticalA r' ≤ C_A * ((r' : ℝ) / (r : ℝ)) ^ pPlus)
    (hm1 : 1 ≤ m) (h8mR : 8 * m ≤ R)
    (hJ1 : ∀ (x y : Site) (vx vy : V),
      x ∈ closedCube z (8 * R) → y ∈ closedCube z (8 * R) →
      ι x = some vx → ι y = some vy →
      0 ≤ F.pair vx vy ∧ F.pair vx vy ≤ C_J1 * criticalA (max (supDist x y) 1)) :
    let α_exp : ℝ := 2 - 2 * pPlus
    let K_dyad : ℝ := (2 : ℝ) ^ (1 + α_exp) / ((2 : ℝ) ^ (1 + α_exp) - 1)
    let M_sq : ℝ := 13 ^ 3 * ((C_A / criticalA 1) ^ 2 +
      26 * C_J1 ^ 2 * (C_A / c_A) ^ 2 * K_dyad * 12 ^ 3)
    ∑ y₁ ∈ closedCube z (6 * m), ∑ y₂ ∈ closedCube z (6 * m),
      (match ι y₁, ι y₂ with | some u, some w => F.pair u w | _, _ => 0) ^ 2 ≤
        M_sq * (m : ℝ) ^ 6 * criticalA m ^ 2 := by
  intro α_exp K_dyad M_sq
  have hAm : 0 < criticalA m := hA_pos m
  have hA1_pos : 0 < criticalA 1 := hA_pos 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hα_lt : α_exp < 0 := by dsimp [α_exp]; linarith
  have hα_gt : -1 < α_exp := by dsimp [α_exp]; linarith
  have h2α_gt1 : 1 < (2 : ℝ) ^ (1 + α_exp) := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith : 0 < 1 + α_exp)
  have hK_dyad : 0 < K_dyad := div_pos (Real.rpow_pos_of_pos two_pos _) (sub_pos.mpr h2α_gt1)
  have h6m_sub : closedCube z (6 * m) ⊆ closedCube z (8 * R) :=
    AppA1Local261GProof.closedCube_mono z (by omega)
  have hone_y1 : ∀ y₁ ∈ closedCube z (6 * m),
      (∑ y₂ ∈ closedCube z (6 * m),
        (match ι y₁, ι y₂ with | some u, some w => F.pair u w | _, _ => 0) ^ 2) ≤
      ((C_A / criticalA 1) ^ 2 + 26 * C_J1 ^ 2 * (C_A / c_A) ^ 2 * K_dyad * 12 ^ 3) *
        (m : ℝ) ^ 3 * criticalA m ^ 2 := by
    intro y₁ hy₁
    have hsub12 : closedCube z (6 * m) ⊆ closedCube y₁ (12 * m) := by
      intro y₂ hy₂
      have d1 := (mem_closedCube_iff_supDist z y₁ (6 * m)).mp hy₁
      have d2 := (mem_closedCube_iff_supDist z y₂ (6 * m)).mp hy₂
      have htri := supDist_triangle_a5 y₂ z y₁
      rw [supDist_symm_a5 z y₁] at htri
      exact (mem_closedCube_iff_supDist y₁ y₂ (12 * m)).mpr (by omega)
    have hcov : closedCube z (6 * m) ⊆ {y₁} ∪
        (Finset.Icc 1 (12 * m)).biUnion
          (fun k => (closedCube y₁ k \ closedCube y₁ (k - 1)) ∩ closedCube z (6 * m)) := by
      intro y₂ hy₂
      by_cases heq : y₂ = y₁
      · exact Finset.mem_union_left _ (Finset.mem_singleton.mpr heq)
      · have hd1 : 1 ≤ supDist y₂ y₁ := supDist_pos_of_ne_a5 heq
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨supDist y₂ y₁,
          Finset.mem_Icc.mpr ⟨hd1, (mem_closedCube_iff_supDist y₁ y₂ (12 * m)).mp (hsub12 hy₂)⟩,
          Finset.mem_inter.mpr ⟨?_, hy₂⟩⟩)
        rw [Finset.mem_sdiff, mem_closedCube_iff_supDist, mem_closedCube_iff_supDist]
        omega
    have h0_term :
        (match ι y₁, ι y₁ with | some u, some w => F.pair u w | _, _ => 0) ^ 2 ≤
        (C_A / criticalA 1) ^ 2 * (m : ℝ) ^ 3 * criticalA m ^ 2 := by
      have hle1 : (match ι y₁, ι y₁ with | some u, some w => F.pair u w | _, _ => 0) ^ 2 ≤ 1 := by
        cases hι : ι y₁ with
        | none => norm_num
        | some u => simp [finiteGraph_pair_self_a5 F u]
      have hA1m := (hA_ratio 1 m le_rfl hm1).2
      simp only [Nat.cast_one, div_one] at hA1m
      have h1_le : 1 ≤ (C_A / criticalA 1) * (m : ℝ) ^ pPlus * criticalA m := by
        have hmul := (div_le_iff₀ hAm).mp hA1m
        have := mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr hA1_pos.le)
        rw [mul_inv_cancel₀ hA1_pos.ne'] at this
        linarith [show C_A * (m : ℝ) ^ pPlus * criticalA m * (criticalA 1)⁻¹ =
          (C_A / criticalA 1) * (m : ℝ) ^ pPlus * criticalA m by ring]
      have hsq1 : 1 ≤ (C_A / criticalA 1) ^ 2 * ((m : ℝ) ^ pPlus) ^ 2 * criticalA m ^ 2 := by
        nlinarith [sq_nonneg ((C_A / criticalA 1) * (m : ℝ) ^ pPlus * criticalA m - 1)]
      have hm_pow : ((m : ℝ) ^ pPlus) ^ 2 ≤ (m : ℝ) ^ 3 := by
        rw [← Real.rpow_natCast ((m : ℝ) ^ pPlus) 2, ← Real.rpow_mul hm_pos.le,
          ← Real.rpow_natCast (m : ℝ) 3]
        exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hm1) (by push_cast; linarith)
      calc _ ≤ 1 := hle1
        _ ≤ (C_A / criticalA 1) ^ 2 * ((m : ℝ) ^ pPlus) ^ 2 * criticalA m ^ 2 := hsq1
        _ ≤ (C_A / criticalA 1) ^ 2 * (m : ℝ) ^ 3 * criticalA m ^ 2 := by gcongr
    have hshell_term : ∀ k ∈ Finset.Icc 1 (12 * m),
        (∑ y₂ ∈ (closedCube y₁ k \ closedCube y₁ (k - 1)) ∩ closedCube z (6 * m),
          (match ι y₁, ι y₂ with | some u, some w => F.pair u w | _, _ => 0) ^ 2) ≤
        (26 * C_J1 ^ 2 * (C_A / c_A) ^ 2 * (12 * (m : ℝ)) ^ (2 * pPlus) * criticalA m ^ 2) *
          (k : ℝ) ^ α_exp := by
      intro k hk
      have hk1 := (Finset.mem_Icc.mp hk).1
      have hk12 := (Finset.mem_Icc.mp hk).2
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
      have hAk_le : criticalA k ≤ (C_A / c_A) * ((12 * (m : ℝ)) / (k : ℝ)) ^ pPlus * criticalA m := by
        have hhi := (hA_ratio k (12 * m) hk1 hk12).2
        have hlo := (hA_ratio m (12 * m) hm1 (by omega)).1
        have hA12_pos := hA_pos (12 * m)
        have h12_ge1 : (1 : ℝ) ≤ ((12 * m : ℕ) : ℝ) / (m : ℝ) := by
          rw [one_le_div hm_pos]; exact_mod_cast (by omega : m ≤ 12 * m)
        have hA12_le : criticalA (12 * m) ≤ c_A⁻¹ * criticalA m := by
          have h1 : c_A ≤ criticalA m / criticalA (12 * m) :=
            (le_mul_of_one_le_right hc_A.le (Real.one_le_rpow h12_ge1 (by linarith))).trans hlo
          have h2 := (le_div_iff₀ hA12_pos).mp h1
          have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hc_A.le)
          rwa [← mul_assoc, inv_mul_cancel₀ hc_A.ne', one_mul] at h3
        have hAk12 : criticalA k ≤ C_A * ((12 * (m : ℝ)) / (k : ℝ)) ^ pPlus * criticalA (12 * m) := by
          have := (div_le_iff₀ hA12_pos).mp hhi
          simpa [Nat.cast_mul, Nat.cast_ofNat] using this
        calc criticalA k
            ≤ C_A * ((12 * (m : ℝ)) / (k : ℝ)) ^ pPlus * (c_A⁻¹ * criticalA m) :=
              hAk12.trans (mul_le_mul_of_nonneg_left hA12_le (by positivity))
          _ = (C_A / c_A) * ((12 * (m : ℝ)) / (k : ℝ)) ^ pPlus * criticalA m := by ring
      have hpt : ∀ y₂ ∈ (closedCube y₁ k \ closedCube y₁ (k - 1)) ∩ closedCube z (6 * m),
          (match ι y₁, ι y₂ with | some u, some w => F.pair u w | _, _ => 0) ^ 2 ≤
            (C_J1 * (C_A / c_A) * ((12 * (m : ℝ)) / (k : ℝ)) ^ pPlus * criticalA m) ^ 2 := by
        intro y₂ hy₂
        have hy₂_sh := (Finset.mem_inter.mp hy₂).1
        have hy₂_6m := (Finset.mem_inter.mp hy₂).2
        have hd_eq : supDist y₁ y₂ = k := by
          rw [supDist_symm_a5]
          have h1 := (mem_closedCube_iff_supDist y₁ y₂ k).mp (Finset.mem_sdiff.mp hy₂_sh).1
          have h2 : ¬ supDist y₂ y₁ ≤ k - 1 := fun h =>
            (Finset.mem_sdiff.mp hy₂_sh).2 ((mem_closedCube_iff_supDist y₁ y₂ (k - 1)).mpr h)
          omega
        cases hι₁ : ι y₁ with
        | none => simp only [zero_pow (by norm_num : 2 ≠ 0)]; exact sq_nonneg _
        | some u =>
            cases hι₂ : ι y₂ with
            | none => simp only [zero_pow (by norm_num : 2 ≠ 0)]; exact sq_nonneg _
            | some w =>
                obtain ⟨hnn, hub⟩ := hJ1 y₁ y₂ u w (h6m_sub hy₁) (h6m_sub hy₂_6m) hι₁ hι₂
                rw [hd_eq, max_eq_left hk1] at hub
                have hub2 : F.pair u w ≤ C_J1 * (C_A / c_A) * ((12 * (m : ℝ)) / (k : ℝ)) ^ pPlus * criticalA m := by
                  calc F.pair u w ≤ C_J1 * criticalA k := hub
                    _ ≤ C_J1 * ((C_A / c_A) * ((12 * (m : ℝ)) / (k : ℝ)) ^ pPlus * criticalA m) :=
                      mul_le_mul_of_nonneg_left hAk_le hC_J1.le
                    _ = _ := by ring
                exact pow_le_pow_left₀ hnn hub2 2
      have hcard_sh : (((closedCube y₁ k \ closedCube y₁ (k - 1)) ∩ closedCube z (6 * m)).card : ℝ) ≤
          26 * (k : ℝ) ^ 2 :=
        (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)).trans
          (card_closedCube_shell_le y₁ hk1)
      calc _ ≤ ∑ _y₂ ∈ (closedCube y₁ k \ closedCube y₁ (k - 1)) ∩ closedCube z (6 * m),
              (C_J1 * (C_A / c_A) * ((12 * (m : ℝ)) / (k : ℝ)) ^ pPlus * criticalA m) ^ 2 :=
            Finset.sum_le_sum hpt
        _ = (((closedCube y₁ k \ closedCube y₁ (k - 1)) ∩ closedCube z (6 * m)).card : ℝ) *
              (C_J1 * (C_A / c_A) * ((12 * (m : ℝ)) / (k : ℝ)) ^ pPlus * criticalA m) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (26 * (k : ℝ) ^ 2) *
              (C_J1 * (C_A / c_A) * ((12 * (m : ℝ)) / (k : ℝ)) ^ pPlus * criticalA m) ^ 2 :=
            mul_le_mul_of_nonneg_right hcard_sh (sq_nonneg _)
        _ = (26 * C_J1 ^ 2 * (C_A / c_A) ^ 2 * (12 * (m : ℝ)) ^ (2 * pPlus) * criticalA m ^ 2) *
              (k : ℝ) ^ α_exp := by
            rw [Real.div_rpow (by positivity) hk_pos.le]
            have h1 : (((12 * (m : ℝ)) ^ pPlus / (k : ℝ) ^ pPlus) ^ 2) =
                (12 * (m : ℝ)) ^ (2 * pPlus) / (k : ℝ) ^ (2 * pPlus) := by
              rw [div_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
                ← Real.rpow_natCast ((k : ℝ) ^ pPlus) 2, ← Real.rpow_mul hk_pos.le]
              have heq : pPlus * (2 : ℕ) = 2 * pPlus := by push_cast; ring
              rw [heq]
            have h2 : (k : ℝ) ^ 2 / (k : ℝ) ^ (2 * pPlus) = (k : ℝ) ^ α_exp := by
              dsimp [α_exp]; rw [← Real.rpow_natCast (k : ℝ) 2, ← Real.rpow_sub hk_pos]; norm_num
            calc (26 * (k : ℝ) ^ 2) *
                  (C_J1 * (C_A / c_A) * ((12 * (m : ℝ)) ^ pPlus / (k : ℝ) ^ pPlus) * criticalA m) ^ 2
                = (26 * C_J1 ^ 2 * (C_A / c_A) ^ 2 * criticalA m ^ 2) *
                    ((k : ℝ) ^ 2 * (((12 * (m : ℝ)) ^ pPlus / (k : ℝ) ^ pPlus) ^ 2)) := by ring
              _ = (26 * C_J1 ^ 2 * (C_A / c_A) ^ 2 * (12 * (m : ℝ)) ^ (2 * pPlus) * criticalA m ^ 2) *
                    ((k : ℝ) ^ 2 / (k : ℝ) ^ (2 * pPlus)) := by rw [h1]; ring
              _ = _ := by rw [h2]
    have hsplit :
        (∑ y₂ ∈ closedCube z (6 * m),
          (match ι y₁, ι y₂ with | some u, some w => F.pair u w | _, _ => 0) ^ 2) ≤
        (match ι y₁, ι y₁ with | some u, some w => F.pair u w | _, _ => 0) ^ 2 +
        ∑ k ∈ Finset.Icc 1 (12 * m),
          ∑ y₂ ∈ (closedCube y₁ k \ closedCube y₁ (k - 1)) ∩ closedCube z (6 * m),
            (match ι y₁, ι y₂ with | some u, some w => F.pair u w | _, _ => 0) ^ 2 := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ => sq_nonneg _).trans ?_
      refine (sum_union_le_a5 _ _ _ fun _ => sq_nonneg _).trans ?_
      rw [Finset.sum_singleton]
      exact add_le_add le_rfl (sum_biUnion_le_a5 _ _ _ fun _ => sq_nonneg _)
    have hdyad := sum_rpow_neg_le_dyadic hα_lt hα_gt (by omega : 1 ≤ 12 * m)
    have h12m_pow : (12 * (m : ℝ)) ^ (2 * pPlus) * ((12 * m : ℕ) : ℝ) ^ (1 + α_exp) =
        12 ^ 3 * (m : ℝ) ^ 3 := by
      push_cast; rw [← Real.rpow_add (by positivity)]
      have hexp : 2 * pPlus + (1 + α_exp) = 3 := by dsimp [α_exp]; ring
      rw [hexp, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    have hshells_le :
        (∑ k ∈ Finset.Icc 1 (12 * m),
          ∑ y₂ ∈ (closedCube y₁ k \ closedCube y₁ (k - 1)) ∩ closedCube z (6 * m),
            (match ι y₁, ι y₂ with | some u, some w => F.pair u w | _, _ => 0) ^ 2) ≤
        (26 * C_J1 ^ 2 * (C_A / c_A) ^ 2 * K_dyad * 12 ^ 3) * (m : ℝ) ^ 3 * criticalA m ^ 2 := by
      calc _ ≤ ∑ k ∈ Finset.Icc 1 (12 * m),
              (26 * C_J1 ^ 2 * (C_A / c_A) ^ 2 * (12 * (m : ℝ)) ^ (2 * pPlus) * criticalA m ^ 2) *
                (k : ℝ) ^ α_exp := Finset.sum_le_sum hshell_term
        _ = (26 * C_J1 ^ 2 * (C_A / c_A) ^ 2 * (12 * (m : ℝ)) ^ (2 * pPlus) * criticalA m ^ 2) *
              ∑ k ∈ Finset.Icc 1 (12 * m), (k : ℝ) ^ α_exp := (Finset.mul_sum _ _ _).symm
        _ ≤ (26 * C_J1 ^ 2 * (C_A / c_A) ^ 2 * (12 * (m : ℝ)) ^ (2 * pPlus) * criticalA m ^ 2) *
              (K_dyad * ((12 * m : ℕ) : ℝ) ^ (1 + α_exp)) :=
            mul_le_mul_of_nonneg_left hdyad (by positivity)
        _ = (26 * C_J1 ^ 2 * (C_A / c_A) ^ 2 * K_dyad * criticalA m ^ 2) *
              ((12 * (m : ℝ)) ^ (2 * pPlus) * ((12 * m : ℕ) : ℝ) ^ (1 + α_exp)) := by ring
        _ = _ := by rw [h12m_pow]; ring
    linarith
  have hcard_6m : ((closedCube z (6 * m)).card : ℝ) ≤ (13 * (m : ℝ)) ^ 3 := by
    rw [card_closedCube_eq]
    have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have h13 : (2 * (6 * (m : ℝ)) + 1) ≤ 13 * (m : ℝ) := by linarith
    push_cast
    exact pow_le_pow_left₀ (by positivity) h13 3
  calc _ ≤ ∑ _y₁ ∈ closedCube z (6 * m),
          ((C_A / criticalA 1) ^ 2 + 26 * C_J1 ^ 2 * (C_A / c_A) ^ 2 * K_dyad * 12 ^ 3) *
            (m : ℝ) ^ 3 * criticalA m ^ 2 := Finset.sum_le_sum hone_y1
    _ = ((closedCube z (6 * m)).card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (13 * (m : ℝ)) ^ 3 * _ := mul_le_mul_of_nonneg_right hcard_6m (by positivity)
    _ = M_sq * (m : ℝ) ^ 6 * criticalA m ^ 2 := by dsimp [M_sq]; ring

/-! ### 9. Main Discharge Theorem: Lemma A.5 Exponential Loss Moment (`lowtemp_A_5_ordered_5_2_two_copy_loss`) -/

set_option maxHeartbeats 800000 in
/-- **Discharge of the two-copy loss estimate (`Lemma A.5`):**
Proves `twoCopyMean F.J 0 (fun p => Φ (pqP p.1 p.2) ^ 2) ≤ C_loss * Real.exp (C_loss * |I_bands|)`
directly from `Stage1PublishedInputs Δ E δ` and the verbatim generic finite-graph two-copy
quadratic bound `OrderedExpQuadMoment` (`Ordered` Appendix C / `Huang` Lemma 12.1). -/
theorem a5_two_copy_loss_of_ordered_exp {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ)
    (hOrd : OrderedExpQuadMoment) :
    ∀ (ν₀ : ℝ), 0 < ν₀ → ∃ cstar v_loss C_loss : ℝ, 0 < cstar ∧ 0 < v_loss ∧ 1 ≤ C_loss ∧
      (∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        let N := firstExcessScale β δ
        ∀ {V : Type} [Fintype V] [DecidableEq V] (F : FiniteGraph V) (ι : Site → Option V)
          (z : Site) (R : ℕ) (I_bands : Finset ℕ),
          1 ≤ R → ((20 * R : ℕ) : ℝ) ≤ cstar * (N : ℝ) →
          IsHomogeneousInCube F ι β z (20 * R) →
          (∀ m ∈ I_bands, 1 ≤ m ∧ 8 * m ≤ R) →
          (∀ m₁ ∈ I_bands, ∀ m₂ ∈ I_bands, m₁ < m₂ → 2 ^ 18 * m₁ ≤ m₂) →
          let B_mat := bandLossMat ι z ν₀ I_bands
          let Φ : (V → ℝ) → ℝ := fun s =>
            Real.exp (v_loss * ∑ u : V, ∑ w : V, B_mat u w * (F.pair u w - 2 * s u * s w))
          twoCopyMean F.J (fun _ => 0) (fun p => Φ (pqP p.1 p.2) ^ 2) ≤
            C_loss * Real.exp (C_loss * (I_bands.card : ℝ))) := by
  classical
  intro ν₀ hν₀
  obtain ⟨c_ord, C_ord, hc_ord, hC_ord, hOrd_all⟩ := hOrd
  obtain ⟨cstar, C_J1, hcstar, hC_J1, hJ1_ev⟩ := j1_pair_upper_bound h
  let pMinus : ℝ := (1 + 2 * Δ) / 2
  let pPlus : ℝ := (2 * Δ + 3 / 2) / 2
  have hpM1 : 1 < pMinus := by dsimp [pMinus]; linarith [h.critical.delta_gt]
  have hpM2 : pMinus < 2 * Δ := by dsimp [pMinus]; linarith [h.critical.delta_gt]
  have hpP1 : 2 * Δ < pPlus := by dsimp [pPlus]; linarith [h.critical.delta_lt]
  have hpP2 : pPlus < 3 / 2 := by dsimp [pPlus]; linarith [h.critical.delta_lt]
  have hpP_gt1 : 1 < pPlus := lt_trans hpM1 (lt_trans hpM2 hpP1)
  obtain ⟨c_A, C_A, hc_A, hC_A, -, hA_ratio⟩ :=
    h.critical.critical_pair_bounds pMinus pPlus hpM1 hpM2 hpP1 hpP2
  have hA1_pos : 0 < criticalA 1 := h.critical.criticalA_pos 1
  have h2ν_gt1 : 1 < (2 : ℝ) ^ ν₀ := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hν₀
  let K_ν : ℝ := (2 : ℝ) ^ ν₀ / ((2 : ℝ) ^ ν₀ - 1)
  have hK_ν : 0 < K_ν := div_pos (Real.rpow_pos_of_pos two_pos ν₀) (sub_pos.mpr h2ν_gt1)
  let C_sum : ℝ := 13 ^ 3 * K_ν
  have hC_sum : 0 < C_sum := by dsimp [C_sum]; positivity
  let α_exp : ℝ := 2 - 2 * pPlus
  have h1α_pos : 0 < 1 + α_exp := by dsimp [α_exp]; linarith [hpP2]
  have h2α_gt1 : 1 < (2 : ℝ) ^ (1 + α_exp) := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two h1α_pos
  let K_dyad : ℝ := (2 : ℝ) ^ (1 + α_exp) / ((2 : ℝ) ^ (1 + α_exp) - 1)
  have hK_dyad : 0 < K_dyad := div_pos (Real.rpow_pos_of_pos two_pos _) (sub_pos.mpr h2α_gt1)
  let M_sq : ℝ := 13 ^ 3 * ((C_A / criticalA 1) ^ 2 +
    26 * C_J1 ^ 2 * (C_A / c_A) ^ 2 * K_dyad * 12 ^ 3)
  have hM_sq : 0 < M_sq := by dsimp [M_sq]; positivity
  let C_tr1 : ℝ := K_ν ^ 2 * M_sq
  have hC_tr1 : 0 < C_tr1 := by dsimp [C_tr1]; positivity
  let C_cross : ℝ := C_sum ^ 2 * (C_J1 / c_A) ^ 2 / c_A
  have hC_cross : 0 < C_cross := by dsimp [C_cross]; positivity
  let C_tr : ℝ := C_tr1 + 2 * C_cross
  have hC_tr : 0 < C_tr := by dsimp [C_tr]; positivity
  let C_op : ℝ := √C_tr1 + 2 * √C_cross
  have hC_op : 0 < C_op := by dsimp [C_op]; positivity
  let v_loss : ℝ := c_ord / C_op
  have hv_loss : 0 < v_loss := div_pos hc_ord hC_op
  let C_loss : ℝ := max C_ord (C_ord * v_loss ^ 2 * C_tr)
  have hC_loss : 1 ≤ C_loss := hC_ord.trans (le_max_left _ _)
  refine ⟨cstar, v_loss, C_loss, hcstar, hv_loss, hC_loss, ?_⟩
  filter_upwards [hJ1_ev] with β hJ1β
  intro N V _ _ F ι z R I_bands hR1 h20R_N hHom hI_range hI_sep B_mat Φ
  have hJ1 := hJ1β F ι z R hR1 h20R_N hHom
  let trBlock (m₁ m₂ : ℕ) : ℝ :=
    ∑ u : V, ∑ v₁ : V, ∑ w : V, ∑ q : V,
      bandLossMatOne ι z ν₀ m₁ u v₁ * F.pair v₁ w * bandLossMatOne ι z ν₀ m₂ w q * F.pair q u
  have htr_self : ∀ m ∈ I_bands, trBlock m m ≤ C_tr1 := by
    intro m hm
    obtain ⟨hm1, h8mR⟩ := hI_range m hm
    refine bandLossMatOne_self_trace_le F ι z hν₀ hm1 (h.critical.criticalA_pos m) hM_sq.le ?_
    exact cube_pair_sq_sum_le F ι z hpM1 hpP_gt1 hpP2 hc_A hC_A hC_J1
      h.critical.criticalA_pos hA_ratio hm1 h8mR hJ1
  have htr_cross : ∀ m₁ ∈ I_bands, ∀ m₂ ∈ I_bands, m₁ < m₂ →
      trBlock m₁ m₂ ≤ C_cross * ((m₁ : ℝ) / (m₂ : ℝ)) ^ pMinus := by
    intro m₁ hm₁ m₂ hm₂ hlt
    obtain ⟨hm₁1, h8m₁R⟩ := hI_range m₁ hm₁
    obtain ⟨hm₂1, h8m₂R⟩ := hI_range m₂ hm₂
    have hsep := hI_sep m₁ hm₁ m₂ hm₂ hlt
    have hAm₁ : 0 < criticalA m₁ := h.critical.criticalA_pos m₁
    have hAm₂ : 0 < criticalA m₂ := h.critical.criticalA_pos m₂
    have hsupp : ∀ (m : ℕ) (a b : V), bandLossMatOne ι z ν₀ m a b ≠ 0 →
        (∃ x ∈ bandSet z m, ι x = some a) ∧ (∃ y ∈ bandSet z m, ι y = some b) := by
      intro m a b hne
      by_contra hnot; apply hne
      unfold bandLossMatOne
      refine Finset.sum_eq_zero fun j _ => ?_
      have h0 : (∑ c ∈ bandGridCorners z m (2 ^ j),
          (∑ y ∈ bandCell c (2 ^ j), if ι y = some a then uniformWeight (bandCell c (2 ^ j)) y else 0) *
          (∑ y ∈ bandCell c (2 ^ j), if ι y = some b then uniformWeight (bandCell c (2 ^ j)) y else 0)) = 0 := by
        refine Finset.sum_eq_zero fun c hc => ?_
        have hsub := (Finset.mem_filter.mp hc).2.2
        by_cases ha : ∃ x ∈ bandSet z m, ι x = some a
        · have hb : ¬ ∃ y ∈ bandSet z m, ι y = some b := fun hb => hnot ⟨ha, hb⟩
          have hb0 : (∑ y ∈ bandCell c (2 ^ j), if ι y = some b then uniformWeight (bandCell c (2 ^ j)) y else 0) = 0 :=
            Finset.sum_eq_zero fun y hy => by
              have : ι y ≠ some b := fun h => hb ⟨y, hsub hy, h⟩; simp [this]
          rw [hb0, mul_zero]
        · have ha0 : (∑ y ∈ bandCell c (2 ^ j), if ι y = some a then uniformWeight (bandCell c (2 ^ j)) y else 0) = 0 :=
            Finset.sum_eq_zero fun y hy => by
              have : ι y ≠ some a := fun h => ha ⟨y, hsub hy, h⟩; simp [this]
          rw [ha0, zero_mul]
      dsimp only; rw [h0, mul_zero]
    have hpair_far : ∀ (a b : V),
        (∃ x ∈ bandSet z m₁, ι x = some a) → (∃ y ∈ bandSet z m₂, ι y = some b) →
        0 ≤ F.pair a b ∧ F.pair a b ≤ (C_J1 / c_A) * criticalA m₂ := by
      rintro a b ⟨x, hx, hιx⟩ ⟨y, hy, hιy⟩
      have hx6 := (Finset.mem_sdiff.mp hx).1
      have hy6 := (Finset.mem_sdiff.mp hy).1
      have hy_out : ¬ y ∈ openCube z (2 * m₂) := (Finset.mem_sdiff.mp hy).2
      have hxz : supDist x z ≤ 6 * m₁ := (mem_closedCube_iff_supDist z x (6 * m₁)).mp hx6
      have hyz : 2 * m₂ ≤ supDist y z := by
        by_contra hlt2; push Not at hlt2
        apply hy_out
        simp only [openCube, Fintype.mem_piFinset, Finset.mem_Ioo]
        intro i
        have hi : ((y - z) i).natAbs ≤ supDist y z :=
          Finset.le_sup (f := fun j : Fin 3 => ((y - z) j).natAbs) (Finset.mem_univ i)
        have hlt_i : |(y - z) i| < ((2 * m₂ : ℕ) : ℤ) :=
          (Int.abs_eq_natAbs _).trans_lt (Int.ofNat_lt.mpr (by omega))
        have habs := abs_lt.mp hlt_i
        simp only [Pi.sub_apply] at habs
        omega
      have htri := supDist_triangle_a5 y x z
      have hxy_ge : m₂ ≤ supDist x y := by rw [supDist_symm_a5]; omega
      have hx8 : x ∈ closedCube z (8 * R) := AppA1Local261GProof.closedCube_mono z (by omega) hx6
      have hy8 : y ∈ closedCube z (8 * R) := AppA1Local261GProof.closedCube_mono z (by omega) hy6
      obtain ⟨hnn, hub⟩ := hJ1 x y a b hx8 hy8 hιx hιy
      rw [max_eq_left (hm₂1.trans hxy_ge)] at hub
      have hA_le : criticalA (supDist x y) ≤ c_A⁻¹ * criticalA m₂ := by
        have hlo := (hA_ratio m₂ (supDist x y) hm₂1 hxy_ge).1
        have hge1 : (1 : ℝ) ≤ (supDist x y : ℝ) / (m₂ : ℝ) := by
          rw [one_le_div (Nat.cast_pos.mpr hm₂1)]; exact_mod_cast hxy_ge
        have h1 : c_A ≤ criticalA m₂ / criticalA (supDist x y) :=
          (le_mul_of_one_le_right hc_A.le (Real.one_le_rpow hge1 (by linarith))).trans hlo
        have h2 := (le_div_iff₀ (h.critical.criticalA_pos _)).mp h1
        have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hc_A.le)
        rwa [← mul_assoc, inv_mul_cancel₀ hc_A.ne', one_mul] at h3
      refine ⟨hnn, ?_⟩
      calc F.pair a b ≤ C_J1 * criticalA (supDist x y) := hub
        _ ≤ C_J1 * (c_A⁻¹ * criticalA m₂) := mul_le_mul_of_nonneg_left hA_le hC_J1.le
        _ = (C_J1 / c_A) * criticalA m₂ := by ring
    have hpt : ∀ u v₁ w q : V,
        bandLossMatOne ι z ν₀ m₁ u v₁ * F.pair v₁ w * bandLossMatOne ι z ν₀ m₂ w q * F.pair q u ≤
        bandLossMatOne ι z ν₀ m₁ u v₁ * bandLossMatOne ι z ν₀ m₂ w q * ((C_J1 / c_A) * criticalA m₂) ^ 2 := by
      intro u v₁ w q
      by_cases h1 : bandLossMatOne ι z ν₀ m₁ u v₁ = 0
      · rw [h1]; simp
      · by_cases h2 : bandLossMatOne ι z ν₀ m₂ w q = 0
        · rw [h2]; simp
        · obtain ⟨hu, hv₁⟩ := hsupp m₁ u v₁ h1
          obtain ⟨hw, hq⟩ := hsupp m₂ w q h2
          obtain ⟨hp1_nn, hp1⟩ := hpair_far v₁ w hv₁ hw
          obtain ⟨hp2_nn, hp2⟩ := hpair_far u q hu hq
          rw [finiteGraph_pair_symm_a5 F q u]
          have hb1_nn := bandLossMatOne_nonneg ι z ν₀ m₁ hAm₁ u v₁
          have hb2_nn := bandLossMatOne_nonneg ι z ν₀ m₂ hAm₂ w q
          have hprod : F.pair v₁ w * F.pair u q ≤ ((C_J1 / c_A) * criticalA m₂) ^ 2 := by
            rw [sq]; exact mul_le_mul hp1 hp2 hp2_nn (by positivity)
          calc bandLossMatOne ι z ν₀ m₁ u v₁ * F.pair v₁ w * bandLossMatOne ι z ν₀ m₂ w q * F.pair u q
              = (bandLossMatOne ι z ν₀ m₁ u v₁ * bandLossMatOne ι z ν₀ m₂ w q) * (F.pair v₁ w * F.pair u q) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hprod (mul_nonneg hb1_nn hb2_nn)
    have hsum1 := bandLossMatOne_entry_sum_le ι z hν₀ hm₁1 hAm₁
    have hsum2 := bandLossMatOne_entry_sum_le ι z hν₀ hm₂1 hAm₂
    have hA_rat : criticalA m₂ / criticalA m₁ ≤ c_A⁻¹ * ((m₁ : ℝ) / (m₂ : ℝ)) ^ pMinus := by
      have hlo := (hA_ratio m₁ m₂ hm₁1 hlt.le).1
      have h1 : c_A * ((m₂ : ℝ) / (m₁ : ℝ)) ^ pMinus * criticalA m₂ ≤ criticalA m₁ :=
        (le_div_iff₀ hAm₂).mp hlo
      have hpos : 0 < c_A * ((m₂ : ℝ) / (m₁ : ℝ)) ^ pMinus := by positivity
      have h2 : criticalA m₂ / criticalA m₁ ≤ (c_A * ((m₂ : ℝ) / (m₁ : ℝ)) ^ pMinus)⁻¹ := by
        rw [div_le_iff₀ hAm₁]
        have hm := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hpos.le)
        rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul] at hm
        linarith
      have hinv : (c_A * ((m₂ : ℝ) / (m₁ : ℝ)) ^ pMinus)⁻¹ = c_A⁻¹ * ((m₁ : ℝ) / (m₂ : ℝ)) ^ pMinus := by
        rw [mul_inv, ← Real.inv_rpow (by positivity), inv_div]
      rwa [hinv] at h2
    have hfac_sum :
        (∑ u : V, ∑ v₁ : V, ∑ w : V, ∑ q : V,
          bandLossMatOne ι z ν₀ m₁ u v₁ * bandLossMatOne ι z ν₀ m₂ w q * ((C_J1 / c_A) * criticalA m₂) ^ 2) =
        (∑ u : V, ∑ v₁ : V, bandLossMatOne ι z ν₀ m₁ u v₁) *
        (∑ w : V, ∑ q : V, bandLossMatOne ι z ν₀ m₂ w q) * ((C_J1 / c_A) * criticalA m₂) ^ 2 := by
      simp_rw [← Finset.sum_mul]
      congr 1
      have h1 : ∀ u v₁ : V,
          (∑ w : V, ∑ q : V, bandLossMatOne ι z ν₀ m₁ u v₁ * bandLossMatOne ι z ν₀ m₂ w q) =
          bandLossMatOne ι z ν₀ m₁ u v₁ * ∑ w : V, ∑ q : V, bandLossMatOne ι z ν₀ m₂ w q := by
        intro u v₁; simp_rw [← Finset.mul_sum]
      simp_rw [h1, ← Finset.sum_mul]
    calc trBlock m₁ m₂
        ≤ ∑ u : V, ∑ v₁ : V, ∑ w : V, ∑ q : V,
            bandLossMatOne ι z ν₀ m₁ u v₁ * bandLossMatOne ι z ν₀ m₂ w q * ((C_J1 / c_A) * criticalA m₂) ^ 2 :=
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v₁ _ =>
            Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun q _ => hpt u v₁ w q
      _ = (∑ u : V, ∑ v₁ : V, bandLossMatOne ι z ν₀ m₁ u v₁) *
          (∑ w : V, ∑ q : V, bandLossMatOne ι z ν₀ m₂ w q) * ((C_J1 / c_A) * criticalA m₂) ^ 2 := hfac_sum
      _ ≤ (C_sum / criticalA m₁) * (C_sum / criticalA m₂) * ((C_J1 / c_A) * criticalA m₂) ^ 2 := by
          gcongr
          exact Finset.sum_nonneg fun w _ => Finset.sum_nonneg fun q _ =>
            bandLossMatOne_nonneg ι z ν₀ m₂ hAm₂ w q
      _ = C_sum ^ 2 * (C_J1 / c_A) ^ 2 * (criticalA m₂ / criticalA m₁) := by
          field_simp [hAm₁.ne', hAm₂.ne']
      _ ≤ C_sum ^ 2 * (C_J1 / c_A) ^ 2 * (c_A⁻¹ * ((m₁ : ℝ) / (m₂ : ℝ)) ^ pMinus) :=
          mul_le_mul_of_nonneg_left hA_rat (by positivity)
      _ = C_cross * ((m₁ : ℝ) / (m₂ : ℝ)) ^ pMinus := by dsimp [C_cross]; ring
  have htrBlock_symm : ∀ m₁ m₂ : ℕ, trBlock m₁ m₂ = trBlock m₂ m₁ := by
    intro m₁ m₂; dsimp [trBlock]
    rw [Finset.sum_comm]
    have h1 : ∀ v₁ : V, (∑ u : V, ∑ w : V, ∑ q : V,
        bandLossMatOne ι z ν₀ m₁ u v₁ * F.pair v₁ w * bandLossMatOne ι z ν₀ m₂ w q * F.pair q u) =
        ∑ w : V, ∑ q : V, ∑ u : V,
          bandLossMatOne ι z ν₀ m₂ w q * F.pair q u * bandLossMatOne ι z ν₀ m₁ u v₁ * F.pair v₁ w := by
      intro v₁; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun u _ => by ring
    simp_rw [h1]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ => Finset.sum_comm
  have htr_row_le : ∀ m₁ ∈ I_bands,
      (∑ m₂ ∈ I_bands, trBlock m₁ m₂) ≤ C_tr ∧
      (∑ m₂ ∈ I_bands, √(trBlock m₁ m₂)) ≤ C_op := by
    intro m₁ hm₁
    have hpart : ∀ f : ℕ → ℝ,
        (∑ m₂ ∈ I_bands, f m₂) =
        f m₁ + (∑ m₂ ∈ I_bands.filter (fun m => m₁ < m), f m₂) +
          (∑ m₂ ∈ I_bands.filter (fun m => m < m₁), f m₂) := by
      intro f
      have h1 := Finset.sum_filter_add_sum_filter_not I_bands (fun m => m = m₁) f
      have h2 := Finset.sum_filter_add_sum_filter_not (I_bands.filter (fun m => ¬ m = m₁)) (fun m => m₁ < m) f
      have hflt_eq : I_bands.filter (fun m => m = m₁) = {m₁} := by
        ext m; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ hm₁, h⟩⟩
      have hflt_gt : (I_bands.filter (fun m => ¬ m = m₁)).filter (fun m => m₁ < m) =
          I_bands.filter (fun m => m₁ < m) := by
        ext m; simp only [Finset.mem_filter]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by omega⟩, h.2⟩⟩
      have hflt_lt : (I_bands.filter (fun m => ¬ m = m₁)).filter (fun m => ¬ m₁ < m) =
          I_bands.filter (fun m => m < m₁) := by
        ext m; simp only [Finset.mem_filter]
        exact ⟨fun h => ⟨h.1.1, by have := h.1.2; have := h.2; omega⟩,
               fun h => ⟨⟨h.1, by omega⟩, by omega⟩⟩
      rw [hflt_eq, Finset.sum_singleton] at h1
      rw [hflt_gt, hflt_lt] at h2
      linarith
    obtain ⟨hlac_hi, hlac_lo⟩ := lacunary_band_sums hpM1 (fun m hm => (hI_range m hm).1) hI_sep hm₁
    have hself := htr_self m₁ hm₁
    constructor
    · rw [hpart (trBlock m₁)]
      have hhi : (∑ m₂ ∈ I_bands.filter (fun m => m₁ < m), trBlock m₁ m₂) ≤ C_cross := by
        calc _ ≤ ∑ m₂ ∈ I_bands.filter (fun m => m₁ < m), C_cross * ((m₁ : ℝ) / (m₂ : ℝ)) ^ pMinus :=
              Finset.sum_le_sum fun m₂ hm₂ => htr_cross m₁ hm₁ m₂ (Finset.mem_filter.mp hm₂).1 (Finset.mem_filter.mp hm₂).2
          _ ≤ ∑ m₂ ∈ I_bands.filter (fun m => m₁ < m), C_cross * ((m₁ : ℝ) / (m₂ : ℝ)) ^ (pMinus / 2) := by
              refine Finset.sum_le_sum fun m₂ hm₂ => mul_le_mul_of_nonneg_left ?_ hC_cross.le
              have hm₁1 := (hI_range m₁ hm₁).1
              have hlt := (Finset.mem_filter.mp hm₂).2
              have hle1 : (m₁ : ℝ) / (m₂ : ℝ) ≤ 1 := by
                rw [div_le_one (Nat.cast_pos.mpr (by omega))]; exact_mod_cast hlt.le
              have hpos_r : 0 < (m₁ : ℝ) / (m₂ : ℝ) := div_pos (Nat.cast_pos.mpr hm₁1) (Nat.cast_pos.mpr (by omega))
              exact Real.rpow_le_rpow_of_exponent_ge hpos_r hle1 (by linarith)
          _ = C_cross * ∑ m₂ ∈ I_bands.filter (fun m => m₁ < m), ((m₁ : ℝ) / (m₂ : ℝ)) ^ (pMinus / 2) :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ C_cross * 1 := mul_le_mul_of_nonneg_left hlac_hi hC_cross.le
          _ = C_cross := mul_one _
      have hlo : (∑ m₂ ∈ I_bands.filter (fun m => m < m₁), trBlock m₁ m₂) ≤ C_cross := by
        calc _ = ∑ m₂ ∈ I_bands.filter (fun m => m < m₁), trBlock m₂ m₁ :=
              Finset.sum_congr rfl fun m₂ _ => htrBlock_symm m₁ m₂
          _ ≤ ∑ m₂ ∈ I_bands.filter (fun m => m < m₁), C_cross * ((m₂ : ℝ) / (m₁ : ℝ)) ^ pMinus :=
              Finset.sum_le_sum fun m₂ hm₂ => htr_cross m₂ (Finset.mem_filter.mp hm₂).1 m₁ hm₁ (Finset.mem_filter.mp hm₂).2
          _ ≤ ∑ m₂ ∈ I_bands.filter (fun m => m < m₁), C_cross * ((m₂ : ℝ) / (m₁ : ℝ)) ^ (pMinus / 2) := by
              refine Finset.sum_le_sum fun m₂ hm₂ => mul_le_mul_of_nonneg_left ?_ hC_cross.le
              have hm₂1 := (hI_range m₂ (Finset.mem_filter.mp hm₂).1).1
              have hlt := (Finset.mem_filter.mp hm₂).2
              have hle1 : (m₂ : ℝ) / (m₁ : ℝ) ≤ 1 := by
                rw [div_le_one (Nat.cast_pos.mpr (by omega))]; exact_mod_cast hlt.le
              have hpos_r : 0 < (m₂ : ℝ) / (m₁ : ℝ) := div_pos (Nat.cast_pos.mpr hm₂1) (Nat.cast_pos.mpr (by omega))
              exact Real.rpow_le_rpow_of_exponent_ge hpos_r hle1 (by linarith)
          _ = C_cross * ∑ m₂ ∈ I_bands.filter (fun m => m < m₁), ((m₂ : ℝ) / (m₁ : ℝ)) ^ (pMinus / 2) :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ C_cross * 1 := mul_le_mul_of_nonneg_left hlac_lo hC_cross.le
          _ = C_cross := mul_one _
      dsimp [C_tr]; linarith
    · rw [hpart (fun m₂ => √(trBlock m₁ m₂))]
      have hsqrt_rpow : ∀ r : ℝ, 0 ≤ r → √(C_cross * r ^ pMinus) = √C_cross * r ^ (pMinus / 2) := by
        intro r hr
        rw [Real.sqrt_mul hC_cross.le]; congr 1
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hr]; congr 1; ring
      have hhi : (∑ m₂ ∈ I_bands.filter (fun m => m₁ < m), √(trBlock m₁ m₂)) ≤ √C_cross := by
        calc _ ≤ ∑ m₂ ∈ I_bands.filter (fun m => m₁ < m), √(C_cross * ((m₁ : ℝ) / (m₂ : ℝ)) ^ pMinus) :=
              Finset.sum_le_sum fun m₂ hm₂ => Real.sqrt_le_sqrt
                (htr_cross m₁ hm₁ m₂ (Finset.mem_filter.mp hm₂).1 (Finset.mem_filter.mp hm₂).2)
          _ = √C_cross * ∑ m₂ ∈ I_bands.filter (fun m => m₁ < m), ((m₁ : ℝ) / (m₂ : ℝ)) ^ (pMinus / 2) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun m₂ _ => hsqrt_rpow _ (by positivity)
          _ ≤ √C_cross * 1 := mul_le_mul_of_nonneg_left hlac_hi (Real.sqrt_nonneg _)
          _ = √C_cross := mul_one _
      have hlo : (∑ m₂ ∈ I_bands.filter (fun m => m < m₁), √(trBlock m₁ m₂)) ≤ √C_cross := by
        calc _ = ∑ m₂ ∈ I_bands.filter (fun m => m < m₁), √(trBlock m₂ m₁) :=
              Finset.sum_congr rfl fun m₂ _ => congrArg Real.sqrt (htrBlock_symm m₁ m₂)
          _ ≤ ∑ m₂ ∈ I_bands.filter (fun m => m < m₁), √(C_cross * ((m₂ : ℝ) / (m₁ : ℝ)) ^ pMinus) :=
              Finset.sum_le_sum fun m₂ hm₂ => Real.sqrt_le_sqrt
                (htr_cross m₂ (Finset.mem_filter.mp hm₂).1 m₁ hm₁ (Finset.mem_filter.mp hm₂).2)
          _ = √C_cross * ∑ m₂ ∈ I_bands.filter (fun m => m < m₁), ((m₂ : ℝ) / (m₁ : ℝ)) ^ (pMinus / 2) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun m₂ _ => hsqrt_rpow _ (by positivity)
          _ ≤ √C_cross * 1 := mul_le_mul_of_nonneg_left hlac_lo (Real.sqrt_nonneg _)
          _ = √C_cross := mul_one _
      have hs_le : √(trBlock m₁ m₁) ≤ √C_tr1 := Real.sqrt_le_sqrt hself
      dsimp [C_op]; linarith
  -- Expand total trace `Tr(B_mat G_F B_mat G_F) ≤ C_tr * |I_bands|`
  have hTr_tot :
      (∑ u : V, ∑ v₁ : V, ∑ w : V, ∑ q : V,
        B_mat u v₁ * F.pair v₁ w * B_mat w q * F.pair q u) ≤
      C_tr * (I_bands.card : ℝ) := by
    have hexp :
        (∑ u : V, ∑ v₁ : V, ∑ w : V, ∑ q : V,
          B_mat u v₁ * F.pair v₁ w * B_mat w q * F.pair q u) =
        ∑ m₁ ∈ I_bands, ∑ m₂ ∈ I_bands, trBlock m₁ m₂ := by
      dsimp [B_mat, trBlock]; simp_rw [bandLossMat_eq_sum_one]
      have hpt : ∀ u v₁ w q : V,
          (∑ m₁ ∈ I_bands, bandLossMatOne ι z ν₀ m₁ u v₁) * F.pair v₁ w *
          (∑ m₂ ∈ I_bands, bandLossMatOne ι z ν₀ m₂ w q) * F.pair q u =
          ∑ m₁ ∈ I_bands, ∑ m₂ ∈ I_bands,
            bandLossMatOne ι z ν₀ m₁ u v₁ * F.pair v₁ w * bandLossMatOne ι z ν₀ m₂ w q * F.pair q u := by
        intro u v₁ w q
        rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m₁ _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
      simp_rw [hpt]
      have hpush : ∀ (g : ℕ → ℕ → V → ℝ),
          (∑ a : V, ∑ m₁ ∈ I_bands, ∑ m₂ ∈ I_bands, g m₁ m₂ a) =
          ∑ m₁ ∈ I_bands, ∑ m₂ ∈ I_bands, ∑ a : V, g m₁ m₂ a := fun g => by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      simp_rw [hpush (fun m₁ m₂ q => bandLossMatOne ι z ν₀ m₁ _ _ * F.pair _ _ * bandLossMatOne ι z ν₀ m₂ _ q * F.pair q _)]
      simp_rw [hpush (fun m₁ m₂ w => ∑ q : V, bandLossMatOne ι z ν₀ m₁ _ _ * F.pair _ w * bandLossMatOne ι z ν₀ m₂ w q * F.pair q _)]
      simp_rw [hpush (fun m₁ m₂ v₁ => ∑ w : V, ∑ q : V, bandLossMatOne ι z ν₀ m₁ _ v₁ * F.pair v₁ w * bandLossMatOne ι z ν₀ m₂ w q * F.pair q _)]
      exact hpush (fun m₁ m₂ u => ∑ v₁ : V, ∑ w : V, ∑ q : V, bandLossMatOne ι z ν₀ m₁ u v₁ * F.pair v₁ w * bandLossMatOne ι z ν₀ m₂ w q * F.pair q u)
    rw [hexp]
    calc _ ≤ ∑ _m₁ ∈ I_bands, C_tr := Finset.sum_le_sum fun m₁ hm₁ => (htr_row_le m₁ hm₁).1
      _ = C_tr * (I_bands.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- Operator norm bound via block Cauchy–Schwarz + AM–GM!
  have hOp_tot : ∀ x : V → ℝ,
      (∑ u : V, ∑ v₁ : V, ∑ w : V, ∑ q : V,
        x u * B_mat u v₁ * F.pair v₁ w * B_mat w q * x q) ≤
      C_op * (∑ u : V, ∑ w : V, x u * B_mat u w * x w) := by
    intro x
    let E_b (m : ℕ) : ℝ := ∑ u : V, ∑ w : V, x u * bandLossMatOne ι z ν₀ m u w * x w
    have hE_nn : ∀ m ∈ I_bands, 0 ≤ E_b m := fun m _ =>
      bandLossMatOne_quad_nonneg ι z ν₀ m (h.critical.criticalA_pos m) x
    have hB_E : (∑ u : V, ∑ w : V, x u * B_mat u w * x w) = ∑ m ∈ I_bands, E_b m := by
      dsimp [B_mat, E_b]; simp_rw [bandLossMat_eq_sum_one]
      have h1 : ∀ u w : V, x u * (∑ m ∈ I_bands, bandLossMatOne ι z ν₀ m u w) * x w =
          ∑ m ∈ I_bands, x u * bandLossMatOne ι z ν₀ m u w * x w := fun u w => by
        rw [Finset.mul_sum, Finset.sum_mul]
      simp_rw [h1]; rw [Finset.sum_comm]
      have h2 : ∀ w : V, (∑ u : V, ∑ m ∈ I_bands, x u * bandLossMatOne ι z ν₀ m u w * x w) =
          ∑ m ∈ I_bands, ∑ u : V, x u * bandLossMatOne ι z ν₀ m u w * x w := fun _ => Finset.sum_comm
      simp_rw [h2]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    have hLHS_exp :
        (∑ u : V, ∑ v₁ : V, ∑ w : V, ∑ q : V,
          x u * B_mat u v₁ * F.pair v₁ w * B_mat w q * x q) =
        ∑ m₁ ∈ I_bands, ∑ m₂ ∈ I_bands,
          ∑ u : V, ∑ v₁ : V, ∑ w : V, ∑ q : V,
            x u * bandLossMatOne ι z ν₀ m₁ u v₁ * F.pair v₁ w * bandLossMatOne ι z ν₀ m₂ w q * x q := by
      dsimp [B_mat]; simp_rw [bandLossMat_eq_sum_one]
      have hpt : ∀ u v₁ w q : V,
          x u * (∑ m₁ ∈ I_bands, bandLossMatOne ι z ν₀ m₁ u v₁) * F.pair v₁ w *
          (∑ m₂ ∈ I_bands, bandLossMatOne ι z ν₀ m₂ w q) * x q =
          ∑ m₁ ∈ I_bands, ∑ m₂ ∈ I_bands,
            x u * bandLossMatOne ι z ν₀ m₁ u v₁ * F.pair v₁ w * bandLossMatOne ι z ν₀ m₂ w q * x q := by
        intro u v₁ w q
        rw [Finset.mul_sum (a := x u), Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m₁ _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
      simp_rw [hpt]
      have hpush : ∀ (g : ℕ → ℕ → V → ℝ),
          (∑ a : V, ∑ m₁ ∈ I_bands, ∑ m₂ ∈ I_bands, g m₁ m₂ a) =
          ∑ m₁ ∈ I_bands, ∑ m₂ ∈ I_bands, ∑ a : V, g m₁ m₂ a := fun g => by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      simp_rw [hpush (fun m₁ m₂ q => x _ * bandLossMatOne ι z ν₀ m₁ _ _ * F.pair _ _ * bandLossMatOne ι z ν₀ m₂ _ q * x q)]
      simp_rw [hpush (fun m₁ m₂ w => ∑ q : V, x _ * bandLossMatOne ι z ν₀ m₁ _ _ * F.pair _ w * bandLossMatOne ι z ν₀ m₂ w q * x q)]
      simp_rw [hpush (fun m₁ m₂ v₁ => ∑ w : V, ∑ q : V, x _ * bandLossMatOne ι z ν₀ m₁ _ v₁ * F.pair v₁ w * bandLossMatOne ι z ν₀ m₂ w q * x q)]
      exact hpush (fun m₁ m₂ u => ∑ v₁ : V, ∑ w : V, ∑ q : V, x u * bandLossMatOne ι z ν₀ m₁ u v₁ * F.pair v₁ w * bandLossMatOne ι z ν₀ m₂ w q * x q)
    rw [hLHS_exp, hB_E]
    calc _ ≤ ∑ m₁ ∈ I_bands, ∑ m₂ ∈ I_bands,
            √(trBlock m₁ m₂) * √(E_b m₁) * √(E_b m₂) :=
          Finset.sum_le_sum fun m₁ _ => Finset.sum_le_sum fun m₂ _ =>
            bandLossMatOne_block_cs F ι z ν₀ m₁ m₂
              (h.critical.criticalA_pos m₁) (h.critical.criticalA_pos m₂) x
      _ ≤ ∑ m₁ ∈ I_bands, ∑ m₂ ∈ I_bands,
            √(trBlock m₁ m₂) * ((E_b m₁ + E_b m₂) / 2) := by
          refine Finset.sum_le_sum fun m₁ hm₁ => Finset.sum_le_sum fun m₂ hm₂ => ?_
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
          have hsq := sq_nonneg (√(E_b m₁) - √(E_b m₂))
          rw [sub_sq, Real.sq_sqrt (hE_nn m₁ hm₁), Real.sq_sqrt (hE_nn m₂ hm₂)] at hsq
          linarith
      _ = ∑ m₁ ∈ I_bands, E_b m₁ * ∑ m₂ ∈ I_bands, √(trBlock m₁ m₂) := by
          have hsplit :
              (∑ m₁ ∈ I_bands, ∑ m₂ ∈ I_bands, √(trBlock m₁ m₂) * ((E_b m₁ + E_b m₂) / 2)) =
              (1 / 2 : ℝ) * (∑ m₁ ∈ I_bands, ∑ m₂ ∈ I_bands, √(trBlock m₁ m₂) * E_b m₁) +
              (1 / 2 : ℝ) * (∑ m₁ ∈ I_bands, ∑ m₂ ∈ I_bands, √(trBlock m₁ m₂) * E_b m₂) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun m₁ _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun m₂ _ => by ring
          rw [hsplit]
          have hsym : (∑ m₁ ∈ I_bands, ∑ m₂ ∈ I_bands, √(trBlock m₁ m₂) * E_b m₂) =
              ∑ m₁ ∈ I_bands, ∑ m₂ ∈ I_bands, √(trBlock m₁ m₂) * E_b m₁ := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun m₁ _ => Finset.sum_congr rfl fun m₂ _ => by
              rw [htrBlock_symm m₂ m₁]
          rw [hsym]
          have hfac : (∑ m₁ ∈ I_bands, ∑ m₂ ∈ I_bands, √(trBlock m₁ m₂) * E_b m₁) =
              ∑ m₁ ∈ I_bands, E_b m₁ * ∑ m₂ ∈ I_bands, √(trBlock m₁ m₂) :=
            Finset.sum_congr rfl fun m₁ _ => by rw [← Finset.sum_mul, mul_comm]
          linarith
      _ ≤ ∑ m₁ ∈ I_bands, E_b m₁ * C_op :=
          Finset.sum_le_sum fun m₁ hm₁ =>
            mul_le_mul_of_nonneg_left (htr_row_le m₁ hm₁).2 (hE_nn m₁ hm₁)
      _ = C_op * ∑ m₁ ∈ I_bands, E_b m₁ := by rw [← Finset.sum_mul, mul_comm]
  have hB_nn : ∀ u w, 0 ≤ B_mat u w :=
    bandLossMat_nonneg ι z ν₀ I_bands fun m _ => h.critical.criticalA_pos m
  have hB_symm : ∀ u w, B_mat u w = B_mat w u := bandLossMat_symm ι z ν₀ I_bands
  have hB_psd : ∀ x : V → ℝ, 0 ≤ ∑ u : V, ∑ w : V, x u * B_mat u w * x w := by
    intro x
    have h1 : (∑ u : V, ∑ w : V, x u * B_mat u w * x w) =
        ∑ m ∈ I_bands, ∑ u : V, ∑ w : V, x u * bandLossMatOne ι z ν₀ m u w * x w := by
      dsimp [B_mat]
      symm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [bandLossMat_eq_sum_one, Finset.mul_sum, Finset.sum_mul]
    rw [h1]
    exact Finset.sum_nonneg fun m _ => bandLossMatOne_quad_nonneg ι z ν₀ m (h.critical.criticalA_pos m) x
  have hv_lam : v_loss * C_op ≤ c_ord := by
    dsimp [v_loss]; rw [div_mul_cancel₀ _ hC_op.ne']
  have happ := hOrd_all F B_mat (C_tr * (I_bands.card : ℝ)) C_op v_loss
    hB_nn hB_symm hB_psd (mul_nonneg hC_tr.le (Nat.cast_nonneg _)) hC_op.le hv_loss.le hv_lam hTr_tot hOp_tot
  refine happ.trans ?_
  have hexp_le : Real.exp (C_ord * v_loss ^ 2 * (C_tr * (I_bands.card : ℝ))) ≤
      Real.exp (C_loss * (I_bands.card : ℝ)) := by
    refine Real.exp_le_exp.mpr ?_
    have hle : C_ord * v_loss ^ 2 * C_tr ≤ C_loss := le_max_right _ _
    calc C_ord * v_loss ^ 2 * (C_tr * (I_bands.card : ℝ))
        = (C_ord * v_loss ^ 2 * C_tr) * (I_bands.card : ℝ) := by ring
      _ ≤ C_loss * (I_bands.card : ℝ) := mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)
  exact mul_le_mul (le_max_left _ _) hexp_le (Real.exp_pos _).le (zero_le_one.trans hC_loss)

end IsingOrderedGap.AppAFull
