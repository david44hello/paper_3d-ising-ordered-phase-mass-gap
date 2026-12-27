-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B4Components
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Data.Nat.Dist
public import Mathlib.Data.Nat.ModEq

@[expose] public section

open scoped Classical

namespace IsingOrderedGap.AppAB4

/-! Tube hits across the bands of Appendix A. The sample can include any
labels along with the components. All estimates use the original weights,
so they also apply to a family of total mass zero. -/

open Finset Real

variable {Ω : Type*} [Fintype Ω] {w : Ω → ℝ} {p : ℕ → Ω → ℝ}
  {W U S a : ℝ} {n h : ℕ}

private lemma traffic_exp_chord (a x : ℝ) (hx : 0 ≤ x ∧ x ≤ 1) :
    exp (a * x) ≤ 1 + exp a * x := by
  have hc := convexOn_exp.2 (Set.mem_univ a) (Set.mem_univ 0)
    hx.1 (sub_nonneg.mpr hx.2) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, exp_zero, mul_one] at hc
  rw [mul_comm a x, mul_comm (exp a) x]
  linarith [hx.1]

/-- The tangent at the proposed upper bound avoids division by the total mass. -/
private lemma traffic_mean_le {f : Ω → ℝ} {b : ℝ}
    (hw : ∀ ω, 0 ≤ w ω) (hs : ∑ ω, w ω = S)
    (he : (∑ ω, w ω * exp (f ω)) ≤ S * exp b) :
    (∑ ω, w ω * f ω) ≤ b * S := by
  have ht : (∑ ω, w ω * (f ω - b + 1)) ≤ S := by
    calc
      _ ≤ ∑ ω, w ω * exp (f ω - b) := sum_le_sum fun ω _ =>
        mul_le_mul_of_nonneg_left (add_one_le_exp _) (hw ω)
      _ = (∑ ω, w ω * exp (f ω)) / exp b := by
        simp only [exp_sub, sum_div, mul_div_assoc]
      _ ≤ S := (div_le_iff₀ (exp_pos b)).mpr he
  simp only [mul_add, mul_sub, mul_one, sum_add_distrib, sum_sub_distrib,
    ← sum_mul, hs] at ht
  linarith

/-- Each term in the product expansion costs at most the same global
allowance. The empty term only uses the total mass. -/
private lemma traffic_term_le (hW : 1 ≤ W) (hw : ∀ ω, 0 ≤ w ω)
    (hs : ∑ ω, w ω = S) (hu : U ≤ W ^ n * S) (J : Finset ℕ)
    (hm : J.Nonempty → (∑ ω, w ω * ∏ i ∈ J, p i ω) ≤ U * exp (-a) ^ J.card) :
    (∑ ω, w ω * ∏ i ∈ J, (exp a * p i ω)) ≤ W ^ n * S := by
  rcases J.eq_empty_or_nonempty with rfl | hJ
  · have hS : 0 ≤ S := hs ▸ sum_nonneg fun ω _ => hw ω
    simpa only [prod_empty, mul_one, hs, one_mul] using
      mul_le_mul_of_nonneg_right (one_le_pow₀ (n := n) hW) hS
  calc
    _ = (∑ ω, w ω * ∏ i ∈ J, p i ω) * exp a ^ J.card := by
      rw [sum_mul]
      refine sum_congr rfl fun ω _ => ?_
      rw [prod_mul_distrib, prod_const]
      ring
    _ ≤ U * exp (-a) ^ J.card * exp a ^ J.card :=
      mul_le_mul_of_nonneg_right (hm hJ) (by positivity)
    _ = U := by rw [mul_assoc, ← mul_pow, ← exp_add, neg_add_cancel, exp_zero, one_pow, mul_one]
    _ ≤ _ := hu

private lemma traffic_class_le (hW : 1 ≤ W) (hw : ∀ ω, 0 ≤ w ω)
    (hs : ∑ ω, w ω = S) (hu : U ≤ W ^ n * S)
    (I : Finset ℕ) (hc : I.card ≤ n) (hp : ∀ i ∈ I, ∀ ω, 0 ≤ p i ω ∧ p i ω ≤ 1)
    (hm : ∀ J ⊆ I, J.Nonempty →
      (∑ ω, w ω * ∏ i ∈ J, p i ω) ≤ U * exp (-a) ^ J.card) :
    a * (∑ ω, w ω * ∑ i ∈ I, p i ω) ≤ (n : ℝ) * log (2 * W) * S := by
  have hS : 0 ≤ S := hs ▸ sum_nonneg fun ω _ => hw ω
  have hwpos : 0 < W := zero_lt_one.trans_le hW
  rw [mul_sum]
  calc
    _ = ∑ ω, w ω * (a * ∑ i ∈ I, p i ω) :=
      sum_congr rfl fun ω _ => mul_left_comm _ _ _
    _ ≤ _ := by
      apply traffic_mean_le hw hs
      calc
        _ ≤ ∑ ω, w ω * ∏ i ∈ I, (1 + exp a * p i ω) := by
          refine sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hw ω)
          rw [mul_sum, exp_sum]
          exact prod_le_prod₀ (fun _ _ => (exp_pos _).le)
            (fun i hi => traffic_exp_chord _ _ (hp i hi ω))
        _ = ∑ J ∈ I.powerset, ∑ ω, w ω * ∏ i ∈ J, (exp a * p i ω) := by
          simp only [prod_one_add, mul_sum]
          rw [sum_comm]
        _ ≤ ∑ _J ∈ I.powerset, W ^ n * S := sum_le_sum fun J hJ =>
          traffic_term_le hW hw hs hu J (hm J (mem_powerset.mp hJ))
        _ = (2 : ℝ) ^ I.card * (W ^ n * S) := by
          rw [sum_const, nsmul_eq_mul, card_powerset, Nat.cast_pow, Nat.cast_ofNat]
        _ ≤ (2 : ℝ) ^ n * (W ^ n * S) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hc) (by positivity)
        _ = S * exp ((n : ℝ) * log (2 * W)) := by
          rw [exp_nat_mul, exp_log (by positivity), mul_pow]
          ring

private lemma traffic_residue_separated {r : ℕ} {J : Finset ℕ}
    (hJ : J ⊆ (range n).filter (fun i => i % h = r)) :
    (J : Set ℕ).Pairwise (fun i j => h ≤ Nat.dist i j) := by
  intro i hi j hj hne
  have hij : Nat.ModEq h i j :=
    (mem_filter.mp (hJ hi)).2.trans (mem_filter.mp (hJ hj)).2.symm
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · rw [Nat.dist_eq_sub_of_le hlt.le]
    exact Nat.le_sub_of_add_le' (hij.add_le_of_lt hlt)
  · rw [Nat.dist_eq_sub_of_le_right hlt.le]
    exact Nat.le_sub_of_add_le' (hij.symm.add_le_of_lt hlt)

/-- Quantitative tube traffic bound. The moment rate is `exp (-a)`.
In each residue class modulo `h`, every subset is separated, and the
expansion has at most `2 ^ n` terms. -/
theorem tube_traffic_log_bound (hW : 1 ≤ W) (hh : 0 < h)
    (hw : ∀ ω, 0 ≤ w ω) (hs : ∑ ω, w ω = S) (hu : U ≤ W ^ n * S)
    (hp : ∀ i ∈ range n, ∀ ω, 0 ≤ p i ω ∧ p i ω ≤ 1)
    (hm : ∀ J ⊆ range n, J.Nonempty →
      (J : Set ℕ).Pairwise (fun i j => h ≤ Nat.dist i j) →
      (∑ ω, w ω * ∏ i ∈ J, p i ω) ≤ U * exp (-a) ^ J.card) :
    a * (∑ ω, w ω * ∑ i ∈ range n, p i ω) ≤
      (h : ℝ) * log (2 * W) * n * S := by
  have hmap : ∀ i ∈ range n, i % h ∈ range h := fun i _ => mem_range.mpr (Nat.mod_lt i hh)
  calc
    _ = ∑ r ∈ range h, a * (∑ ω, w ω * ∑ i ∈ range n with i % h = r, p i ω) := by
      rw [← mul_sum, sum_comm (s := range h)]
      simp_rw [← mul_sum, sum_fiberwise_of_maps_to hmap]
    _ ≤ ∑ _r ∈ range h, (n : ℝ) * log (2 * W) * S := by
      refine sum_le_sum fun r _ => traffic_class_le hW hw hs hu _ ?_ ?_ ?_
      · exact (card_filter_le _ _).trans_eq (card_range n)
      · exact fun i hi => hp i (mem_filter.mp hi).1
      · intro J hJ hne
        exact hm J (hJ.trans (filter_subset _ _)) hne (traffic_residue_separated hJ)
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring

/-- The choice `q = exp (-(h * log (2 * W) / θ))` works for every finite
weighted family, every band count, and every choice of hit fractions. -/
theorem exists_tube_traffic_bound {θ : ℝ} (hW : 1 ≤ W) (hh : 0 < h) (hθ : 0 < θ) :
    ∃ q : ℝ, 0 < q ∧
      ∀ {Ω : Type*} [Fintype Ω] {n : ℕ} {w : Ω → ℝ} {p : ℕ → Ω → ℝ} {S U : ℝ},
        (∀ ω, 0 ≤ w ω) → (∑ ω, w ω) = S → U ≤ W ^ n * S →
        (∀ i ∈ range n, ∀ ω, 0 ≤ p i ω ∧ p i ω ≤ 1) →
        (∀ J ⊆ range n, J.Nonempty →
          (J : Set ℕ).Pairwise (fun i j => h ≤ Nat.dist i j) →
          (∑ ω, w ω * ∏ i ∈ J, p i ω) ≤ U * q ^ J.card) →
        (∑ ω, w ω * ∑ i ∈ range n, p i ω) ≤ θ * n * S := by
  let a := (h : ℝ) * log (2 * W) / θ
  have ha : 0 < a := by
    have hl : 0 < log (2 * W) := log_pos (by linarith)
    unfold a
    positivity
  refine ⟨exp (-a), exp_pos _, ?_⟩
  intro Ω _ n w p S U hw hs hu hp hm
  apply le_of_mul_le_mul_left _ ha
  refine (tube_traffic_log_bound hW hh hw hs hu hp hm).trans_eq ?_
  rw [← mul_assoc a, ← mul_assoc a, show a * θ = (h : ℝ) * log (2 * W) from
    div_mul_cancel₀ _ hθ.ne']

section Tips

variable {T : Type*} [Fintype T] {μ : ℕ → T → ℝ} {hit : ℕ → T → Ω → Prop}

/-- The mass of tips whose tube is hit in the given band and sample. -/
noncomputable def tubeHitFraction (μ : ℕ → T → ℝ) (hit : ℕ → T → Ω → Prop)
    (i : ℕ) (ω : Ω) : ℝ :=
  ∑ u, if hit i u ω then μ i u else 0

omit [Fintype Ω] in
lemma tubeHitFraction_bounds {i : ℕ} (hμ : ∀ u, 0 ≤ μ i u) (hs : ∑ u, μ i u = 1)
    (hit : ℕ → T → Ω → Prop) (ω : Ω) :
    0 ≤ tubeHitFraction μ hit i ω ∧ tubeHitFraction μ hit i ω ≤ 1 := by
  refine ⟨sum_nonneg fun u _ => ite_nonneg (hμ u) le_rfl, ?_⟩
  unfold tubeHitFraction
  refine le_trans ?_ hs.le
  refine sum_le_sum fun u _ => ?_
  split
  · exact le_rfl
  · exact hμ u

/-- A bound uniform over fixed choices of supported tips passes to the
product of the hit fractions. The hit events may depend on the entire
sample, and no independence of these events is required. -/
lemma tubeHitFraction_moment_le {J : Finset ℕ} {B : ℝ}
    (hμ : ∀ i ∈ J, ∀ u, 0 ≤ μ i u) (hs : ∀ i ∈ J, ∑ u, μ i u = 1)
    (hfixed : ∀ t : J → T, (∀ i : J, μ i (t i) ≠ 0) →
      (∑ ω, if ∀ i : J, hit i (t i) ω then w ω else 0) ≤ B) :
    (∑ ω, w ω * ∏ i ∈ J, tubeHitFraction μ hit i ω) ≤ B := by
  let M (t : J → T) := ∏ i : J, μ i (t i)
  have hmass : ∑ t : J → T, M t = 1 := by
    calc
      _ = ∏ i : J, ∑ u, μ i u := (Fintype.prod_sum (fun (i : J) u => μ i u)).symm
      _ = 1 := prod_eq_one fun i _ => hs i i.property
  have hprod (ω : Ω) :
      (∏ i ∈ J, tubeHitFraction μ hit i ω) =
        ∑ t : J → T, if ∀ i : J, hit i (t i) ω then M t else 0 := by
    rw [← prod_attach J]
    change (∏ i : J, ∑ u, if hit i u ω then μ i u else 0) = _
    rw [Fintype.prod_sum]
    exact sum_congr rfl fun _ _ => Fintype.prod_ite_zero
  calc
    _ = ∑ t : J → T, M t * (∑ ω, if ∀ i : J, hit i (t i) ω then w ω else 0) := by
      simp_rw [hprod, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun t _ => sum_congr rfl fun ω _ => ?_
      rw [mul_ite, mul_ite, mul_zero, mul_zero, mul_comm (w ω)]
    _ ≤ ∑ t : J → T, M t * B := by
      refine sum_le_sum fun t _ => ?_
      by_cases hz : M t = 0
      · simp [hz]
      have ht : ∀ i : J, μ i (t i) ≠ 0 :=
        fun i => prod_ne_zero_iff.mp hz i (mem_univ i)
      exact mul_le_mul_of_nonneg_left (hfixed t ht)
        (prod_nonneg fun i _ => hμ i i.property _)
    _ = B := by rw [← sum_mul, hmass, one_mul]

/-- Sum the losses in the order used in the cut comparison, first fixing
the band and tip and then counting the weight of samples hitting the tube.
Only choices of tips in the support of the band laws need to be tested. -/
theorem exists_tube_hit_bound {θ : ℝ} (hW : 1 ≤ W) (hh : 0 < h) (hθ : 0 < θ) :
    ∃ q : ℝ, 0 < q ∧
      ∀ {Ω T : Type*} [Fintype Ω] [Fintype T] {n : ℕ} {w : Ω → ℝ}
        {μ : ℕ → T → ℝ} {hit : ℕ → T → Ω → Prop} {S U : ℝ},
        (∀ ω, 0 ≤ w ω) → (∑ ω, w ω) = S → U ≤ W ^ n * S →
        (∀ i ∈ range n, ∀ u, 0 ≤ μ i u) → (∀ i ∈ range n, ∑ u, μ i u = 1) →
        (∀ J ⊆ range n, J.Nonempty →
          (J : Set ℕ).Pairwise (fun i j => h ≤ Nat.dist i j) →
          ∀ t : J → T, (∀ i : J, μ i (t i) ≠ 0) →
          (∑ ω, if ∀ i : J, hit i (t i) ω then w ω else 0) ≤ U * q ^ J.card) →
        (∑ i ∈ range n, ∑ u, μ i u * ∑ ω, if hit i u ω then w ω else 0) ≤ θ * n * S := by
  obtain ⟨q, hq, htraffic⟩ := exists_tube_traffic_bound hW hh hθ
  refine ⟨q, hq, ?_⟩
  intro Ω T _ _ n w μ hit S U hw hs hu hμ hmass hfixed
  have hp := fun i hi => tubeHitFraction_bounds (hμ i hi) (hmass i hi) hit
  calc
    _ = ∑ ω, w ω * ∑ i ∈ range n, tubeHitFraction μ hit i ω := by
      simp only [tubeHitFraction, mul_sum]
      rw [sum_comm (s := univ) (t := range n)]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun ω _ => sum_congr rfl fun u _ => ?_
      rw [mul_ite, mul_ite, mul_zero, mul_zero, mul_comm (μ i u)]
    _ ≤ _ := htraffic hw hs hu hp fun J hJ hne hsep =>
      tubeHitFraction_moment_le (fun i hi => hμ i (hJ hi)) (fun i hi => hmass i (hJ hi))
        (hfixed J hJ hne hsep)

end Tips

end IsingOrderedGap.AppAB4
