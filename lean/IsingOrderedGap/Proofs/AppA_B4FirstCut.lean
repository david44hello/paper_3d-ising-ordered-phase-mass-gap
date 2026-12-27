-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B4Components

@[expose] public section

open scoped Classical

namespace IsingOrderedGap.AppAB4

open IsingOrderedGap.AppBB10

/-! First cut at fixed marks (Hot, lines 2593–2636). -/

variable {V : Type} [Fintype V] [DecidableEq V]
    {W : Law V} {Ψ : V → V → Finset V → ℝ} {Z : Finset V → ℝ}

/-- Expose D before summing over tips. The endpoint is fixed for the hit
term and equals the tip for the surviving term. -/
private lemma tip_sum_expand (cut : VacantCut W Ψ Z) (S : Finset V) (i k l : V)
    (μ : V → ℝ) (endpoint : V → V) (P : Event V) (Q : V → Event V)
    [∀ u D, Decidable (Q u D)] :
    (∑ u, μ u * two W S i (endpoint u) k l P (Q u)) =
      ∑ D, W S k l D * ∑ u, (if Q u D then μ u else 0) * arm W (S \ D) i (endpoint u) P := by
  simp_rw [two_swap cut S i, two_expand, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun D _ => Finset.sum_congr rfl fun u _ => ?_
  by_cases hu : Q u D <;> simp [hu, mul_left_comm]

/-- At fixed D the hit tips cost at most their total weight times R0 * h.
Splitting on the sign of the remaining coefficient avoids dividing by h. -/
private lemma first_cut_at (hW : Positive W) (J D : Finset V) (i j : V)
    (μ : V → ℝ) (confined : Event V) (T : V → Finset V) {G R0 h : ℝ}
    (hμ : ∀ u, 0 ≤ μ u) (hG : 0 ≤ G)
    (hband : arm W J i j (all V) ≤ G * h)
    (hconf : 9 / 10 * h ≤ ∑ u, μ u * arm W J i u confined)
    (htip : ∀ u, μ u ≠ 0 → arm W J i u (all V) ≤ R0 * h) :
    9 / 10 * arm W J i j (all V) -
        R0 * (∑ u, (if ¬ Disjoint D (T u) then μ u else 0) * arm W J i j (all V)) ≤
      G * ∑ u, (if Disjoint D (T u) then μ u else 0) * arm W J i u confined := by
  let p := ∑ u, if ¬ Disjoint D (T u) then μ u else 0
  let b := ∑ u, (if Disjoint D (T u) then μ u else 0) * arm W J i u confined
  have hkeep : (9 / 10 - R0 * p) * h ≤ b := by
    rw [sub_mul, sub_le_iff_le_add, mul_right_comm R0 p h]
    refine hconf.trans ?_
    unfold b p
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u _ => ?_
    by_cases hd : Disjoint D (T u)
    · simp [hd]
    by_cases hu : μ u = 0
    · simp [hu]
    have hle : arm W J i u confined ≤ arm W J i u (all V) := by
      rw [arm_all]
      refine Finset.sum_le_sum fun C _ => ?_
      split
      · exact le_rfl
      · exact hW _ _ _ _
    simp only [hd, not_false_eq_true, ite_false, ite_true, zero_mul, zero_add]
    rw [mul_comm (R0 * h)]
    exact mul_le_mul_of_nonneg_left (hle.trans (htip u hu)) (hμ u)
  rw [← Finset.sum_mul, ← mul_assoc, ← sub_mul]
  rcases le_total 0 (9 / 10 - R0 * p) with hc | hc
  · calc
      _ ≤ (9 / 10 - R0 * p) * (G * h) := mul_le_mul_of_nonneg_left hband hc
      _ = G * ((9 / 10 - R0 * p) * h) := mul_left_comm _ _ _
      _ ≤ G * b := mul_le_mul_of_nonneg_left hkeep hG
  · have hb : 0 ≤ b := Finset.sum_nonneg fun u _ =>
      mul_nonneg (ite_nonneg (hμ u) le_rfl) (arm_nn hW _ _ _ _)
    exact (mul_nonpos_of_nonpos_of_nonneg hc (arm_nn hW J i j (all V))).trans (mul_nonneg hG hb)

/-- Cut the arm from i to j, charging the full original weight on tube hits.
The band, confinement and tip bounds are needed only on good D of positive weight. -/
theorem first_cut (cut : VacantCut W Ψ Z) (hW : Positive W)
    (S : Finset V) (i j k l : V) (μ : V → ℝ) (Good confined : Event V)
    (T : V → Finset V) (G R0 : ℝ) (hμ : ∀ u, 0 ≤ μ u) (hG : 0 ≤ G) (hR0 : 0 ≤ R0)
    (hbounds : ∀ D, Good D → 0 < W S k l D →
      let h := ∑ u, μ u * arm W (S \ D) i u (all V)
      arm W (S \ D) i j (all V) ≤ G * h ∧
      9 / 10 * h ≤ (∑ u, μ u * arm W (S \ D) i u confined) ∧
      ∀ u, μ u ≠ 0 → arm W (S \ D) i u (all V) ≤ R0 * h) :
    9 / 10 * two W S i j k l (all V) Good -
        R0 * (∑ u, μ u * two W S i j k l (all V) (fun D => ¬ Disjoint D (T u))) ≤
      G * ∑ u, μ u * two W S i u k l confined (fun D => Good D ∧ Disjoint D (T u)) := by
  rw [tip_sum_expand cut S i k l μ (fun _ => j) (all V) (fun u D => ¬ Disjoint D (T u)),
    tip_sum_expand cut S i k l μ (fun u => u) confined (fun u D => Good D ∧ Disjoint D (T u)),
    two_swap cut, two_expand, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun D _ => ?_
  rcases (hW S k l D).eq_or_lt with hz | hw
  · simp [← hz]
  by_cases hd : Good D
  · obtain ⟨hband, hconf, htip⟩ := hbounds D hd hw
    simp only [hd, ite_true, true_and]
    rw [mul_left_comm _ (W S k l D), mul_left_comm R0 (W S k l D),
      mul_left_comm G (W S k l D), ← mul_sub]
    exact mul_le_mul_of_nonneg_left
      (first_cut_at hW (S \ D) D i j μ confined T hμ hG hband hconf htip) hw.le
  · simp only [hd, ite_false, false_and, zero_mul, Finset.sum_const_zero, mul_zero,
      zero_sub, neg_nonpos]
    exact mul_nonneg hR0 (mul_nonneg hw.le (Finset.sum_nonneg fun u _ =>
      mul_nonneg (ite_nonneg (hμ u) le_rfl) (arm_nn hW _ _ _ _)))

end IsingOrderedGap.AppAB4
