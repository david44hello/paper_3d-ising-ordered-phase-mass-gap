-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B4Components

/-! # Appendix B.4 — Standard band loss and variation of logarithmic rows

Decreasing the exponent cannot decrease the standard band loss. Along a
progression of bands, one-sided step bounds, endpoint bounds and a bound on
the sum of losses control the total variation of the logarithm.
-/

@[expose] public section

open scoped Classical

namespace IsingOrderedGap.AppAB4

open IsingOrderedGap.AppAFull

private lemma bandLoss_dyadic_bounds {m j : ℕ} (hm : 1 ≤ m)
    (hj : j ∈ Finset.range (Nat.log 2 m + 1)) :
    1 ≤ 2 ^ j ∧ 2 ^ j ≤ m :=
  ⟨Nat.one_le_pow _ _ (by decide), (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).trans (Nat.pow_log_le_self _ (by omega))⟩

section Cells

variable {V : Type*} [Fintype V] [DecidableEq V] {F J : FiniteGraph V}

private lemma bandCell_diff_nonneg (hJF : J.IsSubgraph F) (ι : Site → Option V)
    (u : ℕ) (x : Site) :
    let α := embeddedUniform ι (bandCell x u)
    0 ≤ F.pairMeasure α α - J.pairMeasure α α := by
  intro α
  exact sub_nonneg.mpr (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_left (fg_pair_mono hJF a b)
      (mul_nonneg (embeddedUniform_nonneg ι _ a) (embeddedUniform_nonneg ι _ b)))

/-- A bound for a smaller exponent controls the standard loss at every larger
exponent, so the cut and confinement estimates can share a common exponent. -/
theorem bandLoss_antitone {m : ℕ} (hJF : J.IsSubgraph F) (hAm : 0 < criticalA m)
    (ι : Site → Option V) (z : Site) (hm : 1 ≤ m) :
    Antitone (bandLoss F J ι z m) := by
  intro ν ν' hν
  unfold bandLoss
  refine add_le_add le_rfl (Finset.sum_le_sum fun j hj => ?_)
  obtain ⟨hu, hum⟩ := bandLoss_dyadic_bounds hm hj
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge
    (div_pos (Nat.cast_pos.mpr hu) hm') ((div_le_one hm').mpr (Nat.cast_le.mpr hum))
    (add_le_add_right hν 3)) (Finset.sum_nonneg fun x _ =>
      div_nonneg (bandCell_diff_nonneg hJF ι _ x) hAm.le)

end Cells

/-! ### Variation along one progression of bands

Therm, Lemmas 7.8–7.9, and Hot, Section 7. For a signed increment d bounded
above by a nonnegative cost w, we have |d| ≤ 2w - d. The signed terms
telescope, leaving only the two endpoint values.
-/

private lemma variation_of_upper_steps (g K : ℕ → ℝ) {r : ℕ} {D S E : ℝ}
    (hD : 0 ≤ D) (hK : ∀ i < r, 0 ≤ K i) (hsum : ∑ i ∈ Finset.range r, K i ≤ S)
    (hend : g 0 - g r ≤ E) (hstep : ∀ i < r, g (i + 1) - g i ≤ D * K i) :
    ∑ i ∈ Finset.range r, |g (i + 1) - g i| ≤ 2 * D * S + E := by
  calc
    _ ≤ ∑ i ∈ Finset.range r, (2 * D * K i - (g (i + 1) - g i)) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      exact abs_le.mpr ⟨by linarith only [mul_nonneg hD (hK i hi')],
        by linarith only [hstep i hi']⟩
    _ = 2 * D * (∑ i ∈ Finset.range r, K i) + (g 0 - g r) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_range_sub]
      ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hsum (by positivity)) hend

private lemma log_step_le {x y k c p : ℝ} (hx : 0 < x) (hy : 0 < y) (hk : 1 ≤ k)
    (hstep : y ≤ c * k ^ p * x) :
    Real.log y - Real.log x ≤ (|Real.log c| + |p|) * k := by
  have hk' := zero_lt_one.trans_le hk
  have hpow := Real.rpow_pos_of_pos hk' p
  have hc : 0 < c := pos_of_mul_pos_left (pos_of_mul_pos_left (hy.trans_le hstep) hx.le) hpow.le
  have hlog := Real.log_le_log hy hstep
  rw [Real.log_mul (mul_pos hc hpow).ne' hx.ne', Real.log_mul hc.ne' hpow.ne',
    Real.log_rpow hk'] at hlog
  have hlk : Real.log k ≤ k := (Real.log_le_sub_one_of_pos hk').trans (sub_le_self _ zero_le_one)
  rw [add_mul]
  exact (show Real.log y - Real.log x ≤ Real.log c + p * Real.log k by linarith only [hlog]).trans
    (add_le_add ((le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hk))
      (mul_le_mul (le_abs_self _) hlk (Real.log_nonneg hk) (abs_nonneg _)))

/-- Use 1 + log k ≤ k to absorb the constant term into the loss budget. -/
private lemma log_endpoint_le {x U H k C S L : ℝ} (hx : 0 < x) (hU : 0 < U)
    (hH : 2 ≤ H) (hk : 1 ≤ k) (hS : k ≤ S) (hL : Real.log H ≤ L)
    (hlog : |Real.log (x / U)| ≤ C * (1 + Real.log H + Real.log k)) :
    |Real.log x - Real.log U| ≤ |C| * (S + L) := by
  rw [← Real.log_div hx.ne' hU.ne']
  refine hlog.trans (mul_le_mul (le_abs_self C) ?_ ?_ (abs_nonneg C))
  · linarith only [hS, hL, Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hk)]
  · exact add_nonneg (add_nonneg zero_le_one (Real.log_nonneg (one_le_two.trans hH)))
      (Real.log_nonneg hk)

/-- Finite log variation for either row of a band progression. The first
alternative charges upward steps to the left band. The second charges
downward steps to the right band. The constant is uniform in the length,
the normalization U and the choice of direction. -/
theorem finite_log_variation_le (A B C C' p : ℝ) :
    ∃ Ctot : ℝ, 1 ≤ Ctot ∧
      ∀ (n : ℕ) (f K : ℕ → ℝ) (U H : ℝ), 1 ≤ n → 0 < U → 2 ≤ H →
        Real.log H ≤ B * n → (∑ i ∈ Finset.range n, K i) ≤ A * n →
        (∀ i < n, 1 ≤ K i) → (∀ i < n, 0 < f i) →
        (∀ i < n, |Real.log (f i / U)| ≤ C * (1 + Real.log H + Real.log (K i))) →
        ((∀ i, i + 1 < n → f (i + 1) ≤ C' * K i ^ p * f i) ∨
         (∀ i, i + 1 < n → f i ≤ C' * K (i + 1) ^ p * f (i + 1))) →
        ∑ i ∈ Finset.range (n - 1), |Real.log (f (i + 1)) - Real.log (f i)| ≤ Ctot * n := by
  let D := |Real.log C'| + |p|
  have hD : 0 ≤ D := add_nonneg (abs_nonneg _) (abs_nonneg _)
  let M := 2 * (D * A + |C| * (A + B))
  refine ⟨max 1 M, le_max_left _ _, ?_⟩
  intro n f K U H hn hU hH hlogH hsum hK hf hlog hstep
  let r := n - 1
  have hr : r + 1 = n := Nat.sub_add_cancel hn
  have hrn : r < n := hr.le
  have hnext (i : ℕ) (hi : i < r) : i + 1 < n := Nat.lt_of_le_of_lt hi hrn
  have hK0 (i : ℕ) (hi : i < n) : 0 ≤ K i := zero_le_one.trans (hK i hi)
  let E := |C| * (A * n + B * n)
  have hbound (i : ℕ) (hi : i < n) : |Real.log (f i) - Real.log U| ≤ E := by
    have hiK : K i ≤ A * n := (Finset.single_le_sum (f := K)
      (fun j hj => hK0 j (Finset.mem_range.mp hj)) (Finset.mem_range.mpr hi)).trans hsum
    exact log_endpoint_le (hf i hi) hU hH (hK i hi) hiK hlogH (hlog i hi)
  have hend (i j : ℕ) (hi : i < n) (hj : j < n) :
      Real.log (f i) - Real.log (f j) ≤ 2 * E := by
    linarith only [(abs_le.mp (hbound i hi)).2, (abs_le.mp (hbound j hj)).1]
  have hsum' : ∑ i ∈ Finset.range (r + 1), K i ≤ A * n := by rwa [hr]
  refine le_trans (b := 2 * D * (A * n) + 2 * E) ?_ ?_
  · rcases hstep with hforward | hbackward
    · rw [Finset.sum_range_succ] at hsum'
      have hs : ∑ i ∈ Finset.range r, K i ≤ A * n :=
        (le_add_of_nonneg_right (hK0 r hrn)).trans hsum'
      exact variation_of_upper_steps (fun i => Real.log (f i)) K hD
        (fun i hi => hK0 i (hi.trans hrn)) hs (hend 0 r hn hrn) fun i hi =>
          log_step_le (hf i (hi.trans hrn)) (hf (i + 1) (hnext i hi)) (hK i (hi.trans hrn))
            (hforward i (hnext i hi))
    · rw [Finset.sum_range_succ'] at hsum'
      have hs : ∑ i ∈ Finset.range r, K (i + 1) ≤ A * n :=
        (le_add_of_nonneg_right (hK0 0 hn)).trans hsum'
      have hrev := variation_of_upper_steps (E := 2 * E)
        (fun i => -Real.log (f i)) (fun i => K (i + 1))
        hD (fun i hi => hK0 (i + 1) (hnext i hi)) hs
        (by rw [neg_sub_neg]; exact hend r 0 hrn hn)
        (fun i hi => by
          rw [neg_sub_neg]
          exact log_step_le (hf (i + 1) (hnext i hi)) (hf i (hi.trans hrn))
            (hK (i + 1) (hnext i hi)) (hbackward i (hnext i hi)))
      simpa only [neg_sub_neg, abs_sub_comm] using hrev
  · calc
      _ = M * n := by dsimp only [M, E]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)

end IsingOrderedGap.AppAB4
