-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppB_CapacityChain

@[expose] public section

open scoped Classical

namespace IsingOrderedGap.AppBB10

/-- Outside both exceptional counts, at least half the bands pass. -/
private theorem half_pass {ι : Type} [Fintype ι] [DecidableEq ι]
    (V T : Finset ι) (w : ℝ) (hw : 0 ≤ w)
    (hV : ¬ Fintype.card ι ≤ 8 * V.card) (hT : ¬ Fintype.card ι ≤ 8 * T.card) :
    (Fintype.card ι : ℝ) * w ≤ 2 * ∑ j : ι, if j ∉ V ∧ j ∉ T then w else 0 := by
  have hset : (Finset.univ.filter fun j => j ∉ V ∧ j ∉ T) = Finset.univ \ (V ∪ T) := by
    ext j
    simp [not_or]
  have hcount : Fintype.card ι ≤ 2 * (Finset.univ \ (V ∪ T)).card := by
    have hpart := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (V ∪ T))
    rw [Finset.card_univ] at hpart
    have := Finset.card_union_le V T
    omega
  rw [← Finset.sum_filter, hset, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcount) hw

private theorem weight_or_le (a b : Prop) [Decidable a] [Decidable b] (w : ℝ) (hw : 0 ≤ w) :
    (if a ∨ b then w else 0) ≤ (if a then w else 0) + (if b then w else 0) := by
  by_cases ha : a <;> by_cases hb : b <;> simp [ha, hb, hw]

/-- Final transfer in LowTemp v4, Lemma 3.20, for any visits retained on the
positive support of the joint weight. The row estimate uses no independence of bands. -/
theorem single_transfer {α ι : Type} [Fintype ι] [DecidableEq ι]
    (s : Finset α) (P W : α → ℝ) (J : α → α → ℝ)
    (bad visit : α → Prop) (vol pot : α → Finset ι) (B : ℝ)
    (hn : 1 ≤ Fintype.card ι)
    (hJ : ∀ d ∈ s, ∀ c ∈ s, 0 ≤ J d c)
    (hP : ∀ d ∈ s, (∑ c ∈ s, J d c) = P d)
    (hW : ∀ c ∈ s, (∑ d ∈ s, J d c) = W c)
    (hvisit : ∀ d ∈ s, bad d → ∀ c ∈ s, 0 < J d c → visit c)
    (hpass : ∀ d ∈ s, bad d → ∀ j : ι,
      (∑ c ∈ s, if j ∉ vol c ∧ j ∉ pot c then J d c else 0) ≤ P d / 8)
    (hvol : (∑ c ∈ s, if visit c ∧ Fintype.card ι ≤ 8 * (vol c).card then W c else 0) ≤
      Real.exp (-((B + 2) * (Fintype.card ι : ℝ))))
    (hpot : (∑ c ∈ s, if Fintype.card ι ≤ 8 * (pot c).card then W c else 0) ≤
      Real.exp (-((B + 2) * (Fintype.card ι : ℝ)))) :
    (∑ d ∈ s.filter bad, P d) ≤ (4 / 3 : ℝ) * Real.exp (-(B * (Fintype.card ι : ℝ))) := by
  let n : ℝ := Fintype.card ι
  have hn₁ : 1 ≤ n := by
    unfold n
    exact_mod_cast hn
  let exc (c : α) := (visit c ∧ Fintype.card ι ≤ 8 * (vol c).card) ∨
    Fintype.card ι ≤ 8 * (pot c).card
  -- Conditional Markov estimate, keeping the row unnormalized even when P d = 0.
  have hrow (d : α) (hd : d ∈ s) (hb : bad d) :
      3 / 4 * P d ≤ ∑ c ∈ s.filter exc, J d c := by
    let pass (c : α) (j : ι) := if j ∉ vol c ∧ j ∉ pot c then J d c else 0
    have htotal : (∑ c ∈ s, ∑ j : ι, pass c j) ≤ n * (P d / 8) := by
      rw [Finset.sum_comm]
      calc
        _ ≤ ∑ _j : ι, P d / 8 := Finset.sum_le_sum fun j _ => hpass d hd hb j
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hpoint (c : α) (hc : c ∈ s) :
        n * J d c ≤ n * (if exc c then J d c else 0) + 2 * ∑ j : ι, pass c j := by
      by_cases he : exc c
      · rw [ite_eq_left he]
        refine le_add_of_nonneg_right (mul_nonneg (by norm_num) (Finset.sum_nonneg ?_))
        intro j _
        exact ite_nonneg (hJ d hd c hc) le_rfl
      rw [ite_eq_right he, mul_zero, zero_add]
      rcases (hJ d hd c hc).eq_or_lt with hz | hp
      · simp [pass, ← hz]
      exact half_pass (vol c) (pot c) (J d c) hp.le
        (fun hv => he (.inl ⟨hvisit d hd hb c hc hp, hv⟩)) (fun ht => he (.inr ht))
    have hsum := Finset.sum_le_sum hpoint
    rw [← Finset.mul_sum, hP d hd, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_filter, ← Finset.mul_sum] at hsum
    apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hn₁)
    linarith only [hsum, htotal]
  -- Sum the bad rows, then bound each restricted column by its full marginal.
  have hmass : 3 / 4 * (∑ d ∈ s.filter bad, P d) ≤ ∑ c ∈ s.filter exc, W c := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun d hd => hrow d (Finset.mem_filter.mp hd).1
      (Finset.mem_filter.mp hd).2).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun c hc => ?_
    have hcs := (Finset.mem_filter.mp hc).1
    rw [← hW c hcs]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun d hd _ => hJ d hd c hcs
  have htail : (∑ c ∈ s.filter exc, W c) ≤ Real.exp (-(B * n)) := by
    rw [Finset.sum_filter]
    refine le_trans ?_ ((add_le_add hvol hpot).trans ?_)
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun c hc => weight_or_le _ _ _ ?_
      rw [← hW c hc]
      exact Finset.sum_nonneg fun d hd => hJ d hd c hc
    · have htwo : 2 ≤ Real.exp (2 * n) := by linarith only [hn₁, Real.add_one_le_exp (2 * n)]
      rw [← two_mul]
      calc
        _ ≤ Real.exp (2 * n) * Real.exp (-((B + 2) * n)) :=
          mul_le_mul_of_nonneg_right htwo (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
  linarith only [hmass.trans htail]

end IsingOrderedGap.AppBB10
