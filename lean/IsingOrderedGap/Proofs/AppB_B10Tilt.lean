-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppB_CapacityChain

@[expose] public section

open scoped Classical

namespace IsingOrderedGap.AppBB10

/-- Outside the loss and clock events, at least a quarter of the selected bands
are good. The three sets in the cover may overlap. -/
private theorem many_good {ι : Type} [DecidableEq ι] {A L F G : Finset ι}
    (hcover : A ⊆ L ∪ F ∪ G) (hl : ¬ A.card < 4 * L.card)
    (hf : ¬ A.card ≤ 2 * F.card) : A.card ≤ 4 * G.card := by
  have hcard := Finset.card_le_card hcover
  have hLF := Finset.card_union_le L F
  have hLFG := Finset.card_union_le (L ∪ F) G
  omega

/-- The chronological contradiction of LowTemp v4, Lemma 3.18, for a fixed
selection of bands. We sum the tilted weights without dividing by their mass. -/
theorem tilt_bound {ω ι : Type} [Fintype ι] [DecidableEq ι]
    (s : Finset ω) (p w : ω → ℝ) (A : Finset ι)
    (lost fire good : ω → Finset ι) (D : ℝ)
    (hn : 1 ≤ Fintype.card ι) (hA : Fintype.card ι ≤ 8 * A.card)
    (hp : ∀ a ∈ s, 0 ≤ p a) (hunit : (∑ a ∈ s, p a) ≤ 1)
    (hw : ∀ a ∈ s, 0 ≤ w a ∧ w a ≤ 1)
    (hcover : ∀ a ∈ s, A ⊆ lost a ∪ fire a ∪ good a)
    (hloss : Real.exp (-(D * (Fintype.card ι : ℝ))) ≤ (∑ a ∈ s, p a * w a) →
       (∑ a ∈ s, if A.card < 4 * (lost a).card then p a * w a else 0) ≤
        (∑ a ∈ s, p a * w a) / 8)
    (hclock : (∑ a ∈ s, if A.card ≤ 2 * (fire a).card then p a else 0) ≤
       Real.exp (-((D + 2) * (Fintype.card ι : ℝ))))
    (hprod : ∀ a ∈ s, Fintype.card ι ≤ 32 * (good a).card →
       w a ≤ Real.exp (-((D + 2) * (Fintype.card ι : ℝ)))) :
    (∑ a ∈ s, p a * w a) ≤ Real.exp (-(D * (Fintype.card ι : ℝ))) := by
  let n : ℝ := Fintype.card ι
  let Z := ∑ a ∈ s, p a * w a
  let ε := Real.exp (-((D + 2) * n))
  have hε : 0 < ε := Real.exp_pos _
  change Z ≤ Real.exp (-(D * n))
  by_contra! hlarge
  -- Charge each history to excess loss, frequent firing, or the product bound.
  have hZ : Z ≤ Z / 8 + (ε + ε) := by
    calc
      Z ≤ ∑ a ∈ s, ((if A.card < 4 * (lost a).card then p a * w a else 0) +
          ((if A.card ≤ 2 * (fire a).card then p a else 0) + p a * ε)) := by
        refine Finset.sum_le_sum ?_
        intro a ha
        have htail := mul_nonneg (hp a ha) hε.le
        by_cases hl : A.card < 4 * (lost a).card
        · rw [ite_eq_left hl]
          apply le_add_of_nonneg_right
          refine add_nonneg ?_ htail
          split
          · exact hp a ha
          · exact le_rfl
        rw [ite_eq_right hl, zero_add]
        by_cases hf : A.card ≤ 2 * (fire a).card
        · rw [ite_eq_left hf]
          exact (mul_le_of_le_one_right (hp a ha) (hw a ha).2).trans
            (le_add_of_nonneg_right htail)
        rw [ite_eq_right hf, zero_add]
        have hgood := many_good (hcover a ha) hl hf
        exact mul_le_mul_of_nonneg_left (hprod a ha (by omega)) (hp a ha)
      _ ≤ Z / 8 + (ε + ε) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
        exact add_le_add (hloss hlarge.le)
          (add_le_add hclock (mul_le_of_le_one_left hε.le hunit))
  -- The two exponential errors together cannot account for seven eighths of Z.
  have hgap : 3 * ε ≤ Real.exp (-(D * n)) := by
    have hn' : 1 ≤ n := by
      unfold n
      exact_mod_cast hn
    have hthree : 3 ≤ Real.exp (2 * n) := by
      linarith only [hn', Real.add_one_le_exp (2 * n)]
    calc
      3 * ε ≤ Real.exp (2 * n) * ε := mul_le_mul_of_nonneg_right hthree hε.le
      _ = Real.exp (-(D * n)) := by
        unfold ε
        rw [← Real.exp_add]
        congr 1
        ring
  linarith only [hZ, hgap, hlarge, hε]

end IsingOrderedGap.AppBB10
