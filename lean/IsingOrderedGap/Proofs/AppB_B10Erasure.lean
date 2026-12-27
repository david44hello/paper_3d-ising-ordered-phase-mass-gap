-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppB_CapacityChain

@[expose] public section

open scoped Classical

namespace IsingOrderedGap.AppBB10

/-- The four extra units in the exponent pay for the intrinsic loss tail. -/
private theorem base_tail_le {D n Z : ℝ} (hn : 1 ≤ n) (hZ : Real.exp (-(D * n)) ≤ Z) :
    Real.exp (-((D + 4) * n)) ≤ Z / 16 := by
  have hfour : 16 ≤ Real.exp (4 * n) := by
    calc
      (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ Real.exp n ^ 4 := pow_le_pow_left₀ (by norm_num)
        (by linarith only [hn, Real.add_one_le_exp n]) 4
      _ = Real.exp (4 * n) := by simpa using (Real.exp_nat_mul n 4).symm
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 16)]
  calc
    _ ≤ Real.exp (-((D + 4) * n)) * Real.exp (4 * n) :=
      mul_le_mul_of_nonneg_left hfour (Real.exp_pos _).le
    _ = Real.exp (-(D * n)) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Z := hZ

/-- Reverse exposure and conditional extra loss for LowTemp v4, (3.9) and Lemma 3.16.
The visit event depends only on the marked component. Both estimates use unnormalized
weights, including on histories of zero mass. -/
theorem reverse_extra {ω α ι : Type} [Fintype ι]
    (s : Finset ω) (u : Finset α) (A : Finset ι) (p : ω → ℝ) (W : α → ℝ)
    (w rev extra : ω → α → ℝ) (cost base : α → ℝ)
    (ell : ω → ℝ) (lost : ω → Finset ι) (visit : α → Prop) (D H L : ℝ)
    (hn : 1 ≤ Fintype.card ι) (hL : 0 < L)
    (hp : ∀ a ∈ s, 0 ≤ p a) (hW : ∀ c ∈ u, 0 ≤ W c)
    (hc : ∀ c ∈ u, 0 ≤ cost c)
    (hr : ∀ a ∈ s, ∀ c ∈ u, 0 ≤ rev a c)
    (hrsum : ∀ c ∈ u, (∑ a ∈ s, rev a c) = 1)
    (hrev : ∀ a ∈ s, ∀ c ∈ u,
      p a * w a c = W c * Real.exp (-cost c) * rev a c)
    (hbase : (∑ c ∈ u, if H * (Fintype.card ι : ℝ) < base c then W c else 0) ≤
      Real.exp (-((D + 4) * (Fintype.card ι : ℝ))))
    (hextra : ∀ a ∈ s, ∀ c ∈ u, 0 ≤ extra a c)
    (hinc : ∀ a ∈ s, ∀ c ∈ u, 0 < rev a c → ell a ≤ base c + extra a c)
    (hmean : ∀ c ∈ u, (∑ a ∈ s, rev a c * extra a c) ≤ L * (Fintype.card ι : ℝ))
    (hmark : ∀ a ∈ s, A.card < 4 * (lost a).card →
      (H + 16 * L) * (Fintype.card ι : ℝ) < ell a) :
    let wV := fun a => ∑ c ∈ u, if visit c then w a c else 0
    (∑ c ∈ u, if visit c then W c * Real.exp (-cost c) else 0) = (∑ a ∈ s, p a * wV a) ∧
    (Real.exp (-(D * (Fintype.card ι : ℝ))) ≤ (∑ a ∈ s, p a * wV a) →
       (∑ a ∈ s, if A.card < 4 * (lost a).card then p a * wV a else 0) ≤
        (∑ a ∈ s, p a * wV a) / 8) := by
  intro wV
  -- Keep hp in the interface. The factorization already controls p a * w a c.
  have _ := hp
  let n : ℝ := Fintype.card ι
  let T (c : α) := if visit c then W c * Real.exp (-cost c) else 0
  -- Retain an arbitrary event of the history when reversing the exposure.
  have hreverse (t : Finset ω) (ht : t ⊆ s) :
      (∑ a ∈ t, p a * wV a) = ∑ c ∈ u, T c * ∑ a ∈ t, rev a c := by
    unfold wV T
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c hcu => Finset.sum_congr rfl fun a ha => ?_
    by_cases hv : visit c
    · simpa only [ite_eq_left hv] using hrev a (ht ha) c hcu
    simp [hv]
  have hZ : (∑ c ∈ u, T c) = ∑ a ∈ s, p a * wV a := by
    rw [hreverse s (Finset.Subset.refl _)]
    exact Finset.sum_congr rfl fun c hcu => by rw [hrsum c hcu, mul_one]
  refine ⟨hZ, ?_⟩
  intro hlarge
  have hn₁ : 1 ≤ n := by
    unfold n
    exact_mod_cast hn
  let b := s.filter fun a => A.card < 4 * (lost a).card
  have hb : b ⊆ s := Finset.filter_subset _ _
  -- For small intrinsic loss, a bad history forces a large erasure increment
  -- on the positive support of the reverse law for this component.
  have hmarkov (c : α) (hcu : c ∈ u) (hsmall : base c ≤ H * n) :
      (∑ a ∈ b, rev a c) ≤ 1 / 16 := by
    have hn₀ : 0 < n := zero_lt_one.trans_le hn₁
    apply le_of_mul_le_mul_right _ (show 0 < 16 * L * n by positivity)
    calc
      _ = ∑ a ∈ b, rev a c * (16 * L * n) := Finset.sum_mul _ _ _
      _ ≤ ∑ a ∈ b, rev a c * extra a c := by
        refine Finset.sum_le_sum fun a ha => ?_
        rcases (hr a (hb ha) c hcu).eq_or_lt with hz | hpos
        · simp [← hz]
        refine mul_le_mul_of_nonneg_left ?_ hpos.le
        have hloss : (H + 16 * L) * n < ell a := hmark a (hb ha) (Finset.mem_filter.mp ha).2
        linarith only [hloss, hsmall, hinc a (hb ha) c hcu hpos]
      _ ≤ ∑ a ∈ s, rev a c * extra a c :=
        Finset.sum_le_sum_of_subset_of_nonneg hb fun a ha _ =>
          mul_nonneg (hr a ha c hcu) (hextra a ha c hcu)
      _ ≤ L * n := hmean c hcu
      _ = _ := by ring
  -- Charge large intrinsic losses to W and all other components to T / 16.
  have hbad : (∑ c ∈ u, T c * ∑ a ∈ b, rev a c) ≤
      (∑ c ∈ u, if H * n < base c then W c else 0) + (∑ c ∈ u, T c) / 16 := by
    rw [div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun c hcu => ?_
    have hT : 0 ≤ T c := ite_nonneg (mul_nonneg (hW c hcu) (Real.exp_pos _).le) le_rfl
    by_cases hbig : H * n < base c
    · rw [ite_eq_left hbig]
      have hprob : (∑ a ∈ b, rev a c) ≤ 1 := by
        rw [← hrsum c hcu]
        exact Finset.sum_le_sum_of_subset_of_nonneg hb fun a ha _ => hr a ha c hcu
      have hTW : T c ≤ W c := by
        unfold T
        split
        · exact mul_le_of_le_one_right (hW c hcu)
            (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hc c hcu)))
        · exact hW c hcu
      exact (mul_le_of_le_one_right hT hprob).trans
        (hTW.trans (le_add_of_nonneg_right (by positivity)))
    rw [ite_eq_right hbig, zero_add]
    calc
      _ ≤ T c * (1 / 16) := mul_le_mul_of_nonneg_left (hmarkov c hcu (le_of_not_gt hbig)) hT
      _ = _ := by ring
  have htail := hbase.trans (base_tail_le hn₁ hlarge)
  rw [← Finset.sum_filter, hreverse b hb]
  rw [hZ] at hbad
  linarith only [hbad, htail]

end IsingOrderedGap.AppBB10
