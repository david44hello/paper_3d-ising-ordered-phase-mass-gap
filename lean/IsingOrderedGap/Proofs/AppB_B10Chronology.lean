-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppB_CapacityChain

@[expose] public section

open scoped Classical

namespace IsingOrderedGap.AppBB10

/-- Remove the last band in a prescribed intersection. Its predecessors form
exactly the kind of event on which the one-band estimate is available. -/
private theorem intersection_bound {ω ι κ : Type} [DecidableEq ι] [LinearOrder κ]
    (rank : ι → κ) (hrank : Function.Injective rank)
    (s : Finset ω) (p : ω → ℝ) (A : Finset ι) (fire : ω → Finset ι) (t : ℝ)
    (hunit : (∑ a ∈ s, p a) ≤ 1)
    (hstep : ∀ j ∈ A, ∀ S : Finset ι, S ⊆ A → (∀ i ∈ S, rank i < rank j) →
      (∑ a ∈ s, if S ⊆ fire a ∧ j ∈ fire a then p a else 0) ≤
        Real.exp (-t) * (∑ a ∈ s, if S ⊆ fire a then p a else 0)) :
    ∀ S : Finset ι, S ⊆ A →
      (∑ a ∈ s, if S ⊆ fire a then p a else 0) ≤ Real.exp (-t * S.card) := by
  intro S
  induction S using Finset.induction_on_max_value rank with
  | empty =>
    intro _
    simpa using hunit
  | insert j S hj hmax ih =>
    intro hsub
    obtain ⟨hjA, hSA⟩ := Finset.insert_subset_iff.mp hsub
    have hearlier : ∀ i ∈ S, rank i < rank j := by
      intro i hi
      exact lt_of_le_of_ne (hmax i hi) (fun h => hj (hrank h ▸ hi))
    calc
      _ = ∑ a ∈ s, if S ⊆ fire a ∧ j ∈ fire a then p a else 0 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        exact if_congr (Finset.insert_subset_iff.trans and_comm) rfl rfl
      _ ≤ Real.exp (-t) * (∑ a ∈ s, if S ⊆ fire a then p a else 0) :=
        hstep j hjA S hSA hearlier
      _ ≤ Real.exp (-t) * Real.exp (-t * S.card) :=
        mul_le_mul_of_nonneg_left (ih hSA) (Real.exp_pos _).le
      _ = Real.exp (-t * (insert j S).card) := by
        rw [← Real.exp_add, Finset.card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one]
        congr 1
        ring

/-- LowTemp (166 v4), Lemma 3.17, with an explicit exposure order.
In particular a natural number rank can order bands indexed by a product of finite types. -/
theorem chronological_of_rank {ω ι κ : Type} [Fintype ι] [DecidableEq ι] [LinearOrder κ]
    (rank : ι → κ) (hrank : Function.Injective rank)
    (s : Finset ω) (p : ω → ℝ) (A : Finset ι)
    (fire : ω → Finset ι) (D : ℝ)
    (hD : 0 ≤ D) (hA : Fintype.card ι ≤ 8 * A.card)
    (hp : ∀ a ∈ s, 0 ≤ p a) (hunit : (∑ a ∈ s, p a) ≤ 1)
    (hfire : ∀ a ∈ s, fire a ⊆ A)
    (hstep : ∀ j ∈ A, ∀ S : Finset ι, S ⊆ A → (∀ i ∈ S, rank i < rank j) →
      (∑ a ∈ s, if S ⊆ fire a ∧ j ∈ fire a then p a else 0) ≤
        Real.exp (-(16 * (D + 3))) * (∑ a ∈ s, if S ⊆ fire a then p a else 0)) :
    (∑ a ∈ s, if A.card ≤ 2 * (fire a).card then p a else 0) ≤
      Real.exp (-((D + 2) * (Fintype.card ι : ℝ))) := by
  let n := Fintype.card ι
  let choices := A.powerset.filter fun S => A.card ≤ 2 * S.card
  let mass (S : Finset ι) (a : ω) := if S ⊆ fire a then p a else 0
  have hcount : (choices.card : ℝ) ≤ Real.exp n := by
    have hc : choices.card ≤ 2 ^ A.card :=
      (Finset.card_filter_le _ _).trans_eq (Finset.card_powerset A)
    calc
      (choices.card : ℝ) ≤ (2 : ℝ) ^ A.card := by exact_mod_cast hc
      _ ≤ Real.exp 1 ^ A.card := pow_le_pow_left₀ (by norm_num)
        (by simpa only [one_add_one_eq_two] using Real.add_one_le_exp 1) _
      _ = Real.exp A.card := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ Real.exp n := Real.exp_le_exp.mpr (Nat.cast_le.mpr (Finset.card_le_univ A))
  have hbound := intersection_bound rank hrank s p A fire (16 * (D + 3)) hunit hstep
  calc
    -- For a history with enough firings, its full firing set witnesses the union.
    _ ≤ ∑ a ∈ s, ∑ S ∈ choices, mass S a := by
      refine Finset.sum_le_sum fun a ha => ?_
      have hnn : ∀ S ∈ choices, 0 ≤ mass S a := by
        intro S _
        unfold mass
        split
        · exact hp a ha
        · exact le_rfl
      split
      next h =>
        have hm : fire a ∈ choices :=
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hfire a ha), h⟩
        simpa [mass] using Finset.single_le_sum hnn hm
      next => exact Finset.sum_nonneg hnn
    _ = ∑ S ∈ choices, ∑ a ∈ s, mass S a := Finset.sum_comm
    _ ≤ ∑ _S ∈ choices, Real.exp (-((D + 3) * n)) := by
      refine Finset.sum_le_sum fun S hS => ?_
      obtain ⟨hSA, hsize⟩ := Finset.mem_filter.mp hS
      refine (hbound S (Finset.mem_powerset.mp hSA)).trans (Real.exp_le_exp.mpr ?_)
      have hn : (n : ℝ) ≤ 16 * (S.card : ℝ) := by
        have h : n ≤ 16 * S.card := by unfold n; omega
        exact_mod_cast h
      linarith only [mul_le_mul_of_nonneg_left hn (show 0 ≤ D + 3 by positivity)]
    _ ≤ Real.exp n * Real.exp (-((D + 3) * n)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcount (Real.exp_pos _).le
    _ = Real.exp (-((D + 2) * n)) := by
      rw [← Real.exp_add]
      congr 1
      ring

/-- Chronological clock count for a linearly ordered band index. The one-band
bound only needs to hold on intersections of earlier firing events. -/
theorem chronological {ω ι : Type} [Fintype ι] [LinearOrder ι]
    (s : Finset ω) (p : ω → ℝ) (A : Finset ι)
    (fire : ω → Finset ι) (D : ℝ)
    (hD : 0 ≤ D) (hA : Fintype.card ι ≤ 8 * A.card)
    (hp : ∀ a ∈ s, 0 ≤ p a) (hunit : (∑ a ∈ s, p a) ≤ 1)
    (hfire : ∀ a ∈ s, fire a ⊆ A)
    (hstep : ∀ j ∈ A, ∀ S : Finset ι, S ⊆ A → (∀ i ∈ S, i < j) →
      (∑ a ∈ s, if S ⊆ fire a ∧ j ∈ fire a then p a else 0) ≤
        Real.exp (-(16 * (D + 3))) * (∑ a ∈ s, if S ⊆ fire a then p a else 0)) :
    (∑ a ∈ s, if A.card ≤ 2 * (fire a).card then p a else 0) ≤
      Real.exp (-((D + 2) * (Fintype.card ι : ℝ))) :=
  chronological_of_rank id Function.injective_id s p A fire D hD hA hp hunit hfire hstep

end IsingOrderedGap.AppBB10
