-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B6CurrentDefs

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators Classical

namespace IsingOrderedGap.AppAB6

open IsingOrderedGap.AppAFull
open IsingOrderedGap.RandomCurrentMeet
open IsingOrderedGap.AppBB3Collapsed

section TwoCurrentModel

variable {V : Type} [Fintype V] [DecidableEq V] [LinearOrder V]

/-- Exact Fourier / spin identity for currents with sources `{x} △ {y}` on edge set `S`. -/
lemma sum_currWeight_exactSources_eq (G : EdgeGraph V (FgEdge V)) (S : Finset (FgEdge V)) (x y : V) :
    (∑ n : CurrentConfig (FgEdge V),
      if hasExactSources G S n x y then G.currWeight S n else 0) =
    (2 : ℝ) ^ (-(Fintype.card V : ℤ)) *
      ∑ σ : V → Bool, Real.exp (G.hamOn S σ) * (spin (σ x) * spin (σ y)) := by
  have hexp : ∀ σ : V → Bool,
      Real.exp (G.hamOn S σ) * (spin (σ x) * spin (σ y)) =
      ∑ n : CurrentConfig (FgEdge V),
        if ∀ e ∉ S, n e = .closed then
          G.currWeight S n *
            ∏ v : V, spin (σ v) ^ (G.degOdd S n v + (if v = x then 1 else 0) + (if v = y then 1 else 0))
        else 0 := by
    intro σ
    rw [G.exp_hamOn_eq_sum_curr S σ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs
    · rw [mul_assoc]; congr 1
      have hprod_x : ∏ v : V, spin (σ v) ^ (if v = x then 1 else 0) = spin (σ x) := by
        rw [Finset.prod_eq_single x (fun v _ hv => by simp [hv]) (fun h => absurd (Finset.mem_univ _) h)]
        simp
      have hprod_y : ∏ v : V, spin (σ v) ^ (if v = y then 1 else 0) = spin (σ y) := by
        rw [Finset.prod_eq_single y (fun v _ hv => by simp [hv]) (fun h => absurd (Finset.mem_univ _) h)]
        simp
      rw [← hprod_x, ← hprod_y, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun v _ => by rw [pow_add, pow_add, mul_assoc]
    · simp
  simp_rw [hexp]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hsupp : ∀ e ∉ S, n e = .closed
  · simp_rw [ite_eq_left hsupp, ← Finset.mul_sum]
    have hsp_sum : (∑ σ : V → Bool, ∏ v : V,
        spin (σ v) ^ (G.degOdd S n v + (if v = x then 1 else 0) + (if v = y then 1 else 0))) =
        if ∀ v : V, Even (G.degOdd S n v + (if v = x then 1 else 0) + (if v = y then 1 else 0))
        then (2 : ℝ) ^ (Fintype.card V) else 0 :=
      by simpa only [Nat.not_odd_iff_even] using sum_spin_pow_univ (fun v => G.degOdd S n v + (if v = x then 1 else 0) + (if v = y then 1 else 0))
    rw [hsp_sum]
    have hiff : (∀ v : V, Even (G.degOdd S n v + (if v = x then 1 else 0) + (if v = y then 1 else 0))) ↔
        ∀ v : V, decide (Odd (G.degOdd S n v)) = xor (decide (v = x)) (decide (v = y)) := by
      refine forall_congr' fun v => ?_
      generalize G.degOdd S n v = d
      suffices ∀ (P Q : Prop) [Decidable P] [Decidable Q],
          Even (d + (if P then 1 else 0) + (if Q then 1 else 0)) ↔
            decide (Odd d) = xor (decide P) (decide Q) from this (v = x) (v = y)
      intro P Q _ _
      by_cases h1 : P <;> by_cases h2 : Q <;>
        simp [h1, h2, Nat.odd_iff, Nat.even_iff] <;> omega
    by_cases hp : ∀ v : V, decide (Odd (G.degOdd S n v)) = xor (decide (v = x)) (decide (v = y))
    · rw [ite_eq_left ⟨hsupp, hp⟩, ite_eq_left (hiff.mpr hp)]
      have h2 := zpow_neg_nat_mul_pow (Fintype.card V)
      calc G.currWeight S n = ((2 : ℝ) ^ (-(Fintype.card V : ℤ)) * (2 : ℝ) ^ (Fintype.card V)) * G.currWeight S n := by
            rw [h2, one_mul]
        _ = _ := by ring
    · rw [ite_eq_right (fun h => hp h.2), ite_eq_right (fun h => hp (hiff.mp h)), mul_zero, mul_zero]
  · simp_rw [ite_eq_right hsupp, Finset.sum_const_zero, mul_zero]
    rw [ite_eq_right (fun h => hsupp h.1)]

lemma sum_currWeight_sourceless_eq (G : EdgeGraph V (FgEdge V)) (S : Finset (FgEdge V)) :
    (∑ n : CurrentConfig (FgEdge V),
      if isSourceless G S n then G.currWeight S n else 0) =
    (2 : ℝ) ^ (-(Fintype.card V : ℤ)) * ∑ σ : V → Bool, Real.exp (G.hamOn S σ) := by
  by_cases hne : Nonempty V
  · obtain ⟨x₀⟩ := hne
    have h := sum_currWeight_exactSources_eq G S x₀ x₀
    simp_rw [hasExactSources_self_iff] at h
    rw [h]; congr 1
    refine Finset.sum_congr rfl fun σ _ => by cases σ x₀ <;> simp [spin]
  · haveI : IsEmpty V := not_nonempty_iff.mp hne
    have hcard : Fintype.card V = 0 := Fintype.card_eq_zero
    have hS : S = ∅ := by ext e; exact isEmptyElim e.1.1
    subst hS
    simp only [hcard, Nat.cast_zero, neg_zero, zpow_zero, one_mul, EdgeGraph.hamOn,
      Finset.sum_empty, Real.exp_zero, Finset.sum_const, Finset.card_univ, Fintype.card_unique,
      nsmul_eq_mul, mul_one]
    have h1 : ∀ n : CurrentConfig (FgEdge V), isSourceless G ∅ n := fun n =>
      ⟨fun e => isEmptyElim e.1.1, fun v => isEmptyElim v⟩
    simp_rw [ite_eq_left (h1 _), EdgeGraph.currWeight, Finset.prod_empty]
    haveI : Unique (CurrentConfig (FgEdge V)) := ⟨⟨fun e => isEmptyElim e.1.1⟩, fun f => funext fun e => isEmptyElim e.1.1⟩
    simp


end TwoCurrentModel
end IsingOrderedGap.AppAB6
