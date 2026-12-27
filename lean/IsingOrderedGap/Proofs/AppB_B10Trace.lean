-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppB_B10Sweep
public import IsingOrderedGap.Proofs.AppB_B10Chronology
public import IsingOrderedGap.Proofs.AppB_B10Erasure

@[expose] public section

open Filter Topology Finset
open scoped BigOperators Classical

namespace IsingOrderedGap.AppBB10

/-! A finite history of erasures. The marked weight is kept pointwise until
the visits are imposed, so the clock estimates have no visit hypothesis. -/

variable {α ι : Type} [Fintype ι] [DecidableEq ι]

/-- A finite history, with post-erasure marked weights and a reverse law
for each possible component. -/
structure Trace (α ι : Type) where
  Ω : Type
  sample : Finset Ω
  rank : ι → ℕ
  p : Ω → ℝ
  marked : Ω → α → ℝ
  rev : Ω → α → ℝ
  extra : Ω → α → ℝ
  readings : Ω → BandReadings ι

namespace Trace

noncomputable def visitMass (T : Trace α ι) (u : Finset α) (visit : α → Prop) (a : T.Ω) : ℝ :=
  ∑ c ∈ u, if visit c then T.marked a c else 0

/-- The estimates on the history needed for an arbitrary marked event.
Only the clock test on a single band is conditioned on earlier successes. -/
structure Bounds (T : Trace α ι) (u : Finset α) (W : α → ℝ)
    (cost : ι → α → ℝ) (base : α → ℝ) (A : Finset ι) (D M δ L : ℝ) : Prop where
  rank_inj : Function.Injective T.rank
  nn : ∀ a ∈ T.sample, 0 ≤ T.p a
  total : (∑ a ∈ T.sample, T.p a) ≤ 1
  marked_nn : ∀ a ∈ T.sample, ∀ c ∈ u, 0 ≤ T.marked a c
  marked_bound : ∀ a ∈ T.sample, (∑ c ∈ u, T.marked a c) ≤ 1
  rev_nn : ∀ a ∈ T.sample, ∀ c ∈ u, 0 ≤ T.rev a c
  rev_total : ∀ c ∈ u, (∑ a ∈ T.sample, T.rev a c) = 1
  reverse : ∀ a ∈ T.sample, ∀ c ∈ u, T.p a * T.marked a c =
    W c * Real.exp (-(∑ j ∈ A, cost j c)) * T.rev a c
  extra_nn : ∀ a ∈ T.sample, ∀ c ∈ u, 0 ≤ T.extra a c
  increase : ∀ a ∈ T.sample, ∀ c ∈ u, 0 < T.rev a c →
    (∑ j ∈ A, (T.readings a).triple j) ≤ base c + T.extra a c
  mean_extra : ∀ c ∈ u, (∑ a ∈ T.sample, T.rev a c * T.extra a c) ≤ L * (Fintype.card ι : ℝ)
  loss_nn : ∀ a ∈ T.sample, ∀ j ∈ A,
    0 ≤ (T.readings a).before j ∧ 0 ≤ (T.readings a).inner j ∧ 0 ≤ (T.readings a).outer j
  pair_nn : ∀ a ∈ T.sample, ∀ j ∈ A, 0 ≤ (T.readings a).after j
  pair_mono : ∀ a ∈ T.sample, ∀ j ∈ A,
    (T.readings a).finalPair j ≤ (T.readings a).after j
  clock : ∀ j ∈ A, ∀ S : Finset ι, S ⊆ A → (∀ i ∈ S, T.rank i < T.rank j) →
    (∑ a ∈ T.sample, if S ⊆ (T.readings a).fire M δ A ∧ (T.readings a).before j ≤ M
        then T.p a * (T.readings a).after j else 0) ≤
      δ * Real.exp (-(16 * (D + 3))) *
        (∑ a ∈ T.sample, if S ⊆ (T.readings a).fire M δ A then T.p a else 0)

lemma cost_tilt (T : Trace α ι) (u : Finset α) (W : α → ℝ) (visit : α → Prop)
    (cost : ι → α → ℝ) (base : α → ℝ) (A : Finset ι) (D H L M δ : ℝ)
    (hn : 1 ≤ Fintype.card ι) (hA : Fintype.card ι ≤ 8 * A.card)
    (hD : 0 ≤ D) (hH : 0 ≤ H) (hL : 0 < L) (hM : 32 * (H + 16 * L) ≤ M) (hδ : 0 < δ)
    (hW : ∀ c ∈ u, 0 ≤ W c)
    (hc : ∀ j, ∀ c ∈ u, 0 ≤ cost j c)
    (hbase : (∑ c ∈ u, if H * (Fintype.card ι : ℝ) < base c then W c else 0) ≤
      Real.exp (-((D + 4) * (Fintype.card ι : ℝ))))
    (h : T.Bounds u W cost base A D M δ L)
    (hprod : ∀ a ∈ T.sample, Fintype.card ι ≤ 32 * ((T.readings a).good M δ).card →
      T.visitMass u visit a ≤ Real.exp (-((D + 2) * (Fintype.card ι : ℝ)))) :
    (∑ c ∈ u, if visit c then W c * Real.exp (-(∑ j ∈ A, cost j c)) else 0) ≤
      Real.exp (-(D * (Fintype.card ι : ℝ))) := by
  let lost a := (T.readings a).lost M A
  let fire a := (T.readings a).fire M δ A
  let good a := (T.readings a).good M δ
  have hclock := chronological_of_rank T.rank h.rank_inj T.sample T.p A fire D hD hA h.nn h.total
    (fun _ _ => Finset.filter_subset _ _) (fun j hj S hS hlt =>
      clock_markov T.sample T.p T.readings A S j M δ (16 * (D + 3)) hδ h.nn
        (fun a ha => h.pair_nn a ha j hj) (h.clock j hj S hS hlt))
  have hrev := reverse_extra T.sample u A T.p W T.marked T.rev T.extra
    (fun c => ∑ j ∈ A, cost j c) base (fun a => ∑ j ∈ A, (T.readings a).triple j)
    lost visit D H L hn hL h.nn hW
    (fun c hcu => Finset.sum_nonneg fun j _ => hc j c hcu)
    h.rev_nn h.rev_total h.reverse hbase h.extra_nn h.increase h.mean_extra
    (fun a ha hl => (T.readings a).many_lost A (by positivity) hM hA (h.loss_nn a ha) hl)
  have hmass : ∀ a ∈ T.sample, 0 ≤ T.visitMass u visit a ∧ T.visitMass u visit a ≤ 1 := by
    intro a ha
    constructor
    · exact Finset.sum_nonneg fun c hcu => ite_nonneg (h.marked_nn a ha c hcu) le_rfl
    · refine le_trans (Finset.sum_le_sum ?_) (h.marked_bound a ha)
      intro c hcu
      split_ifs
      · exact le_rfl
      · exact h.marked_nn a ha c hcu
  exact hrev.1.trans_le (tilt_bound T.sample T.p (T.visitMass u visit) A lost fire good D
    hn hA h.nn h.total hmass (fun a ha => (T.readings a).cover A M δ (h.pair_mono a ha))
    hrev.2 hclock hprod)

end Trace

end IsingOrderedGap.AppBB10
