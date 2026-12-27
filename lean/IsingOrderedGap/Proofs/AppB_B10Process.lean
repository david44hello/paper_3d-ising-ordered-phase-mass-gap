-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppB_B10Timing
public import IsingOrderedGap.Proofs.AppB_B10Flow

@[expose] public section

open Finset
open scoped BigOperators Classical

namespace IsingOrderedGap.AppBB10

/-! Construct the forward and reverse path weights from single-band
transition probabilities. The order can be any enumeration of the bands.
The values assigned to tests on impossible paths do not affect a sum. -/

namespace Path

variable {ι X α : Type} [Fintype X] [Fintype ι] [DecidableEq ι] {n : ℕ}

noncomputable section

structure Process (X α ι : Type) (n : ℕ) where
  start : X
  e : ι ≃ Fin n
  kernel : Kernel X n
  reverse : α → Kernel X n
  W : X → α → ℝ
  pre : ι → X → ℝ
  inner : ι → X → ℝ
  outer : ι → X → ℝ
  test : ι → X → ℝ
  extra : History X n → α → ℝ

namespace Process
variable (p : Process X α ι n)

def raw (a : History X n) : BandReadings ι :=
  { before := fun j => p.pre j (a (p.e j).castSucc)
    inner := fun j => p.inner j (a (Fin.last n))
    outer := fun j => p.outer j (a (Fin.last n))
    after := fun j => p.test j (a (p.e j).succ)
    finalPair := fun j => p.test j (a (Fin.last n)) }

def trace : Trace α ι :=
  { Ω := History X n
    sample := Finset.univ
    rank := fun j => (p.e j).val
    p := weight p.kernel p.start
    marked := fun a => p.W (a (Fin.last n))
    rev := fun a c => weight (p.reverse c) p.start a
    extra := p.extra
    readings := fun a =>
      { p.raw a with after := fun j => max ((p.raw a).finalPair j) ((p.raw a).after j) } }

structure Assumptions (u : Finset α) (A : Finset ι) (cost : ι → α → ℝ) (base : α → ℝ)
    (D M δ L : ℝ) : Prop where
  kernel_prob : Markov p.kernel
  reverse_prob : ∀ c ∈ u, Markov (p.reverse c)
  source_nn : ∀ x, ∀ c ∈ u, 0 ≤ p.W x c
  source_bound : ∀ x, (∑ c ∈ u, p.W x c) ≤ 1
  commute : ∀ c ∈ u, ∀ j : ι, ∀ x y,
    p.kernel (p.e j) x y * p.W y c =
      p.W x c * Real.exp (-(if j ∈ A then cost j c else 0)) * p.reverse c (p.e j) x y
  extra_nn : ∀ a, ∀ c ∈ u, 0 ≤ p.extra a c
  increase : ∀ a, ∀ c ∈ u, 0 < weight (p.reverse c) p.start a →
    (∑ j ∈ A, (p.raw a).triple j) ≤ base c + p.extra a c
  mean_extra : ∀ c ∈ u, expect (p.reverse c) p.start (fun a => p.extra a c) ≤ L * (Fintype.card ι : ℝ)
  losses_nn : ∀ j ∈ A, ∀ x, 0 ≤ p.pre j x ∧ 0 ≤ p.inner j x ∧ 0 ≤ p.outer j x
  test_nn : ∀ j ∈ A, ∀ x, 0 ≤ p.test j x
  test_mono : ∀ a, 0 < weight p.kernel p.start a → ∀ j ∈ A,
    p.test j (a (Fin.last n)) ≤ p.test j (a (p.e j).succ)
  step : ∀ j ∈ A, ∀ x, p.pre j x ≤ M →
    (∑ y, p.kernel (p.e j) x y * p.test j y) ≤ δ * Real.exp (-(16 * (D + 3)))

variable {u : Finset α} {A : Finset ι} {cost : ι → α → ℝ} {base : α → ℝ}
    {D M δ L : ℝ}

lemma path_reverse (h : p.Assumptions u A cost base D M δ L) (a : History X n)
    (c : α) (hc : c ∈ u) :
    weight p.kernel p.start a * p.W (a (Fin.last n)) c =
      p.W p.start c * Real.exp (-(∑ j ∈ A, cost j c)) * weight (p.reverse c) p.start a := by
  let f := fun i : Fin n => if p.e.symm i ∈ A then cost (p.e.symm i) c else 0
  have hf : (∑ i, f i) = ∑ j ∈ A, cost j c := by
    rw [← Equiv.sum_comp p.e f]
    simp only [f, Equiv.symm_apply_apply]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [← hf]
  apply reverse_path p.kernel (p.reverse c) p.start a (fun x => p.W x c) f
  intro i x y
  simpa only [f, Equiv.apply_symm_apply] using h.commute c hc (p.e.symm i) x y

lemma trace_bounds (h : p.Assumptions u A cost base D M δ L)
    (hδ : 0 < δ) (hD : 0 ≤ D) : p.trace.Bounds u (p.W p.start) cost base A D M δ L := by
  have hp := h.kernel_prob
  refine ⟨fun _ _ he => p.e.injective (Fin.ext he),
    fun a _ => weight_nonneg p.kernel hp p.start a,
    (weight_sum p.kernel hp p.start).le,
    fun a _ => h.source_nn (a (Fin.last n)),
    fun a _ => h.source_bound (a (Fin.last n)),
    fun a _ c hc => weight_nonneg _ (h.reverse_prob c hc) p.start a,
    fun c hc => weight_sum _ (h.reverse_prob c hc) p.start,
    fun a _ => p.path_reverse h a, fun a _ => h.extra_nn a,
    fun a _ => h.increase a, h.mean_extra, ?_, ?_, ?_, ?_⟩
  · intro a _ j hj
    exact ⟨(h.losses_nn j hj (a (p.e j).castSucc)).1,
      (h.losses_nn j hj (a (Fin.last n))).2⟩
  · intro a _ j hj
    exact le_max_of_le_left (h.test_nn j hj _)
  · intro a _ j _
    exact le_max_left _ _
  · intro j hj S hs hlt
    have hclock := clock_estimate p.kernel hp p.start p.e A p.pre p.test p.raw M δ D
      hδ hD (fun _ _ => rfl) (fun _ _ => rfl) h.step j hj S hs hlt
    have hfire : ∀ a : History X n, 0 < weight p.kernel p.start a →
        (p.trace.readings a).fire M δ A = (p.raw a).fire M δ A := by
      intro a ha
      ext i
      simp only [BandReadings.fire, Finset.mem_filter]
      refine and_congr_right fun hi => ?_
      have hm : (p.raw a).finalPair i ≤ (p.raw a).after i := h.test_mono a ha i hi
      simp only [trace, max_eq_right hm]
    refine le_trans (le_of_eq ?_) (hclock.trans (le_of_eq ?_))
    · refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : weight p.kernel p.start a = 0
      · simp only [trace, ha, zero_mul, ite_self]
      · have hpos := lt_of_le_of_ne (weight_nonneg _ hp _ a) (Ne.symm ha)
        have hm : (p.raw a).finalPair j ≤ (p.raw a).after j := h.test_mono a hpos j hj
        rw [hfire a hpos]
        simp only [trace, max_eq_right hm]
    · refine congrArg (fun t : ℝ => δ * Real.exp (-(16 * (D + 3))) * t) ?_
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : weight p.kernel p.start a = 0
      · simp only [trace, ha, ite_self]
      · rw [hfire a (lt_of_le_of_ne (weight_nonneg _ hp _ a) (Ne.symm ha))]
        rfl

end Process
end
end Path

end IsingOrderedGap.AppBB10
