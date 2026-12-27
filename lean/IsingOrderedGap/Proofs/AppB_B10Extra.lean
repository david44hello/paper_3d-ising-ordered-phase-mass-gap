-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppB_CapacityChain
public import IsingOrderedGap.Proofs.AppB_B10Schedule

@[expose] public section

open scoped Classical

namespace IsingOrderedGap.AppBB10
namespace Stack

variable {M k K : ℕ} (s : Stack M k K) [LinearOrder (cube M)]

/-- Deleting the marked component as well can only increase each loss.
This comparison holds even on histories of zero reverse weight. -/
lemma increase {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ) (ν η : ℝ)
    (A : Finset (Band k K)) :
    ∀ a : Trail M k K, ∀ C ∈ (cube M).powerset,
      (∑ j ∈ A, ((s.algo ν η A).raw a).triple j) ≤
        s.baseLoss ν C + s.totalExtra ν A a C := by
  intro a C _
  let D := C.subtype (· ∈ cube M)
  let initial (j : Band k K) (t : Fin 3) := s.loss ν (s.y j.1) (s.auxRadius (j,t)) D
  have test (j : Band k K) (t : Fin 3) :
      s.loss ν (s.y j.1) (s.auxRadius (j,t)) (Finset.univ \ a (atTest (j,t))) ≤
        initial j t + s.increment ν D a (j,t) := by
    unfold initial increment
    rw [add_comm, sub_add_cancel]
    exact s.loss_mono h ν _ _ (Finset.sdiff_subset_sdiff Finset.Subset.rfl Finset.sdiff_subset)
  have hbase : (∑ j ∈ A, ∑ t, initial j t) ≤ s.baseLoss ν C := by
    rw [baseLoss, baseVertex, Fintype.sum_prod_type]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) fun j _ _ => ?_
    exact Finset.sum_nonneg fun t _ => zero_le_one.trans (s.loss_ge_one h ν _ _ D)
  refine le_trans ?_ (add_le_add hbase le_rfl)
  unfold totalExtra
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  -- The auxiliary indices run inner, central, outer. The triple starts with the central test.
  rw [← Finset.sum_add_distrib, Fin.sum_univ_three, BandReadings.triple,
    add_comm _ (((s.algo ν η A).raw a).inner j)]
  exact add_le_add (add_le_add (test j 0) (test j 1)) (test j 2)

/-- Sum the conditional mean increases over the three tests of each selected band. -/
lemma aggregate_extra (ν η : ℝ) (A : Finset (Band k K)) {L : ℝ} (hL : 0 ≤ L)
    (C : Finset Site)
    (hlocal : ∀ j ∈ A, ∀ t : Fin 3,
      Path.expect (Path.restore (s.forward η A) (C.subtype (· ∈ cube M))) Finset.univ
        (fun a => s.increment ν (C.subtype (· ∈ cube M)) a (j,t)) ≤ L) :
    Path.expect (Path.restore (s.forward η A) (C.subtype (· ∈ cube M))) Finset.univ
      (fun a => s.totalExtra ν A a C) ≤ (3 * L) * (Fintype.card (Band k K) : ℝ) := by
  let D := C.subtype (· ∈ cube M)
  let P := Path.restore (s.forward η A) D
  calc
    _ = ∑ j ∈ A, ∑ t : Fin 3, Path.expect P Finset.univ
        (fun a => s.increment ν D a (j,t)) := by
      simp only [Path.expect, totalExtra, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ ≤ ∑ _j ∈ A, ∑ _t : Fin 3, L :=
      Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun t _ => hlocal j hj t
    _ = (3 * L) * (A.card : ℝ) := by
      rw [mul_comm (3 * L)]
      simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_univ A)) (by positivity)

end Stack
end IsingOrderedGap.AppBB10
