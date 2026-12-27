-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppB_B10Delete
public import IsingOrderedGap.Proofs.AppB_B10Active
public import IsingOrderedGap.Proofs.AppB_B10BandProcess
public import IsingOrderedGap.Proofs.AppB_B10Loss

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators Classical

namespace IsingOrderedGap.AppBB10

/-! A chronological sweep in the specified free box. The state records
the surviving vertices, so the same implicit graph is used in the
transition, the loss, and the final two-current observable. -/

open IsingOrderedGap.AppBFull

namespace Stack
noncomputable section
variable {M k K : ℕ} (s : Stack M k K)

abbrev Slots (k K : ℕ) := Fintype.card (Band k K)
abbrev State (M : ℕ) := Finset (cube M)
abbrev Trail (M k K : ℕ) := Path.History (State M) (Slots k K)
def order (k K : ℕ) : Band k K ≃ Fin (Slots k K) := Fintype.equivFin _

def selected (A : Finset (Band k K)) (i : Fin (Slots k K)) : State M :=
  let j := (order k K).symm i
  if j ∈ A then (s.band j).subtype (· ∈ cube M) else ∅

def unitAt (η : ℝ) (i : Fin (Slots k K)) :=
  clockUnit η (s.radius ((order k K).symm i))

def atTest (i : Band k K × Fin 3) : Fin (Slots k K + 1) :=
  if i.2 = 1 then ((order k K) i.1).castSucc else Fin.last _

def increment (ν : ℝ) (C : State M) (a : Trail M k K) (i : Band k K × Fin 3) : ℝ :=
  s.loss ν (s.y i.1.1) (s.auxRadius i) (Finset.univ \ (a (atTest i) \ C)) -
    s.loss ν (s.y i.1.1) (s.auxRadius i) C

def totalExtra (ν : ℝ) (A : Finset (Band k K)) (a : Trail M k K) (C : Finset Site) : ℝ :=
  ∑ j ∈ A, ∑ t : Fin 3, s.increment ν (C.subtype (· ∈ cube M)) a (j,t)

lemma increment_nn {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ)
    (ν : ℝ) (C : State M) (a : Trail M k K) (i : Band k K × Fin 3) :
    0 ≤ s.increment ν C a i := by
  apply sub_nonneg.mpr
  exact s.loss_mono h ν _ _ (fun x hx =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hm => (Finset.mem_sdiff.mp hm).2 hx⟩)

variable [LinearOrder (cube M)]

def forward (η : ℝ) (A : Finset (Band k K)) :=
  Path.bands (activeW s.F) (s.selected A) (s.unitAt η)

def algo (ν η : ℝ) (A : Finset (Band k K)) :
    Path.Process (State M) (Finset Site) (Band k K) (Slots k K) where
  start := Finset.univ
  e := order k K
  kernel := s.forward η A
  reverse := fun C => Path.restore (s.forward η A) (C.subtype (· ∈ cube M))
  W := fun S C => activeW s.F S ⟨0,s.h0⟩ ⟨s.x,s.hx⟩ (C.subtype (· ∈ cube M))
  pre := fun j S => s.loss ν (s.y j.1) (s.radius j) (Finset.univ \ S)
  inner := fun j S => s.loss ν (s.y j.1) (s.radius j / 64) (Finset.univ \ S)
  outer := fun j S => s.loss ν (s.y j.1) (64 * s.radius j) (Finset.univ \ S)
  test := fun j S => s.pairRatio j (Finset.univ \ S)
  extra := s.totalExtra ν A

lemma forward_prob {η : ℝ} (A : Finset (Band k K))
    (ht : ∀ j, 0 < clockUnit η (s.radius j)) : Path.Markov (s.forward η A) :=
  bandKernel_markov (activeW_vacuum_nonneg s.F exists_randomCurrentModel)
    (activeW_vacuum_sum s.F exists_randomCurrentModel) _ _ (fun _ _ => (ht _).le)

lemma algo_start (ν η : ℝ) (A : Finset (Band k K)) (C : Finset Site)
    (hC : C ∈ (cube M).powerset) :
    (s.algo ν η A).W (s.algo ν η A).start C = s.W C := by
  obtain ⟨rc⟩ := exists_randomCurrentModel s.F
  change activeW s.F Finset.univ ⟨0,s.h0⟩ ⟨s.x,s.hx⟩ (C.subtype (· ∈ cube M)) = _
  rw [activeW_univ _ rc, rc_compWeight_eq_pairWeight M s.β s.h0 s.hx rc]
  have hmap : (C.subtype (· ∈ cube M)).map
      (⟨Subtype.val, Subtype.val_injective⟩ : cube M ↪ Site) = C := by
    change (C.subtype (· ∈ cube M)).map (Function.Embedding.subtype _) = C
    rw [Finset.subtype_map]
    exact Finset.filter_true_of_mem fun _ hm => Finset.mem_powerset.mp hC hm
  rw [hmap]
  rfl

lemma algo_normalized (ν η : ℝ) (A : Finset (Band k K)) (S : State M) :
    (∑ C ∈ (cube M).powerset, (s.algo ν η A).W S C) ≤ 1 := by
  change (∑ C ∈ (cube M).powerset,
    activeW s.F S ⟨0,s.h0⟩ ⟨s.x,s.hx⟩ (C.subtype (· ∈ cube M))) ≤ 1
  unfold activeW
  by_cases hs : (⟨0,s.h0⟩ : cube M) ∈ S ∧ (⟨s.x,s.hx⟩ : cube M) ∈ S
  · simp only [ite_eq_left hs]
    exact s.compWeightEdge_delete_sum_le_one _
  · simp only [ite_eq_right hs, Finset.sum_const_zero, zero_le_one]

lemma algo_commute (ν η : ℝ) (A : Finset (Band k K)) (C : Finset Site)
    (hC : C ∈ (cube M).powerset) (j : Band k K) (S T : State M) :
    let p := s.algo ν η A
    p.kernel (p.e j) S T * p.W T C =
      p.W S C * Real.exp (-(if j ∈ A then s.cost (clockUnit η) j C else 0)) *
        p.reverse C (p.e j) S T := by
  intro p
  have heq : (((C.subtype (· ∈ cube M) ∩ s.selected A (order k K j)).card : ℝ) /
      s.unitAt η (order k K j)) = if j ∈ A then s.cost (clockUnit η) j C else 0 := by
    simp only [selected, unitAt, Equiv.symm_apply_apply]
    split_ifs with hj
    · unfold cost
      have hi : (C.subtype (· ∈ cube M) ∩ (s.band j).subtype (· ∈ cube M)) =
          (C ∩ s.band j).subtype (· ∈ cube M) := by ext x; simp
      have he : ((C ∩ s.band j).subtype (· ∈ cube M)).card = (C ∩ s.band j).card := by
        have hf : (C ∩ s.band j).filter (· ∈ cube M) = C ∩ s.band j :=
          Finset.filter_true_of_mem fun _ hm => Finset.mem_powerset.mp hC (Finset.mem_inter.mp hm).1
        rw [Finset.card_subtype, hf]
      rw [hi, he]
    · simp
  rw [← heq]
  exact Path.bands_commute (activeW_vacantCut s.F) (s.selected A) (s.unitAt η)
    ⟨0,s.h0⟩ ⟨s.x,s.hx⟩ _ _ _ _

end
end Stack

end IsingOrderedGap.AppBB10
