-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppB_B10Match
public import IsingOrderedGap.Proofs.AppB_B10Separated
public import IsingOrderedGap.Proofs.AppB_B10Geometry
public import IsingOrderedGap.Proofs.AppB_B3Collapsed

import all IsingOrderedGap.Proofs.AppB_B3Collapsed

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators Classical

namespace IsingOrderedGap.AppBB10

open IsingOrderedGap.AppAFull

namespace Stack
variable {M k K : ℕ} (s : Stack M k K)

lemma coupling_eq {β : ℝ} (hs : s.β = β) (hβ : 0 ≤ β) :
    s.F.J = fun a b => coupling β a.val b.val := by
  funext a b
  unfold F
  rw [AppBB3Collapsed.boxSubFiniteGraph_const_eq M _ (le_max_right _ _), hs, max_eq_left hβ]
  rfl

/-- Loss after deleting a set of vertices, including the deleted diagonal. -/
noncomputable def loss (ν : ℝ) (z : Site) (u : ℕ) (D : Finset (cube M)) : ℝ :=
  1 + ∑ a : cube M, ∑ b : cube M, bandLossMat (bandBoxEmb (cube M)) z ν {u} a b *
    (s.F.pair a b - s.F.pairDeleted D a b)

noncomputable def baseVertex (ν : ℝ) (D : Finset (cube M)) : ℝ :=
  ∑ i : Band k K × Fin 3, s.loss ν (s.y i.1.1) (s.auxRadius i) D

noncomputable def baseLoss (ν : ℝ) (C : Finset Site) : ℝ :=
  s.baseVertex ν (C.subtype (· ∈ cube M))

/-- Loss concentration on all three separated tests per band. The marked
measure here is the same one used for the single-current transfer. -/
theorem base_tail {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ)
    (hOrd : OrderedExpQuadMoment) {ν : ℝ} (hν : 0 < ν) (D : ℝ) :
    ∃ c H : ℝ, 0 < c ∧ 0 ≤ H ∧
      ∀ᶠ β in 𝓝[>] criticalCoupling, 0 ≤ β →
        ∀ {M k K N r R : ℕ} {η : ℝ} (s : Stack M k K), s.β = β →
          (r : ℝ) ≤ c * (firstExcessScale β δ : ℝ) →
          3000 ≤ R → s.Window N r R η →
          (∑ C ∈ (cube M).powerset,
            if H * (Fintype.card (Band k K) : ℝ) < s.baseLoss ν C then s.W C else 0) ≤
            Real.exp (-((D + 4) * (Fintype.card (Band k K) : ℝ))) := by
  obtain ⟨c₀,C,hc₀,hC,hsep⟩ := eventually_auxBand_logOdds h
  obtain ⟨c₁,t,L,hc₁,ht,hL,hjoint⟩ := separated_band_joint_tail h hOrd ν hν
  let H := separatedThreshold C L t (D + 4)
  refine ⟨min c₀ c₁,H,lt_min hc₀ hc₁,
    (by norm_num : (0:ℝ) ≤ 3).trans (three_le_separatedThreshold _ _ _ _),?_⟩
  filter_upwards [hsep,hjoint] with β hsepβ hjβ
  intro hβ M k K N r R η s hs hr hR hw
  obtain ⟨rc⟩ := h.appA1.exists_rc_model s.F
  have hr₀ := hr.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))
  have hr₁ := hr.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _))
  have hn : 1 ≤ Fintype.card (Band k K) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact Nat.mul_pos hw.k_pos hw.K_pos
  have hcard : Fintype.card (Band k K × Fin 3) ≤ 3 * Fintype.card (Band k K) := by
    simp [mul_comm]
  let z := fun i : Band k K × Fin 3 => s.y i.1.1
  have hsum := hjβ s.F rc ⟨0,s.h0⟩ ⟨s.x,s.hx⟩ z s.auxRadius
    (s.coupling_eq hs hβ) hw.auxRadius_pos (hw.auxRadius_scale hR hr₁)
    (hw.auxCube_subset hR) hw.auxBand_disjoint hC.le
    (hsepβ hw hr₀) hn hcard (le_refl (separatedThreshold C L t (D + 4)))
  have heq := sum_compWeight_subtype M s.β s.h0 s.hx rc
    (fun C w => if H * (Fintype.card (Band k K) : ℝ) < s.baseVertex ν C then w else 0)
  exact heq.symm.trans_le hsum

end Stack

end IsingOrderedGap.AppBB10
