-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppB_B10Support
public import IsingOrderedGap.Proofs.AppB_B10Geometry
public import IsingOrderedGap.Proofs.AppB_B10Tail
public import IsingOrderedGap.Proofs.AppB_B10Witness
public import IsingOrderedGap.Proofs.AppB_B10Diagonal
public import IsingOrderedGap.Proofs.AppB_B10Potential

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators Classical

namespace IsingOrderedGap.AppBB10

open IsingOrderedGap.AppAFull

namespace Stack
variable {M k K : ℕ} (s : Stack M k K)

noncomputable def tests (j : Band k K) (w : ℕ × Site) :=
  diagMat (cube M) (s.patch j w) (s.side j w.1)

noncomputable def threshold {k K : ℕ} (A L : ℝ) (_ : Band k K) (w : ℕ × Site) : ℝ :=
  A + L * w.1

lemma no_witness {A L : ℝ} {C : Finset Site} (hc : C ∈ (cube M).powerset)
    (hA : ∀ b, 0 < criticalA b) (j : Band k K) (hv : 1 ≤ s.radius j)
    (hn : j ∉ s.offending s.choices s.tests (threshold A L) C) :
    s.Nonoffending A L C j := by
  intro d hd z hz b
  obtain ⟨y,hy,hs⟩ := s.cover j hd hz
  have hb := (s.side_bounds j hv d).1
  have hpos : 0 < (s.side j d : ℝ) ^ 3 * criticalA (s.side j d) := mul_pos (by positivity) (hA _)
  have hlt : ¬ (threshold A L j (d,y) ≤ ∑ u : cube M, ∑ v : cube M,
      s.tests j (d,y) u v * (s.F.pair u v - s.F.pairDeleted (C.subtype (· ∈ cube M)) u v)) :=
    fun h => hn ((s.mem_offending _ _ _ C j).mpr ⟨(d,y),hy,h⟩)
  have hmap : (C.subtype (· ∈ cube M)).map
        (⟨Subtype.val,Subtype.val_injective⟩ : cube M ↪ Site) = C := by
    change (C.subtype (· ∈ cube M)).map (Function.Embedding.subtype _) = C
    rw [Finset.subtype_map]
    exact Finset.filter_true_of_mem fun _ h => Finset.mem_powerset.mp hc h
  unfold tests at hlt
  rw [diagMat_loss] at hlt
  dsimp only [threshold] at hlt
  rw [hmap] at hlt
  have hsub : (C ∩ s.band j ∩ closedCube z (24 * b)) ⊆ C ∩ s.patch j (d,y) := by
    intro u hu
    obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp hu
    exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h₁).1,
      hs (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h₁).2,h₂⟩)⟩
  exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
    ((div_lt_iff₀ hpos).mp (lt_of_not_ge hlt)).le

lemma Window.main_disjoint {s : Stack M k K} {N r R : ℕ} {η : ℝ}
    (hw : s.Window N r R η) : Pairwise (fun i j => Disjoint (s.band i) (s.band j)) := by
  intro i j hij
  exact hw.auxBand_disjoint (i := (i,1)) (j := (j,1)) (fun h => hij (Prod.mk.inj h).1)

lemma rest_main (j : Band k K) :
    (Finset.univ.erase j).biUnion s.band ⊆
      (Finset.univ.erase (j,(1:Fin 3))).biUnion s.auxBand := by
  intro z hz
  obtain ⟨i,hi,hz⟩ := Finset.mem_biUnion.mp hz
  exact Finset.mem_biUnion.mpr ⟨(i,1), Finset.mem_erase.mpr
    ⟨fun he => (Finset.mem_erase.mp hi).1 (Prod.mk.inj he).1, Finset.mem_univ _⟩,hz⟩

/-- Potential failures on any of the stacks in the capacity proof.
The joint bound is charged only for the snapped witnesses, one per
offending band. The scale need not be a power of two. -/
theorem potential_estimate {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ)
    (hOrd : OrderedExpQuadMoment) : PotentialEstimate δ := by
  intro B hB
  obtain ⟨c₀,C,hc₀,hC,hsep⟩ := eventually_auxBand_logOdds h
  obtain ⟨c₁,t,L,hc₁,ht,hL,hmoment⟩ := one_band_diag_exp_bound h hOrd
  have hbudget : 0 ≤ 8 * (B + 2 + 1 + 2 * C + L + 1) := by linarith
  obtain ⟨A,P,hA,hP,hcost⟩ := choices_cost ht hbudget
  obtain ⟨c₂,H,hc₂,hH,henergy⟩ := nonoffending_energy h A P hA hP
  refine ⟨H,min c₀ (min c₁ c₂),hH,lt_min hc₀ (lt_min hc₁ hc₂),?_⟩
  filter_upwards [hsep,hmoment,henergy] with β hsepβ hmβ heβ
  intro hβ M k K r R η s hs hr _ hw
  have hin : ∀ j, s.band j ⊆ cube M := fun j => hw.auxBand_subset (j,1)
  have hsep0 := hr.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))
  have hsmall : ∀ j, (s.radius j : ℝ) ≤ min c₁ c₂ * (firstExcessScale β δ : ℝ) := by
    intro j
    have hrad : s.radius j ≤ r := by
      have hf := hw.fit j
      rw [Nat.add_mul] at hf
      omega
    exact (Nat.cast_le.mpr hrad).trans (hr.trans
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)))
  have hcount : Fintype.card (Band k K) = k * K := by simp [Band]
  have hn : 1 ≤ Fintype.card (Band k K) := hcount.symm ▸ Nat.mul_pos hw.k_pos hw.K_pos
  have htail := s.offending_tail s.choices s.tests (threshold A P) s.band
    (s₀ := t) (L := L) hin hw.main_disjoint hC.le
    (by
      rw [hs, max_eq_left hβ]
      exact fun j D hd => hsepβ hw hsep0 (j,1) D (hd.trans (s.rest_main j)))
    (by
      intro j w _ u v hnz
      obtain ⟨hu,hv⟩ := diagMat_support _ _ _ _ _ hnz
      exact ⟨(Finset.mem_inter.mp hu).1,(Finset.mem_inter.mp hv).1⟩)
    (by
      intro j w hw'
      obtain ⟨hb,hbv⟩ := s.side_bounds_of_mem j (s.radius_pos j hw.mark_pos) hw'
      exact hmβ s hs (s.radius j) _ w.2 _ (s.radius_pos j hw.mark_pos) hb hbv
        Finset.inter_subset_right (Finset.inter_subset_left.trans (hin j))
        ((hsmall j).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))))
    ht.le (zero_le_one.trans hL) hn hB (by
      intro j
      rw [neg_mul]
      exact hcost M k K s j (s.radius_pos j hw.mark_pos))
  rw [hcount] at htail
  refine (Finset.sum_le_sum ?_).trans htail
  intro C hC'
  have hsub : s.potFail H C ⊆ s.offending s.choices s.tests (threshold A P) C := by
    intro j hj
    by_contra hn'
    exact (not_lt_of_ge (heβ s hs j C (s.radius_pos j hw.mark_pos)
      ((hsmall j).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)))
      (hin j) (s.no_witness hC' h.critical.criticalA_pos j (s.radius_pos j hw.mark_pos) hn')))
      (Finset.mem_filter.mp hj).2
  split_ifs with hv ho
  · exact le_rfl
  · exact absurd (hv.trans (Nat.mul_le_mul_left 8 (Finset.card_le_card hsub))) ho
  · exact s.W_nonneg _
  · exact le_rfl

end Stack

end IsingOrderedGap.AppBB10
