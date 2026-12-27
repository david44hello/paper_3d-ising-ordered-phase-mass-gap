-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppB_B10Histories
public import IsingOrderedGap.Proofs.AppB_B10PotentialTail
public import IsingOrderedGap.Proofs.AppB_B10ClockInput

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators Classical

namespace IsingOrderedGap.AppBB10

/-! From one-band estimates to the capacity implication used in Lemma B.4.
The prior estimates are stated separately from that implication. As in
Section 2.1, δ is fixed sufficiently small for the cited results, in
particular so δ/8 is within the tolerance of Ordered. Positivity of δ
alone does not assert that these earlier results hold. -/

open IsingOrderedGap.AppBFull

namespace Stack
theorem bulk_of_scale {r n N : ℕ} {c : ℝ}
    (hr : (r : ℝ) ≤ min c (1 / 1000) * (n : ℝ)) (hn : n ≤ N) : 1000 * r ≤ N := by
  have h := hr.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _))
  refine le_trans ?_ hn
  exact_mod_cast (show 1000 * (r : ℝ) ≤ (n : ℝ) by linarith)

end Stack
end IsingOrderedGap.AppBB10

namespace IsingOrderedGap.AppBFull

open AppBB10

/-- Inputs to Appendix B from prior papers. The two excursion forms
use ordinary vertices and the zero-extended component law respectively.
The transfer from local estimates to the simultaneous cube event is proved
below. -/
structure AppB2PriorInputs (δ : ℝ) : Prop where
  /-- **`Huang` Lemma 14.1 / eq. `(9.2)` (v3 source l. 1111):** finite-box covariance bound in terms
  of the single-current component weight and the Bhattacharyya overlap of `+`/`-` boundary marginals
  on `D`. The component-dependent Cauchy–Schwarz + spin-flip step (`paper.tex:1114–1115`) is
  discharged locally in `AppB_HuangCS.bhattacharyya_le_plusBoxExpect_exp`. -/
  huang_14_1_9_2_bhattacharyya : ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
    ∀ (x : Site) (M_box : ℕ) (h0 : (0 : Site) ∈ cube M_box) (hx : x ∈ cube M_box),
      plusBoxCov β (cube M_box) 0 x ≤
        ∑ D ∈ (cube M_box).powerset,
          singleCurrentCompWeight β M_box h0 hx D *
            ∑ s : D → Bool,
              √(boxMarginalPlus β (cube M_box) D s * boxMarginalMinus β (cube M_box) D s)
  /-- Ordered, equation (2.4) and Theorem A.1(3) on the full reference box. -/
  ordered_viewer_bounds : Stack.PublishedViewerBounds δ
  /-- LowTemp, proof of Lemma 3.20, first paragraph, conditional on the
  single-current component. -/
  lowtemp_restoration : Stack.Restoration
  /-- Ordered, equation (2.4) on the active graph after deleting vertices. -/
  ordered_excursion : Stack.PublishedExcursion δ
  /-- Ordered, equation (A.5), one pair of tests and one band. -/
  ordered_clock : Stack.OrderedClockInput δ

/-- Prove the cube-visit implication, preserving the order of choices.
The band-loss threshold precedes d. The clocks and capacity threshold
precede the choice of the number of bands and the lattice spacing. -/
theorem capacityInputs_of_band_estimates {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ)
    (hOrd : AppAFull.OrderedExpQuadMoment) (hb : AppB2PriorInputs δ) : CapacityInputs δ := by
  refine ⟨hb.huang_14_1_9_2_bhattacharyya, ?_⟩
  intro _ ν _ hν B hB
  obtain ⟨ζ,hζ,hclock⟩ := hb.ordered_clock
  have hstep : Stack.OneStep δ ζ := Stack.single_band_clock h hclock
  have hhist := Stack.clock_estimate h hOrd hb.ordered_excursion hζ hstep
  have hpot := Stack.potential_estimate h hOrd
  obtain ⟨m,hm,h1⟩ := Stack.select_parameters h hb.ordered_viewer_bounds
    hb.lowtemp_restoration hpot hhist ν hν B hB
  refine ⟨B + 5, m, 1, by linarith, hm, le_rfl, ?_⟩
  intro d hd
  obtain ⟨η,hη,hη1,h2⟩ := h1 d hd
  obtain ⟨a,ha,hunit⟩ := clock_units h η hη hη1
  obtain ⟨R,ε,H,c,hR,hε,hH,hc,hev⟩ := h2 a ha
  refine ⟨R,ε,η,min c (1/1000),hR,hε,hη,lt_min hc (by norm_num),?_⟩
  filter_upwards [hev,eventually_firstExcessScale_le_ord h,self_mem_nhdsWithin] with β hbβ hN hβ
  have hβ0 : 0 ≤ β := criticalCoupling_nonneg.trans (show criticalCoupling < β from hβ).le
  refine ⟨hβ0,?_⟩
  intro N M r K κ hr hrN hK hκ hκR _ ρ hρ htime k y x h0 hx hk hsep haway hin hadm
    F ι v emb hp low
  let s : Stack M k K := ⟨β,ρ,y,x,h0,hx⟩
  have htime' : ∀ j, 2 ≤ η * (s.radius j : ℝ) := fun j =>
    htime.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (s.radius_min j)) hη.le)
  have hw : s.Window (ordFirstExcessScale β (δ / 8)) r R η :=
    ⟨hk,hK,hρ,hr,Stack.bulk_of_scale hrN hN,hsep,haway,hin,hadm,
      s.fit_of_floor r R κ hκ hκR rfl,htime'⟩
  have hrc := hrN.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))
  obtain ⟨hh,hpot',hview⟩ := hbβ hβ0 M k K r s rfl hrc hw
  have ht : ∀ j, 0 < Stack.clockUnit η (s.radius j) ∧
      a * s.U j ≤ Stack.clockUnit η (s.radius j) :=
    fun j => (hunit (s.radius j) (s.radius_pos j hρ) (htime' j)).2.2
  have hsum := s.cap_bound ν m d B a ε H R (Stack.clockUnit η) hB hd hk hK hρ ha hε hH
    h.critical.criticalA_pos ht hh hview hpot' hp
  refine le_trans (le_of_eq (Finset.sum_congr ?_ (fun _ _ => rfl))) hsum
  ext D
  simp only [Finset.mem_filter]
  rfl

end IsingOrderedGap.AppBFull
