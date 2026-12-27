-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppB_B10PathBounds
public import IsingOrderedGap.Proofs.AppB_B10Excursion
public import IsingOrderedGap.Proofs.AppB_B10Extra
public import IsingOrderedGap.Proofs.AppB_B10Realized
public import IsingOrderedGap.Proofs.AppB_B10Support

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators Classical

namespace IsingOrderedGap.AppBB10

open IsingOrderedGap.AppAFull

namespace Stack

/-- Ordered, equation (2.4) on vertex-deleted subgraphs of the free box.
The unit and the radius cutoff both come from that paper. -/
def PublishedExcursion (δ : ℝ) : Prop :=
  ∃ L : ℝ, 0 < L ∧ ∀ᶠ β in 𝓝[>] criticalCoupling, 0 ≤ β →
    ∀ {M k K : ℕ} (s : Stack M k K) [LinearOrder (cube M)], s.β = β →
      s.Excursion (ordFirstExcessScale β (δ / 8)) L

section
variable {M k K : ℕ} (s : Stack M k K) [LinearOrder (cube M)]
variable {N r R : ℕ} {η ν L : ℝ}

lemma expected_extra {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ)
    (hw : s.Window N r R η) (hν : 0 < ν) (hL : 0 < L) (he : s.Excursion N L)
    (A : Finset (Band k K)) (ht : ∀ j, 0 < clockUnit η (s.radius j)) (C : Finset Site) :
    Path.expect (Path.restore (s.forward η A) (C.subtype (· ∈ cube M))) Finset.univ
      (fun a => s.totalExtra ν A a C) ≤ (3 * extraCost ν L) * (Fintype.card (Band k K) : ℝ) := by
  let D := C.subtype (· ∈ cube M)
  let P := Path.restore (s.forward η A) D
  have hp : Path.Markov P := Path.restore_markov _ (s.forward_prob A ht) _
  refine s.aggregate_extra ν η A (extraCost_pos hν hL).le C ?_
  intro j _ t
  let i := (j,t)
  exact s.expected_increment h hν _ (hw.auxRadius_pos i) D (Path.weight P Finset.univ)
    (Path.weight_nonneg P hp _) (Path.weight_sum P hp _) (fun a => Finset.univ \ (a (atTest i) \ D))
    (L * 27) (by positivity) (fun x y hx _ => s.pair_loss_bound h hw hL.le he A ht D i x y hx)

/-- Construct a witness for every selection of bands. The original and
reversed histories are the actual finite transition paths. -/
theorem histories_of_step {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ)
    (hw : s.Window N r R η) {ζ μ D H m d : ℝ}
    (hν : 0 < ν) (hνζ : ν ≤ ζ) (hνμ : ν ≤ μ)
    (hL : 0 < L) (he : s.Excursion N L)
    (hH : 0 ≤ H) (hD : 0 ≤ D) (hd : 0 < d)
    (hm : 32 * (H + 16 * (3 * extraCost ν L)) ≤ m)
    (ht : ∀ j, 0 < clockUnit η (s.radius j))
    (hbase : (∑ C ∈ (cube M).powerset,
        if H * (Fintype.card (Band k K) : ℝ) < s.baseLoss ν C then s.W C else 0) ≤
        Real.exp (-((D + 4) * (Fintype.card (Band k K) : ℝ))))
    (hstep : s.StepEstimate ζ η m d D) :
    s.Histories μ m d D (s.cost (clockUnit η)) := by
  have hpos := extraCost_pos hν hL
  refine ⟨s.baseLoss ν, H, 3 * extraCost ν L, hH, by positivity, hm, hbase, ?_⟩
  intro A _
  have hs : s.StepEstimate ν η m d D := s.step_weaken hstep
    (fun j C => s.loss_anti_exp h hνζ _ (s.radius_pos j hw.mark_pos) C)
  refine ⟨(s.algo ν η A).trace, s.trace_bounds_of ν η A D m d _ hd hD ?_, ?_⟩
  · exact s.path_assumptions h ν η m d D _ A ht hs (s.increase h ν η A)
      (fun C _ => s.expected_extra h hw hν hL he A ht C)
  · exact s.terminal_realized h (fun z _ hu C => s.loss_anti_exp h hνμ z hu C) η A hw.mark_pos

end

/-- The local clock estimate uniformly in the number of centers and the
stack depth. The test for one fixed band is applied after each prefix
of the sweep. -/
def OneStep (δ ζ : ℝ) : Prop :=
  ∀ m D d : ℝ, 1 ≤ m → 0 < d →
    ∃ η c : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < c ∧
      ∀ᶠ β in 𝓝[>] criticalCoupling, 0 ≤ β →
        ∀ {M k K r R : ℕ} (s : Stack M k K) [LinearOrder (cube M)], s.β = β →
          (r : ℝ) ≤ c * (firstExcessScale β δ : ℝ) →
          3000 ≤ R → s.Window (ordFirstExcessScale β (δ/8)) r R η →
          s.StepEstimate ζ η m d D

theorem clock_estimate {Δ E δ ζ : ℝ} (h : Stage1PublishedInputs Δ E δ)
    (hOrd : OrderedExpQuadMoment) (hexc : PublishedExcursion δ)
    (hζ : 0 < ζ) (hone : OneStep δ ζ) : ClockEstimate δ := by
  intro μ hμ B hB
  let ν := min ζ μ
  have hν : 0 < ν := lt_min hζ hμ
  let D := B + 5
  have hD : 0 ≤ D := by unfold D; linarith
  obtain ⟨L,hL,hev⟩ := hexc
  obtain ⟨c₀,H,hc₀,hH,hbase⟩ := base_tail h hOrd hν D
  let m := max 1 (32 * (H + 16 * (3 * extraCost ν L)))
  refine ⟨m, le_max_left _ _, ?_⟩
  intro d hd
  obtain ⟨η,c₁,hη,hη1,hc₁,hstep⟩ := hone m D d (le_max_left _ _) hd
  obtain ⟨_,_,hunits⟩ := clock_units h η hη hη1
  refine ⟨η,min c₀ c₁,hη,hη1,lt_min hc₀ hc₁,?_⟩
  filter_upwards [hev,hbase,hstep] with β heβ hbβ hsβ
  intro hβ M k K r R s hs hr hR hw
  let _ : LinearOrder (cube M) :=
    LinearOrder.lift' (Fintype.equivFin (cube M)) (Fintype.equivFin (cube M)).injective
  have ht : ∀ j, 0 < clockUnit η (s.radius j) :=
    fun j => (hunits _ (s.radius_pos j hw.mark_pos) (hw.min_time j)).2.2.1
  have hr₀ := hr.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))
  have hr₁ := hr.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _))
  exact s.histories_of_step h hw hν (min_le_left _ _) (min_le_right _ _) hL
    (heβ hβ s hs) hH hD hd (le_max_right _ _) ht
    (hbβ hβ s hs hr₀ hR hw) (hsβ hβ s hs hr₁ hR hw)

end Stack

end IsingOrderedGap.AppBB10
