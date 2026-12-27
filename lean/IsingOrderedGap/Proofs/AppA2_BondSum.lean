-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Earlier material and modification notices are listed in NOTICE.
module

public import IsingOrderedGap.Defs.Inputs
public import Mathlib.Analysis.Calculus.Monotone

@[expose] public section

open Filter Topology MeasureTheory Set

namespace IsingOrderedGap

/-- Apply Ordered (3.2) at differentiability points. Monotonicity gives
the required differentiability almost everywhere above criticality. -/
theorem OrderedUpstreamInputs.ordered_bondsum_deriv {δ : ℝ}
    (h : OrderedUpstreamInputs δ) : ∀ᶠ (t : ℝ) in 𝓝[>] (0 : ℝ),
    ∀ᵐ β ∂(volume.restrict (Icc (criticalCoupling + t) (criticalCoupling + 2 * t))),
      DifferentiableAt ℝ spontMag β ∧
      ∀ (e : Site × Fin 3) (S : Finset Site),
        (∑ a ∈ S, ProbabilityTheory.covariance (fun σ : Site → Bool => spin (σ a))
            (edgeSpin e) (plusState β : Measure (Site → Bool))) ≤
          deriv spontMag β := by
  filter_upwards [h.ordered_bondsum, self_mem_nhdsWithin] with t hsum ht
  rw [ae_restrict_iff' measurableSet_Icc] at hsum ⊢
  filter_upwards [hsum, h.mag_monotone.ae_differentiableWithinAt_of_mem]
    with β hb hd hβ
  have hlt : criticalCoupling < β := (lt_add_of_pos_right _ (show 0 < t from ht)).trans_le hβ.1
  have hd' := (hd hlt).differentiableAt (Ioi_mem_nhds hlt)
  exact ⟨hd', hb hβ hd'⟩

end IsingOrderedGap
