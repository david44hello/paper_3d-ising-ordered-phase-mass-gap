-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Earlier material and modification notices are listed in NOTICE.
module

public import IsingOrderedGap.Proofs.RandomCurrentMeet
public import IsingOrderedGap.Proofs.AppB_Full
public import IsingOrderedGap.Proofs.AppB_B3Collapsed

/-!
# Appendix B.1 + B.2 Bridge: Proposition B.6 (`cap:gap`) Discharging Lemma B.1

Discharges `AppBFull.LemB1MeetSeveral` using our proved unconditional theorem
`RandomCurrentMeet.lemma_B_1_meet_several`, yielding **Proposition B.6 (`cap:gap`)** directly
from `Stage1PublishedInputs` and `AppBFull.CapacityInputs`.
-/

@[expose] public section

open Filter Topology

namespace IsingOrderedGap.AppBPropB6Bridge

/-- Discharges `AppBFull.LemB1MeetSeveral` directly from `RandomCurrentMeet.lemma_B_1_meet_several`. -/
theorem lem_B_1_discharged : AppBFull.LemB1MeetSeveral := by
  intro V E _ _ _ _ G k U L B hU hL hLbdry hB v₀ vx hv₀ hvx
  exact RandomCurrentMeet.lemma_B_1_meet_several G U L B hU hL hLbdry hB v₀ vx hv₀ hvx

/-- **Proposition B.6 (`cap:gap`, public v3)** with Lemma B.1 and Lemma B.3 collapsed-boundary
estimates completely discharged. -/
theorem prop_B_6_cap_gap_discharged {Δ E δ : ℝ}
    (h : Stage1PublishedInputs Δ E δ)
    (hPosPred : AppAFull.HuangPositivePrediction)
    (hVisit : AppAFull.HuangVisitMoments)
    (hB2 : AppBFull.CapacityInputs δ) :
    ∃ c₁ C₀ c₂ C_gap c_gap : ℝ, ∃ r₀ : ℕ,
      0 < c₁ ∧ 0 < C₀ ∧ 0 < c₂ ∧ 0 < C_gap ∧ 0 < c_gap ∧ 1 ≤ r₀ ∧
      ∀ᶠ (β : ℝ) in 𝓝[>] criticalCoupling,
        ∀ (r : ℕ), r₀ ≤ r → (r : ℝ) ≤ c₁ * (firstExcessScale β δ : ℝ) →
        ∀ (H u c₅ C' : ℝ), 1 ≤ H → 0 ≤ u → 0 < c₅ → c₅ ≤ 1 → 1 ≤ C' →
          TiltGapAssembly.HasSparseTiltDecay β r H C₀ c₂ u c₅ C' →
          ∀ x : Site,
            0 ≤ truncPair β 0 x ∧
            truncPair β 0 x ≤
              C_gap * C' * Real.exp (-(c_gap * c₅ / H * ((supNorm x : ℝ) / (r : ℝ)))) :=
  AppBFull.prop_B_6_cap_gap h lem_B_1_discharged
    (AppBB3Collapsed.ordered_A3_therm_56_collapsed_of_huang h hPosPred hVisit) hB2

end IsingOrderedGap.AppBPropB6Bridge
