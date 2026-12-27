-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Statements
public import IsingOrderedGap.Paper.Conditional

@[expose] public section

namespace IsingOrderedGap

/-- Theorem 1.1, given the explicit inputs listed in OrderedLimitStatement. -/
theorem ordered_limit : OrderedLimitStatement := by
  intro Δ E δ h hA hB
  exact theorem_1_1_ordered_scaling_limit_conditional h.toStage1 (hA.toCitations h.toStage1) hB

/-- Theorem 1.2, given the explicit inputs listed in PureLatticeStatement. -/
theorem pure_lattice : PureLatticeStatement := by
  intro Δ E δ h hA hB
  exact theorem_1_2_pure_phase_lattice_conditional h.toStage1 (hA.toCitations h.toStage1) hB

end IsingOrderedGap
