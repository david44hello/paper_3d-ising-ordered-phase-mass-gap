-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Earlier material and modification notices are listed in NOTICE.
module

public import IsingOrderedGap.Proofs.AppA_Full
public import IsingOrderedGap.Proofs.AppA_B6Separator
public import IsingOrderedGap.Proofs.AppA2_OrderPropA14

/-! # Joining inputs for the order and tilt arguments -/

@[expose] public section

namespace IsingOrderedGap

variable {Δ E δ : ℝ}

/-- The one-ghost joining bound with exterior marks, in the notation of Appendix A.2. -/
theorem theorem_A_1_join_one (h : Stage1PublishedInputs Δ E δ)
    (hA : AppAFull.AppAPriorPaperCitations Δ E δ) : ThmA1JoinOne δ :=
  AppAFull.thm_A_1_join_one h hA

/-- The two-ghost joining bound in the notation of Appendix A.2. -/
theorem theorem_A_2_join_two (h : Stage1PublishedInputs Δ E δ)
    (hA : AppAFull.AppAPriorPaperCitations Δ E δ) : ThmA2JoinTwo δ :=
  AppAFull.thm_A_2_join_two h hA

theorem cut_band_and_pin (h : Stage1PublishedInputs Δ E δ)
    (hA : AppAFull.AppAPriorPaperCitations Δ E δ) :
    AppA2OrderPropA14.ThermOrderedBandAndPin δ :=
  AppAFull.therm_ordered_band_and_pin_of_huang h hA.huang_thm_4_6_pos_pred hA.huang_eq_2_4_2_7_visits

/-- The boundary-cluster estimate in the range of the local ordered estimates. -/
theorem cut_cluster_separator (h : Stage1PublishedInputs Δ E δ)
    (hA : AppAFull.AppAPriorPaperCitations Δ E δ) :
    AppA2OrderPropA14.OrderedLem41ClusterSeparator δ :=
  AppAB6.ordered_lem_4_1_cluster_separator_of_huang h
    hA.huang_thm_4_6_pos_pred hA.huang_eq_2_4_2_7_visits

end IsingOrderedGap
