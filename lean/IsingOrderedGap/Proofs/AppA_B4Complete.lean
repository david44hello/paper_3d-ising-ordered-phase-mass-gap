-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_B4Solution
public import IsingOrderedGap.Proofs.AppA_Comparison

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators Classical

namespace IsingOrderedGap.AppAB4

open IsingOrderedGap.AppBB10

open IsingOrderedGap.AppAFull

/-- The joining step of A.1 and A.2 derived from the preceding estimates.
The row normalization for exterior marks is exactly Lemma A.4. -/
theorem joining {Δ E δ : ℝ} (h : Stage1PublishedInputs Δ E δ)
    (hp : AppAPriorPaperCitations Δ E δ) : Joining δ :=
  joining_of_estimates h hp.huang_thm_4_6_pos_pred hp.huang_eq_2_4_2_7_visits
    hp.lowtemp_fold_average hp.huang_eq_2_8_two_visit (lem_A_4_two_currents h hp)

end IsingOrderedGap.AppAB4
