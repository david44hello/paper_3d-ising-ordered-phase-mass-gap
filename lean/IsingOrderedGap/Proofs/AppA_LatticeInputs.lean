-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Proofs.AppA_PredictionScale
public import IsingOrderedGap.Proofs.AppA_WickPairings

@[expose] public section

namespace IsingOrderedGap.AppAFull

/-- The inputs for Appendix A before comparing scales and summing the Wick bound.
The first five fields are as in AppAPriorPaperCitations. -/
structure LatticeInputs (Δ E δ : ℝ) : Prop where
  /-- LowTemp v4, local folding in an intact cube. -/
  lowtemp_fold_average : HuangFoldAverage
  /-- Huang (2.8). -/
  huang_eq_2_8_two_visit : HuangTwoVisit
  /-- Huang Theorem 4.6. -/
  huang_thm_4_6_pos_pred : HuangPositivePrediction
  /-- Huang (2.4) and (2.7). -/
  huang_eq_2_4_2_7_visits : HuangVisitMoments
  /-- Ordered v5 Lemma 5.2(iv). -/
  ordered_lem_5_2_iv_exp_quad : OrderedExpQuadMoment
  /-- Hot Lemma 3.1(3) at heated couplings by Part Eight Proposition 4.1, step 1. -/
  prediction : HeatedPrediction δ
  /-- Part Eight Proposition 4.1, step 4. -/
  smooth_covariance : SmoothCovariance δ
  /-- Four-spin pairing bound, Part Eight Proposition 4.1, step 1. -/
  wick : FourSpinBound

/-- The two homogeneous estimates used to transfer Lemma A.7 to a finite graph. -/
theorem LatticeInputs.toCitations {Δ E δ : ℝ} (a : LatticeInputs Δ E δ)
    (h : Stage1PublishedInputs Δ E δ) : AppAPriorPaperCitations Δ E δ where
  lowtemp_fold_average := a.lowtemp_fold_average
  huang_eq_2_8_two_visit := a.huang_eq_2_8_two_visit
  huang_thm_4_6_pos_pred := a.huang_thm_4_6_pos_pred
  huang_eq_2_4_2_7_visits := a.huang_eq_2_4_2_7_visits
  ordered_lem_5_2_iv_exp_quad := a.ordered_lem_5_2_iv_exp_quad
  hot_lem_3_1_3_heated_ope := heated_ope_of_prediction h a.prediction
  part8_prop_4_1_step4_cov := heated_cov_of_wick h a.smooth_covariance (heatedWick_of_four h a.wick)

end IsingOrderedGap.AppAFull
