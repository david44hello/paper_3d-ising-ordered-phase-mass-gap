-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Defs.Core
public import IsingOrderedGap.Proofs.LowTempInfrared
public import IsingOrderedGap.Proofs.AppA_LatticeInputs
public import IsingOrderedGap.Proofs.AppB_B10Estimates

@[expose] public section

open MeasureTheory

namespace IsingOrderedGap

/-- Theorem 1.1 of version 3, with the gap in the Osterwalder–Schrader
Hilbert space and the three specified groups of hypotheses. -/
def OrderedLimitStatement : Prop :=
  ∀ {Δ E δ : ℝ}, Stage1InfraredInputs Δ E δ →
    AppAFull.LatticeInputs Δ E δ → AppBFull.AppB2PriorInputs δ →
    ∃ (X : ProbabilityMeasure TemperedField) (M : ℝ), IsOrderedScalingLimit X M

/-- Theorem 1.2 of version 3, on the same limit and the same mean.
The three input groups are those of the preceding statement. -/
def PureLatticeStatement : Prop :=
  ∀ {Δ E δ : ℝ}, Stage1InfraredInputs Δ E δ →
    AppAFull.LatticeInputs Δ E δ → AppBFull.AppB2PriorInputs δ →
    ∃ (X : ProbabilityMeasure TemperedField) (M : ℝ),
      IsOrderedScalingLimit X M ∧ PurePhaseLatticeBounds Δ E M

end IsingOrderedGap
