-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Defs.Inputs

@[expose] public section

open Filter Topology MeasureTheory Set Finset
open scoped BigOperators Classical

namespace IsingOrderedGap.AppBB10

/-! Critical normalization and first excess in the units of Ordered. -/

noncomputable def ordA (r : ℕ) : ℝ :=
  (r : ℝ)⁻¹ ^ 3 * ∑ x ∈ cube r, criticalPair 0 x

noncomputable def ordU (r : ℕ) : ℝ := (r : ℝ) ^ 3 * ordA r

noncomputable def ordB (r : ℕ) : ℝ := (r : ℝ) ^ 3 * ordA r ^ 2

def ordExcessRadii (β δₒ : ℝ) : Set ℕ :=
  {r : ℕ | 1 ≤ r ∧ ∃ x : Site, supNorm x = r ∧
    δₒ * ordA r ≤ stateCorr β 2 ![0, x] - criticalPair 0 x}

noncomputable def ordFirstExcessScale (β δₒ : ℝ) : ℕ := sInf (ordExcessRadii β δₒ)

end IsingOrderedGap.AppBB10
