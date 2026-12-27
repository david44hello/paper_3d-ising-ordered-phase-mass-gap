-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import IsingOrderedGap.Statements

/-! Comparison targets only. The proofs are in IsingOrderedGap.lean. -/

public section

namespace IsingOrderedGap

/-- Theorem 1.1 under the three input groups of OrderedLimitStatement, with the
vacuum and mass gap in the Osterwalder–Schrader space and time semigroup.
The relativistic identification is outside this comparison. -/
theorem ordered_limit : OrderedLimitStatement := by sorry

/-- Theorem 1.2 under the three input groups of PureLatticeStatement, with
the same field, mean and Osterwalder–Schrader conclusion. -/
theorem pure_lattice : PureLatticeStatement := by sorry

end IsingOrderedGap
