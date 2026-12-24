import LongRangeAudit.Vocabulary.LongRangeStatements

/-!
The challenge: for every dimension and every sleep rate, if the exponent of the step law is small
enough, then the survival threshold from a single active particle is less than one, and some
density below one has survival. The `sorry` is intentional. The proof is in `Solution.lean`.
-/

open ArwLongrange

namespace LongRangeAudit

/-- The threshold is less than one, and some density below one has survival. -/
theorem belowOne_arw :
    BelowOneStatement := by
  sorry

end LongRangeAudit
