import LongRange.ShortClose

/-!
The statement of `Challenge.lean`, proved from the library.
-/

open ArwLongrange

namespace LongRangeAudit

/-- The threshold is less than one, and some density below one has survival. -/
theorem belowOne_arw :
    BelowOneStatement := by
  exact ArwLongrange.Short.BelowOne_holds

end LongRangeAudit
