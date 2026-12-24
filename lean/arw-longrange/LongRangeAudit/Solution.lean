import LongRange.ShortClose
import LongRange.RootExpansion

/-!
The statements of `Challenge.lean`, proved from the library.
-/

open ArwLongrange

namespace LongRangeAudit

/-- The threshold is less than one, and some density below one has survival. -/
theorem belowOne_arw :
    BelowOneStatement := by
  exact ArwLongrange.Short.BelowOne_holds

/-- The critical density of the branching process has an expansion in powers of the exponent. -/
theorem rCrit_expansion_arw :
    RCritExpansionStatement := by
  exact ArwLongrange.rCrit_expansion

end LongRangeAudit
