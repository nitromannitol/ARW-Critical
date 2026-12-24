import LongRange.ShortClose
import LongRange.RootExpansion
import LongRange.StageBMain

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

/-- The threshold: localization, expansions, and the bound for the mean range. -/
theorem main_arw :
    MainStatement := by
  exact ArwLongrange.StageB.mainAndScale_holds.1

/-- Survival and the tails at and near the threshold. -/
theorem scale_arw :
    ScaleStatement := by
  exact ArwLongrange.StageB.mainAndScale_holds.2

end LongRangeAudit
