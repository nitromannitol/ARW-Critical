import LongRangeAudit.Vocabulary.MainScaleStatements

/-!
The challenge has four statements, for every dimension and every sleep rate and for small exponents of
the step law. First, the survival threshold from a single active particle is less than one, and some
density below one has survival. Second, the critical density of the truncated-history branching
process has an expansion in powers of the exponent. Third, the threshold is close to that critical
density, has an expansion to second order and to every order, and the mean range below it is bounded.
Fourth, the behaviour at and near the threshold: survival, and the tails of the number of jumps and of
the range. Each `sorry` is intentional. The proofs are in `Solution.lean`.
-/

open ArwLongrange

namespace LongRangeAudit

/-- The threshold is less than one, and some density below one has survival. -/
theorem belowOne_arw :
    BelowOneStatement := by
  sorry

/-- The critical density of the branching process has an expansion in powers of the exponent. -/
theorem rCrit_expansion_arw :
    RCritExpansionStatement := by
  sorry

/-- The threshold: localization, expansions, and the bound for the mean range. -/
theorem main_arw :
    MainStatement := by
  sorry

/-- Survival and the tails at and near the threshold. -/
theorem scale_arw :
    ScaleStatement := by
  sorry

end LongRangeAudit
