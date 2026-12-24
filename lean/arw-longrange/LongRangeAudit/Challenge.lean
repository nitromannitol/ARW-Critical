import LongRangeAudit.Vocabulary.RootExpansionStatements

/-!
The challenge has two statements, for every dimension and every sleep rate and for small exponents of
the step law. First, the survival threshold from a single active particle is less than one, and some
density below one has survival. Second, the critical density of the truncated-history branching
process has an expansion in powers of the exponent. Each `sorry` is intentional. The proofs are in
`Solution.lean`.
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

end LongRangeAudit
