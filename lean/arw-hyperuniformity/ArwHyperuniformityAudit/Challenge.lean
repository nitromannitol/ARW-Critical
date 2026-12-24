import ArwHyperuniformityAudit.Vocabulary.Statements

/-!
# Number fluctuations of activated random walk (statements over Mathlib only)

The four statements are defined in `Vocabulary/Statements.lean`. `Vocabulary/` imports only Mathlib.
The proofs here are the intentional `sorry`s of the challenge; `Solution.lean` proves the same theorems
from the library, and the comparator checks that the statements and the definitions they depend on are
identical. Permitted axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open ArwLower

namespace ArwHyperuniformityAudit

theorem limitExists_arw :
    LimitExists := by
  sorry

theorem varianceLowerBound_arw :
    VarianceLowerBound := by
  sorry

theorem notHyperuniform_arw :
    NotHyperuniform := by
  sorry

theorem notLittleO_arw :
    NotLittleO := by
  sorry

end ArwHyperuniformityAudit
