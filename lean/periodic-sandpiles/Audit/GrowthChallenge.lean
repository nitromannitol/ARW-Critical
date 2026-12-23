import Audit.Vocabulary.Growth

/-!
# Growth matrices on the square lattice (Mathlib-only statements)

This file imports only Mathlib through `Vocabulary/Growth.lean`. The three proofs are the intentional `sorry`s of the
challenge; `GrowthSolution.lean` proves the same theorems from the library, and the comparator checks that the
statements and the definitions they depend on are identical. Permitted axioms: `propext`, `Classical.choice`,
`Quot.sound`.
-/

set_option autoImplicit false

namespace Audit

open Audit.Growth

theorem family : Family := by
  sorry

theorem allUnitBoundary : AllUnitBoundary := by
  sorry

theorem squareExample : Example := by
  sorry

end Audit
