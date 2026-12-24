import D4.Main
import D4Audit.Bridge

/-!
# The main theorem, from the library

The statement is that of `D4Audit/Challenge.lean`, over the same vocabulary.  The proof is
the theorem `D4.main_theorem` of the library and the equivalence of
`D4Audit/Bridge.lean`.
-/

namespace D4Audit

/-- The main theorem. -/
theorem main_theorem :
    MainTheorem := by
  exact Bridge.mainTheorem_iff.2 _root_.D4.main_theorem

end D4Audit
