import D4.Main
import D4.Stage3.All3
import D4Audit.Bridge

/-!
# The three theorems, from the library

The statements are those of `D4Audit/Challenge.lean`, over the same vocabulary.  The proofs
are the theorems `D4.main_theorem`, `D4.further_conclusions` and `D4.thirdStage_proved` of the
library and the three equivalences of `D4Audit/Bridge.lean`.
-/

namespace D4Audit

/-- The main theorem. -/
theorem main_theorem :
    MainTheorem := by
  exact Bridge.mainTheorem_iff.2 _root_.D4.main_theorem

/-- The further conclusions. -/
theorem further_conclusions :
    FurtherConclusions := by
  exact Bridge.furtherConclusions_iff.2 _root_.D4.further_conclusions

/-- The remaining conclusions. -/
theorem remaining_conclusions :
    ThirdStage := by
  exact Bridge.thirdStage_iff.2 _root_.D4.thirdStage_proved

end D4Audit
