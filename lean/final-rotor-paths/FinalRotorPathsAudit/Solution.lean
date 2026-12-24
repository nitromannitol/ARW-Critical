import FinalRotorPaths

/-!
# The solution

The statement of `Challenge.lean`, where the definitions are those of the libraries; the proof is the library theorem.
-/

namespace FinalRotorPathsAudit

theorem cardinal : FinalRotors.finalRotorCardinal := by
  exact FinalRotors.finalRotorCardinal_holds

end FinalRotorPathsAudit
