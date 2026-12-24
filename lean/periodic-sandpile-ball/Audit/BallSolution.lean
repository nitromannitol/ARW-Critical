import PeriodicBall.Main

/-!
# The solution

The statements of `BallChallenge.lean`, where the definitions are those of the library; each proof is the library
theorem.
-/

namespace BallAudit

theorem mainTheorem : LaplacianGrowth.PeriodicBall.MainTheorem := by
  exact LaplacianGrowth.PeriodicBall.mainTheorem_holds

theorem cellBounds : LaplacianGrowth.PeriodicBall.CellBounds := by
  exact LaplacianGrowth.PeriodicBall.cellBounds_holds

end BallAudit
