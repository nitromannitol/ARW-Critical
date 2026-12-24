/-
The gradient of the Green function and the direction noise, in every dimension `d ≥ 1`. The text gets
the decay in time by splitting the semigroup at half the time. For `d ≥ 2` Lean gets it from the
product form of the killed kernel. In dimension one Lean uses the energy identity of the killed Green
function instead.
-/
import SpreadLine.Forms
import ArwPoint.ArrowMax
import ArwPoint.PiecePhi
import ArwPoint.PieceDirLp
import ArwPoint.FreeLine
import ArwPoint.PieceKilledLine
import ArwPoint.LineSurvival
import ArwPoint.ProductGreen
import ArwPoint.PieceGradGreen
import ArwPoint.PieceDirBound
import ArwPoint.StepDirProb
import ArwPoint.PieceFluct

open ArwPoint

namespace SpreadLine

/-- **L3a.** The gradient of the Green function. -/
theorem gradGreenAll_holds : GradGreenAll :=
  PieceGradGreen_holds (PieceKilledLine_holds FreeLine_holds) LineSurvival_holds ProductGreen_holds

/-- **L3b.** The two bounds on the directions (the text of `DirPiece`). -/
theorem dirPiece_holds : GradGreenAll → DirLpProbAll ∧ DirLpBoundAll :=
  fun h => ⟨PieceDirLp_holds (PiecePhi_holds ArrowMax_holds), PieceDirBound_holds h⟩

/-- **L3c.** The two bounds on sums over the steps (the text of `StepPiece`). -/
theorem stepPiece_holds : StepDirProbAll ∧ FluctDirProbAll :=
  ⟨StepDirProb_holds, PieceFluct_holds ArrowMax_holds⟩

end SpreadLine
