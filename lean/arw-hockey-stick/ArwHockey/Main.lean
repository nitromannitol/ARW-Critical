import ArwHockey.WordLaw
import ArwHockey.StepSupport
import ArwHockey.MeanSteps
import ArwHockey.ChainProb
import ArwHockey.OneSite
import ArwHockey.Mixture
import ArwHockey.Below
import ArwHockey.Deficit
import ArwHockey.Mean
import ArwHockey.Prob
import ArwHockey.Path
import ArwHockey.PoissonForm

/-!
The hockey stick for activated random walk on wired boxes: all statements.
-/

namespace ArwHockey

theorem hockey_stick :
    ChainProb ∧ OneSiteBound ∧ HockeyMean ∧ HockeyProb ∧ HockeyPath ∧ HockeyPoisson :=
  hockey_of_pieces wordLaw stepSupport meanStepsPiece chainProbPiece oneSiteBound mixturePiece
    belowDensity deficitPiece meanPiece probPiece pathPiece poissonPiece

#print axioms hockey_stick

end ArwHockey
