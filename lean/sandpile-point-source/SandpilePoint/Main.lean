/-
The shape of the stochastic sandpile started from a point source, `d ≥ 2`, without a premise.
-/
import SandpilePoint.Root
import SandpilePoint.BoxFinitePiece
import SandpilePoint.CapBalancePiece
import SandpilePoint.CapPairPiece
import SandpilePoint.CoverPiece
import SandpilePoint.DKProbPiece
import SandpilePoint.EmptyPathPiece
import SandpilePoint.EntryIndepPiece
import SandpilePoint.FillFreshPiece
import SandpilePoint.FinitePiece
import SandpilePoint.GlobalBoundPiece
import SandpilePoint.GlobalNoisePiece
import SandpilePoint.HighWPiece
import SandpilePoint.KilledBoxPiece
import SandpilePoint.KilledCompactPiece
import SandpilePoint.KilledPiece
import SandpilePoint.MainBackPiece
import SandpilePoint.MainPiece
import SandpilePoint.ModelFactsPiece
import SandpilePoint.NoCrossPiece
import SandpilePoint.PeierlsPiece
import SandpilePoint.ReadAzumaPiece
import SandpilePoint.ReadBackPiece
import SandpilePoint.SmallBallPiece
import SandpilePoint.WovenLawPiece
import SandpilePoint.WovenMapPiece

open ArwHighDim ArwPoint

namespace SandpilePoint

/-- Every statement of `Pieces.lean` which the proof uses. -/
theorem sandpilePieces : SandpilePieces where
  wovenMap := WovenMapPiece_holds
  wovenLaw := WovenLawPiece_holds
  fillFresh := FillFreshPiece_holds
  entryIndep := EntryIndepPiece_holds
  readAzuma := ReadAzumaPiece_holds
  modelFacts := ModelFactsPiece_holds
  high := HighWPiece_holds
  boxFinite := BoxFinitePiece_holds
  globalBound := GlobalBoundPiece_holds
  globalNoise := GlobalNoisePiece_holds
  killedBox := KilledBoxPiece_holds
  killedCompact := KilledCompactPiece_holds
  killed := KilledPiece_holds
  capBalance := CapBalancePiece_holds
  capPair := CapPairPiece_holds
  dkProb := DKProbPiece_holds
  cover := CoverPiece_holds
  peierls := PeierlsPiece_holds
  emptyPath := EmptyPathPiece_holds
  finite := FinitePiece_holds
  smallBall := SmallBallPiece_holds
  noCross := NoCrossPiece_holds
  main := MainPiece_holds
  readBack := ReadBackPiece_holds
  mainBack := MainBackPiece_holds

/-- Theorem `main` of the text for the stochastic sandpile. -/
theorem mainSandpile_holds : MainSandpile := mainSandpile_of_pieces sandpilePieces

/-- The statement for the sandpile in lean/arw-point-source. Its type keeps the premise
`CFTPositive`, which the proof does not use; `mainSandpile_holds` has no premise. -/
theorem mainSSM_holds : MainSSM := mainSSM_of_pieces sandpilePieces

end SandpilePoint
