/-
Spread for activated random walk and for the stochastic sandpile, and the localization theorem, in
every dimension `d ≥ 1`, with no hypothesis.

The pieces are proved in the other files of this folder and of `Localization`; here they are put into
`LinePieces` and into the three theorems of `SpreadLine/Root.lean`.
-/
import SpreadLine.Root
import SpreadLine.LineInputs
import SpreadLine.LocalDensity
import SpreadLine.LimitDensity
import SpreadLine.GreenGradient
import SpreadLine.WalkCounts
import SpreadLine.HighSandpile
import SpreadLine.LimitEquation
import SpreadLine.Growth
import SpreadLine.Empty
import SpreadLine.EmptyWoven
import SpreadLine.CriticalDensity
import SpreadLine.SandpileTail
import SandpileSpread.Main
import Localization.LineMain

namespace SpreadLine

/-- Every piece of the line. -/
theorem linePieces : LinePieces where
  localDensity := LocalDensity_holds
  etaRho := etaRhoAll_holds
  gradGreen := gradGreenAll_holds
  dir := dirPiece_holds
  step := stepPiece_holds
  walkConc := walkConcAll_holds
  parity := parityPiece_holds
  highWalk := highWalk_holds
  highSandpile := HighSandpile_holds
  base := BasePiece_holds
  ssmTuple := SsmTupleAll_holds
  poissonPot := PoissonPotAll_holds
  compact := CompactPiece_holds
  pde := PdePiece_holds
  cond := CondPiece_holds
  grow := GrowPiece_holds
  emptyWalk := EmptyWalk_holds
  emptyWoven := EmptyWoven_holds
  rhoEq := rhoEqARWAll_holds
  ballTransfer := ballTransferAll_holds
  boxTail := boxTailAll_holds
  tailZd := tailZdAll_holds
  moments := momentsAll_holds
  confinement := confinementAssemblyAll_holds
  boxTailS := boxTailSAll_holds
  localization := ArwLocalization.localizationPiece_holds

/-- Theorem `t:main` of `spread.tex` for activated random walk, every `d ≥ 1`. -/
theorem spreadARWAll_holds : SpreadARWAll := spreadARWAll_of linePieces

/-- Theorem `t:main` of `spread.tex` for the stochastic sandpile, every `d ≥ 1`. -/
theorem spreadSandpileAll_holds : SpreadSandpileAll :=
  spreadSandpileAll_of linePieces SandpileSpread.spreadPieces identOne posOne

/-- Theorem `t:main` of `localization.tex` for activated random walk, every `d ≥ 1`. -/
theorem localizationAll_holds : LocalizationAll := localizationAll_of linePieces

end SpreadLine
