/-
`le:parity`, and the form of it that the avalanche uses. No hypothesis.
-/
import PairedD1.Parity.Assembly
import PairedD1.Avalanche.WalkCut
import PairedD1.Avalanche.WalkExit
import PairedD1.Avalanche.WalksLaw
import PairedD1.Parity.BranchingCut
import PairedD1.Parity.Bridge
import PairedD1.Parity.CrossDepartures
import PairedD1.Parity.CrossProduct
import PairedD1.Parity.CrossStep
import PairedD1.Parity.Extinction
import PairedD1.Parity.InverseMean
import PairedD1.Parity.IterateOne
import PairedD1.Parity.LogCostCut
import PairedD1.Parity.ParityLemma
import PairedD1.Parity.ParityLower
import PairedD1.Parity.ParityUpper
import PairedD1.Parity.RatLower
import PairedD1.Parity.RatMean
import PairedD1.Parity.RoundedPath
import PairedD1.Parity.TiltDom
import PairedD1.Parity.TiltMean

namespace ArwPaired

open Parity

theorem walkFresh_holds : WalkFresh := walkFresh_of WalkExit_holds WalksLaw_holds

theorem parityDomination_closed : ParityDomination :=
  parity_of
    (Parity.walkBranching_of Parity.CrossStep_holds Parity.CrossProduct_holds
      Parity.CrossDepartures_holds)
    ParityUpper_holds IterateOne_holds ExtinctionPiece_holds RoundedPath_holds TiltMean_holds
    InverseMeanPiece_holds
    (LogCostPiece_of_cuts RatLower_holds Parity.TiltDomPiece_holds RatMeanPiece_holds)
    ParityLowerPiece_holds ParityLemmaPiece_holds

theorem parityComparison_closed : ParityComparison :=
  parityComparison_of BridgePiece_holds walkFresh_holds parityDomination_closed

end ArwPaired

#print axioms ArwPaired.parityDomination_closed
#print axioms ArwPaired.parityComparison_closed
