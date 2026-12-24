/-
The rows of `Root` which follow from a cut by its theorem `of_cut`, each with the proved parts put
in. The two interpolation rows are in `InterpPieces`.
-/
import HighDimSeeded.Lower.Proofs.CouplingPiece
import HighDimSeeded.Lower.Proofs.DomShell
import HighDimSeeded.Lower.Proofs.DomSum
import HighDimSeeded.Lower.Proofs.ExploCount
import HighDimSeeded.Lower.Proofs.ExploDeliver
import HighDimSeeded.Lower.Proofs.ExploDist
import HighDimSeeded.Lower.Proofs.ExploDonePiece
import HighDimSeeded.Lower.Proofs.ExploGhost
import HighDimSeeded.Lower.Proofs.ExploUsed
import HighDimSeeded.Lower.Proofs.ExploVisitPiece
import HighDimSeeded.Lower.Proofs.Finite
import HighDimSeeded.Lower.Proofs.First
import HighDimSeeded.Lower.Proofs.FixedFresh
import HighDimSeeded.Lower.Proofs.FullRat
import HighDimSeeded.Lower.Proofs.Ident
import HighDimSeeded.Lower.Proofs.Free
import HighDimSeeded.Lower.Proofs.Graft
import HighDimSeeded.Lower.Proofs.Late
import HighDimSeeded.Lower.Proofs.Mark
import HighDimSeeded.Lower.Proofs.NearThreshold
import HighDimSeeded.Lower.Proofs.NearTransfer
import HighDimSeeded.Lower.Proofs.PatAdj
import HighDimSeeded.Lower.Proofs.PatAgg
import HighDimSeeded.Lower.Proofs.PropChild
import HighDimSeeded.Lower.Proofs.PropMeas
import HighDimSeeded.Lower.Proofs.PropSample
import HighDimSeeded.Lower.Proofs.PropSeen
import HighDimSeeded.Lower.Proofs.PropTri
import HighDimSeeded.Lower.Proofs.PropUnread
import HighDimSeeded.Lower.Proofs.R1Trunc
import HighDimSeeded.Lower.Proofs.R2Trunc
import HighDimSeeded.Lower.Proofs.RedirectDet
import HighDimSeeded.Lower.Proofs.RunLocal
import HighDimSeeded.Lower.Proofs.RunMeas
import HighDimSeeded.Lower.Proofs.TorusSame
import HighDimSeeded.Lower.Proofs.TorusSum
import HighDimSeeded.Lower.Proofs.VisMono
import HighDimSeeded.Lower.Proofs.Weight
import HighDimSeeded.Lower.Proofs.AdjAlg
import HighDimSeeded.Lower.Proofs.AdjFirst
import HighDimSeeded.Lower.Proofs.AdjSecond
import HighDimSeeded.Lower.Proofs.Base
import HighDimSeeded.Lower.Proofs.Coef
import HighDimSeeded.Lower.Proofs.Count
import HighDimSeeded.Lower.Proofs.DomPair
import HighDimSeeded.Lower.Proofs.HeldRead
import HighDimSeeded.Lower.Proofs.Hist
import HighDimSeeded.Lower.Proofs.KBound
import HighDimSeeded.Lower.Proofs.LowSteps
import HighDimSeeded.Lower.Proofs.PathDet
import HighDimSeeded.Lower.Proofs.PathProb
import HighDimSeeded.Lower.Proofs.PathTransfer
import HighDimSeeded.Lower.Proofs.PatFin
import HighDimSeeded.Lower.Proofs.SecondBound
import HighDimSeeded.Lower.Proofs.SymInv
import HighDimSeeded.Lower.Proofs.Transport
import HighDimSeeded.Lower.Proofs.Shift
import HighDimSeeded.Lower.Proofs.TorusTail
import HighDimSeeded.Lower.Proofs.TreeRead
import HighDimSeeded.Lower.Proofs.TreeSand
import HighDimSeeded.Lower.Proofs.WalkFar
import HighDimSeeded.Lower.Cuts.AdjPath
import HighDimSeeded.Lower.Cuts.Calib
import HighDimSeeded.Lower.Cuts.Expand
import HighDimSeeded.Lower.Cuts.Explo
import HighDimSeeded.Lower.Cuts.Kern
import HighDimSeeded.Lower.Cuts.Limit
import HighDimSeeded.Lower.Cuts.Near
import HighDimSeeded.Lower.Cuts.Poly
import HighDimSeeded.Lower.Cuts.Pat
import HighDimSeeded.Lower.Cuts.Propag
import HighDimSeeded.Lower.Cuts.Redirect
import HighDimSeeded.Lower.Cuts.RedirectTree
import HighDimSeeded.Lower.Cuts.Rules
import HighDimSeeded.Lower.Cuts.TreeStep
import HighDimSeeded.Proofs.LeastW
import HighDimSeeded.Proofs.MeasTree
import HighDimSeeded.Proofs.MeasW
import HighDimSeeded.Proofs.StabExists

set_option autoImplicit false

namespace ArwHighDim.Seeded.Lower.LowerCut

theorem RedirectTreePiece_holds : RedirectTreePiece :=
  redirectTreePiece_of_cut MarkStmt_holds RedirectDetStmt_holds WeightStmt_holds FiniteStmt_holds

theorem RedirectPiece_holds : RedirectPiece :=
  redirectPiece_of_three RunMeasStmt_holds RunLocalStmt_holds FixedFreshStmt_holds

theorem RulesPiece_holds : RulesPiece :=
  rulesPiece_of_cut FreeStmt_holds LateStmt_holds R1TruncStmt_holds R2TruncStmt_holds

theorem HeldReadStmt_holds : HeldReadStmt :=
  heldReadStmt_of ShiftStmt_holds FixedFreshStmt_holds RunLocalStmt_holds

theorem TreeReadStmt_holds : TreeReadStmt :=
  treeReadStmt_of ShiftStmt_holds FixedFreshStmt_holds RunLocalStmt_holds

theorem TreeStepStmt_holds : TreeStepStmt :=
  treeStepStmt_of_cut HeldReadStmt_holds FreeStmt_holds CouplingPiece_holds KBoundStmt_holds
    GraftStmt_holds

theorem PathStmt_holds : PathStmt :=
  pathStmt_of_cut HeldReadStmt_holds TreeReadStmt_holds AdjAlgStmt_holds SecondBoundPiece_holds
    PathDetStmt_holds PathProbStmt_holds PathTransferStmt_holds

theorem AdjStmt_holds : AdjStmt :=
  adjStmt_of_cut HeldReadStmt_holds TreeReadStmt_holds AdjAlgStmt_holds AdjFirstPiece_holds
    AdjSecondPiece_holds SecondBoundPiece_holds

theorem CalibPiece_holds : CalibPiece :=
  calibPiece_of_cut TreeSandStmt_holds FullRatStmt_holds IdentStmt_holds

theorem KernPiece_holds : KernPiece :=
  kernPiece_of_cut LowStepsStmt_holds DomPairStmt_holds WalkFar_holds FreeStmt_holds

theorem ExpandPiece_holds : ExpandPiece :=
  expandPiece_of_cut FirstStmt_holds DomShellStmt_holds DomSumStmt_holds VisMonoStmt_holds
    FreeStmt_holds

theorem PropagPiece_holds : PropagPiece := fun explo exploMeas =>
  propagStmt_of_cut explo exploMeas PropSeenStmt_holds PropChildStmt_holds PropUnreadStmt_holds
    PropMeasStmt_holds PropSampleStmt_holds PropTriStmt_holds

theorem ExploStmt_holds : ExploStmt :=
  exploStmt_of_cut LeastWStmt_holds StabExistsStmt_holds ExploDeliverStmt_holds
    ExploGhostPiece_holds ExploUsedStmt_holds ExploDistStmt_holds ExploCountPiece_holds
    ExploDonePiece_holds ExploVisitPiece_holds

theorem NearPiece_holds : NearPiece :=
  nearPiece_of_cut NearTransferPiece_holds NearThresholdPiece_holds

theorem PatPiece_holds : PatPiece :=
  patPiece_of_cut PatAdjStmt_holds PatAggStmt_holds

theorem LimitPiece_holds : LimitPiece :=
  limitPiece_of_cut LeastWStmt_holds MeasWStmt_holds StabExistsStmt_holds MeasTreeStmt_holds
    TorusSame_holds TorusTailStmt_holds TorusSumStmt_holds

theorem HistStmt_holds : HistStmt :=
  HistPiece_holds CoefStmt_holds

theorem PolyStmt_holds : PolyStmt :=
  polyStmt_of_pieces HeldReadStmt_holds CoefPiece_holds HistPiece_holds TransportStmt_holds
    CountStmt_holds Base.BasePiece_holds (SymInvStmt_of HistStmt_holds TransportStmt_holds)

theorem PatFinStmt_holds : PatFinStmt :=
  PatFinStmt_of HistStmt_holds

end ArwHighDim.Seeded.Lower.LowerCut

#print axioms ArwHighDim.Seeded.Lower.LowerCut.RedirectTreePiece_holds
#print axioms ArwHighDim.Seeded.Lower.LowerCut.RedirectPiece_holds
#print axioms ArwHighDim.Seeded.Lower.LowerCut.RulesPiece_holds
#print axioms ArwHighDim.Seeded.Lower.LowerCut.HeldReadStmt_holds
#print axioms ArwHighDim.Seeded.Lower.LowerCut.TreeReadStmt_holds
#print axioms ArwHighDim.Seeded.Lower.LowerCut.TreeStepStmt_holds
#print axioms ArwHighDim.Seeded.Lower.LowerCut.PathStmt_holds
#print axioms ArwHighDim.Seeded.Lower.LowerCut.KernPiece_holds
#print axioms ArwHighDim.Seeded.Lower.LowerCut.AdjStmt_holds
#print axioms ArwHighDim.Seeded.Lower.LowerCut.CalibPiece_holds
#print axioms ArwHighDim.Seeded.Lower.LowerCut.ExpandPiece_holds
#print axioms ArwHighDim.Seeded.Lower.LowerCut.PropagPiece_holds
#print axioms ArwHighDim.Seeded.Lower.LowerCut.ExploStmt_holds
#print axioms ArwHighDim.Seeded.Lower.LowerCut.NearPiece_holds
#print axioms ArwHighDim.Seeded.Lower.LowerCut.PatPiece_holds
#print axioms ArwHighDim.Seeded.Lower.LowerCut.LimitPiece_holds
#print axioms ArwHighDim.Seeded.Lower.LowerCut.HistStmt_holds
#print axioms ArwHighDim.Seeded.Lower.LowerCut.PolyStmt_holds
#print axioms ArwHighDim.Seeded.Lower.LowerCut.PatFinStmt_holds
