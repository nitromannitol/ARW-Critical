import HighDimSeeded.UpperRoot
import HighDimSeeded.Proofs.AdaptiveRead
import HighDimSeeded.Proofs.AnyOrder
import HighDimSeeded.Proofs.AxisRep
import HighDimSeeded.Proofs.Bfs
import HighDimSeeded.Proofs.Block
import HighDimSeeded.Proofs.BranchLaplace
import HighDimSeeded.Proofs.BranchSurvival
import HighDimSeeded.Proofs.CloseCount
import HighDimSeeded.Proofs.Compat
import HighDimSeeded.Proofs.Concat
import HighDimSeeded.Proofs.Conserv
import HighDimSeeded.Proofs.Continuity
import HighDimSeeded.Proofs.Count
import HighDimSeeded.Proofs.CoupleDet
import HighDimSeeded.Proofs.CoupleExit
import HighDimSeeded.Proofs.CritDies
import HighDimSeeded.Proofs.CrossFar
import HighDimSeeded.Proofs.CutCover
import HighDimSeeded.Proofs.CutProb
import HighDimSeeded.Proofs.D4Means
import HighDimSeeded.Proofs.D4Solve
import HighDimSeeded.Proofs.DescBound
import HighDimSeeded.Proofs.Drift
import HighDimSeeded.Proofs.Extinct
import HighDimSeeded.Proofs.Far
import HighDimSeeded.Proofs.FirstJoin
import HighDimSeeded.Proofs.Fresh
import HighDimSeeded.Proofs.FreshStep
import HighDimSeeded.Proofs.FromFrontier
import HighDimSeeded.Proofs.FullHistoryCouple
import HighDimSeeded.Proofs.FullHistoryPair
import HighDimSeeded.Proofs.GWFix
import HighDimSeeded.Proofs.GWMax
import HighDimSeeded.Proofs.GapLaw
import HighDimSeeded.Proofs.HitFar
import HighDimSeeded.Proofs.InitLaw
import HighDimSeeded.Proofs.JumpInf
import HighDimSeeded.Proofs.Kept
import HighDimSeeded.Proofs.LaterJoin
import HighDimSeeded.Proofs.LeastW
import HighDimSeeded.Proofs.LeftSolve
import HighDimSeeded.Proofs.LemmaP
import HighDimSeeded.Proofs.LongRet
import HighDimSeeded.Proofs.LossCap
import HighDimSeeded.Proofs.Machine
import HighDimSeeded.Proofs.MatrixSeries
import HighDimSeeded.Proofs.MeasR
import HighDimSeeded.Proofs.MeasRK
import HighDimSeeded.Proofs.MeasTree
import HighDimSeeded.Proofs.MeasW
import HighDimSeeded.Proofs.Moment
import HighDimSeeded.Proofs.NbJoin
import HighDimSeeded.Proofs.NbTreeMean
import HighDimSeeded.Proofs.Near
import HighDimSeeded.Proofs.NearEdge
import HighDimSeeded.Proofs.NearEnd
import HighDimSeeded.Proofs.NearHit
import HighDimSeeded.Proofs.NoExit
import HighDimSeeded.Proofs.NonTwo
import HighDimSeeded.Proofs.OClass
import HighDimSeeded.Proofs.OCollide
import HighDimSeeded.Proofs.OFree
import HighDimSeeded.Proofs.OLaw
import HighDimSeeded.Proofs.OLump
import HighDimSeeded.Proofs.ORead
import HighDimSeeded.Proofs.OdoStack
import HighDimSeeded.Proofs.OdoTree
import HighDimSeeded.Proofs.OneReturn
import HighDimSeeded.Proofs.OtherRet
import HighDimSeeded.Proofs.Perc
import HighDimSeeded.Proofs.PerronAsm
import HighDimSeeded.Proofs.PerronSolve
import HighDimSeeded.Proofs.PerronUnique
import HighDimSeeded.Proofs.PerronZero
import HighDimSeeded.Proofs.PointBound
import HighDimSeeded.Proofs.ProjectedAsm
import HighDimSeeded.Proofs.QuadId
import HighDimSeeded.Proofs.RationalNonneg
import HighDimSeeded.Proofs.RationalZero
import HighDimSeeded.Proofs.ReleaseDet
import HighDimSeeded.Proofs.ReleaseFin
import HighDimSeeded.Proofs.ReleaseLaw
import HighDimSeeded.Proofs.RetMeas
import HighDimSeeded.Proofs.ReturnLaw
import HighDimSeeded.Proofs.ReturnSeen
import HighDimSeeded.Proofs.ReturnVia
import HighDimSeeded.Proofs.RhRoot
import HighDimSeeded.Proofs.SameFar
import HighDimSeeded.Proofs.SameRet
import HighDimSeeded.Proofs.SecondMoment
import HighDimSeeded.Proofs.Select
import HighDimSeeded.Proofs.Square
import HighDimSeeded.Proofs.SquareLower
import HighDimSeeded.Proofs.SquareUpper
import HighDimSeeded.Proofs.StateRank
import HighDimSeeded.Proofs.StateTreeAsm
import HighDimSeeded.Proofs.Steer
import HighDimSeeded.Proofs.Subcrit
import HighDimSeeded.Proofs.SurvivalAsm
import HighDimSeeded.Proofs.SurviveExit
import HighDimSeeded.Proofs.TailJ
import HighDimSeeded.Proofs.TailR
import HighDimSeeded.Proofs.Thin
import HighDimSeeded.Proofs.ThreeMean
import HighDimSeeded.Proofs.TiltVar
import HighDimSeeded.Proofs.TreeChain
import HighDimSeeded.Proofs.TreeHit
import HighDimSeeded.Proofs.TreeRead
import HighDimSeeded.Proofs.TreeWalk
import HighDimSeeded.Proofs.TreeWeak
import HighDimSeeded.Proofs.Trial
import HighDimSeeded.Proofs.TwoRet
import HighDimSeeded.Proofs.Unvisited
import HighDimSeeded.Proofs.UpperBoundAsm
import HighDimSeeded.Proofs.VLaw
import HighDimSeeded.Proofs.VStep
import HighDimSeeded.Proofs.WalkFinite
import HighDimSeeded.Proofs.WalkMarkLaw
import HighDimSeeded.Proofs.WalkMatch
import HighDimSeeded.Proofs.WalkRange
import HighDimSeeded.Proofs.WalkReadingAsm
import HighDimSeeded.Proofs.WalkTree
import HighDimSeeded.Proofs.WidthStep

/-!
# The upper half, assembled

Every piece of the two roots is filled with its proof, so the statements hold without a premise.
-/

namespace ArwHighDim.Seeded

/-- All pieces of the tail and of the walk reading. -/
theorem tailOpen_holds : TailOpen where
  leastW := LeastWStmt_holds
  measW := MeasWStmt_holds
  adaptiveRead := AdaptiveReadStmt_holds
  gapLaw := GapLawStmt_holds
  walkMarkLaw := WalkMarkLawStmt_holds
  walkMatch := WalkMatchStmt_holds
  odoTree := OdoTreeStmt_holds
  odoStack := OdoStackStmt_holds
  walkRange := WalkRangeStmt_holds
  measRK := MeasRKStmt_holds
  measTree := MeasTreeStmt_holds
  walkReadingAsm := WalkReadingAsmStmt_holds
  walkTree := WalkTreeStmt_holds
  vstep := VStepStmt_holds
  vlaw := VLawStmt_holds
  initLaw := InitLawStmt_holds
  stateTreeAsm := StateTreeAsmStmt_holds
  treeChain := TreeChainPieceStmt_holds
  stateRank := StateRankStmt_holds
  perronZero := PerronZeroStmt_holds
  perronSolve := PerronSolveStmt_holds
  perronUnique := PerronUniqueStmt_holds
  perronAsm := PerronAsmStmt_holds
  rhRoot := RhRootStmt_holds
  pointBound := PointBoundStmt_holds
  coupleDet := CoupleDetStmt_holds
  cutCover := CutCoverStmt_holds
  cutProb := CutProbStmt_holds
  gwFix := GWFixStmt_holds
  gwMax := GWMaxStmt_holds
  leftSolve := LeftSolveStmt_holds
  critDies := CritDiesStmt_holds QuadIdStmt_holds
  quadId := QuadIdStmt_holds
  projectedAsm := ProjectedAsmStmt_holds
  branchLaplace := BranchLaplaceStmt_holds
  continuity := ContinuityStmt_holds
  tailJ := TailJStmt_holds
  tailR := TailRStmt_holds

/-- All pieces of the upper half. -/
theorem upperOpen_holds : UpperOpen where
  toTailOpen := tailOpen_holds
  anyOrder := AnyOrderStmt_holds
  subcrit := SubcritStmt_holds
  fullHistoryCouple := FullHistoryCoupleStmt_holds
  fullHistoryPair := FullHistoryPairStmt_holds
  rationalZero := RationalZeroStmt_holds
  rationalNonneg := RationalNonnegStmt_holds
  matrixSeries := MatrixSeriesStmt_holds
  conserv := ConservStmt_holds
  releaseFin := ReleaseFinStmt_holds
  releaseDet := ReleaseDetStmt_holds
  releaseLaw := ReleaseLawStmt_holds
  walkFinite := WalkFiniteStmt_holds
  fresh := FreshStmt_holds
  unvisited := UnvisitedStmt_holds
  axisRep := AxisRepStmt_holds
  treeWalk := TreeWalkStmt_holds
  treeWeak := TreeWeakStmt_holds
  returnSeen := ReturnSeenStmt_holds
  returnVia := ReturnViaStmt_holds
  returnLaw := ReturnLawStmt_holds
  treeHit := TreeHitStmt_holds
  nbTreeMean := NbTreeMeanStmt_holds
  nbJoin := NbJoinStmt_holds
  retMeas := RetMeasStmt_holds
  twoRet := TwoRetStmt_holds
  sameRet := SameRetStmt_holds
  squareUpper := SquareUpperStmt_holds
  squareLower := SquareLowerStmt_holds
  otherRet := OtherRetStmt_holds
  threeMean := ThreeMeanStmt_holds
  longRet := LongRetStmt_holds
  firstJoin := FirstJoinStmt_holds
  oneReturn := OneReturnStmt_holds
  nonTwo := NonTwoStmt_holds
  square := SquareStmt_holds
  laterJoin := LaterJoinStmt_holds
  d4Means := D4MeansStmt_holds
  d4Solve := D4SolveStmt_holds
  compat := CompatStmt_holds
  branchSurvival := BranchSurvivalStmt_holds
  drift := DriftStmt_holds
  measR := MeasRStmt_holds
  jumpInf := JumpInfStmt_holds
  count := CountStmt_holds
  widthStep := WidthStepStmt_holds
  extinct := ExtinctStmt_holds
  noExit := NoExitStmt_holds
  surviveExit := SurviveExitStmt_holds
  coupleExit := CoupleExitStmt_holds
  stopFar := FarStmt_holds
  stopNear := NearStmt_holds
  stopSelect := SelectStmt_holds
  bfs := BfsStmt_holds
  moment := MomentStmt_holds
  block := BlockStmt_holds
  steer := SteerStmt_holds
  oLump := OLumpStmt_holds
  oCollide := OCollideStmt_holds
  oFree := OFreeStmt_holds
  tiltVar := TiltVarStmt_holds
  oClass := OClassStmt_holds
  oRead := OReadStmt_holds
  oLaw := OLawStmt_holds
  lemmaP := LemmaPStmt_holds
  secondMoment := SecondMomentStmt_holds
  lossCap := LossCapStmt_holds
  freshStep := FreshStepStmt_holds
  descBound := DescBoundStmt_holds
  hitFar := HitFarStmt_holds
  crossFar := CrossFarStmt_holds
  sameFar := SameFarStmt_holds
  nearHit := NearHitStmt_holds
  nearEdge := NearEdgeStmt_holds
  closeCount := CloseCountStmt_holds
  nearEnd := NearEndStmt_holds
  treeRead := TreeReadStmt_holds
  kept := KeptStmt_holds
  machine := MachineStmt_holds
  trial := TrialStmt_holds
  percOnce := PercOnceStmt_holds
  percCircuit := PercCircuitStmt_holds
  percAnimal := PercAnimalStmt_holds
  thin := ThinStmt_holds
  fromFrontier := FromFrontierStmt_holds
  concat := ConcatStmt_holds
  survivalAsm := SurvivalAsmStmt_holds
  upperBoundAsm := UpperBoundAsmStmt_holds

/-- The walk reading and the tail of the total odometer. -/
theorem tail_holds : WalkReadingStmt ∧ TailStatement :=
  tail_of_pieces tailOpen_holds

/-- The upper half. -/
theorem upper_holds : UpperStatement :=
  upper_of_pieces upperOpen_holds

/-- For every `lam > 0` and every `h ≥ 4`: `r_h` tends to `s` as `d` grows; for large `d` the
eigenvalue near 1 of the mean matrix at `r_h` equals 1; and (the eigenvalue at `r_h + eps`, minus 1)
divided by `eps` tends to 1 as `d` grows and `eps` tends to 0. -/
theorem rhRoot_holds : RhRootGoal := (tail_chain tailOpen_holds).rhRoot

/-- The two means of the model with finite lookback are rational in `(r, p, 1/D)`, with one common
denominator. -/
theorem modelRational_holds : ModelRationalStatement := by
  obtain ⟨_, _, _, treeChain, perron, rhRoot, _⟩ := tail_chain tailOpen_holds
  exact rationalStmt_of_cut RationalZeroStmt_holds RationalNonnegStmt_holds
    MatrixSeriesStmt_holds treeChain StateRankStmt_holds perron rhRoot

#print axioms tail_holds
#print axioms modelRational_holds
#print axioms upper_holds
#print axioms rhRoot_holds

end ArwHighDim.Seeded
