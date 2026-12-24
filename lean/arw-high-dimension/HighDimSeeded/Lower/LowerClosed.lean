/-
The lower half, assembled. Every piece of `LowerOpen` is filled with its proof. The statements
which `Lower.Root` takes from the upper half are filled from `Seeded.UpperClosed`.

Module `HighDimSeeded.Lower.LowerClosed`.
-/
import HighDimSeeded.UpperClosed
import HighDimSeeded.Lower.Root
import HighDimSeeded.Lower.Proofs.Abel
import HighDimSeeded.Lower.Proofs.Ancestor
import HighDimSeeded.Lower.Proofs.Base
import HighDimSeeded.Lower.Proofs.Box
import HighDimSeeded.Lower.Proofs.ChildAccept
import HighDimSeeded.Lower.Proofs.ChildEnd
import HighDimSeeded.Lower.Proofs.ChildLimit
import HighDimSeeded.Lower.Proofs.ChildZero
import HighDimSeeded.Lower.Proofs.Coef
import HighDimSeeded.Lower.Proofs.Conserve
import HighDimSeeded.Lower.Proofs.Conv
import HighDimSeeded.Lower.Proofs.Count
import HighDimSeeded.Lower.Proofs.Defer
import HighDimSeeded.Lower.Proofs.Distant
import HighDimSeeded.Lower.Proofs.Exhaust
import HighDimSeeded.Lower.Proofs.ExpansionPiece
import HighDimSeeded.Lower.Proofs.ExploDeliver
import HighDimSeeded.Lower.Proofs.ExploGhost
import HighDimSeeded.Lower.Proofs.ExploMeas
import HighDimSeeded.Lower.Proofs.Extrap
import HighDimSeeded.Lower.Proofs.Fresh
import HighDimSeeded.Lower.Proofs.GapPiece
import HighDimSeeded.Lower.Proofs.Hist
import HighDimSeeded.Lower.Proofs.HitMono
import HighDimSeeded.Lower.Proofs.HoldLate
import HighDimSeeded.Lower.Proofs.Ideal
import HighDimSeeded.Lower.Proofs.InterpPieces
import HighDimSeeded.Lower.Proofs.LazyStmt
import HighDimSeeded.Lower.Proofs.Least
import HighDimSeeded.Lower.Proofs.LowerBoundPiece
import HighDimSeeded.Lower.Proofs.Meas
import HighDimSeeded.Lower.Proofs.MeasRA
import HighDimSeeded.Lower.Proofs.PatCount
import HighDimSeeded.Lower.Proofs.PatFin
import HighDimSeeded.Lower.Proofs.Poisson
import HighDimSeeded.Lower.Proofs.R1ExactPiece
import HighDimSeeded.Lower.Proofs.Record
import HighDimSeeded.Lower.Proofs.Reward
import HighDimSeeded.Lower.Proofs.RewardCount
import HighDimSeeded.Lower.Proofs.Root
import HighDimSeeded.Lower.Proofs.Rows
import HighDimSeeded.Lower.Proofs.SHeld
import HighDimSeeded.Lower.Proofs.Sandwich
import HighDimSeeded.Lower.Proofs.Seed
import HighDimSeeded.Lower.Proofs.Shell
import HighDimSeeded.Lower.Proofs.SignFrom
import HighDimSeeded.Lower.Proofs.SingleFar
import HighDimSeeded.Lower.Proofs.Solve
import HighDimSeeded.Lower.Proofs.Split
import HighDimSeeded.Lower.Proofs.Stay
import HighDimSeeded.Lower.Proofs.SusPiece
import HighDimSeeded.Lower.Proofs.SymInv
import HighDimSeeded.Lower.Proofs.ThetaMono
import HighDimSeeded.Lower.Proofs.TorusSusPiece
import HighDimSeeded.Lower.Proofs.Transport
import HighDimSeeded.Lower.Proofs.Unread
import HighDimSeeded.Lower.Proofs.WBound
import HighDimSeeded.Lower.Proofs.Zbar

open ArwMonotonicity ArwDensity ArwThreshold

namespace ArwHighDim.Seeded.Lower

open LowerCut

/-! ## Closed forms -/

theorem FreshStmt_closed : FreshStmt := FreshStmt_of LeastStmt_holds MeasStmt_holds

theorem StayStmt_closed : StayStmt := stayStmt_of AbelStmt_holds

theorem HoldLateStmt_closed : HoldLateStmt := HoldLateStmt_of LeastStmt_holds MeasStmt_holds

theorem ZbarStmt_closed : ZbarStmt :=
  ZbarStmt_of LeastStmt_holds MeasStmt_holds AbelStmt_holds FreshStmt_closed
    LowerCut.TreeReadStmt_holds

theorem AncestorStmt_closed : AncestorStmt :=
  ancestorStmt_of ExploStmt_holds LazyStmt_holds RecordStmt_holds

theorem SymInvStmt_closed : SymInvStmt :=
  SymInvStmt_of (HistPiece_holds CoefStmt_holds) TransportStmt_holds

theorem WBoundStmt_closed : WBoundStmt :=
  WBoundStmt_holds ExploDeliverStmt_holds (ExploGhostPiece_holds ExploDeliverStmt_holds)

theorem PatFinStmt_closed : PatFinStmt := PatFinStmt_of (HistPiece_holds CoefStmt_holds)

theorem PolyStmt_closed : PolyStmt :=
  polyStmt_of_pieces HeldReadStmt_holds CoefPiece_holds HistPiece_holds TransportStmt_holds
    LowerCut.CountStmt_holds Base.BasePiece_holds SymInvStmt_closed

/-! ## The input from the upper half which it does not state -/

theorem fullHistory_closed : FullHistoryStatement :=
  fullHistoryStmt_of_cut upperOpen_holds.fullHistoryCouple upperOpen_holds.fullHistoryPair
    upperOpen_holds.pointBound upperOpen_holds.subcrit

/-! ## All pieces -/

/-- All pieces of the lower half. -/
theorem lowerOpen_holds : LowerOpen where
  leastW := LeastWStmt_holds
  measW := MeasWStmt_holds
  stabEx := StabExistsStmt_holds
  least := LeastPiece_holds
  meas := MeasPiece_holds
  abel := AbelStmt_holds
  fresh := FreshStmt_closed
  heldRead := HeldReadStmt_holds
  unread := UnreadStmt_holds
  stay := StayStmt_closed
  holdLate := HoldLateStmt_closed
  treeRead := LowerCut.TreeReadStmt_holds
  hitMono := HitMonoStmt_holds
  redirectTree := RedirectTreePiece_holds
  redirect := RedirectPiece_holds
  signFrom := SignFromPiece_holds
  sHeld := SHeldStmt_holds
  shell := ShellStmt_holds
  zbar := ZbarStmt_closed
  r1Exact := R1ExactPiece_holds
  interp1 := Interp1Piece_holds
  interp2 := Interp2Piece_holds
  conv := ConvStmt_holds
  rules := RulesPiece_holds
  treeStep := TreeStepStmt_holds
  expand := ExpandPiece_holds
  symInv := SymInvStmt_closed
  poly := PolyStmt_closed
  patFin := PatFinStmt_closed
  patCount := PatCountStmt_holds
  adj := AdjStmt_holds
  path := PathStmt_holds
  kern := KernPiece_holds
  pat := PatPiece_holds
  explo := ExploStmt_holds
  exploMeas := ExploMeasStmt_holds
  propag := PropagPiece_holds
  ancestor := AncestorStmt_closed
  defer := DeferStmt_holds
  singleFar := SingleFarStmt_holds
  distant := DistantPiece_holds
  split := SplitPiece_holds
  rank := StateRankStmt_holds
  poisson := PoissonPiece_holds
  localMean := localPiece_of_cut LazyStmt_holds RecordStmt_holds RewardStmt_holds
    RewardCountStmt_holds SolveStmt_holds IdealStmt_holds RootStmt_holds
    (child_of ChildPot.PotZeroStmt_holds ChildPot.PotEndStmt_holds
      ChildRun.PotAcceptStmt_holds)
  sandwich := SandwichPiece_holds
  wBound := WBoundStmt_closed
  conserve := ConserveStmt_holds
  walkReading := tail_holds.1
  limit := LimitPiece_holds
  extrap := ExtrapStmt_holds
  calib := CalibPiece_holds
  torusSus := TorusSusPiece_holds
  box := BoxStmt_holds
  exhaust := ExhaustStmt_holds
  measRA := MeasRAStmt_holds
  sus := SusPiece_holds
  seed := SeedStmt_holds
  thetaMono := ThetaMonoStmt_holds
  lowerBound := LowerBoundPiece_holds
  expansion := ExpansionPiece_holds
  gap := GapPiece_holds
  near := NearPiece_holds

/-- The lower half. -/
theorem lower_holds : LowerStatement :=
  lowerOpen_holds.lowerStatement modelRational_holds
    upper_holds.1 fullHistory_closed upper_holds.2.1

/-- The seeded theorem, both halves. `ArwSecondOrderStatement` is a theorem of other work. -/
theorem seeded_of (hdriven : ArwSecondOrderStatement) : SeededStatement :=
  lowerOpen_holds.seededStatement modelRational_holds
    upper_holds.1 fullHistory_closed upper_holds.2.1
    upper_holds.2.2.1 upper_holds.2.2.2 hdriven

end ArwHighDim.Seeded.Lower

#print axioms ArwHighDim.Seeded.Lower.lowerOpen_holds
#print axioms ArwHighDim.Seeded.Lower.lower_holds
#print axioms ArwHighDim.Seeded.Lower.seeded_of
