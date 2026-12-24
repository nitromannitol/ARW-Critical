import ArwPoint.RootB
import ArwPoint.PartA
import ArwStacks.FirstAll
import ArwStacks.GreenPointwiseAll
import ArwStacks.HarmDiff
import ArwStacks.Restriction
import ArwStacks.ThermoARWProof
import ArwPoint.AsymArzela
import ArwPoint.BoundedNear0
import ArwPoint.BoxFinite
import ArwPoint.CapBalance
import ArwPoint.CapBarrier
import ArwPoint.CapPair
import ArwPoint.CapStab
import ArwPoint.CompactAsm
import ArwPoint.CondList
import ArwPoint.Cover
import ArwPoint.CubeRiemann
import ArwPoint.CutLap
import ArwPoint.DKDet
import ArwPoint.DKProb
import ArwPoint.DiagExtract
import ArwPoint.DiscreteMax
import ArwPoint.DistPde
import ArwPoint.EmptyAsm
import ArwPoint.Equicont
import ArwPoint.EtaLimit
import ArwPoint.EtaRho
import ArwPoint.EventMeasLocal
import ArwPoint.FaceLimits
import ArwPoint.FacesCover
import ArwPoint.FacesOutside
import ArwPoint.FiniteStab
import ArwPoint.GlobalBound
import ArwPoint.GlobalNoise
import ArwPoint.GreenSums
import ArwPoint.GrowAsm
import ArwPoint.GrowMax
import ArwPoint.InterpProps
import ArwPoint.KilledAsm
import ArwPoint.KilledBox
import ArwPoint.KilledCompact
import ArwPoint.KilledEq
import ArwPoint.KilledTuple
import ArwPoint.LapByParts
import ArwPoint.LevelSet
import ArwPoint.LimitBounds
import ArwPoint.LimitData
import ArwPoint.MainAsm
import ArwPoint.NearOutside
import ArwPoint.NoCross
import ArwPoint.NoExit
import ArwPoint.OscInterior
import ArwPoint.PathOut
import ArwPoint.PdeAsm
import ArwPoint.Peierls
import ArwPoint.PoissonPot
import ArwPoint.PosPropagate
import ArwPoint.PotByParts
import ArwPoint.ProfileSolves
import ArwPoint.PuncturedMax
import ArwPoint.ReadAzuma
import ArwPoint.ReadStab
import ArwPoint.RiemannSum
import ArwPoint.SecondDeriv
import ArwPoint.ShiftInv
import ArwPoint.SingularUnique
import ArwPoint.SmallBall
import ArwPoint.StabCongr
import ArwPoint.StepApprox
import ArwPoint.SubStab
import ArwPoint.SupportInside
import ArwPoint.T5Cover
import ArwPoint.T5Prob
import ArwPoint.TaylorLap
import ArwPoint.TestC2
import ArwPoint.TestSet
import ArwPoint.TupleBalance
import ArwPoint.VitaliChain
import ArwPoint.WalkMono
import ArwPoint.WeakDir
import ArwPoint.WeakMax
import ArwPoint.ZeroSet

/-!
# The main theorem for activated random walk started from a point source

`mainARW_holds` is `MainARW` with no hypothesis. `grow_holds` and `emptyPath_holds` are the
propositions `grow` and `empty_path` for the walk.
-/

open MeasureTheory Filter ArwMonotonicity ArwDensity ArwStacks
open scoped Topology

namespace ArwPoint

/-- The statements of `StageOne`, from the shared library. -/
theorem stageOne : StageOne where
  firstARW := FirstARW_proved
  thermoARW := ThermoARW_holds
  greenBasic := GreenBasic_holds
  greenPointwise := GreenPointwise_holds
  harmDiff := HarmDiff_holds
  restriction := Restriction_holds

/-- The statements of `FirstHalf`. -/
theorem firstHalf : FirstHalf where
  arrowPush := ArrowPush_holds
  jumpsLeWalk := JumpsLeWalk_holds
  walkConc := walkConc_holds
  highARW := highARW_holds
  dirLpProb := blockS7_holds.2.2.1
  dirLpBound := blockS7_holds.2.2.2.1
  stepDirProb := StepDirProb_holds
  fluctDirProb := blockS7_holds.2.2.2.2.2
  fillAbelian := FillAbelian_holds
  fillShift := FillShift_holds
  rhoEq := rhoEqARW_holds

/-- The pieces of the limit equation. -/
theorem pdePieces : PdePieces where
  interp := InterpProps_holds
  limitBounds := LimitBounds_holds
  testSet := TestSet_holds
  facesOutside := FacesOutside_holds
  stepApprox := StepApprox_holds
  weakDir := WeakDir_holds
  lapByParts := LapByParts_holds
  potByParts := PotByParts_holds
  riemann := RiemannSum_holds
  taylorLap := TaylorLap_holds
  supportInside := SupportInside_holds
  cubeRiemann := CubeRiemann_holds
  distPde := DistPde_holds
  etaRho := EtaRho_holds
  cutLap := CutLap_holds
  secondDeriv := SecondDeriv_holds
  levelSet := LevelSet_holds
  zeroSet := ZeroSet_holds
  pdeAsm := PdeAsm_holds

/-- The pieces of `p:grow`. -/
theorem growPieces : GrowPieces where
  eventMeasLocal := EventMeasLocal_holds
  diagExtract := DiagExtract_holds
  poissonPot := PoissonPot_holds
  t5Cover := T5Cover_holds
  t5Prob := T5Prob_holds
  condList := CondList_holds
  faceLimits := FaceLimits_holds
  etaLimit := EtaLimit_holds
  limitData := LimitData_holds
  facesCover := FacesCover_holds
  weakMax := WeakMax_holds
  posPropagate := PosPropagate_holds
  growMax := GrowMax_holds
  growAsm := GrowAsm_holds

/-- The pieces of compactness. -/
theorem compactPieces : CompactPieces where
  discreteMax := DiscreteMax_holds
  oscInterior := OscInterior_holds
  nearOutside := NearOutside_holds
  equicont := Equicont_holds
  asymArzela := AsymArzela_holds
  compactAsm := CompactAsm_holds

/-- The pieces of the empty paths. -/
theorem emptyPieces : EmptyPieces where
  capStab := CapStab_holds
  capBalance := CapBalance_holds
  capPair := CapPair_holds
  capBarrier := CapBarrier_holds
  dkProb := DKProb_holds
  dkDet := DKDet_holds
  cover := Cover_holds
  vitali := VitaliChain_holds
  peierls := Peierls_holds
  emptyAsm := EmptyAsm_holds

/-- The pieces of the killed odometer. -/
theorem killedPieces : KilledPieces where
  boxFinite := BoxFinite_holds
  tupleBalance := TupleBalance_holds
  subStab := SubStab_holds
  killedTuple := KilledTuple_holds
  stabCongr := StabCongr_holds
  shiftInv := ShiftInv_holds
  globalBound := GlobalBound_holds
  greenSums := GreenSums_holds
  readAzuma := ReadAzuma_holds
  readStab := ReadStab_holds
  globalNoise := GlobalNoise_holds
  testC2 := TestC2_holds
  killedBox := KilledBox_holds
  killedCompact := KilledCompact_holds
  killedEq := KilledEq_holds
  profileSolves := ProfileSolves_holds
  boundedNear0 := BoundedNear0_holds
  puncturedMax := PuncturedMax_holds
  singularUnique := SingularUnique_holds
  killedAsm := KilledAsm_holds

/-- The pieces of finiteness and the main theorem. -/
theorem mainPieces : MainPieces where
  noExit := NoExit_holds
  pathOut := PathOut_holds
  finite := FiniteStab_holds
  walkMono := WalkMono_holds
  smallBall := SmallBall_holds
  noCross := NoCross_holds
  mainAsm := MainAsm_holds

/-- The main theorem for activated random walk. -/
theorem mainARW_holds : MainARW :=
  mainARW_of_pieces stageOne firstHalf pdePieces compactPieces growPieces emptyPieces
    killedPieces mainPieces

/-- The proposition `grow` for activated random walk. -/
theorem grow_holds : ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ lam : ℝ, 0 < lam → Grow (arwModel d lam) :=
  blockGrow stageOne firstHalf pdePieces compactPieces growPieces

/-- The proposition `empty_path` for activated random walk. -/
theorem emptyPath_holds :
    ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ lam : ℝ, 0 < lam → EmptyPath (arwModel d lam) :=
  blockEmpty stageOne firstHalf pdePieces compactPieces growPieces emptyPieces killedPieces

end ArwPoint
