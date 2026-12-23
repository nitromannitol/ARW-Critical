/-
The rows that are proved, each with its type written out again, and what is closed.
-/
module

public import DimRed.Later.Pieces2
public import DimRed.Later.SelfSimilarityClosed
public import DimRed.Later.CutKernel
public import DimRed.Later.GapGrowth
public import DimRed.Later.GapPropagates
public import DimRed.Later.GapVanishes
public import DimRed.Later.SigNonneg
public import DimRed.Later.BoundedDataClosed
public import DimRed.Later.PointClosed
public import DimRed.Later.OuterAxis
public import DimRed.Later.RingSum
public import DimRed.Later.PartsIdentity
public import DimRed.Later.BinomLower
public import DimRed.Later.PlanarWalk
public import DimRed.Later.FormulaStep
public import DimRed.Later.Tilt
public import DimRed.Later.Compare
public import DimRed.Later.MassBound
public import DimRed.Later.AxisMass
public import DimRed.Later.Gradient
public import DimRed.Later.Transverse
public import DimRed.Later.BookTwo
public import DimRed.Later.RadUnbounded
public import DimRed.Later.LineSource
public import DimRed.Later.LineCompare
public import DimRed.Later.SquareTerm
public import DimRed.Later.Central
public import DimRed.Later.Line
public import DimRed.Later.LineClosed
public import DimRed.Later.LogEstimate
public import DimRed.Later.DoubleBound
public import DimRed.Later.FirstDeviation
public import DimRed.Later.DynamicRegion
public import DimRed.Later.SquareOnly
public import DimRed.Later.Library
public import DimRed.Later.Edge
public import DimRed.Later.Corner
public import DimRed.Later.Final

@[expose] public section

namespace DimRed.Later

example : FoldNeighbor := foldNeighbor_holds
example : FoldNeighbor → AxisAntitone := axisAntitone_holds
example : AxisAntitone → FoldNeighbor → LagInequality := lagInequality_holds
example : LagInequality → FoldNeighbor → WeightedUpper := weightedUpper_holds
example : WeightedUpper → UpperComparison := upperComparison_holds
example : AxisAntitone → FoldNeighbor → LowerComparison := lowerComparison_holds
example : UpperComparison → LowerComparison → SelfSimilarityAll := selfSimilarityAll_holds
example : AxisAntitone := axisAntitone_closed
example : LowerComparison := lowerComparison_closed
example : SelfSimilarityAll := selfSimilarityAll_closed

example : CutoffFacts → SecondDiffBound → CutSecond := cutSecond_holds
example : CutoffFacts := cutoffFacts_holds
example : SecondDiffBound := secondDiffBound_holds
example : KernelLap := kernelLap_holds
example : KernelLap → CutoffFacts → CutSecond → CutKernel := cutKernel_holds
example : CutSecond := cutSecond_closed
example : CutKernel := cutKernel_closed

example : RadFacts → SourceMonotone → GapPropagates := gapPropagates_holds
example : RadFacts → SourceMonotone → GapGrowth := gapGrowth_holds
example : GapPropagates → GapGrowth → RadFacts → GapVanishes := gapVanishes_holds
example : SigNonneg := sigNonneg_holds

example : MinPrinciple := minPrinciple_holds
example : ReflectInvariant := reflectInvariant_holds
example : CornerStabilizes := cornerStabilizes_holds
example : BarrierFar := barrierFar_holds
example : BarrierLap := barrierLap_closed
example : BoundedDataDiff := boundedDataDiff_closed
example : SecondDiffUnbounded := secondDiffUnbounded_closed
example : BoundedSecondDiffFalse := boundedSecondDiffFalse_closed
example : SourceMonotone := sourceMonotone_closed
example : RadFacts := radFacts_closed
example : LowBound := lowBound_closed
example : Growth := growth_closed
example : AxisFormula := axisFormula_closed
example : GapPropagates := gapPropagates_closed
example : GapGrowth := gapGrowth_closed
example : GapVanishes := gapVanishes_closed
example : SigInvariant := sigInvariant_closed
example : AxisHeight := axisHeight_closed
example : Transverse → AxisFormula → GapVanishes → AxisHeight → SigInvariant → OuterAxis := outerAxis_holds

example : PlanarWalk := planarWalk_holds
example : BinomLower := binomLower_holds
example : RingSum := ringSum_holds
example : PartsIdentity := partsIdentity_holds
example : TiltStep := tiltStep_holds
example : TiltStep → TiltLemma := tiltLemma_holds
example : TiltLemma → TiltHalfTwo := tiltHalfTwo_holds
example : TiltLemma → TiltHalfStep := tiltHalfStep_holds
example : TiltLemma → TiltZero := tiltZero_holds
example : UpperBarrier := upperBarrier_holds
example : FormulaStepInner := formulaStepInner_holds
example : FormulaStepOuter := formulaStepOuter_holds
example : FormulaStepStable := formulaStepStable_holds
example : DeleteUpper := deleteUpper_holds

theorem tiltLemma_closed : TiltLemma := tiltLemma_holds tiltStep_holds
theorem tiltHalfTwo_closed : TiltHalfTwo := tiltHalfTwo_holds tiltLemma_closed
theorem tiltHalfStep_closed : TiltHalfStep := tiltHalfStep_holds tiltLemma_closed
theorem tiltZero_closed : TiltZero := tiltZero_holds tiltLemma_closed

example : PlanarWalk → BinomLower → MassBound := massBound_holds
example : MassBound := massBound_closed
example : MassBound → RadFacts → AxisMass := axisMass_holds
example : DoubleBound → MinPrinciple → SourceMonotone → RadFacts → SigNonneg → Gradient := gradient_holds
example : Growth → Gradient → LogEstimate → SourceMonotone → RadFacts → Transverse := transverse_holds
example : OuterAxis → LineSource → SigInvariant → RadFacts → DimReductionBookTwo := dimReductionBookTwo_holds

theorem axisMass_closed : AxisMass := axisMass_holds massBound_closed radFacts_closed

/-- The statement for the plane, from the logarithmic estimate, the doubling bound and the line
source. -/
theorem bookTwo_of_log (hlog : LogEstimate) (hdouble : DoubleBound) (hsource : LineSource) : DimReductionBookTwo :=
  dimReductionBookTwo_holds
    (outerAxis_holds
      (transverse_holds growth_closed
        (gradient_holds hdouble minPrinciple_holds sourceMonotone_closed radFacts_closed sigNonneg_closed)
        hlog sourceMonotone_closed radFacts_closed)
      axisFormula_closed gapVanishes_closed axisHeight_closed sigInvariant_closed)
    hsource sigInvariant_closed radFacts_closed

example : LineSource := lineSource_holds
example : PointSourceFinite := pointSourceFinite_holds
example : PointSourceFinite → RadFacts → RadUnbounded := radUnbounded_holds
example : LibDimRed → LibCubeSym → CentralAll := centralAll_holds
example : FoldNeighbor → LineRec := lineRec_holds
example : LineRec → FormulaStepInner → FormulaStepOuter → FormulaStepStable → LineDynamic := lineDynamic_holds
example : LineDynamic → LineCompare := lineCompare_holds
example : LineDynamic → DeleteUpper → SquareTerm := squareTerm_holds
example : CentralAll := centralAll_closed

theorem lineRec_closed : LineRec := lineRec_holds foldNeighbor_holds
theorem lineDynamic_closed : LineDynamic :=
  lineDynamic_holds lineRec_closed formulaStepInner_holds formulaStepOuter_holds formulaStepStable_holds
theorem lineCompare_closed : LineCompare := lineCompare_holds lineDynamic_closed
theorem squareTerm_closed : SquareTerm := squareTerm_holds lineDynamic_closed deleteUpper_holds

/-- The statement for the plane, from the logarithmic estimate and the doubling bound. -/
theorem bookTwo_of_kernel (hlog : LogEstimate) (hdouble : DoubleBound) : DimReductionBookTwo :=
  bookTwo_of_log hlog hdouble lineSource_holds

example : CutKernel → AxisMass → RingSum → PartsIdentity → LowBound → RadFacts → MassBound → LogEstimate :=
  logEstimate_holds
example : LogEstimate → SourceMonotone → RadFacts → MassBound → DoubleBound := doubleBound_holds

theorem logEstimate_closed : LogEstimate :=
  logEstimate_holds cutKernel_closed axisMass_closed ringSum_holds partsIdentity_holds lowBound_closed radFacts_closed
    massBound_closed
theorem doubleBound_closed : DoubleBound :=
  doubleBound_holds logEstimate_closed sourceMonotone_closed radFacts_closed massBound_closed
theorem gradient_closed : Gradient :=
  gradient_holds doubleBound_closed minPrinciple_holds sourceMonotone_closed radFacts_closed sigNonneg_closed
theorem transverse_closed : Transverse :=
  transverse_holds growth_closed gradient_closed logEstimate_closed sourceMonotone_closed radFacts_closed
theorem outerAxis_closed : OuterAxis :=
  outerAxis_holds transverse_closed axisFormula_closed gapVanishes_closed axisHeight_closed sigInvariant_closed
theorem dimReductionBookTwo_closed : DimReductionBookTwo :=
  dimReductionBookTwo_holds outerAxis_closed lineSource_holds sigInvariant_closed radFacts_closed

example : LowerComparison → CentralAll → DeleteUpper → LineCompare → SquareTerm → AxisAntitone → LineDynamic →
    LibCubeSym → FirstDeviation := fun a b c d e f g _ => firstDeviation_holds a b c d e f g
example : FirstDeviation → LineCompare → FoldNeighbor → DynamicRegion := dynamicRegion_holds

theorem firstDeviation_closed : FirstDeviation :=
  firstDeviation_holds lowerComparison_closed centralAll_closed deleteUpper_holds lineCompare_closed
    squareTerm_closed axisAntitone_closed lineDynamic_closed
theorem dynamicRegion_closed : DynamicRegion :=
  dynamicRegion_holds firstDeviation_closed lineCompare_closed foldNeighbor_holds

example : SquareTerm → LineDynamic → CentralAll → DeleteUpper → LineCompare → FirstDeviation →
    SquareOnlyCentral := squareOnlyCentral_holds

theorem squareOnlyCentral_closed : SquareOnlyCentral :=
  squareOnlyCentral_holds squareTerm_closed lineDynamic_closed centralAll_closed deleteUpper_holds
    lineCompare_closed firstDeviation_closed

example : AxisAntitone → UpperBarrier → LibCubeSym → EdgeBound := edgeBound_holds
example : MinPrinciple → UpperBarrier → SquareLower := squareLower_holds

theorem edgeBound_closed : EdgeBound := edgeBound_holds axisAntitone_closed upperBarrier_holds libCubeSym_holds
theorem squareLower_closed : SquareLower := squareLower_holds minPrinciple_holds upperBarrier_holds

example : UpperBarrier → EdgeBound → SquareLower → CornerDiffFacts := cornerDiffFacts_holds
example : CornerDiffFacts → TiltHalfTwo → TiltHalfStep → TiltZero → CentralAll → LineDynamic → CornerZero :=
  cornerZero_holds
example : CornerZero → CentralAll → LineDynamic → LibCubeSym → CodimZeroTerminal := codimZeroTerminal_holds
example : CornerZero → CentralAll → LineDynamic → LibCubeSym → CodimZeroAllFaces := codimZeroAllFaces_holds
example : CornerZero → CentralAll → LineDynamic → LibCubeSym → RegionLarge := regionLarge_holds

theorem cornerDiffFacts_closed : CornerDiffFacts :=
  cornerDiffFacts_holds upperBarrier_holds edgeBound_closed squareLower_closed
theorem cornerZero_closed : CornerZero :=
  cornerZero_holds cornerDiffFacts_closed tiltHalfTwo_closed tiltHalfStep_closed tiltZero_closed centralAll_closed
    lineDynamic_closed
theorem codimZeroTerminal_closed : CodimZeroTerminal :=
  codimZeroTerminal_holds cornerZero_closed centralAll_closed lineDynamic_closed libCubeSym_holds
theorem codimZeroAllFaces_closed : CodimZeroAllFaces :=
  codimZeroAllFaces_holds cornerZero_closed centralAll_closed lineDynamic_closed libCubeSym_holds
theorem regionLarge_closed : RegionLarge :=
  regionLarge_holds cornerZero_closed centralAll_closed lineDynamic_closed libCubeSym_holds

end DimRed.Later
