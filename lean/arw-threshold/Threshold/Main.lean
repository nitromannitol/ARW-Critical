/-
The theorem on the survival threshold and the theorem on the critical window, with their two
consequences, without hypotheses. Everything used is proved in the imported files.
-/
import Threshold.ExtinctionBelow
import Threshold.Corollaries
import Threshold.Heat
import Threshold.ShortGood
import Threshold.ShortHit
import Threshold.SegmentOps
import Threshold.SegmentStep
import Threshold.OrientedSix
import Threshold.OrientedReturn
import Threshold.Oriented
import Threshold.PathBuild
import Threshold.PathOverlap
import Threshold.PathValue
import Threshold.Paths
import Threshold.RetainedVisited
import Threshold.EdgeJumps
import Threshold.EdgeLaw
import Threshold.WeightSite
import Threshold.Weight
import Threshold.Super
import Threshold.RangeMono
import Threshold.RangeLower
import Threshold.RangeJumps
import Threshold.Count
import Threshold.Shrink
import Threshold.WJLegal
import Threshold.WJEnough
import Threshold.WJReach
import Threshold.WJMeas
import Threshold.WJSplit
import Threshold.WJWeight
import Threshold.WJBound
import Threshold.Confined

namespace ArwThreshold

theorem survival_holds : Survival where
  gap := GapPiece_holds
  heat := HeatPiece_holds
  shortGood := ShortGoodPiece_holds
  shortHit := ShortHitPiece_holds
  segmentOps := SegmentOpsPiece_holds
  segmentStep := SegmentStep_holds
  orientedSix := OrientedSixPiece_holds
  orientedReturnStep := OrientedReturnStep_holds
  orientedStep := OrientedStep_holds
  pathBuild := PathBuildPiece_holds
  pathOverlap := PathOverlapPiece_holds
  pathValue := PathValuePiece_holds
  pathsStep := PathsStep_holds
  retainedVisited := RetainedVisitedPiece_holds
  edgeJumps := EdgeJumpsPiece_holds
  edgeLawStep := EdgeLawStep_holds
  weightSite := WeightSitePiece_holds
  weightStep := WeightStep_holds
  superStep := SuperStep_holds

theorem window_holds : Window where
  rangeMono := RangeMonoPiece_holds
  rangeLowerStep := RangeLowerStep_holds
  rangeJumps := RangeJumpsPiece_holds
  count := CountPiece_holds
  shrink := ShrinkPiece_holds
  weightedJumps := weightedJumps_of_parts wjLegal_holds wjEnough_holds wjReach_holds
    WJMeasPiece_holds WJSplitPiece_holds WJWeightPiece_holds WJBoundPiece_holds
  confinedStep := ConfinedStep_holds

/-- The bounds on the survival threshold and on the survival probability. -/
theorem threshold_holds : ThresholdStatement :=
  threshold basic_holds below_holds entropy_holds retention_holds survival_holds

/-- The two tails across the critical window. -/
theorem critical_holds : CriticalStatement :=
  critical basic_holds below_holds entropy_holds survival_holds window_holds

/-- The survival probability near the threshold. -/
theorem thetaNearThreshold_holds : ThetaNearThresholdStatement :=
  theta_near_threshold threshold_holds

/-- The two tails at the threshold. -/
theorem criticalAtThreshold_holds : CriticalAtThresholdStatement :=
  critical_at_threshold threshold_holds critical_holds

end ArwThreshold
