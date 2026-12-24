/-
Upper bound on the survival probability: for every sleep rate `lam > 0` there is a constant `C`
with `theta d lam ρ ≤ C * (ρ - sOf lam)` for every `d ≥ 1` and every density `ρ` in `[sOf lam, 1]`.
All hypotheses of `survival_upper` are proved in the imported files.
-/
import Threshold.Root
import Threshold.Measure
import Threshold.LeastAction
import Threshold.BoxStable
import Threshold.Good
import Threshold.Fresh
import Threshold.Transfer
import Threshold.RunFacts
import Threshold.Bridge
import Threshold.Conservation
import Threshold.SleeperMean
import Threshold.Hold
import Threshold.FirstBound
import Threshold.Adaptive
import Threshold.ExplorationMeasurable
import Threshold.ExploreStep
import Threshold.RangeUpper

namespace ArwThreshold

theorem basic_holds : Basic where
  measure := MeasurePiece_holds
  leastAction := LeastActionPiece_holds
  boxStable := BoxStablePiece_holds
  good := GoodPiece_holds
  fresh := FreshPiece_holds
  transfer := TransferPiece_holds
  runFacts := RunFactsPiece_holds

theorem below_holds : Below where
  bridge := BridgePiece_holds
  conservation := ConservationPiece_holds
  sleeperMean := SleeperMeanPiece_holds
  hold := HoldPiece_holds
  firstBoundStep := FirstBoundStep_holds

theorem entropy_holds : Entropy where
  adaptive := AdaptivePiece_holds
  exploration := ExplorationPiece_holds
  exploreStep := ExploreStep_holds
  rangeUpperStep := RangeUpperStep_holds

/-- The survival probability at density `ρ ≥ sOf lam` is at most a constant, which depends on the
sleep rate only, times `ρ - sOf lam`. -/
theorem survivalUpper_holds : ∀ lam : ℝ, 0 < lam → ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d →
    ∀ ρ ∈ Set.Icc (sOf lam) 1, theta d lam ρ ≤ C * (ρ - sOf lam) :=
  survival_upper basic_holds below_holds entropy_holds

end ArwThreshold
