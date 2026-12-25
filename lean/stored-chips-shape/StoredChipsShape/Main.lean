import StoredChipsThreshold.Main
import StoredChipsShape.ShapeFromClaims
import StoredChipsShape.FrozenProcess
import StoredChipsShape.RankedOrder
import StoredChipsShape.CellsAndLaplacian
import StoredChipsShape.CompactnessAndLine
import StoredChipsShape.JumpCountSuprema
import StoredChipsShape.KilledPileLimit
import StoredChipsShape.PairOccasion
import StoredChipsShape.PairTrap
import StoredChipsShape.PairStep
import StoredChipsShape.FrozenMeanInequality
import StoredChipsShape.FrozenDecay
import StoredChipsShape.AnnulusCounts
import StoredChipsShape.AnnulusSilent
import StoredChipsShape.VisitedInsideBall
import StoredChipsShape.WholeLattice
import StoredChipsShape.EmittingOffOrigin
import StoredChipsShape.EmittingNearOrigin
import StoredChipsShape.WeakHeightLimit
import StoredChipsShape.LimitsGiveShape
import StoredChipsShape.KilledGreenBounds
import StoredChipsShape.KilledGreenRegularity
import StoredChipsShape.KilledGreenLimit
import StoredChipsShape.KilledGreenLine
import StoredChipsShape.PotentialEquation
import StoredChipsShape.BoxSubsequences
import StoredChipsShape.DensityOnPositiveSet
import StoredChipsShape.EmptyOnZeroSet
import StoredChipsShape.ObstacleEquation
import StoredChipsShape.ObstacleUnique
import StoredChipsShape.LocalMeans
import StoredChipsShape.WeakLimitDensity
import StoredChipsShape.PotentialOscillation
import StoredChipsShape.PotentialCompactness
import StoredChipsShape.PotentialLimitEquation
import StoredChipsShape.WeakCompactness

/-!
The shape theorem (`StoredChips.Shape.ShapeTheorem`), from `shapeTheorem_of`, the threshold theorem
and the proofs of the claims.
-/

open HeightStacks.Threshold HeightStacks.Shape HeightStacks.Shape.CubeTest StoredChips.Assembly

namespace StoredChips

/-- The shape theorem. -/
theorem shape_theorem : StoredChips.Shape.ShapeTheorem :=
  shapeTheorem_of
    (thresholdIsDensity' := threshold_and_fixation.1)
    (jumpCountEquation' := jumpCountEquation)
    (freshAfterStabilization' := freshAfterStabilization)
    (walkCompletion' := walkCompletion)
    (restrictionAndTranslation' := restrictionAndTranslation)
    (legalListSupremum' := legalListSupremum)
    (arrivalsAsStacks' := ArrivalsAsStacks.of_iid arrivalsAsStacks)
    (killedWalkGreenBounds' := killedWalkGreenBounds)
    (visitDeviation' := visitDeviation)
    (smallCubeAverages' := smallCubeAverages)
    (growthEstimate' := GrowthEstimate.of_iid poissonLaw_holds growthEstimate)
    (growthChain' := growthChain_holds)
    (cellsAndLaplacian := cellsAndLaplacian_holds)
    (compactnessAndLine := compactnessAndLine_holds)
    (jumpCountSuprema := fun _ _ => jumpCountSuprema_holds)
    (potentialOscillation := potentialOscillation_holds)
    (weakCompactness := weakCompactness_holds)
    (localMeans := localMeans_holds)
    (frozenProcessFacts := fun _ => frozenProcessFacts_holds)
    (rankedOrder := fun _ => rankedOrder_holds)
    (pairOccasion := pairOccasion_holds)
    (pairStep := pairStep_holds)
    (pairTrap := pairTrap_holds)
    (frozenMeanInequality := frozenMeanInequality_holds)
    (frozenDecay := frozenDecay_holds)
    (potentialCompactness := potentialCompactness_holds)
    (potentialLimitEquation := potentialLimitEquation_holds)
    (weakLimitDensity := fun h _ => weakLimitDensity_holds h)
    (killedGreenBounds := killedGreenBounds_holds)
    (killedGreenRegularity := fun h _ => killedGreenRegularity_holds h)
    (killedGreenLimit := killedGreenLimit_holds)
    (killedGreenLine := fun _ => killedGreenLine_holds)
    (potentialEquation := potentialEquation_holds)
    (boxSubsequences := boxSubsequences_holds)
    (densityOnPositiveSet := densityOnPositiveSet_holds)
    (emptyOnZeroSet := emptyOnZeroSet_holds)
    (obstacleEquation := fun a b c _ => obstacleEquation_holds a b c)
    (obstacleUnique := obstacleUnique_holds)
    (killedPileLimit := killedPileLimit_holds)
    (annulusCounts := annulusCounts_holds)
    (annulusSilent := annulusSilent_holds)
    (visitedInsideBall := visitedInsideBall_holds)
    (wholeLattice := fun a _ _ => wholeLattice_holds a)
    (emittingOffOrigin := emittingOffOrigin_holds)
    (emittingNearOrigin := emittingNearOrigin_holds)
    (weakHeightLimit := weakHeightLimit_holds)
    (limitsGiveShape := limitsGiveShape_holds)

end StoredChips
