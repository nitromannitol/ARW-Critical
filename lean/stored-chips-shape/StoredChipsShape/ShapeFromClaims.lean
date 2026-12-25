import StoredChipsShape.Claims
import StoredChipsThreshold.Claims

/-!
The shape theorem from the claims. The first hypotheses are the threshold theorem and the claims of
its library that are used here. Then there is one hypothesis for every claim of `Claims.lean`, in
the form "the claims that it uses imply it". Nothing else is assumed; `Main.lean` proves them all.
-/

open HeightStacks.Threshold

namespace HeightStacks.Shape

/-- `LimitsGiveShape` (S l.56-73, 422). The threshold theorem, the bridge to the maps of the
statement, and the limits in the killing box and on the whole lattice give the shape theorem. -/
def LimitsGiveShape : Prop :=
  StoredChips.ThresholdIsDensity → JumpCountEquation → ArrivalsAsStacks → JumpCountSuprema →
    KilledPileLimit → VisitedInsideBall → WholeLattice → EmittingOffOrigin →
    EmittingNearOrigin → WeakHeightLimit → StoredChips.Shape.ShapeTheorem

/-- The claims imply the shape theorem. -/
theorem shapeTheorem_of
    (thresholdIsDensity' : StoredChips.ThresholdIsDensity)
    (jumpCountEquation' : JumpCountEquation)
    (freshAfterStabilization' : FreshAfterStabilization)
    (walkCompletion' : WalkCompletion)
    (restrictionAndTranslation' : RestrictionAndTranslation)
    (legalListSupremum' : LegalListSupremum)
    (arrivalsAsStacks' : ArrivalsAsStacks)
    (killedWalkGreenBounds' : KilledWalkGreenBounds)
    (visitDeviation' : VisitDeviation)
    (smallCubeAverages' : SmallCubeAverages)
    (growthEstimate' : GrowthEstimate)
    (growthChain' : GrowthChain)
    (cellsAndLaplacian : CellsAndLaplacian)
    (compactnessAndLine : CompactnessAndLine)
    (jumpCountSuprema : JumpCountEquation → LegalListSupremum → JumpCountSuprema)
    (potentialOscillation : PotentialOscillation)
    (weakCompactness : WeakCompactness)
    (localMeans : LocalMeans)
    (frozenProcessFacts : JumpCountEquation → FrozenProcessFacts)
    (rankedOrder : FrozenProcessFacts → RankedOrder)
    (pairOccasion : FrozenProcessFacts → RankedOrder → PairOccasion)
    (pairStep : ArrivalsAsStacks → RankedOrder → PairOccasion → PairStep)
    (pairTrap : ArrivalsAsStacks → FrozenProcessFacts → RankedOrder → PairOccasion → PairStep →
        PairTrap)
    (frozenMeanInequality : FrozenProcessFacts → PairTrap → FrozenMeanInequality)
    (frozenDecay : FrozenProcessFacts → FrozenMeanInequality → FrozenDecay)
    (potentialCompactness : PotentialOscillation → CompactnessAndLine → PotentialCompactness)
    (potentialLimitEquation : PotentialCompactness → CellsAndLaplacian → PotentialLimitEquation)
    (weakLimitDensity : LocalMeans → CellsAndLaplacian → WeakLimitDensity)
    (killedGreenBounds : KilledWalkGreenBounds → CellsAndLaplacian → KilledGreenBounds)
    (killedGreenRegularity : KilledGreenBounds → PotentialCompactness → KilledGreenRegularity)
    (killedGreenLimit : KilledGreenBounds → KilledGreenRegularity → KilledWalkGreenBounds →
        CellsAndLaplacian → CompactnessAndLine → KilledGreenLimit)
    (killedGreenLine : CellsAndLaplacian → CompactnessAndLine → KilledGreenLine)
    (potentialEquation : KilledWalkGreenBounds → VisitDeviation → JumpCountEquation →
        FreshAfterStabilization → WalkCompletion → ArrivalsAsStacks → PotentialEquation)
    (boxSubsequences : KilledGreenLimit → KilledGreenLine → PotentialEquation →
        PotentialCompactness → PotentialLimitEquation → WeakCompactness → CellsAndLaplacian →
          CompactnessAndLine → BoxSubsequences)
    (densityOnPositiveSet : PotentialEquation → BoxSubsequences → SmallCubeAverages →
        WeakLimitDensity → DensityOnPositiveSet)
    (emptyOnZeroSet : BoxSubsequences → EmptyOnZeroSet)
    (obstacleEquation : BoxSubsequences → DensityOnPositiveSet → EmptyOnZeroSet →
        CellsAndLaplacian → CompactnessAndLine → ObstacleEquation)
    (obstacleUnique : ObstacleEquation → ObstacleUnique)
    (killedPileLimit : BoxSubsequences → DensityOnPositiveSet → EmptyOnZeroSet → ObstacleEquation →
        ObstacleUnique → CompactnessAndLine → KilledPileLimit)
    (annulusCounts : JumpCountEquation → GrowthEstimate → GrowthChain → KilledPileLimit →
        AnnulusCounts)
    (annulusSilent : JumpCountEquation → RestrictionAndTranslation → FrozenProcessFacts →
        FrozenDecay → AnnulusCounts → AnnulusSilent)
    (visitedInsideBall : AnnulusSilent → VisitedInsideBall)
    (wholeLattice : JumpCountEquation → LegalListSupremum → JumpCountSuprema → VisitedInsideBall →
        WholeLattice)
    (emittingOffOrigin : ObstacleEquation → KilledPileLimit → EmittingOffOrigin)
    (emittingNearOrigin : PotentialEquation → ObstacleEquation → KilledPileLimit →
        KilledWalkGreenBounds → EmittingNearOrigin)
    (weakHeightLimit : ArrivalsAsStacks → CellsAndLaplacian → KilledPileLimit → VisitedInsideBall →
        WholeLattice → WeakHeightLimit)
    (limitsGiveShape : LimitsGiveShape) :
    StoredChips.Shape.ShapeTheorem := by
  have cellsAndLaplacian' : CellsAndLaplacian := cellsAndLaplacian
  have compactnessAndLine' : CompactnessAndLine := compactnessAndLine
  have jumpCountSuprema' : JumpCountSuprema :=
      jumpCountSuprema jumpCountEquation' legalListSupremum'
  have potentialOscillation' : PotentialOscillation := potentialOscillation
  have weakCompactness' : WeakCompactness := weakCompactness
  have localMeans' : LocalMeans := localMeans
  have frozenProcessFacts' : FrozenProcessFacts := frozenProcessFacts jumpCountEquation'
  have rankedOrder' : RankedOrder := rankedOrder frozenProcessFacts'
  have pairOccasion' : PairOccasion := pairOccasion frozenProcessFacts' rankedOrder'
  have pairStep' : PairStep := pairStep arrivalsAsStacks' rankedOrder' pairOccasion'
  have pairTrap' : PairTrap := pairTrap arrivalsAsStacks' frozenProcessFacts' rankedOrder'
      pairOccasion' pairStep'
  have frozenMeanInequality' : FrozenMeanInequality :=
      frozenMeanInequality frozenProcessFacts' pairTrap'
  have frozenDecay' : FrozenDecay := frozenDecay frozenProcessFacts' frozenMeanInequality'
  have potentialCompactness' : PotentialCompactness :=
      potentialCompactness potentialOscillation' compactnessAndLine'
  have potentialLimitEquation' : PotentialLimitEquation :=
      potentialLimitEquation potentialCompactness' cellsAndLaplacian'
  have weakLimitDensity' : WeakLimitDensity := weakLimitDensity localMeans' cellsAndLaplacian'
  have killedGreenBounds' : KilledGreenBounds :=
      killedGreenBounds killedWalkGreenBounds' cellsAndLaplacian'
  have killedGreenRegularity' : KilledGreenRegularity :=
      killedGreenRegularity killedGreenBounds' potentialCompactness'
  have killedGreenLimit' : KilledGreenLimit :=
      killedGreenLimit killedGreenBounds' killedGreenRegularity' killedWalkGreenBounds'
        cellsAndLaplacian' compactnessAndLine'
  have killedGreenLine' : KilledGreenLine := killedGreenLine cellsAndLaplacian' compactnessAndLine'
  have potentialEquation' : PotentialEquation :=
      potentialEquation killedWalkGreenBounds' visitDeviation' jumpCountEquation'
        freshAfterStabilization' walkCompletion' arrivalsAsStacks'
  have boxSubsequences' : BoxSubsequences :=
      boxSubsequences killedGreenLimit' killedGreenLine' potentialEquation' potentialCompactness'
        potentialLimitEquation' weakCompactness' cellsAndLaplacian' compactnessAndLine'
  have densityOnPositiveSet' : DensityOnPositiveSet :=
      densityOnPositiveSet potentialEquation' boxSubsequences' smallCubeAverages' weakLimitDensity'
  have emptyOnZeroSet' : EmptyOnZeroSet := emptyOnZeroSet boxSubsequences'
  have obstacleEquation' : ObstacleEquation :=
      obstacleEquation boxSubsequences' densityOnPositiveSet' emptyOnZeroSet' cellsAndLaplacian'
        compactnessAndLine'
  have obstacleUnique' : ObstacleUnique := obstacleUnique obstacleEquation'
  have killedPileLimit' : KilledPileLimit :=
      killedPileLimit boxSubsequences' densityOnPositiveSet' emptyOnZeroSet' obstacleEquation'
        obstacleUnique' compactnessAndLine'
  have annulusCounts' : AnnulusCounts :=
      annulusCounts jumpCountEquation' growthEstimate' growthChain' killedPileLimit'
  have annulusSilent' : AnnulusSilent :=
      annulusSilent jumpCountEquation' restrictionAndTranslation' frozenProcessFacts' frozenDecay'
        annulusCounts'
  have visitedInsideBall' : VisitedInsideBall := visitedInsideBall annulusSilent'
  have wholeLattice' : WholeLattice := wholeLattice jumpCountEquation' legalListSupremum'
      jumpCountSuprema' visitedInsideBall'
  have emittingOffOrigin' : EmittingOffOrigin :=
      emittingOffOrigin obstacleEquation' killedPileLimit'
  have emittingNearOrigin' : EmittingNearOrigin :=
      emittingNearOrigin potentialEquation' obstacleEquation' killedPileLimit'
        killedWalkGreenBounds'
  have weakHeightLimit' : WeakHeightLimit :=
      weakHeightLimit arrivalsAsStacks' cellsAndLaplacian' killedPileLimit' visitedInsideBall'
        wholeLattice'
  exact limitsGiveShape thresholdIsDensity' jumpCountEquation' arrivalsAsStacks' jumpCountSuprema'
      killedPileLimit' visitedInsideBall' wholeLattice' emittingOffOrigin' emittingNearOrigin'
        weakHeightLimit'

end HeightStacks.Shape
