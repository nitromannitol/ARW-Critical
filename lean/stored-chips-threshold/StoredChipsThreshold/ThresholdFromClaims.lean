import StoredChipsThreshold.Claims
import StoredChips.Main

/-!
The threshold theorem from its claims. There is one hypothesis for every claim, in the form "the
claims that it uses imply it"; nothing else is assumed. The statement is in the file
`StoredChipsThreshold.Statements` with the density theorem, which is proved
(`HeightStacks.densityTheorem`) and is given here to the last claim, `ThresholdFromFixation`.
-/

namespace HeightStacks.Threshold

/-- `ThresholdFromFixation`. The threshold is the density: this follows from the density theorem and
from what happens on the two sides of the density. -/
def ThresholdFromFixation : Prop :=
  StoredChips.DensityTheorem → FixationBelow → FixationFailsAbove → StoredChips.ThresholdIsDensity

/-- **The theorem from the claims.** The claims imply the threshold theorem. -/
theorem thresholdIsDensity_of
    (jumpCountEquation : JumpCountEquation)
    (legalWithStoredParticles : JumpCountEquation → LegalWithStoredParticles)
    (freshAfterStabilization : JumpCountEquation → FreshAfterStabilization)
    (killedWalkGreenBounds : KilledWalkGreenBounds)
    (storedStabilizationFinite : LegalWithStoredParticles → FreshAfterStabilization →
      JumpCountEquation → StoredStabilizationFinite)
    (characterEquation : KilledWalkGreenBounds → JumpCountEquation → StoredStabilizationFinite →
      CharacterEquation)
    (twoStagesLegal : LegalWithStoredParticles → JumpCountEquation → TwoStagesLegal)
    (walkCompletion : JumpCountEquation → WalkCompletion)
    (secondStageVisits : StoredStabilizationFinite → TwoStagesLegal → WalkCompletion →
      SecondStageVisits)
    (legalListSupremum : JumpCountEquation → LegalListSupremum)
    (visitDeviation : KilledWalkGreenBounds → LegalListSupremum → VisitDeviation)
    (twoStagesJumps : TwoStagesLegal → TwoStagesJumps)
    (fewCharacters : KilledWalkGreenBounds → CharacterEquation → FewCharacters)
    (characterMean : CharacterEquation → StoredStabilizationFinite → JumpCountEquation →
      CharacterMean)
    (heldParticleVisits : KilledWalkGreenBounds → VisitDeviation → WalkCompletion →
      LegalWithStoredParticles → StoredStabilizationFinite → JumpCountEquation → HeldParticleVisits)
    (stageHeightsIndependent : SecondStageVisits → TwoStagesJumps → StoredStabilizationFinite →
      StageHeightsIndependent)
    (firstStageFills : HeldParticleVisits → LegalWithStoredParticles → VisitDeviation →
      WalkCompletion → StoredStabilizationFinite → KilledWalkGreenBounds → FirstStageFills)
    (stationaryStacksHeights : JumpCountEquation → LegalListSupremum → StationaryStacksHeights)
    (residueMixing : CharacterMean → FewCharacters → KilledWalkGreenBounds →
      StoredStabilizationFinite → JumpCountEquation → ResidueMixing)
    (freshAfterStages : StageHeightsIndependent → StoredStabilizationFinite → FreshAfterStages)
    (cyclicClasses : CyclicClasses)
    (stationaryFromStored : StationaryStacksHeights → StationaryFromStored)
    (restrictionAndTranslation : JumpCountEquation → RestrictionAndTranslation)
    (inputVisitDeviation : VisitDeviation → KilledWalkGreenBounds → LegalListSupremum →
      InputVisitDeviation)
    (stationaryWeightBound : StationaryFromStored → StationaryWeightBound)
    (boundaryInputCount : RestrictionAndTranslation → BoundaryInputCount)
    (largeJumpCounts : ResidueMixing → FirstStageFills → TwoStagesJumps → StageHeightsIndependent →
      FreshAfterStages → StationaryWeightBound → VisitDeviation → CyclicClasses → WalkCompletion →
      SecondStageVisits → JumpCountEquation → LargeJumpCounts)
    (harmonicExtension : KilledWalkGreenBounds → HarmonicExtension)
    (arrivalsAsStacks : LegalListSupremum → RestrictionAndTranslation → JumpCountEquation →
      ArrivalsAsStacks)
    (smallCubeAverages : LargeJumpCounts → BoundaryInputCount → JumpCountEquation →
      SmallCubeAverages)
    (rawEstimate : HarmonicExtension → JumpCountEquation → FreshAfterStabilization →
      WalkCompletion → VisitDeviation → InputVisitDeviation → ArrivalsAsStacks → RawEstimate)
    (lowerTest : JumpCountEquation → RestrictionAndTranslation → LowerTest)
    (potentialOfSmallMeans : KilledWalkGreenBounds → PotentialOfSmallMeans)
    (limitsUnderFixation : ArrivalsAsStacks → RestrictionAndTranslation → LowerTest →
      LimitsUnderFixation)
    (responseEstimate : RawEstimate → PotentialOfSmallMeans → SmallCubeAverages →
      RestrictionAndTranslation → KilledWalkGreenBounds → HarmonicExtension → ResponseEstimate)
    (exitDisplacement : KilledWalkGreenBounds → HarmonicExtension → ExitDisplacement)
    (innerExpansion : ResponseEstimate → LowerTest → LimitsUnderFixation → KilledWalkGreenBounds →
      HarmonicExtension → InnerExpansion)
    (upperTest : JumpCountEquation → RestrictionAndTranslation → UpperTest)
    (expansionEverywhere : InnerExpansion → ExitDisplacement → RawEstimate → LimitsUnderFixation →
      KilledWalkGreenBounds → HarmonicExtension → ExpansionEverywhere)
    (growthEstimate : ResponseEstimate → UpperTest → KilledWalkGreenBounds → HarmonicExtension →
      JumpCountEquation → GrowthEstimate)
    (growthChain : GrowthChain)
    (fixationBelow : ArrivalsAsStacks → GrowthEstimate → GrowthChain → JumpCountEquation →
      FixationBelow)
    (fixationFailsAbove : ExpansionEverywhere → LimitsUnderFixation → ArrivalsAsStacks →
      FixationFailsAbove)
    (thresholdFromFixation : ThresholdFromFixation) :
    StoredChips.ThresholdIsDensity := by
  have t1a' : JumpCountEquation := jumpCountEquation
  have h5' : LegalWithStoredParticles := legalWithStoredParticles t1a'
  have t1b' : FreshAfterStabilization := freshAfterStabilization t1a'
  have h0' : KilledWalkGreenBounds := killedWalkGreenBounds
  have h7a' : StoredStabilizationFinite := storedStabilizationFinite h5' t1b' t1a'
  have h1a' : CharacterEquation := characterEquation h0' t1a' h7a'
  have h6a' : TwoStagesLegal := twoStagesLegal h5' t1a'
  have t1c' : WalkCompletion := walkCompletion t1a'
  have h7b' : SecondStageVisits := secondStageVisits h7a' h6a' t1c'
  have t8a' : LegalListSupremum := legalListSupremum t1a'
  have h10a' : VisitDeviation := visitDeviation h0' t8a'
  have h6b' : TwoStagesJumps := twoStagesJumps h6a'
  have h2a' : FewCharacters := fewCharacters h0' h1a'
  have h1b' : CharacterMean := characterMean h1a' h7a' t1a'
  have h4' : HeldParticleVisits := heldParticleVisits h0' h10a' t1c' h5' h7a' t1a'
  have h7c' : StageHeightsIndependent := stageHeightsIndependent h7b' h6b' h7a'
  have h3' : FirstStageFills := firstStageFills h4' h5' h10a' t1c' h7a' h0'
  have h8a' : StationaryStacksHeights := stationaryStacksHeights t1a' t8a'
  have h2b' : ResidueMixing := residueMixing h1b' h2a' h0' h7a' t1a'
  have h7d' : FreshAfterStages := freshAfterStages h7c' h7a'
  have h9a' : CyclicClasses := cyclicClasses
  have h8b' : StationaryFromStored := stationaryFromStored h8a'
  have t1d' : RestrictionAndTranslation := restrictionAndTranslation t1a'
  have h10b' : InputVisitDeviation := inputVisitDeviation h10a' h0' t8a'
  have h8c' : StationaryWeightBound := stationaryWeightBound h8b'
  have h11a' : BoundaryInputCount := boundaryInputCount t1d'
  have h9b' : LargeJumpCounts := largeJumpCounts h2b' h3' h6b' h7c' h7d' h8c' h10a' h9a' t1c' h7b'
    t1a'
  have t3a' : HarmonicExtension := harmonicExtension h0'
  have t8b' : ArrivalsAsStacks := arrivalsAsStacks t8a' t1d' t1a'
  have h11b' : SmallCubeAverages := smallCubeAverages h9b' h11a' t1a'
  have t3b' : RawEstimate := rawEstimate t3a' t1a' t1b' t1c' h10a' h10b' t8b'
  have t9b' : LowerTest := lowerTest t1a' t1d'
  have t4b1' : PotentialOfSmallMeans := potentialOfSmallMeans h0'
  have t6b1' : LimitsUnderFixation := limitsUnderFixation t8b' t1d' t9b'
  have t4b2' : ResponseEstimate := responseEstimate t3b' t4b1' h11b' t1d' h0' t3a'
  have t6a2' : ExitDisplacement := exitDisplacement h0' t3a'
  have t6a1' : InnerExpansion := innerExpansion t4b2' t9b' t6b1' h0' t3a'
  have t9a' : UpperTest := upperTest t1a' t1d'
  have t6a3' : ExpansionEverywhere := expansionEverywhere t6a1' t6a2' t3b' t6b1' h0' t3a'
  have t10a' : GrowthEstimate := growthEstimate t4b2' t9a' h0' t3a' t1a'
  have t10b' : GrowthChain := growthChain
  have t5' : FixationBelow := fixationBelow t8b' t10a' t10b' t1a'
  have t6b2' : FixationFailsAbove := fixationFailsAbove t6a3' t6b1' t8b'
  exact thresholdFromFixation HeightStacks.densityTheorem t5' t6b2'

end HeightStacks.Threshold
