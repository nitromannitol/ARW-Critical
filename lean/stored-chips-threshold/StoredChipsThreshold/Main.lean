import StoredChipsThreshold.FixatesOrFails
import StoredChipsThreshold.ThresholdFromInputClaims
import StoredChipsThreshold.JumpCountFacts
import StoredChipsThreshold.FreshUnread
import StoredChipsThreshold.ConcentrationNonneg
import StoredChipsThreshold.VisitDeviation
import StoredChipsThreshold.InputVisitDeviation
import StoredChipsThreshold.CharacterEquation
import StoredChipsThreshold.CharacterMean
import StoredChipsThreshold.FewCharacters
import StoredChipsThreshold.ResidueMixing
import StoredChipsThreshold.HeldParticleVisits
import StoredChipsThreshold.StationaryStacksHeights
import StoredChipsThreshold.StationaryFromStored
import StoredChipsThreshold.StationaryWeightBound
import StoredChipsThreshold.PoissonLaw
import StoredChipsThreshold.KilledWalkGreenBounds
import StoredChipsThreshold.BoundaryInputCount
import StoredChipsThreshold.SmallCubeAverages
import StoredChipsThreshold.FirstStageFills
import StoredChipsThreshold.LegalWithStoredParticles
import StoredChipsThreshold.TwoStagesLegal
import StoredChipsThreshold.TwoStagesJumps
import StoredChipsThreshold.StoredStabilizationFinite
import StoredChipsThreshold.SecondStageVisits
import StoredChipsThreshold.StageHeightsIndependent
import StoredChipsThreshold.FreshAfterStages
import StoredChipsThreshold.CyclicClasses
import StoredChipsThreshold.LargeJumpCounts
import StoredChipsThreshold.GrowthChain
import StoredChipsThreshold.WalkCompletion
import StoredChipsThreshold.PotentialOfSmallMeans
import StoredChipsThreshold.ResponseEstimate
import StoredChipsThreshold.FixationBelow
import StoredChipsThreshold.InnerExpansion
import StoredChipsThreshold.ExitDisplacement
import StoredChipsThreshold.ExpansionEverywhere
import StoredChipsThreshold.LimitsUnderFixation
import StoredChipsThreshold.FixationFailsAbove
import StoredChipsThreshold.ThresholdFromFixation
import StoredChipsThreshold.ArrivalsAsStacks
import StoredChipsThreshold.UpperTest
import StoredChipsThreshold.LowerTest
import StoredChipsThreshold.GrowthEstimate
import StoredChipsThreshold.JumpCountEquation
import StoredChipsThreshold.FreshAfterStabilization
import StoredChipsThreshold.RestrictionAndTranslation
import StoredChipsThreshold.HarmonicExtension
import StoredChipsThreshold.RawEstimate
import StoredChipsThreshold.LegalListSupremum

/-!
# The threshold theorem and the fixation threshold

Every claim of `StoredChipsThreshold.Claims` and `StoredChipsThreshold.InputLaw` is proved in a file
of its own. Here they are put together.
-/

open HeightStacks.Threshold HeightStacks.Threshold.Characters
  HeightStacks.Threshold.FewCharacterSteps
open HeightStacks.Threshold.Mixing HeightStacks.Threshold.SmallCubes

namespace StoredChips.Assembly

/-! ### The claims of the threshold theorem -/

theorem jumpCountEquation : JumpCountEquation := jumpCountEquation_holds
theorem freshAfterStabilization : FreshAfterStabilization :=
    freshAfterStabilization_holds jumpCountEquation
theorem walkCompletion : WalkCompletion := walkCompletion_holds
theorem restrictionAndTranslation : RestrictionAndTranslation := restrictionAndTranslation_holds
theorem legalListSupremum : LegalListSupremum := legalListSupremum_holds
theorem arrivalsAsStacks : Iid.ArrivalsAsStacks := arrivalsAsStacks_holds legalListSupremum
theorem killedWalkGreenBounds : KilledWalkGreenBounds := killedWalkGreenBounds_holds
theorem visitDeviation : VisitDeviation := visitDeviation_holds killedWalkGreenBounds
    legalListSupremum
theorem inputVisitDeviation : Iid.InputVisitDeviation :=
    inputVisitDeviation_holds killedWalkGreenBounds legalListSupremum
theorem legalWithStoredParticles : LegalWithStoredParticles := legalWithStoredParticles_holds
theorem storedStabilizationFinite : StoredStabilizationFinite :=
    storedStabilizationFinite_holds jumpCountEquation
theorem characterEquation : CharacterEquation :=
    characterEquation_holds jumpCountEquation storedStabilizationFinite
theorem twoStagesLegal : TwoStagesLegal := twoStagesLegal_holds legalWithStoredParticles
theorem twoStagesJumps : TwoStagesJumps := twoStagesJumps_holds twoStagesLegal
theorem secondStageVisits : SecondStageVisits := secondStageVisits_holds storedStabilizationFinite
theorem stageHeightsIndependent : StageHeightsIndependent := stageHeightsIndependent_holds
theorem freshAfterStages : FreshAfterStages := freshAfterStages_holds storedStabilizationFinite
theorem fewCharacters : FewCharacters := fewCharacters_holds killedWalkGreenBounds characterEquation
theorem characterMean : CharacterMean := characterMean_holds storedStabilizationFinite
    jumpCountEquation
theorem residueMixing : ResidueMixing := residueMixing_holds characterMean fewCharacters
    killedWalkGreenBounds jumpCountEquation
theorem heldParticleVisits : HeldParticleVisits :=
    heldParticleVisits_holds killedWalkGreenBounds visitDeviation storedStabilizationFinite
theorem firstStageFills : FirstStageFills := firstStageFills_holds heldParticleVisits visitDeviation
    walkCompletion storedStabilizationFinite killedWalkGreenBounds
theorem stationaryWeightBound : StationaryWeightBound :=
    stationaryWeightBound_holds (stationaryFromStored_holds stationaryStacksHeights_holds)
theorem cyclicClasses : CyclicClasses := cyclicClasses_holds
theorem largeJumpCounts : LargeJumpCounts := largeJumpCounts_holds residueMixing firstStageFills
    twoStagesJumps stageHeightsIndependent freshAfterStages stationaryWeightBound visitDeviation
    cyclicClasses walkCompletion secondStageVisits
theorem boundaryInputCount : BoundaryInputCount :=
    boundaryInputCount_holds restrictionAndTranslation
theorem smallCubeAverages : SmallCubeAverages :=
    smallCubeAverages_holds largeJumpCounts boundaryInputCount jumpCountEquation
theorem harmonicExtension : HarmonicExtension := harmonicExtension_holds killedWalkGreenBounds
theorem rawEstimate : Iid.RawEstimate := rawEstimate_holds harmonicExtension jumpCountEquation
    freshAfterStabilization walkCompletion visitDeviation inputVisitDeviation arrivalsAsStacks
theorem potentialOfSmallMeans : PotentialOfSmallMeans :=
    potentialOfSmallMeans_holds killedWalkGreenBounds
theorem responseEstimate : Iid.ResponseEstimate :=
    responseEstimate_holds rawEstimate potentialOfSmallMeans smallCubeAverages killedWalkGreenBounds
    harmonicExtension
theorem upperTest : UpperTest := upperTest_holds jumpCountEquation restrictionAndTranslation
theorem growthEstimate : Iid.GrowthEstimate :=
    growthEstimate_holds responseEstimate upperTest killedWalkGreenBounds harmonicExtension
    jumpCountEquation

end StoredChips.Assembly

namespace StoredChips

open StoredChips.Assembly

/-- The threshold theorem and the fixation threshold for every law of the input. -/
theorem threshold_and_fixation : ThresholdIsDensity ∧ FixationThreshold :=
  threshold_and_fixation_of poissonLaw_holds concNonneg_holds
    (jumpCountEquation := jumpCountEquation)
    (legalWithStoredParticles := fun _ => legalWithStoredParticles)
    (freshAfterStabilization := freshAfterStabilization_holds)
    (killedWalkGreenBounds := killedWalkGreenBounds)
    (storedStabilizationFinite := fun _ _ => storedStabilizationFinite_holds)
    (characterEquation := fun _ => characterEquation_holds)
    (twoStagesLegal := fun h _ => twoStagesLegal_holds h)
    (walkCompletion := fun _ => walkCompletion)
    (secondStageVisits := fun h _ _ => secondStageVisits_holds h)
    (legalListSupremum := fun _ => legalListSupremum)
    (visitDeviation := visitDeviation_holds)
    (twoStagesJumps := twoStagesJumps_holds)
    (fewCharacters := fewCharacters_holds)
    (characterMean := fun _ => characterMean_holds)
    (heldParticleVisits := fun a b _ _ c _ => heldParticleVisits_holds a b c)
    (stageHeightsIndependent := fun _ _ _ => stageHeightsIndependent)
    (firstStageFills := fun a _ => firstStageFills_holds a)
    (stationaryStacksHeights := fun _ _ => stationaryStacksHeights_holds)
    (residueMixing := fun a b c _ => residueMixing_holds a b c)
    (freshAfterStages := fun _ => freshAfterStages_holds)
    (cyclicClasses := cyclicClasses)
    (stationaryFromStored := stationaryFromStored_holds)
    (restrictionAndTranslation := fun _ => restrictionAndTranslation)
    (inputVisitDeviation := fun _ => inputVisitDeviation_holds)
    (stationaryWeightBound := stationaryWeightBound_holds)
    (boundaryInputCount := boundaryInputCount_holds)
    (largeJumpCounts := fun a b c d e f g h i j _ => largeJumpCounts_holds a b c d e f g h i j)
    (harmonicExtension := harmonicExtension_holds)
    (arrivalsAsStacks := fun a _ _ => arrivalsAsStacks_holds a)
    (smallCubeAverages := smallCubeAverages_holds)
    (rawEstimate := rawEstimate_holds)
    (lowerTest := lowerTest_holds)
    (potentialOfSmallMeans := potentialOfSmallMeans_holds)
    (limitsUnderFixation := limitsUnderFixation_holds)
    (responseEstimate := fun a b c _ => responseEstimate_holds a b c)
    (exitDisplacement := exitDisplacement_holds)
    (innerExpansion := fun a _ => innerExpansion_holds a)
    (upperTest := upperTest_holds)
    (expansionEverywhere := fun a b c d e _ => expansionEverywhere_holds a b c d e)
    (growthEstimate := growthEstimate_holds)
    (growthChain := growthChain_holds)
    (fixationBelow := fixationBelow_holds)
    (fixationFailsAbove := fixationFailsAbove_holds)
    (thresholdFromFixation := thresholdFromFixation_holds)

/-- The fixation threshold in full: above it fixation fails almost surely. -/
theorem fixation_threshold_full : FixationThresholdFull :=
  fixationThresholdFull_of threshold_and_fixation.2 fixatesOrFails_holds

end StoredChips
