import StoredChipsThreshold.ThresholdFromClaims
import StoredChipsThreshold.InputLaw

/-! The threshold theorem and Proposition 5.2 from the claims with a general input law. The arrows
are those of `StoredChipsThreshold.ThresholdFromClaims`; the Poisson statements are read off. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace HeightStacks.Threshold

/-! ### The Poisson statements -/

theorem ArrivalsAsStacks.of_iid (h : Iid.ArrivalsAsStacks) : ArrivalsAsStacks := fun R d _ =>
  ⟨(h R d).1, (h R d).2.1, (h R d).2.2.1, fun p => (h R d).2.2.2 (poissonMeasure p)⟩

theorem RawEstimate.of_iid (hP : PoissonLaw) (h : Iid.RawEstimate) : RawEstimate :=
    fun R d _ p C₀ δ N hδ =>
  h R d (poissonMeasure p) p (hP p) C₀ δ N hδ

theorem ResponseEstimate.of_iid (hP : PoissonLaw) (h : Iid.ResponseEstimate) : ResponseEstimate :=
    fun d _ B => by
  obtain ⟨C₁, h1, h2⟩ := h d B
  exact ⟨C₁, h1, fun R hR ρ hc p => h2 R hR ρ hc (poissonMeasure p) p (hP p)⟩

theorem GrowthEstimate.of_iid (hP : PoissonLaw) (h : Iid.GrowthEstimate) : GrowthEstimate :=
    fun R d _ ρ hc p =>
  h R d ρ hc (poissonMeasure p) p (hP p)

theorem FixationBelow.of_iid (hP : PoissonLaw) (h : Iid.FixationBelow) : FixationBelow :=
    fun R d _ ρ hc p =>
  h R d ρ hc (poissonMeasure p) p (hP p)

theorem poisson_full {p : ℝ≥0} (hp : 0 < p) (n : ℕ) : poissonMeasure p {n} ≠ 0 := fun h0 => by
  have h := poissonMeasure_real_singleton_pos n hp
  rw [measureReal_def, h0] at h
  simp at h

theorem FixationFailsAbove.of_iid (hP : PoissonLaw) (hC : ConcNonneg) (h : Iid.FixationFailsAbove) :
    FixationFailsAbove :=
  fun R d _ ρ hc p hp => h R d ρ hc (poissonMeasure p) p (hP p)
    (poisson_full (by exact_mod_cast (hC R d ρ hc).trans_lt hp)) hp

/-! ### The theorem -/

/-- **The theorem from the claims.** The claims, those with an input in the general form, imply the
threshold theorem and Proposition 5.2 in the form `FixationThreshold`. -/
theorem threshold_and_fixation_of
    (hP : PoissonLaw) (hC : ConcNonneg)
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
      Iid.InputVisitDeviation)
    (stationaryWeightBound : StationaryFromStored → StationaryWeightBound)
    (boundaryInputCount : RestrictionAndTranslation → BoundaryInputCount)
    (largeJumpCounts : ResidueMixing → FirstStageFills → TwoStagesJumps → StageHeightsIndependent →
      FreshAfterStages → StationaryWeightBound → VisitDeviation → CyclicClasses → WalkCompletion →
      SecondStageVisits → JumpCountEquation → LargeJumpCounts)
    (harmonicExtension : KilledWalkGreenBounds → HarmonicExtension)
    (arrivalsAsStacks : LegalListSupremum → RestrictionAndTranslation → JumpCountEquation →
      Iid.ArrivalsAsStacks)
    (smallCubeAverages : LargeJumpCounts → BoundaryInputCount → JumpCountEquation →
      SmallCubeAverages)
    (rawEstimate : HarmonicExtension → JumpCountEquation → FreshAfterStabilization →
      WalkCompletion → VisitDeviation → Iid.InputVisitDeviation → Iid.ArrivalsAsStacks →
      Iid.RawEstimate)
    (lowerTest : JumpCountEquation → RestrictionAndTranslation → LowerTest)
    (potentialOfSmallMeans : KilledWalkGreenBounds → PotentialOfSmallMeans)
    (limitsUnderFixation : Iid.ArrivalsAsStacks → RestrictionAndTranslation → LowerTest →
      Iid.LimitsUnderFixation)
    (responseEstimate : Iid.RawEstimate → PotentialOfSmallMeans → SmallCubeAverages →
      RestrictionAndTranslation → KilledWalkGreenBounds → HarmonicExtension → Iid.ResponseEstimate)
    (exitDisplacement : KilledWalkGreenBounds → HarmonicExtension → ExitDisplacement)
    (innerExpansion : Iid.ResponseEstimate → LowerTest → Iid.LimitsUnderFixation →
      KilledWalkGreenBounds → HarmonicExtension → Iid.InnerExpansion)
    (upperTest : JumpCountEquation → RestrictionAndTranslation → UpperTest)
    (expansionEverywhere : Iid.InnerExpansion → ExitDisplacement → Iid.RawEstimate →
      Iid.LimitsUnderFixation → KilledWalkGreenBounds → HarmonicExtension → Iid.ExpansionEverywhere)
    (growthEstimate : Iid.ResponseEstimate → UpperTest → KilledWalkGreenBounds → HarmonicExtension →
      JumpCountEquation → Iid.GrowthEstimate)
    (growthChain : GrowthChain)
    (fixationBelow : Iid.ArrivalsAsStacks → Iid.GrowthEstimate → GrowthChain → JumpCountEquation →
      Iid.FixationBelow)
    (fixationFailsAbove : Iid.ExpansionEverywhere → Iid.LimitsUnderFixation → Iid.ArrivalsAsStacks →
      Iid.FixationFailsAbove)
    (thresholdFromFixation : ThresholdFromFixation) :
    StoredChips.ThresholdIsDensity ∧ FixationThreshold := by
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
  have h10b' : Iid.InputVisitDeviation := inputVisitDeviation h10a' h0' t8a'
  have h8c' : StationaryWeightBound := stationaryWeightBound h8b'
  have h11a' : BoundaryInputCount := boundaryInputCount t1d'
  have h9b' : LargeJumpCounts := largeJumpCounts h2b' h3' h6b' h7c' h7d' h8c' h10a' h9a' t1c' h7b'
    t1a'
  have t3a' : HarmonicExtension := harmonicExtension h0'
  have t8b' : Iid.ArrivalsAsStacks := arrivalsAsStacks t8a' t1d' t1a'
  have h11b' : SmallCubeAverages := smallCubeAverages h9b' h11a' t1a'
  have t3b' : Iid.RawEstimate := rawEstimate t3a' t1a' t1b' t1c' h10a' h10b' t8b'
  have t9b' : LowerTest := lowerTest t1a' t1d'
  have t4b1' : PotentialOfSmallMeans := potentialOfSmallMeans h0'
  have t6b1' : Iid.LimitsUnderFixation := limitsUnderFixation t8b' t1d' t9b'
  have t4b2' : Iid.ResponseEstimate := responseEstimate t3b' t4b1' h11b' t1d' h0' t3a'
  have t6a2' : ExitDisplacement := exitDisplacement h0' t3a'
  have t6a1' : Iid.InnerExpansion := innerExpansion t4b2' t9b' t6b1' h0' t3a'
  have t9a' : UpperTest := upperTest t1a' t1d'
  have t6a3' : Iid.ExpansionEverywhere := expansionEverywhere t6a1' t6a2' t3b' t6b1' h0' t3a'
  have t10a' : Iid.GrowthEstimate := growthEstimate t4b2' t9a' h0' t3a' t1a'
  have t10b' : GrowthChain := growthChain
  have t5' : Iid.FixationBelow := fixationBelow t8b' t10a' t10b' t1a'
  have t6b2' : Iid.FixationFailsAbove := fixationFailsAbove t6a3' t6b1' t8b'
  have hT : StoredChips.ThresholdIsDensity :=
    thresholdFromFixation HeightStacks.densityTheorem (FixationBelow.of_iid hP t5')
      (FixationFailsAbove.of_iid hP hC t6b2')
  refine ⟨hT, fun R d _ ν p hν => ⟨fun h => ?_, fun hs h => ?_⟩⟩
  · exact t5' R d _ (hT R d).2.2.2 ν p hν h
  · exact t6b2' R d _ (hT R d).2.2.2 ν p hν hs h

end HeightStacks.Threshold
