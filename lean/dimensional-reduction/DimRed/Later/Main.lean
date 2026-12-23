/-
The root applied to the proof of every row. The statements of `Statements.lean` hold with no
hypothesis left. Each line gives row `N` of PIECES.md with the type which the root asks for.
-/
module

public import DimRed.Later.Closed

@[expose] public section

namespace DimRed.Later

/-- Terminal reduction near a face, parallel toppling, bounded data, self-similarity, and the
point source in the plane. -/
theorem allStatements :
    (CodimZeroTerminal ∧ CodimZeroAllFaces ∧ RegionLarge) ∧
    (FirstDeviation ∧ DynamicRegion ∧ SquareOnlyCentral) ∧
    (BoundedDataDiff ∧ SecondDiffUnbounded ∧ BoundedSecondDiffFalse) ∧
    SelfSimilarityAll ∧
    (PointSourceFinite ∧ RadUnbounded ∧ OuterAxis ∧ DimReductionBookTwo) :=
  root (libSym := libCubeSym_holds) (libPar := libParabolic_holds) (libRed := libDimRed_holds)
    (libStab := libStabilize_holds)
    (r1 := fun _ => foldNeighbor_holds)
    (r2 := axisAntitone_holds)
    (r3 := lagInequality_holds)
    (r4 := weightedUpper_holds)
    (r5 := upperComparison_holds)
    (r6 := lowerComparison_holds)
    (r7 := selfSimilarityAll_holds)
    (r8 := barrierFar_holds)
    (r9 := barrierLap_holds)
    (r10 := reflectInvariant_holds)
    (r11 := cornerStabilizes_holds)
    (r12 := minPrinciple_holds)
    (r13 := boundedDataDiff_holds)
    (r14a := secondDiffUnbounded_holds)
    (r14b := boundedSecondDiffFalse_holds)
    (r15 := cutSecond_holds)
    (r16 := cutoffFacts_holds)
    (r17 := secondDiffBound_holds)
    (r18 := kernelLap_holds)
    (r19 := cutKernel_holds)
    (r20 := sourceMonotone_holds)
    (r21 := fun h _ => radFacts_holds h)
    (r22 := lowBound_holds)
    (r23 := planarWalk_holds)
    (r24 := binomLower_holds)
    (r25 := massBound_holds)
    (r26 := axisMass_holds)
    (r27 := ringSum_holds)
    (r28 := partsIdentity_holds)
    (r29 := logEstimate_holds)
    (r30 := doubleBound_holds)
    (r31 := growth_holds)
    (r32 := gradient_holds)
    (r32a := sigNonneg_holds)
    (r33 := transverse_holds)
    (r34 := axisFormula_holds)
    (r35 := gapPropagates_holds)
    (r36 := gapGrowth_holds)
    (r37 := gapVanishes_holds)
    (r38 := sigInvariant_holds)
    (r39 := axisHeight_holds)
    (r40 := outerAxis_holds)
    (r41 := fun _ => lineSource_holds)
    (r42 := dimReductionBookTwo_holds)
    (r43 := fun _ => pointSourceFinite_holds)
    (r44 := radUnbounded_holds)
    (r45 := tiltStep_holds)
    (r46 := tiltLemma_holds)
    (r47 := tiltHalfTwo_holds)
    (r48 := tiltHalfStep_holds)
    (r49 := tiltZero_holds)
    (r50 := fun _ => upperBarrier_holds)
    (r51 := edgeBound_holds)
    (r52 := squareLower_holds)
    (r53 := cornerDiffFacts_holds)
    (r54 := centralAll_holds)
    (r55 := lineRec_holds)
    (r56 := formulaStepInner_holds)
    (r57 := formulaStepOuter_holds)
    (r58 := formulaStepStable_holds)
    (r59 := lineDynamic_holds)
    (r60 := cornerZero_holds)
    (r61a := codimZeroTerminal_holds)
    (r61b := codimZeroAllFaces_holds)
    (r61c := regionLarge_holds)
    (r62 := deleteUpper_holds)
    (r63 := lineCompare_holds)
    (r64 := squareTerm_holds)
    (r65 := fun a b c d e f g _ => firstDeviation_holds a b c d e f g)
    (r66 := dynamicRegion_holds)
    (r67 := squareOnlyCentral_holds)

end DimRed.Later
