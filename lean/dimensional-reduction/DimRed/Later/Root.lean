/-
The statements of `Statements.lean` follow from the intermediate statements of `Pieces.lean` and
`Pieces2.lean`, taken as hypotheses, and from four theorems of the library. No intermediate
statement is proved in this file; the other files of this folder prove them.
-/
module

public import DimRed.Later.Pieces
public import DimRed.Later.Pieces2

@[expose] public section

namespace DimRed.Later

open LatticeProb DimRed

/-! ## Library theorems, as hypotheses of their types

The definitions that `Statements.lean` does not copy (the symmetric pile, the sorted simplex,
the supremum norm) are written out. `podo` is a definition. -/

/-- `DimRed.odo_cubeSym`, Dynamic-Dimensional-Reduction, Support/Symmetry.lean. -/
def LibCubeSym : Prop :=
  ∀ (d N : ℕ) (s₀ : Site d → ℤ),
    (∀ (π : Equiv.Perm (Fin d)) (ε : Fin d → Bool) (x : Site d), s₀ (cubeSym d N π ε x) = s₀ x) →
    ∀ (t : ℕ) (π : Equiv.Perm (Fin d)) (ε : Fin d → Bool) (x : Site d),
      odo d N s₀ t (cubeSym d N π ε x) = odo d N s₀ t x

/-- `DimRed.parabolic_comparison`, Dynamic-Dimensional-Reduction, MainTheorems.lean. -/
def LibParabolic : Prop :=
  ∀ (d N : ℕ), 1 ≤ d → ∀ s₀ : Site d → ℤ,
    (∀ y, inCube d N y → s₀ y ≤ 2 * (2 * (d : ℤ)) - 1) →
    (∀ (t : ℕ) (x : Site d), inCube d N x →
        (-(2 * (d : ℤ)) * odo d N s₀ (t + 1) x + nbrSum (odo d N s₀ t) x) + s₀ x
          ≤ 2 * (d : ℤ) - 1) ∧
      ∀ u : ℕ → Site d → ℤ, (∀ t y, 0 ≤ u t y) → (∀ t y, ¬ inCube d N y → u t y = 0) →
        (∀ (t : ℕ) (y : Site d), inCube d N y →
            (-(2 * (d : ℤ)) * u (t + 1) y + nbrSum (u t) y) + s₀ y ≤ 2 * (d : ℤ) - 1) →
        ∀ (t : ℕ) (y : Site d), odo d N s₀ t y ≤ u t y

/-- `DimRed.dimensional_reduction`, Dynamic-Dimensional-Reduction, MainTheorems.lean. -/
def LibDimRed : Prop :=
  ∀ (N d : ℕ), 1 ≤ N → 1 ≤ d → ∀ t : ℕ, 1 ≤ t → ∀ x : Site d,
    ((∀ i : Fin d, 1 ≤ x i ∧ x i ≤ (sideHalf N : ℤ)) ∧ ∀ i j : Fin d, i ≤ j → x j ≤ x i) →
    odoUnif (d + 1) N t (Fin.snoc x 1) = odoUnif d N t x

/-- `LatticeProb.Sandpile.fdbr_podo_stabilizes`, Lattice-Probability,
Sandpile/FdBR/Stabilize.lean. -/
def LibStabilize : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ (N : ℕ) (s0 : Site d → ℤ),
    (∀ x, s0 x = (2 * (d : ℤ) - 2) + (N : ℤ) * Sandpile.dirac 0 x) →
    ∃ T : ℕ, (∀ t : ℕ, T ≤ t → Sandpile.podo s0 t = Sandpile.podo s0 T) ∧
      (∀ x : Site d, s0 x + Sandpile.lap (Sandpile.podo s0 T) x < 2 * (d : ℤ)) ∧
      ∃ K : ℕ, ∀ x : Site d,
        K ≤ (Finset.univ.sup fun i => (x i).natAbs) → Sandpile.podo s0 T x = 0

/-! ## The root -/

/-- The statements of `Statements.lean`, in five groups: terminal reduction near a face,
parallel toppling, bounded data, self-similarity, the point source in the plane.
The hypothesis `rN` is row `N` of PIECES.md. -/
theorem root
    (libSym : LibCubeSym) (libPar : LibParabolic) (libRed : LibDimRed) (libStab : LibStabilize)
    -- block 1: self-similarity and bounded data
    (r1 : LibCubeSym → FoldNeighbor)
    (r2 : FoldNeighbor → AxisAntitone)
    (r3 : AxisAntitone → FoldNeighbor → LagInequality)
    (r4 : LagInequality → FoldNeighbor → WeightedUpper)
    (r5 : WeightedUpper → UpperComparison)
    (r6 : AxisAntitone → FoldNeighbor → LowerComparison)
    (r7 : UpperComparison → LowerComparison → SelfSimilarityAll)
    (r8 : BarrierFar)
    (r9 : BarrierFar → BarrierLap)
    (r10 : ReflectInvariant)
    (r11 : CornerStabilizes)
    (r12 : MinPrinciple)
    (r13 : ReflectInvariant → CornerStabilizes → BarrierLap → MinPrinciple → BoundedDataDiff)
    (r14a : BoundedDataDiff → CornerStabilizes → SecondDiffUnbounded)
    (r14b : BoundedDataDiff → CornerStabilizes → BoundedSecondDiffFalse)
    -- block 2: the point source
    (r15 : CutoffFacts → SecondDiffBound → CutSecond)
    (r16 : CutoffFacts)
    (r17 : SecondDiffBound)
    (r18 : KernelLap)
    (r19 : KernelLap → CutoffFacts → CutSecond → CutKernel)
    (r20 : SourceMonotone)
    (r21 : SourceMonotone → LibStabilize → RadFacts)
    (r22 : RadFacts → SourceMonotone → LowBound)
    (r23 : PlanarWalk)
    (r24 : BinomLower)
    (r25 : PlanarWalk → BinomLower → MassBound)
    (r26 : MassBound → RadFacts → AxisMass)
    (r27 : RingSum)
    (r28 : PartsIdentity)
    (r29 : CutKernel → AxisMass → RingSum → PartsIdentity → LowBound → RadFacts → MassBound →
      LogEstimate)
    (r30 : LogEstimate → SourceMonotone → RadFacts → MassBound → DoubleBound)
    (r31 : SourceMonotone → RadFacts → Growth)
    (r32 : DoubleBound → MinPrinciple → SourceMonotone → RadFacts → SigNonneg → Gradient)
    (r32a : SigNonneg)
    (r33 : Growth → Gradient → LogEstimate → SourceMonotone → RadFacts → Transverse)
    (r34 : RadFacts → LowBound → SourceMonotone → AxisFormula)
    (r35 : RadFacts → SourceMonotone → GapPropagates)
    (r36 : RadFacts → SourceMonotone → GapGrowth)
    (r37 : GapPropagates → GapGrowth → RadFacts → GapVanishes)
    (r38 : SourceMonotone → SigInvariant)
    (r39 : RadFacts → SourceMonotone → AxisHeight)
    (r40 : Transverse → AxisFormula → GapVanishes → AxisHeight → SigInvariant → OuterAxis)
    (r41 : LibStabilize → LineSource)
    (r42 : OuterAxis → LineSource → SigInvariant → RadFacts → DimReductionBookTwo)
    (r43 : LibStabilize → PointSourceFinite)
    (r44 : PointSourceFinite → RadFacts → RadUnbounded)
    -- block 3: terminal reduction near a face, then parallel toppling
    (r45 : TiltStep)
    (r46 : TiltStep → TiltLemma)
    (r47 : TiltLemma → TiltHalfTwo)
    (r48 : TiltLemma → TiltHalfStep)
    (r49 : TiltLemma → TiltZero)
    (r50 : LibParabolic → UpperBarrier)
    (r51 : AxisAntitone → UpperBarrier → LibCubeSym → EdgeBound)
    (r52 : MinPrinciple → UpperBarrier → SquareLower)
    (r53 : UpperBarrier → EdgeBound → SquareLower → CornerDiffFacts)
    (r54 : LibDimRed → LibCubeSym → CentralAll)
    (r55 : FoldNeighbor → LineRec)
    (r56 : FormulaStepInner)
    (r57 : FormulaStepOuter)
    (r58 : FormulaStepStable)
    (r59 : LineRec → FormulaStepInner → FormulaStepOuter → FormulaStepStable → LineDynamic)
    (r60 : CornerDiffFacts → TiltHalfTwo → TiltHalfStep → TiltZero → CentralAll → LineDynamic →
      CornerZero)
    (r61a : CornerZero → CentralAll → LineDynamic → LibCubeSym → CodimZeroTerminal)
    (r61b : CornerZero → CentralAll → LineDynamic → LibCubeSym → CodimZeroAllFaces)
    (r61c : CornerZero → CentralAll → LineDynamic → LibCubeSym → RegionLarge)
    (r62 : DeleteUpper)
    (r63 : LineDynamic → LineCompare)
    (r64 : LineDynamic → DeleteUpper → SquareTerm)
    (r65 : LowerComparison → CentralAll → DeleteUpper → LineCompare → SquareTerm → AxisAntitone →
      LineDynamic → LibCubeSym → FirstDeviation)
    (r66 : FirstDeviation → LineCompare → FoldNeighbor → DynamicRegion)
    (r67 : SquareTerm → LineDynamic → CentralAll → DeleteUpper → LineCompare → FirstDeviation →
      SquareOnlyCentral) :
    (CodimZeroTerminal ∧ CodimZeroAllFaces ∧ RegionLarge) ∧
    (FirstDeviation ∧ DynamicRegion ∧ SquareOnlyCentral) ∧
    (BoundedDataDiff ∧ SecondDiffUnbounded ∧ BoundedSecondDiffFalse) ∧
    SelfSimilarityAll ∧
    (PointSourceFinite ∧ RadUnbounded ∧ OuterAxis ∧ DimReductionBookTwo) := by
  -- shared and block 1
  have fold : FoldNeighbor := r1 libSym
  have anti : AxisAntitone := r2 fold
  have lag : LagInequality := r3 anti fold
  have upper : UpperComparison := r5 (r4 lag fold)
  have lower : LowerComparison := r6 anti fold
  have selfSim : SelfSimilarityAll := r7 upper lower
  have barrier : BarrierLap := r9 r8
  have bdd : BoundedDataDiff := r13 r10 r11 barrier r12
  have unb : SecondDiffUnbounded := r14a bdd r11
  have bsd : BoundedSecondDiffFalse := r14b bdd r11
  -- block 2
  have cutSecond : CutSecond := r15 r16 r17
  have cutKernel : CutKernel := r19 r18 r16 cutSecond
  have rf : RadFacts := r21 r20 libStab
  have low : LowBound := r22 rf r20
  have mass : MassBound := r25 r23 r24
  have axisMass : AxisMass := r26 mass rf
  have logE : LogEstimate := r29 cutKernel axisMass r27 r28 low rf mass
  have dbl : DoubleBound := r30 logE r20 rf mass
  have growth : Growth := r31 r20 rf
  have grad : Gradient := r32 dbl r12 r20 rf r32a
  have trans : Transverse := r33 growth grad logE r20 rf
  have axisF : AxisFormula := r34 rf low r20
  have gapV : GapVanishes := r37 (r35 rf r20) (r36 rf r20) rf
  have sigI : SigInvariant := r38 r20
  have axisH : AxisHeight := r39 rf r20
  have outer : OuterAxis := r40 trans axisF gapV axisH sigI
  have line : LineSource := r41 libStab
  have book : DimReductionBookTwo := r42 outer line sigI rf
  have finite : PointSourceFinite := r43 libStab
  have radU : RadUnbounded := r44 finite rf
  -- block 3
  have tilt : TiltLemma := r46 r45
  have barrierU : UpperBarrier := r50 libPar
  have edge : EdgeBound := r51 anti barrierU libSym
  have square : SquareLower := r52 r12 barrierU
  have facts : CornerDiffFacts := r53 barrierU edge square
  have central : CentralAll := r54 libRed libSym
  have lineDyn : LineDynamic := r59 (r55 fold) r56 r57 r58
  have corner : CornerZero :=
    r60 facts (r47 tilt) (r48 tilt) (r49 tilt) central lineDyn
  have lineCmp : LineCompare := r63 lineDyn
  have sqTerm : SquareTerm := r64 lineDyn r62
  have first : FirstDeviation :=
    r65 lower central r62 lineCmp sqTerm anti lineDyn libSym
  have dynR : DynamicRegion := r66 first lineCmp fold
  have onlyC : SquareOnlyCentral := r67 sqTerm lineDyn central r62 lineCmp first
  exact ⟨⟨r61a corner central lineDyn libSym, r61b corner central lineDyn libSym,
      r61c corner central lineDyn libSym⟩,
    ⟨first, dynR, onlyC⟩, ⟨bdd, unb, bsd⟩, selfSim, ⟨finite, radU, outer, book⟩⟩

end DimRed.Later
