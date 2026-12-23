/-
The self-similarity clause and its steps with no premise left open.
-/
module

public import DimRed.Later.FoldNeighbor
public import DimRed.Later.AxisAntitone
public import DimRed.Later.LagInequality
public import DimRed.Later.WeightedUpper
public import DimRed.Later.UpperComparison
public import DimRed.Later.LowerComparison
public import DimRed.Later.SelfSimilarity

@[expose] public section

namespace DimRed.Later

theorem axisAntitone_closed : AxisAntitone := axisAntitone_holds foldNeighbor_holds

theorem lagInequality_closed : LagInequality :=
  lagInequality_holds axisAntitone_closed foldNeighbor_holds

theorem weightedUpper_closed : WeightedUpper :=
  weightedUpper_holds lagInequality_closed foldNeighbor_holds

theorem upperComparison_closed : UpperComparison :=
  upperComparison_holds weightedUpper_closed

theorem lowerComparison_closed : LowerComparison :=
  lowerComparison_holds axisAntitone_closed foldNeighbor_holds

theorem selfSimilarityAll_closed : SelfSimilarityAll :=
  selfSimilarityAll_holds upperComparison_closed lowerComparison_closed

end DimRed.Later
