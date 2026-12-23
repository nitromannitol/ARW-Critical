/-
The self-similarity of the counts, from the two comparisons.
-/
module

public import DimRed.Later.Pieces

@[expose] public section

namespace DimRed.Later

open LatticeProb DimRed

theorem selfSimilarityAll_holds (hU : UpperComparison) (hL : LowerComparison) :
    SelfSimilarityAll := by
  intro d _ k N j hj hjM t ht x hx hblock
  exact le_antisymm (hU d k N j hj hjM t ht x hx hblock) (hL d k N j hj hjM t x hx hblock)

end DimRed.Later
