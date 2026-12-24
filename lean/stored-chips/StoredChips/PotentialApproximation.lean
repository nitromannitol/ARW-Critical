import StoredChips.GoodScaleCut
import StoredChips.PotentialNetCut
import ArwStacks.GoodScaleAll
import ArwStacks.PotentialNetAll

/-!
The quadratic approximation at one of boundedly many scales and the net of
potentials, for every alphabet with heights bounded by a positive number.  The steps are those of
the public library, for real fields with values in `[-1, 1]`; only the last step of each statement
is new, for the heights divided by their bound.
-/

namespace HeightStacks

open ArwStacks

theorem SC1_holds : SC1 := fun Ht _ htop =>
  ⟨GoodScale_of_pieces (Ht := Ht) OddExtPotential_of ThirdDiffPoincare_of TorusFourier_of
      (LowHighSplit_of TorusFourier_of)
      (MultiscaleSquare_of ThirdDiffPoincare_of (LowHighSplit_of TorusFourier_of)) QuadSupL2_of
      (L2ToSup_of (NetThird_of NetCompare_of) NetTaylor_of QuadSupL2_of) htop,
    PotentialNet_of_pieces (Ht := Ht) NetExt_of NetCompare_of (NetThird_of NetCompare_of)
      NetTaylor_of NetInterp_of NetGrid_of NetSum_of NetRecords_of
      (NetMultiscale_of NetInterp_of NetGrid_of NetSum_of NetRecords_of) htop⟩

end HeightStacks
