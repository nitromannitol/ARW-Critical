/-
`GoodScale` from its steps.
-/
import ArwStacks.GsL2ToSup
import ArwStacks.GsLowHighSplit
import ArwStacks.GsMultiscaleSquare
import ArwStacks.GsOddExtPotential
import ArwStacks.GsQuadSupL2
import ArwStacks.GsThirdDiffPoincare
import ArwStacks.GsTorusFourier
import ArwStacks.NetCompare
import ArwStacks.NetTaylor
import ArwStacks.NetThird

namespace ArwStacks

theorem GoodScale_holds : GoodScale :=
  GoodScale_of_pieces OddExtPotential_of ThirdDiffPoincare_of TorusFourier_of
    (LowHighSplit_of TorusFourier_of)
    (MultiscaleSquare_of ThirdDiffPoincare_of (LowHighSplit_of TorusFourier_of)) QuadSupL2_of
    (L2ToSup_of (NetThird_of NetCompare_of) NetTaylor_of QuadSupL2_of)

end ArwStacks
