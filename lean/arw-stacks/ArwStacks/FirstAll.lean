/-
`FirstARW` and `FirstSSM` from the proved steps, with two hypotheses,
`GoodScale` and `PotentialNet`.
-/
import ArwStacks.FirstRoot
import ArwStacks.TestProof
import ArwStacks.StatRelabel
import ArwStacks.GridTranslate
import ArwStacks.FirstStatProb
import ArwStacks.FirstLawMoved
import ArwStacks.FirstBadMoved
import ArwStacks.FirstPolyCover
import ArwStacks.FirstSubFit
import ArwStacks.FirstTiles
import ArwStacks.FirstClassBound
import ArwStacks.FirstScale
import ArwStacks.FirstNumbers
import ArwStacks.FirstMassBounds
import ArwStacks.FirstLimit

open MeasureTheory Filter Matrix
open ArwMonotonicity ArwDensity
open scoped ENNReal Topology Classical

namespace ArwStacks

open Fi

private theorem first_both (hGood : GoodScale) (hNet : PotentialNet) : FirstARWAll ∧ FirstSSM :=
  First_of hGood TestARW_holds TestSSM_holds hNet StatRelabel_holds GridTranslate_holds
    StatProb_of LawMoved_of BadMoved_of PolyCover_of SubFit_of Tiles_of ClassBound_of
    ScaleBound_holds Numbers_of MassBounds_of Limit_of

theorem FirstARWAll_holds (hGood : GoodScale) (hNet : PotentialNet) : FirstARWAll :=
  (first_both hGood hNet).1

theorem FirstSSM_holds (hGood : GoodScale) (hNet : PotentialNet) : FirstSSM :=
  (first_both hGood hNet).2

end ArwStacks
