/-
The net of potentials, put together from its steps.
-/
import ArwStacks.PotentialNetCut
import ArwStacks.NetExt
import ArwStacks.NetCompare
import ArwStacks.NetThird
import ArwStacks.NetTaylor
import ArwStacks.NetInterp
import ArwStacks.NetGrid
import ArwStacks.NetSum
import ArwStacks.NetRecords
import ArwStacks.NetMultiscale

namespace ArwStacks

theorem PotentialNet_holds : PotentialNet :=
  PotentialNet_of_pieces NetExt_of NetCompare_of (NetThird_of NetCompare_of) NetTaylor_of
    NetInterp_of NetGrid_of NetSum_of NetRecords_of
    (NetMultiscale_of NetInterp_of NetGrid_of NetSum_of NetRecords_of)

end ArwStacks
