import LongRange.StageBRoot
import LongRange.ShortClose
import LongRange.Model.ModelEnds
import LongRange.StageBClosed
import LongRange.StageBBridgeClosed
import LongRange.StageBForestClosed
import LongRange.StageBReleaseClosed
import LongRange.StageBSeedClosed
import LongRange.Ident.RootEnd
import LongRange.Ident.SeedIdentEnd
import LongRange.Ident.StrongLinkPiece
import LongRange.Ident.TreeAllPiece
import LongRange.Ident.TreeSecondPiece
import LongRange.Ident.WindowPiece
import LongRange.Tree.TreeNewPiece
import LongRange.StageBLimitClosed

/-!
# The long-range walk, second stage: the two theorems

`MainStatement` and `ScaleStatement`, with no hypothesis: every part of the root is proved.
-/

namespace ArwLongrange
namespace StageB

theorem mainAndScale_holds : MainStatement ∧ ScaleStatement :=
  mainAndScale_of_blocks Short.BelowOne_holds ModelEnds_holds
    ⟨RankEnd_holds, AugEnd_holds, AhEnd_holds, RootSeries_holds, SeedEnds_holds⟩
    BridgeEnd_holds Release.ReleaseBlock_holds Forest.ForestEnd_holds RootEnd_holds
    SeedIdentEnd_holds TreeNewPiece_holds TreeAllPiece_holds WindowPiece_holds
    TreeSecondPiece_holds StrongLinkPiece_holds LimitsEnd_holds TransferEnd_holds

end StageB
end ArwLongrange
