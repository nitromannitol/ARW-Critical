/- The estimate for one tree, from the pieces on the forest. -/
import LongRange.Forest.LastPiece
import LongRange.Forest.MeanLinearPiece
import LongRange.Forest.VisitPotPiece
import LongRange.Forest.ChildPotPiece
import LongRange.Forest.StateBoundPiece
import LongRange.Forest.SumPresentPiece
import LongRange.Forest.SumRewardPiece
import LongRange.Forest.GroupMeanPiece
import LongRange.Forest.DeliverModelPiece
import LongRange.Forest.ForestBasicPiece
import LongRange.Forest.GoodFactsPiece
import LongRange.Forest.StarPiece
import LongRange.Forest.DeltaPiece
import LongRange.Forest.SplitPiece
import LongRange.Forest.TryCountPiece
import LongRange.Forest.ChargePiece

namespace ArwLongrange.Forest

/-- **The estimate for one tree.** -/
theorem OneTreePiece_holds : OneTreePiece :=
  oneTree_of_pieces LastPiece_holds MeanLinearPiece_holds VisitPotPiece_holds ChildPotPiece_holds
    StateBoundPiece_holds SumPresentPiece_holds SumRewardPiece_holds GroupMeanPiece_holds
    DeliverModelPiece_holds ForestBasicPiece_holds GoodFactsPiece_holds StarPiece_holds
    DeltaPiece_holds SplitPiece_holds TryCountPiece_holds ChargePiece_holds

end ArwLongrange.Forest
