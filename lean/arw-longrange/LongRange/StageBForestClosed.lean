/- The end statement of the part on the forest, from its rows. -/
import LongRange.WalkMassPiece
import LongRange.Model.WalkShiftPiece
import LongRange.Model.WalkTorusPiece
import LongRange.Model.MeasurablePiece
import LongRange.Forest.OneTreePiece
import LongRange.Forest.LastPiece
import LongRange.Forest.MeanLinearPiece
import LongRange.Forest.VisitPotPiece
import LongRange.Forest.ChildPotPiece
import LongRange.Forest.StateBoundPiece
import LongRange.Forest.GoodFactsPiece
import LongRange.Forest.ForestBasicPiece
import LongRange.Forest.TryCountPiece
import LongRange.Forest.CoinPiece
import LongRange.Forest.ThirdBoundPiece
import LongRange.Forest.LinkPiece
import LongRange.Forest.MeasurablePiece
import LongRange.Forest.MarkovPiece
import LongRange.Forest.SplitSetsPiece
import LongRange.Forest.FarFirstPiece
import LongRange.Forest.FarMiddlePiece
import LongRange.Forest.FarThirdPiece
import LongRange.Forest.FarSinglePiece
import LongRange.Forest.LocalPiece
import LongRange.Forest.ResidualPiece
import LongRange.Forest.CombinePiece

set_option autoImplicit false

namespace ArwLongrange
namespace Forest

open StageB

/-- **The end statement of the part on the forest**. -/
theorem ForestEnd_holds : ForestEnd :=
  forestEnd_of_pieces WalkMassPiece_holds WalkShiftPiece_holds WalkTorusPiece_holds
    OneTreePiece_holds LastPiece_holds MeanLinearPiece_holds VisitPotPiece_holds
    ChildPotPiece_holds StateBoundPiece_holds GoodFactsPiece_holds ForestBasicPiece_holds
    TryCountPiece_holds CoinPiece_holds ThirdBoundPiece_holds LinkPiece_holds
    MeasurablePiece_holds MarkovPiece_holds SplitSetsPiece_holds FarFirstPiece_holds
    FarMiddlePiece_holds FarThirdPiece_holds FarSinglePiece_holds LocalPiece_holds
    ResidualPiece_holds CombinePiece_holds

end Forest
end ArwLongrange
