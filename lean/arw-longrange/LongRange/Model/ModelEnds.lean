import LongRange.Model.RunPiece
import LongRange.Model.ComparisonPiece
import LongRange.Model.ExtendPiece
import LongRange.Model.MonotonePiece
import LongRange.Model.MeasurablePiece
import LongRange.Model.BridgePiece
import LongRange.Model.TorusLawPiece
import LongRange.Model.TorusDominatePiece
import LongRange.Model.KeepLimitPiece
import LongRange.Model.ExhaustPiece
import LongRange.Model.WalkTorusPiece
import LongRange.Model.WalkBoundPiece
import LongRange.WalkMassPiece
import LongRange.StageBLimit

/-!
# The end statement of the part on the model

`ModelEnds`, the hypothesis of the root on the model and the walk, from its proved pieces.
-/

namespace ArwLongrange
namespace StageB

theorem ModelEnds_holds : ModelEnds :=
  ⟨⟨RunPiece_holds, ComparisonPiece_holds, ExtendPiece_holds, MonotonePiece_holds,
      MeasurablePiece_holds, BridgePiece_holds, WalkMassPiece_holds, TorusLawPiece_holds⟩,
    TorusDominatePiece_holds, KeepLimitPiece_holds, ExhaustPiece_holds, WalkTorusPiece_holds,
    WalkBoundPiece_holds⟩

end StageB
end ArwLongrange
