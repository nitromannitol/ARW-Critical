/- The end statements of the limits and of the transfer to the threshold, each from its rows. -/
import LongRange.Limit.ArrivalsPiece
import LongRange.Limit.PLimitPiece
import LongRange.Limit.PLimitFarPiece
import LongRange.Limit.VolumePiece
import LongRange.Limit.BoxStepPiece
import LongRange.Limit.WalkLimitPiece
import LongRange.Limit.RootLimitPiece
import LongRange.Limit.NearLimitPiece
import LongRange.Limit.NearRootPiece
import LongRange.Limit.FarLimitPiece
import LongRange.Limit.FarRootPiece
import LongRange.Limit.RangesPiece
import LongRange.Limit.ThetaMonoPiece
import LongRange.Limit.LocPiece
import LongRange.Limit.SecondOrderPiece
import LongRange.Limit.AllOrdersPiece
import LongRange.Limit.MeanFieldPiece
import LongRange.Limit.TailPiece
import LongRange.Limit.CriticalTailPiece
import LongRange.Limit.CriticalSurvivalPiece

namespace ArwLongrange
namespace StageB

/-- **`eq:sus` and `eq:loc`**, from the ends of the blocks before. -/
theorem LimitsEnd_holds : LimitsEnd :=
  limitsEnd_of_pieces ArrivalsPiece_holds PLimitPiece_holds PLimitFarPiece_holds VolumePiece_holds
    BoxStepPiece_holds WalkLimitPiece_holds RootLimitPiece_holds NearLimitPiece_holds
    NearRootPiece_holds FarLimitPiece_holds FarRootPiece_holds RangesPiece_holds
    ThetaMonoPiece_holds LocPiece_holds

/-- **The transfer to `ρ_⋆`** (lines 303 and 313). -/
theorem TransferEnd_holds : TransferEnd :=
  transferEnd_of_pieces SecondOrderPiece_holds AllOrdersPiece_holds ThetaMonoPiece_holds
    MeanFieldPiece_holds TailPiece_holds CriticalTailPiece_holds CriticalSurvivalPiece_holds

end StageB
end ArwLongrange
