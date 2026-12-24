/-
`FarFirstPiece`: the first bound of `eq:far`, from its parts.
-/
import LongRange.Forest.FarFirstAsmPiece
import LongRange.Forest.FirstChargePiece
import LongRange.Forest.FirstNearPiece
import LongRange.Forest.FirstPickPiece
import LongRange.Forest.FirstSplitPiece
import LongRange.Forest.FreshVisitPiece
import LongRange.Forest.GoodFactsPiece
import LongRange.Forest.State
import LongRange.Model.TorusLawPiece

set_option autoImplicit false

namespace ArwLongrange
namespace Forest

open StageB

theorem FarFirstPiece_holds : FarFirstPiece :=
  farFirst_of_parts FirstSplitPiece_holds FirstNearPiece_holds FirstChargePiece_holds
    FirstPickPiece_holds FreshVisitPiece_holds FarFirstAsmPiece_holds LinkGoodPiece_holds
    NewVertexPiece_holds (LinkTodoPiece_holds GoodFactsPiece_holds LinkGoodPiece_holds)
    TorusLawPiece_holds

end Forest
end ArwLongrange
