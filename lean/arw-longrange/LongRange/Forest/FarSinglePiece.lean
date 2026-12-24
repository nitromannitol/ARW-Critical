/-
`FarSinglePiece`: the far pairs one of which is a single visit of a tree, from its parts.
-/
import LongRange.Forest.AdaptReadPiece
import LongRange.Forest.DomCausalPiece
import LongRange.Forest.DomLawPiece
import LongRange.Forest.DomPathPiece
import LongRange.Forest.DomPosPiece
import LongRange.Forest.DomReadsPiece
import LongRange.Forest.DomShapePiece
import LongRange.Forest.DomSinglePiece
import LongRange.Forest.FarSingleAsmPiece
import LongRange.Forest.GoodFactsPiece
import LongRange.Forest.PropTreePiece
import LongRange.Forest.Shared
import LongRange.Forest.State
import LongRange.Model.TorusLawPiece

set_option autoImplicit false

namespace ArwLongrange
namespace Forest

open StageB

theorem FarSinglePiece_holds : FarSinglePiece :=
  farSingle_of_parts TorusStepFacts_holds DomReadsPiece_holds DomPosPiece_holds
    DomShapePiece_holds DomPathPiece_holds DomCausalPiece_holds AdaptReadPiece_holds
    DomLawPiece_holds DomSinglePiece_holds PropTreePiece_holds FarSingleAsmPiece_holds
    LinkGoodPiece_holds NewVertexPiece_holds
    (LinkTodoPiece_holds GoodFactsPiece_holds LinkGoodPiece_holds) TorusLawPiece_holds

end Forest
end ArwLongrange
