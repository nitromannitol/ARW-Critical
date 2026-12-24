/-
The local rewards have mean `a_f` times the mean number of reached sites, up to the far third
moment.
-/
import LongRange.Forest.LocalPieceCore
import LongRange.Forest.Shared
import LongRange.Forest.State

namespace ArwLongrange
namespace Forest

theorem LocalPiece_holds : LocalPiece :=
  local_of_facts LinkGoodPiece_holds NewVertexPiece_holds TorusStepFacts_holds
    (TreeSumFacts_holds LinkGoodPiece_holds NewVertexPiece_holds)

end Forest
end ArwLongrange
