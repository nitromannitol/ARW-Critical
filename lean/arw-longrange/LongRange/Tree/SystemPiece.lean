/-
Lines 114-123: the linear system of the mean operator.
-/
import LongRange.Tree.SystemCore
import LongRange.Tree.OperatorPiece
import LongRange.Tree.RankPiece

namespace ArwLongrange
namespace StageB

theorem SystemPiece_holds : SystemPiece :=
  SystemPiece_of OperatorPiece_holds RankPiece_holds

end StageB
end ArwLongrange
