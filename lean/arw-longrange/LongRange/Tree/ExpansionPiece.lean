/-
Line 126: the expansion of `A_h`.
-/
import LongRange.Tree.ExpansionPieceCore
import LongRange.Tree.SystemPiece

namespace ArwLongrange
namespace StageB

theorem ExpansionPiece_holds : ExpansionPiece :=
  expansionPiece_of OperatorPiece_holds RankPiece_holds SystemPiece_holds

end StageB
end ArwLongrange
