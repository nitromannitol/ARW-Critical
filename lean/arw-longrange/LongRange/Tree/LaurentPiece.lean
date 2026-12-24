/-
Lines 117-123: the Laurent approximation in `p`.
-/
import LongRange.Tree.LaurentPieceCore
import LongRange.Tree.SystemPiece
import LongRange.Tree.PolynomialPiece

namespace ArwLongrange
namespace StageB

theorem LaurentPiece_holds : LaurentPiece :=
  Laurent_of RankPiece_holds PolynomialPiece_holds OperatorPiece_holds SystemPiece_holds

end StageB
end ArwLongrange
