/-
Line 126: the derivative of `A_h` in `r`.
-/
import LongRange.Tree.DerivativePieceCore
import LongRange.Tree.ExpansionPiece
import LongRange.Tree.PolynomialPiece

namespace ArwLongrange
namespace StageB

theorem DerivativePiece_holds : DerivativePiece :=
  derivativePiece_of OperatorPiece_holds PolynomialPiece_holds SystemPiece_holds
    ExpansionPiece_holds

end StageB
end ArwLongrange
