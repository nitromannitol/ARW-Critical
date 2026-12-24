/-
Line 130: the root of `A_h` at `p = 1`.
-/
import LongRange.Tree.RootPieceCore
import LongRange.Tree.DerivativePiece

namespace ArwLongrange
namespace StageB

theorem RootPiece_holds : RootPiece :=
  rootPiece_of OperatorPiece_holds SystemPiece_holds ExpansionPiece_holds DerivativePiece_holds

end StageB
end ArwLongrange
