/-
Line 132: `γ - 1 = (1 + O(δ)) (r - r_h)` at `p = 1`.
-/
import LongRange.Tree.GammaRootPieceCore
import LongRange.Tree.DerivativePiece

namespace ArwLongrange
namespace StageB

theorem GammaRootPiece_holds : GammaRootPiece :=
  GammaRoot_of OperatorPiece_holds SystemPiece_holds DerivativePiece_holds

end StageB
end ArwLongrange
