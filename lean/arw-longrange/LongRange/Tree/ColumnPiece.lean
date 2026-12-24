/-
**The eigenvalue of `M` near `1` and its nonnegative eigenvector near `W`** (line 132).
-/
import LongRange.Tree.ColumnCore
import LongRange.Tree.OperatorPiece

namespace ArwLongrange
namespace StageB

theorem ColumnPiece_holds : ColumnPiece :=
  ColumnPiece_of OperatorPiece_holds

end StageB
end ArwLongrange
