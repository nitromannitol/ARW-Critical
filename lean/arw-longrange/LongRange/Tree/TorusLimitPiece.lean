/-
Line 130: the values on the tori converge to the value on the lattice.
-/
import LongRange.Tree.TorusLimitCore
import LongRange.Tree.SystemPiece

namespace ArwLongrange
namespace StageB

theorem TorusLimitPiece_holds : TorusLimitPiece :=
  TorusLimit_of SystemPiece_holds

end StageB
end ArwLongrange
