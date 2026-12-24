/-
Lines 107-112: the rank identities.
-/
import LongRange.Tree.RankAsmPiece
import LongRange.Tree.RankPowerPiece
import LongRange.Tree.RankMeanPiece

namespace ArwLongrange
namespace StageB

theorem RankPiece_holds : RankPiece :=
  RankAsmPiece_holds RankPowerPiece_holds RankMeanPiece_holds

end StageB
end ArwLongrange
