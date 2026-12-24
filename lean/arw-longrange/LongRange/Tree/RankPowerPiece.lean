/-
Lines 107-112, first identity, from the exact identity for the visits which do not look back.
-/
import LongRange.Tree.RankPowerPieceCore
import LongRange.Tree.RankExact

namespace ArwLongrange
namespace StageB

theorem RankPowerPiece_holds : RankPowerPiece :=
  RankPower.of_fresh fun _ _ _ _ _ hP _ _ _ H _ hh f B hf t =>
    RankExact.freshOp_pow hP H hh f B hf t

end StageB
end ArwLongrange
