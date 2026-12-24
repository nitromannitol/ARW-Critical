/-
Line 132: the perturbation of the eigenvalue.
-/
import LongRange.Tree.PerturbCore
import LongRange.Tree.RankPiece
import LongRange.Tree.SpectrumPiece

namespace ArwLongrange
namespace StageB

theorem PerturbPiece_holds : PerturbPiece :=
  perturbPiece_of RankPiece_holds SpectrumPiece_holds

end StageB
end ArwLongrange
