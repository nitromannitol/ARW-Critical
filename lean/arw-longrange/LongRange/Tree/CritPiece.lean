/-
The critical value from the root of `A_h`, the spectrum of `M` and the mean tree.
-/
import LongRange.Tree.CritCore
import LongRange.Tree.RootPiece
import LongRange.Tree.SpectrumPiece
import LongRange.Tree.GammaRootPiece
import LongRange.Tree.TreeMarkPiece

namespace ArwLongrange
namespace StageB

theorem CritPiece_holds : CritPiece :=
  CritPiece_of RootPiece_holds SpectrumPiece_holds GammaRootPiece_holds TreeMarkPiece_holds

end StageB
end ArwLongrange
