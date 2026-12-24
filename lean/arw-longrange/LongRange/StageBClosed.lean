/- The end statements on the tree and on the series of `r_h`. -/
import LongRange.StageBTaylor
import LongRange.Tree.OperatorPiece
import LongRange.Tree.RankPiece
import LongRange.Tree.SystemPiece
import LongRange.Tree.LaurentPiece
import LongRange.Tree.ExpansionPiece
import LongRange.Tree.DerivativePiece
import LongRange.Tree.RootPiece
import LongRange.Tree.StrongKillingPiece
import LongRange.Tree.TorusLimitPiece
import LongRange.Tree.CritPiece
import LongRange.Taylor.AnalyticApproxPiece
import LongRange.Taylor.GraphAnalyticPiece
import LongRange.Taylor.EpsAnalyticPiece
import LongRange.Taylor.BridgelessPiece
import LongRange.Taylor.MomentPiece
import LongRange.Taylor.TruncationPiece
import LongRange.Taylor.RootExpansionPiece

namespace ArwLongrange
namespace StageB

/-- **`eq:rank`.** -/
theorem RankEnd_holds : RankEnd := ⟨OperatorPiece_holds, RankPiece_holds⟩

/-- **`l:linear`.** -/
theorem AugEnd_holds : AugEnd := ⟨SystemPiece_holds, LaurentPiece_holds⟩

/-- **`A_h`.** -/
theorem AhEnd_holds : AhEnd :=
  ⟨ExpansionPiece_holds, DerivativePiece_holds, RootPiece_holds, StrongKillingPiece_holds,
    TorusLimitPiece_holds, CritPiece_holds⟩

/-- **The series of `r_h` in `α`.** -/
theorem RootSeries_holds : RootSeries :=
  RootExpansionPiece_holds
    (AnalyticApproxPiece_holds (GraphAnalyticPiece_holds EpsAnalyticPiece_holds
        BridgelessPiece_holds) MomentPiece_holds
      (TruncationPiece_holds RankPiece_holds SystemPiece_holds) ExpansionPiece_holds)
    CritPiece_holds DerivativePiece_holds

end StageB
end ArwLongrange
