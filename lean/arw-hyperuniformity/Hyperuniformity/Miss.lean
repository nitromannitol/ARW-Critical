/-
`le:miss` (l.640-646): the statements of MissSteps.lean, put together.
-/
import Hyperuniformity.MissCount
import Hyperuniformity.MissBounds

namespace ArwLower

theorem PieceMiss_holds : PieceMiss :=
  pieceMiss_of_cuts MissArrivals_holds MissMean_holds MissRestrict_holds MissRewardV_holds
    MissLast_holds

end ArwLower
