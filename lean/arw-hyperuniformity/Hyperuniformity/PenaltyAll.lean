import Hyperuniformity.DampColumn
import Hyperuniformity.DampReward
import Hyperuniformity.PenaltyStep

/-!
# The bound on the damped rewards

`pN3` from its three statements on the weighted column.
-/

namespace ArwLower

/-- N3: the damped rewards are integrable, the penalty is at least minus the reward of the walk,
and `(I - P)` of the penalty is bounded below. -/
theorem pN3_holds : pN3 :=
  pN3_of_parts dampColumn_holds DampReward_holds PenaltyStep_holds

end ArwLower
