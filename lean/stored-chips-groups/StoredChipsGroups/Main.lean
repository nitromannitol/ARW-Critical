import PairedD1.MainTheorems
import StoredChipsGroups.RunFromLists
import StoredChipsGroups.LeastAction
import StoredChipsGroups.QuotientsFollow
import StoredChipsGroups.EndLawsFromLists
import StoredChipsGroups.OneChipAdded
import StoredChipsGroups.HeightsAndRemainders
import StoredChipsGroups.ProductInvariant
import StoredChipsGroups.ProductStationaryStep
import StoredChipsGroups.AtMostOneStationary
import StoredChipsGroups.MeanOfProduct
import StoredChipsGroups.VarianceOfProduct
import StoredChipsGroups.PairLineBound
import StoredChipsGroups.TheoremsFromClaims

/-!
The two theorems on groups of `q` chips, without hypotheses (S l.429-446 and l.455, M l.67-71).
-/

namespace StoredChips

open StoredChips.Groups

/-- **Theorem 1.** In every dimension: the stationary law is unique, it is the law of `q η + ξ`, and
its mean and variance. -/
theorem groups_density : Theorem1 :=
  theorem1_of runFromLists leastAction quotientsFollow endLawsFromLists oneChipAdded
    heightsAndRemainders productInvariant productStationaryStep atMostOneStationary meanOfProduct
    varianceOfProduct

/-- **Theorem 2.** On the line: a variance bound for the cyclic rule of `a` passes to the groups,
for every `a ≥ 2`; and for `a = 2` there is a power saving. -/
theorem groups_line : Theorem2 :=
  theorem2_of runFromLists leastAction quotientsFollow endLawsFromLists oneChipAdded
    heightsAndRemainders productInvariant productStationaryStep atMostOneStationary
    varianceOfProduct (pairLineBound ArwPaired.unif_closed.2)

end StoredChips
