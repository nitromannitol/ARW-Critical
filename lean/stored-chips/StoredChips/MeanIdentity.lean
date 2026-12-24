import StoredChips.Claims.MeanIdentity
import StoredChips.MeanJumps

/-!
The mean identity. It is proved in `MeanJumps.lean`.
-/

namespace HeightStacks

theorem T4b_holds : T4b := by
  intro Ht _ _ _ _ V _ _ A _ _ _ net ν
  exact MeanJumps_holds

#print axioms T4b_holds

end HeightStacks
