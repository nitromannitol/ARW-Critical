/-
The Green function of the whole lattice, from the four parts.
-/
import ArwStacks.FreeMinusKilledHarm
import ArwStacks.HarmExtBounds
import ArwStacks.FreeUpper
import ArwStacks.FreeLower

namespace ArwStacks

/-- The statement on the Green function of the whole lattice. -/
theorem GreenFree_holds : GreenFree :=
  GreenFree_of_pieces FreeMinusKilledHarm_of HarmExtBounds_of FreeUpper_of FreeLower_of

end ArwStacks
