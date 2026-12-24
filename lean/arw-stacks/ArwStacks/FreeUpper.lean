/-
The upper bound of the Green function of the whole lattice in dimension at least three.
-/
import ArwStacks.GreenFreeCut
import ArwStacks.FreeGreenUpper

open ArwMonotonicity ArwDensity

namespace ArwStacks

/-- In dimension at least three the Green function of the whole lattice at `z` is at most
`C (1 + |z|) ^ (2 - d)`. -/
theorem FreeUpper_of : FreeUpper := FreeGreenUpper_of

end ArwStacks
