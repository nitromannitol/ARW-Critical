/-
The definition of the module `ArwStacks/Green.lean` of arw-stacks that the statement uses.
-/
import CriticalDensitiesAudit.Vocabulary.Density

open ArwMonotonicity ArwDensity

namespace ArwStacks

/-- A bit as a number. -/
def bitReal (b : Bool) : ℝ := if b then 1 else 0

end ArwStacks
