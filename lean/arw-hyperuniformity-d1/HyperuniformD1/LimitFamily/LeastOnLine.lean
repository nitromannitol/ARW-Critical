import HyperuniformD1.LimitFamily.Inputs
import ArwStacks.LeastExists
import ArwStacks.LeastSolves
import ArwStacks.LeastMonotone
import ArwStacks.LeastRestrict

/-! The input `LeastOnLine` is what the facts on two-sided stacks prove. -/

open ArwStacks ArwDensity

namespace ArwHyper

theorem leastOnLine_shared : LeastOnLine := fun _ _ _ =>
  ⟨LeastExists_holds _ _, LeastSolves_holds _, LeastMonotone_holds _, LeastRestrict_holds _⟩

end ArwHyper
