/-
The input `LeastOnLine` follows from the existence of least solutions on the line.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Common.Inputs
import ArwStacks.LeastExists
import ArwStacks.LeastSolves
import ArwStacks.LeastMonotone
import ArwStacks.LeastRestrict

open ArwStacks ArwDensity

namespace ArwHyper

theorem leastOnLine_shared (𝓜 : Set Model) : LeastOnLine 𝓜 := fun _ _ _ =>
  ⟨LeastExists_holds _ _, LeastSolves_holds _, LeastMonotone_holds _, LeastRestrict_holds _⟩

end ArwHyper

#print axioms ArwHyper.leastOnLine_shared
