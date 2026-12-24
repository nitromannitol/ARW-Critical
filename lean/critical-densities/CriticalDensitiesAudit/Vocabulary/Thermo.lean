/-
The definition of the module `ArwStacks/Thermo.lean` of arw-stacks that the statement uses.
-/
import CriticalDensitiesAudit.Vocabulary.Sampler
import CriticalDensitiesAudit.Vocabulary.Green

open MeasureTheory Filter
open scoped Topology ENNReal Classical

open ArwMonotonicity ArwDensity

namespace ArwStacks

/-- Simple random walk on `V ⊆ ℤ^d` killed on leaving `V`: a letter is a direction. -/
noncomputable def gridNet (d : ℕ) [NeZero d] (V : Finset (Site d)) :
    Net V (fun _ => Fin d × Bool) where
  p _ := PMF.uniformOfFintype (Fin d × Bool)
  head i a := if h : nbr (i : Site d) a ∈ V then some ⟨_, h⟩ else none

end ArwStacks
