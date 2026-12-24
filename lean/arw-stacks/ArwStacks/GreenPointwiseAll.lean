/-
The pointwise bounds for the Green function of the centred box, from the six parts.
-/
import ArwStacks.GreenKilledEq
import ArwStacks.KilledBoxLower
import ArwStacks.FreeGreenUpper
import ArwStacks.KilledLeFree
import ArwStacks.PlanarMaxPrinciple
import ArwStacks.PotentialLogBound

namespace ArwStacks

/-- The lemma on the pointwise bounds of the Green function. -/
theorem GreenPointwise_holds : GreenPointwise :=
  GreenPointwise_of_pieces GreenKilledEq_of KilledBoxLower_of FreeGreenUpper_of KilledLeFree_of
    PlanarMaxPrinciple_of PotentialLogBound_of

end ArwStacks
