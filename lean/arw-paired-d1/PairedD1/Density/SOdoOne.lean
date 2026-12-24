/-
The finite odometer of the stochastic sandpile on the line: `ArwSOdo.SOdoFacts 1`, the premise of
the statements on the density, from `Identification/SOdo.lean` and its premises, all proved.
-/
import PairedD1.Identification.SOdo
import PairedD1.Identification.Weave
import ArwPoint.ArrowPush
import ArwPoint.JumpsLeWalk
import ArwPoint.WalkMgf

open ArwPoint ArwSOdo

namespace ArwPaired

theorem sodoFacts_one : ArwSOdo.SOdoFacts 1 :=
  SOdoPiece_holds ArrowPush_holds JumpsLeWalk_holds WalkMgf_holds WeavePiece_holds 1

end ArwPaired

#print axioms ArwPaired.sodoFacts_one
