import OdometerGrowth.Root
import OdometerGrowth.DensityCut
import OdometerGrowth.UpperCase
import OdometerGrowth.LowerCase
import OdometerGrowth.Exclusive
import OdometerGrowth.InteriorRecurrent
import OdometerGrowth.IidIsErgodic

/-!
Theorem 2, its consequence for fields for which `Rec` or `RecOpen` fails, and
Theorem 1.
-/

namespace OdometerGrowth

theorem theoremTwo : TheoremTwo :=
  theoremTwo_of densityCut upperCase lowerCase exclusive

theorem subqOfNotRec : SubqOfNotRec :=
  subqOfNotRec_of theoremTwo interiorRecurrent

theorem theoremOne : TheoremOne :=
  theoremOne_of subqOfNotRec iidIsErgodic

end OdometerGrowth

#print axioms OdometerGrowth.theoremTwo
#print axioms OdometerGrowth.subqOfNotRec
#print axioms OdometerGrowth.theoremOne
