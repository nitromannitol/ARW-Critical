/-
Symmetry in final rotors, the disk lemma: the count of corners, marks and faces of a disk,
with no hypothesis left.
-/
import FinalRotors.J2Closed
import FinalRotors.J2S
import FinalRotors.J2fRuns
import FinalRotors.J2g

namespace FinalRotors

theorem pairing_holds : pairing := pairing_of_chords pair_side_holds pair_noncross_holds

theorem leftRuns_closed : leftRuns := leftRuns_of disk_inside_holds unjoined_holds

theorem variationLeft_holds : variationLeft :=
  variationLeft_of pairing_holds leftRuns_closed disk_inside_holds disk_crossed_holds disk_arc_holds

theorem variationRight_holds : variationRight :=
  variationRight_of variationLeft_holds streamRange_holds disk_crossed_holds disk_arc_holds

/-- The disk lemma. -/
theorem diskCount_holds : diskCount := diskCount_of pairing_holds variationLeft_holds variationRight_holds

end FinalRotors

#print axioms FinalRotors.diskCount_holds
