/-
Symmetry in final rotors, the disk lemma: the statements that rested only on the basic facts of a disk,
with no hypothesis left, and what the pairing still needs.
-/
import FinalRotors.J20
import FinalRotors.J2a
import FinalRotors.J2b
import FinalRotors.J2e
import FinalRotors.J2h

namespace FinalRotors

theorem streamRange_holds : streamRange := streamRange_of disk_inside_holds disk_crossed_holds disk_boundary_holds

theorem chordStep_holds : chordStep := chordStep_of disk_wind_holds

theorem unjoined_holds : unjoined := unjoined_of disk_inside_holds chordStep_holds

theorem marksLe_holds : marksLe := marksLe_of disk_inside_holds

/-- The pairing needs only that a chord has one side and that two chords do not cross. -/
theorem pairing_of_chords (h_side : pair_side) (h_nc : pair_noncross) : pairing :=
  pairing_of_sides disk_inside_holds disk_crossed_holds h_side h_nc

theorem cornerCount_of_pairing (h_p : pairing) : cornerCount := cornerCount_of disk_crossed_holds h_p unjoined_holds

/-- The disk lemma from the pairing and the two bounds of the variation. -/
theorem diskCount_of (h_p : pairing) (h_l : variationLeft) (h_r : variationRight) : diskCount :=
  disk_of_pieces streamRange_holds h_l h_r (cornerCount_of_pairing h_p) marksLe_holds

end FinalRotors

#print axioms FinalRotors.streamRange_holds
#print axioms FinalRotors.chordStep_holds
#print axioms FinalRotors.unjoined_holds
#print axioms FinalRotors.marksLe_holds
#print axioms FinalRotors.diskCount_of
