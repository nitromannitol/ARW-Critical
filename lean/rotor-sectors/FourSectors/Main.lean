import FourSectors.Rest
import FourSectors.Last
import FourSectors.Irrational
import FourSectors.LatticeSums

/-!
The four sectors of first entries in aligned rotor aggregation, without hypotheses.
-/

namespace AlignedRotor.FourSectors

theorem firstEntry_and_sectors : FirstEntryUnique ∧ Theorem1 :=
  theorem1_of_rest latticeSums_holds irrational2_holds last_of

/-- Every site other than the origin is first entered from exactly one direction. -/
theorem firstEntryUnique_holds : FirstEntryUnique := firstEntry_and_sectors.1

/-- Away from four rays, every site far from the origin is first entered from the direction of its sector. -/
theorem theorem1_holds : Theorem1 := firstEntry_and_sectors.2

end AlignedRotor.FourSectors
