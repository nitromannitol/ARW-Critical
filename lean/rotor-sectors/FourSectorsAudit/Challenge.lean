import FourSectorsAudit.Vocabulary.Sectors

/-!
# The four sectors: the statements, with Mathlib only

Five theorems, stated with every definition that they use; the definitions are in `Vocabulary/`, which uses
only Mathlib. Each proof is the one intentional `sorry` of a challenge. `Solution.lean` proves the same
theorems from the library, and the comparator checks that the statements and all definitions below them are identical.
Permitted axioms: `propext`, `Classical.choice`, `Quot.sound`.

* `sectors`: for every `ε > 0` there is an `R` such that every site `z` with `|z| ≥ R` whose angle lies in the sector of a
  direction, at distance more than `ε` from its two rays, is first entered in this direction.
* `unique`: every site other than the origin has exactly one direction of first entry.
* `rate`: there are `C` and `R` such that a site `z` with `|z| ≥ R` in the open sector of one direction that is first entered
  in another has an angle within `C √(log |z| / |z|)` of one of the four rays.
* `proportions`: the shares of the directions east, north, west, south among the occupied sites other than the origin tend to
  `1/2`, `1/8`, `1/4`, `1/8`.
* `release`: every particle stops, and the particles released one after another form the aggregate.
-/

namespace FourSectorsAudit

theorem sectors : AlignedRotor.FourSectors.Theorem1 := by
  sorry

theorem unique : AlignedRotor.FourSectors.FirstEntryUnique := by
  sorry

theorem rate : AlignedRotor.FourSectors.RateTheorem := by
  sorry

theorem proportions : AlignedRotor.FourSectors.LimitingProportions := by
  sorry

theorem release : AlignedRotor.alignedRelease := by
  sorry

end FourSectorsAudit
