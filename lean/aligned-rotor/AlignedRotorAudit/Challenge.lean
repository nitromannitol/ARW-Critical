import AlignedRotorAudit.Vocabulary.Aligned

/-!
# Aligned rotor aggregation: the statements, with Mathlib only

Three theorems, stated with every definition that they use; the definitions are in `Vocabulary/`, which uses
only Mathlib. Each proof is the one intentional `sorry` of a challenge. `Solution.lean` proves the same
theorems from the library, and the comparator checks that the statements and all definitions below them are identical.
Permitted axioms: `propext`, `Classical.choice`, `Quot.sound`.

* `circularity`: there is one `C` such that for every `n ≥ 1`, with `r = √(n/π)`, the aggregate of `n` particles exists,
  each site `x` with `|x| < r - C` has made a departure, the sites with a departure are occupied, and each occupied
  site `x` satisfies `|x| < r + C`.
* `release`: releasing the particles one after another gives this aggregate, and every particle stops.
* `departures`: the departures from each site go east, south, west, north, and again.
-/

namespace AlignedRotorAudit

theorem circularity : AlignedRotor.alignedCircularity := by
  sorry

theorem release : AlignedRotor.alignedRelease := by
  sorry

theorem departures : AlignedRotor.alignedStack_departures := by
  sorry

end AlignedRotorAudit
