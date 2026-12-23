import FinalRotorsAudit.Vocabulary.Final

/-!
# Symmetry in the final rotors: the statements, with Mathlib only

Three theorems, stated with every definition that they use; the definitions are in `Vocabulary/`, which uses only Mathlib.
Each proof is the one intentional `sorry` of a challenge. `Solution.lean` proves the same theorems from the library, and
the comparator checks that the statements and all definitions below them are identical.
Permitted axioms: `propext`, `Classical.choice`, `Quot.sound`.

* `density`: for every `n` there is an aggregate of `n` particles; for every such aggregate the set of occupied sites `x`
  at which the rotor of `i x` is not the rotor of `x` turned a quarter turn counterclockwise is finite, and its size
  divided by `n` tends to zero.
* `process`: the same limit for the particles released one after another.
* `release`: every particle stops, and the particles released one after another form the aggregate.
-/

namespace FinalRotorsAudit

theorem density : FinalRotors.finalRotorDensity := by
  sorry

theorem process : FinalRotors.finalRotorDensityProcess := by
  sorry

theorem release : AlignedRotor.alignedRelease := by
  sorry

end FinalRotorsAudit
