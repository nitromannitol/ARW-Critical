import Audit.Vocabulary.Ball

/-!
# Periodic sandpiles with a ball as limit: the statements, with Mathlib only

Two theorems, stated with every definition that they use; the definitions are in `Vocabulary/`, which uses only
Mathlib. Each proof is the one intentional `sorry` of a challenge. `BallSolution.lean` proves the same theorems from
the library, and the comparator checks that the statements and all definitions below them are identical.
Permitted axioms: `propext`, `Classical.choice`, `Quot.sound`.

* `mainTheorem`: in every dimension `d ≥ 2`, for the periodic graphs written out in the vocabulary, the sandpile
  from `N` chips at any vertex is finite and unique, and the set of toppled vertices scaled by `N^(-1/d)` is within
  `O(N^(-1/d) log N)` of an explicit Euclidean ball in Hausdorff distance.
* `cellBounds`: with `R` the radius in cells, every vertex of a cell at distance below `R - C log (2 + R)` from the
  source topples, and no vertex of a cell beyond `R + C log (2 + R)` does.
-/

namespace BallAudit

theorem mainTheorem : LaplacianGrowth.PeriodicBall.MainTheorem := by
  sorry

theorem cellBounds : LaplacianGrowth.PeriodicBall.CellBounds := by
  sorry

end BallAudit
