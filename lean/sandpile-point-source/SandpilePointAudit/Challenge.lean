import SandpilePointAudit.Vocabulary.PointStatements

/-!
# The point source of the stochastic sandpile (statement over Mathlib only)

`n` particles start at the origin of `ℤ^d`. A site with at least two particles topples: two of them leave, each along
the next direction of a sequence of independent uniform directions of that site. `sOdometer` counts the jumps made
from a site, `sVisited` is the set of sites reached, and `rhoCS d` is the supremum of the Poisson means `r` at which
the sandpile started from independent Poisson numbers of mean `r` has, almost surely, a finite odometer at the origin.
`MainFor` says: the range and the number of jumps from every site are almost surely finite; the visited set lies
between two balls of radii close to `n^(1/d)` times `critRad`; and on every compact set which avoids the origin the
number of jumps divided by `n^(2/d)` is close to `profile`. To read this file one needs `Vocabulary/`, which imports
only Mathlib. The proof is the one intentional `sorry` of the challenge; `Solution.lean` proves the same theorem from
the library, and the comparator checks that the statement and the definitions it depends on are identical. Permitted
axioms: `propext`, `Classical.choice`, `Quot.sound`. No person has read the argument.
-/

open MeasureTheory Filter Topology
open scoped Classical
open ArwMonotonicity ArwPoint

namespace SandpilePointAudit

/-- The point source, the half on the stochastic sandpile of the main theorem of the text (l.67-79), every `d ≥ 2`. `n`
particles start at the origin of `ℤ^d` and the sandpile settles. Then the threshold `rhoCS` is positive and at most
one, the sandpile settles with a finite range, the set of visited sites is close to the ball of volume `n / rhoCS`,
and the number of jumps from a site, divided by `n^(2/d)`, converges to the profile. The errors have probability at
most `C exp (-c n^(1/d))`. Fixation in continuous time is not formalized: the odometer and the threshold are those
of the sequences of directions. -/
theorem point_source_sandpile :
  ∀ (d : ℕ), 2 ≤ d →
    0 < rhoCS d ∧ rhoCS d ≤ 1 ∧
      MainFor d (arrowMeasure d) (sVisited d) (fun n ins => sOdometer d (sSource d n ins)) (rhoCS d) := by
  sorry

end SandpilePointAudit
