import ArwPointAudit.Vocabulary.PointStatements

/-!
# The point source (statement over Mathlib only)

Activated random walk on `ℤ^d` with sleep rate `lam > 0`. `rhoC d lam` is the fixation threshold defined from finite
boxes. `MainFor` says: the range and the number of jumps from every site are almost surely finite; the visited set lies
between two balls of radii close to `n^(1/d)` times `critRad`; and on every compact set which avoids the origin the
number of jumps divided by `n^(2/d)` is close to `profile`. To read this file one needs `Vocabulary/`, which imports
only Mathlib. The proof is the one intentional `sorry` of the challenge; `Solution.lean` proves the same theorem from
the library, and the comparator checks that the statement and the definitions it depends on are identical. Permitted
axioms: `propext`, `Classical.choice`, `Quot.sound`. No person has read the argument.
-/

open MeasureTheory Filter Topology
open scoped Classical
open ArwMonotonicity ArwDensity ArwPoint

namespace ArwPointAudit

/-- The point source, the half on activated random walk of the main theorem of the text. `n` active particles start at the origin of `ℤ^d` and the system settles. Then the threshold
`rhoC` is positive and at most one, the system settles with a finite range, the set of visited sites is close to the
ball of volume `n / rhoC`, and the number of jumps from a site, divided by `n^(2/d)`, converges to the profile. The
errors have probability at most `C exp (-c n^(1/d))`. -/
theorem point_source_arw :
  ∀ (d : ℕ) (lam : ℝ), 2 ≤ d → 0 < lam →
    0 < rhoC d lam ∧ rhoC d lam ≤ 1 ∧
      MainFor d (instrMeasure d lam) (visited d) (jumps d) (rhoC d lam) := by
  sorry

end ArwPointAudit
