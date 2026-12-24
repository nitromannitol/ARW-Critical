import ArwPoint.Main

/-!
The statement of `Challenge.lean`, proved by the library.
-/

open MeasureTheory Filter Topology
open scoped Classical
open ArwMonotonicity ArwDensity ArwPoint

namespace ArwPointAudit

/-- The point source. `n` active particles start at the origin of `ℤ^d` and the system settles. Then the threshold
`rhoC` is positive and at most one, the system settles with a finite range, the set of visited sites is close to the
ball of volume `n / rhoC`, and the number of jumps from a site, divided by `n^(2/d)`, converges to the profile. The
errors have probability at most `C exp (-c n^(1/d))`. -/
theorem point_source_arw :
  ∀ (d : ℕ) (lam : ℝ), 2 ≤ d → 0 < lam →
    0 < rhoC d lam ∧ rhoC d lam ≤ 1 ∧
      MainFor d (instrMeasure d lam) (visited d) (jumps d) (rhoC d lam) := by
  exact ArwPoint.mainARW_holds

end ArwPointAudit
