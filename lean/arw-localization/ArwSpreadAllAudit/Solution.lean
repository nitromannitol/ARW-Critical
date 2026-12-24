import SpreadLine.Main

/-!
The statement of `Challenge.lean`, proved by the library.
-/

open MeasureTheory
open scoped NNReal
open ArwMonotonicity ArwDensity ArwSpread

namespace ArwSpreadAllAudit

/-- The half on activated random walk of the main theorem of the text (l.60-77), for every `d ≥ 1` and sleep rate
`lam > 0`. The threshold `rhoC d lam` is positive and at most one; the stationary density on the box concentrates at
it; below it the number of jumps from the origin has a stretched exponential tail and finite moments of every order;
and Poisson particles of a mean below it, put on `B_R` only, leave `B_{2R}` with exponentially small probability. -/
theorem spread_arw :
  ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam →
    0 < rhoC d lam ∧ rhoC d lam ≤ 1 ∧
      Concentration d lam ∧ OdometerTail d lam ∧ OdometerMoments d lam ∧ Confinement d lam := by
  exact SpreadLine.spreadARWAll_holds

end ArwSpreadAllAudit
