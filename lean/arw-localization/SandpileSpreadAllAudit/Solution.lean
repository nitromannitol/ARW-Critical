import SpreadLine.Main

/-!
The statement of `Challenge.lean`, proved by the library.
-/

open MeasureTheory
open scoped Classical
open ArwPoint SandpileSpread

namespace SandpileSpreadAllAudit

/-- The half on the stochastic sandpile of the main theorem of the text (l.60-77), for every `d ≥ 1`. The threshold
`rhoCS` is positive and at most one; the stationary density on the box concentrates at it; below it the number of jumps
from the origin has a stretched exponential tail and finite moments of every order; and Poisson particles of a mean
below it, put on `B_R` only, leave `B_{2R}` with exponentially small probability. Fixation in continuous time is not
formalized: the odometer and the threshold are those of the sequences of directions. -/
theorem subcritical_sandpile :
  ∀ (d : ℕ) [NeZero d], 1 ≤ d →
    0 < rhoCS d ∧ rhoCS d ≤ 1 ∧
      ConcentrationAt d (rhoCS d) ∧ OdometerTailS d ∧ OdometerMomentsS d ∧ ConfinementS d := by
  exact SpreadLine.spreadSandpileAll_holds

end SandpileSpreadAllAudit
