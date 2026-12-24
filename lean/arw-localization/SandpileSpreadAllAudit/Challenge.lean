import SandpileSpreadAudit.Vocabulary.SpreadStatements

/-!
# The stochastic sandpile below its critical density (statement over Mathlib only)

A site of `ℤ^d` with at least two particles topples: two of them leave, each along the next direction of a sequence of
independent uniform directions of that site. `sOdometer` counts the jumps made from a site, two for each toppling.
`rhoCS d` is the supremum of the Poisson means `r` at which the sandpile started from independent Poisson numbers of
mean `r` has, almost surely, a finite odometer at the origin. `box d R` is `{-R, ..., R}^d`.

The four parts of the theorem are defined in `Vocabulary/SpreadStatements.lean` of the folder `sandpile-spread`, where
the same theorem is stated for `d ≥ 2`. To read this file one needs that vocabulary, which imports only Mathlib. The
proof is the one intentional `sorry` of the challenge; `Solution.lean` proves the same theorem from the library, and
the comparator checks that the statement and the definitions it depends on are identical. Permitted axioms: `propext`,
`Classical.choice`, `Quot.sound`. No person has read the argument.
-/

open MeasureTheory
open scoped Classical
open ArwPoint SandpileSpread

namespace SandpileSpreadAllAudit

/-- The half on the stochastic sandpile of the main theorem of results/07-subcritical-behavior/spread.tex, for every
`d ≥ 1`. The threshold `rhoCS` is positive and at most one; the stationary density on the box concentrates at it;
below it the number of jumps from the origin has a stretched exponential tail and finite moments of every order; and
Poisson particles of a mean below it, put on `B_R` only, leave `B_{2R}` with exponentially small probability.
Fixation in continuous time is not formalized: the odometer and the threshold are those of the sequences of
directions. -/
theorem subcritical_sandpile :
  ∀ (d : ℕ) [NeZero d], 1 ≤ d →
    0 < rhoCS d ∧ rhoCS d ≤ 1 ∧
      ConcentrationAt d (rhoCS d) ∧ OdometerTailS d ∧ OdometerMomentsS d ∧ ConfinementS d := by
  sorry

end SandpileSpreadAllAudit
