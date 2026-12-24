import SandpileSpreadAudit.Vocabulary.SpreadStatements

/-!
# The stochastic sandpile below its critical density (statement over Mathlib only)

A site of `ℤ^d` with at least two particles topples: two of them leave, each along the next direction of a sequence of
independent uniform directions of that site. `sOdometer` counts the jumps made from a site, two for each toppling.
`rhoCS d` is the supremum of the Poisson means `r` at which the sandpile started from independent Poisson numbers of
mean `r` has, almost surely, a finite odometer at the origin. `box d R` is `{-R, ..., R}^d`.

* `ConcentrationAt` is about the chain which adds a particle at a uniform site of a box and stabilizes the box, where
  particles that leave the box are removed. On every box it has exactly one stationary law, and under it the density
  of particles is close to `rhoCS d`.
* `OdometerTailS` and `OdometerMomentsS` bound the number of jumps from the origin at a mean below `rhoCS d`.
* `ConfinementS` bounds the probability that a particle leaves `box d (2 * R)` when the Poisson particles, of a mean
  below `rhoCS d`, are put on `box d R` only.

To read this file one needs `Vocabulary/`, which imports only Mathlib. The proof is the one intentional `sorry` of the
challenge; `Solution.lean` proves the same theorem from the library, and the comparator checks that the statement and
the definitions it depends on are identical. Permitted axioms: `propext`, `Classical.choice`, `Quot.sound`. No person has
read the argument.
-/

open MeasureTheory
open scoped Classical
open ArwPoint SandpileSpread

namespace SandpileSpreadAudit

/-- The half on the stochastic sandpile of the main theorem of the text (l.60-77), for every `d ≥ 2`. The threshold
`rhoCS` is positive and at most one, and:
(i) for every `δ > 0`, the stationary density on the box `B_R` is further than `δ` from the threshold with probability at
most `C exp (-c |B_R|)`, for every `R ≥ 1`;
(ii) at a Poisson mean below the threshold, at least `k` jumps are made from the origin with probability at most
`C exp (-c √k)`, for every `k ≥ 1`, and the number of these jumps has finite moments of every order;
(iii) from Poisson particles of a mean below the threshold on `B_R` and none outside, some particle leaves `B_{2R}` with
probability at most `C exp (-c R)`, for every `R ≥ 1`.
Fixation in continuous time is not formalized: the odometer and the threshold are those of the sequences of directions. -/
theorem subcritical_sandpile :
  ∀ (d : ℕ) [NeZero d], 2 ≤ d →
    0 < rhoCS d ∧ rhoCS d ≤ 1 ∧
      ConcentrationAt d (rhoCS d) ∧ OdometerTailS d ∧ OdometerMomentsS d ∧ ConfinementS d := by
  sorry

end SandpileSpreadAudit
