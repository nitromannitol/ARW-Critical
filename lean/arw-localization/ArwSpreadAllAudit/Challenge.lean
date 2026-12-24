import ArwSpreadAudit.Vocabulary.SpreadStatements

/-!
# Activated random walk below its critical density (statement over Mathlib only)

`rhoC d lam` is the fixation threshold defined from finite boxes, and `box d R` is `{-R, ..., R}^d`. The four parts of
the theorem are defined in `Vocabulary/SpreadStatements.lean` of the folder `arw-spread`, where the same theorem is
stated for `d ≥ 2`. To read this file one needs that vocabulary, which imports only Mathlib. The proof is the one
intentional `sorry` of the challenge; `Solution.lean` proves the same theorem from the library, and the comparator
checks that the statement and the definitions it depends on are identical. Permitted axioms: `propext`,
`Classical.choice`, `Quot.sound`. No person has read the argument.
-/

open MeasureTheory
open scoped NNReal
open ArwMonotonicity ArwDensity ArwSpread

namespace ArwSpreadAllAudit

/-- The half on activated random walk of the main theorem of results/07-subcritical-behavior/spread.tex, for every
`d ≥ 1` and sleep rate `lam > 0`. The threshold `rhoC d lam` is positive and at most one; the stationary density on
the box concentrates at it; below it the number of jumps from the origin has a stretched exponential tail and finite
moments of every order; and Poisson particles of a mean below it, put on `B_R` only, leave `B_{2R}` with
exponentially small probability. -/
theorem spread_arw :
  ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam →
    0 < rhoC d lam ∧ rhoC d lam ≤ 1 ∧
      Concentration d lam ∧ OdometerTail d lam ∧ OdometerMoments d lam ∧ Confinement d lam := by
  sorry

end ArwSpreadAllAudit
