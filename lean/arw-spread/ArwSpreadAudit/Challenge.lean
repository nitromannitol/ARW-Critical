import ArwSpreadAudit.Vocabulary.SpreadStatements

/-!
# Subcritical activated random walk (statement over Mathlib only)

`rhoC d lam` is the fixation threshold defined from finite boxes. The four properties are defined in
`Vocabulary/SpreadStatements.lean`. To read this file one needs `Vocabulary/`, which imports only Mathlib. The proof is
the one intentional `sorry` of the challenge; `Solution.lean` proves the same theorem from the library, and the
comparator checks that the statement and the definitions it depends on are identical. Permitted axioms: `propext`,
`Classical.choice`, `Quot.sound`. No person has read the argument.
-/

open MeasureTheory
open scoped NNReal
open ArwMonotonicity ArwDensity ArwSpread

namespace ArwSpreadAudit

/-- Subcritical activated random walk on `ℤ^d`, `d ≥ 2`, with sleep rate `lam > 0`. The threshold `rhoC` is positive
and at most one. The density of the stationary law on a box of radius `R` is within `δ` of `rhoC` outside an event of
probability at most `C exp (-c |B_R|)`. Below `rhoC`, the number of jumps from the origin has a tail at most
`C exp (-c √k)` and finite moments of every order, and particles started in the box of radius `R` use no instruction
outside the box of radius `2 R` outside an event of probability at most `C exp (-c R)`. -/
theorem spread_arw :
  ∀ (d : ℕ) (lam : ℝ), 2 ≤ d → 0 < lam →
    0 < rhoC d lam ∧ rhoC d lam ≤ 1 ∧
      Concentration d lam ∧ OdometerTail d lam ∧ OdometerMoments d lam ∧ Confinement d lam := by
  sorry

end ArwSpreadAudit
