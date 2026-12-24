import ArwHighDimensionAudit.Vocabulary.HighDimSeeded.Lower.Main

/-!
# Seeded activated random walk in high dimension (statements over Mathlib only)

One active particle at the origin of `ℤ^d` and independent Bernoulli sleepers elsewhere. The four statements and every
definition they use are restated in `Vocabulary/`, which imports only Mathlib. The proofs are the intentional `sorry`s
of the challenge; `Solution.lean` proves the same theorems from the library, and the comparator checks that the
statements and the definitions they depend on are identical. Permitted axioms: `propext`, `Classical.choice`,
`Quot.sound`. No person has read the argument.
-/

open ArwHighDim.Seeded

namespace ArwHighDimensionAudit

/-- The main theorem of the two texts: the susceptibility bound and the lower bound, the results at the true survival
threshold, and one expansion in `1 / (2d)`, with the same coefficients, for `r_h` and for that threshold. -/
theorem main_arw :
    Lower.LowerStatement ∧ Lower.SeededStatement ∧ Lower.SameExpansionStatement := by
  sorry

/-- For every sleep rate `lam > 0`: the expansion of `r_h` in `1 / (2d)`, the survival probability just above `r_h`, the
tail laws of the number of jumps and of the range, and the upper bound `r_h + C (2d) ^ (-q)` for the survival
threshold. -/
theorem upper_arw :
    UpperStatement := by
  sorry

/-- The number of visited sites and the number of jumps of the walk have the law of the two counts of the exploration
with the whole history, and their tails on the scales `n ≤ D ^ (2k)` have the stated limit. -/
theorem tail_arw :
    WalkReadingStmt ∧ TailStatement := by
  sorry

/-- Near criticality the mean numbers of new visits and of emitted jumps of the finite-memory model are ratios of
polynomials, and `r_h` is the zero of their denominator. This connects `rh`, defined as an infimum, with the texts. -/
theorem rationalModel_arw :
    ModelRationalStatement := by
  sorry

end ArwHighDimensionAudit
