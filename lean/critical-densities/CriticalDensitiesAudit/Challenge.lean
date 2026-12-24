import CriticalDensitiesAudit.Vocabulary.HighDimStatements

/-!
# Critical densities in high dimension (statements over Mathlib only)

The statements are defined in `Vocabulary/HighDimStatements.lean`. To read this file one needs `Vocabulary/`, which
imports only Mathlib. The proofs are the intentional `sorry`s of the challenge; `Solution.lean` proves the same theorems
from the library, and the comparator checks that the statements and the definitions they depend on are identical.
Permitted axioms: `propext`, `Classical.choice`, `Quot.sound`. No person has read the argument.
-/

open ArwHighDim

namespace CriticalDensitiesAudit

/-- `t:main` (l.64-71), activated random walk: at every sleep rate `lam > 0` the critical density on `ℤ^d` has an
expansion in `1/(2d)` to every finite order as `d → ∞`, and its coefficients of degrees 0, 1 and 2 are `s`, `s u` and
`s u (2 + u^2)`, where `s = lam / (1 + lam)` and `u = 1 - s`. -/
theorem expansion_arw :
    MainARWExpansion := by
  sorry

/-- The bound of `t:strict` (l.75-80) for the density of the driven sandpile, not for its fixation threshold: for
`d ≥ 2`, every `ρ` in `[0, 1]` around which the density of large cubes concentrates is at least
`1/2 + (3/4 - log 2) / (36 d)`. -/
theorem lower_driven_ssm :
    DrivenSSMStrict := by
  sorry

/-- `t:main` (l.64-71), stochastic sandpile: the fixation threshold `rhoCS d` of `ℤ^d` has an expansion in `1/(2d)` to
every finite order as `d → ∞`, and its coefficients of degrees 0, 1 and 2 are all `1/2`. -/
theorem expansion_ssm :
    MainSSMExpansion := by
  sorry

/-- `t:strict` (l.75-80) for `d ≥ 2`: the sandpile fixates at every Poisson mean below
`1/2 + (3/4 - log 2) / (36 d)`, and its fixation threshold is at least that number. -/
theorem strict_ssm :
    StrictFixationTwo ∧ StrictBoundTwo := by
  sorry

/-- `t:strict` (l.75-80) in every dimension `d ≥ 1`: the sandpile fixates at every Poisson mean below
`1/2 + (3/4 - log 2) / (36 d)`, and its fixation threshold is at least that number. -/
theorem strict_ssm_all :
    StrictFixation ∧ StrictBound := by
  sorry

end CriticalDensitiesAudit
