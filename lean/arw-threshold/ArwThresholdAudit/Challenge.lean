import ArwThresholdAudit.Vocabulary.ThresholdCorollaries

/-!
# Activated random walk from one active particle (statements over Mathlib only)

One active particle at the origin of `ℤ^d` and independent Bernoulli sleepers of density `rho` elsewhere. The four
statements are defined in `Vocabulary/ThresholdStatements.lean` and `Vocabulary/ThresholdCorollaries.lean`. To read
this file one needs `Vocabulary/`, which imports only Mathlib. The proofs are the intentional `sorry`s of the
challenge; `Solution.lean` proves the same theorems from the library, and the comparator checks that the statements and
the definitions they depend on are identical. Permitted axioms: `propext`, `Classical.choice`, `Quot.sound`. No person
has read the argument.
-/

open ArwThreshold

namespace ArwThresholdAudit

/-- For every sleep rate `lam > 0` and all large `d`: the survival threshold lies between
`s + s u / (2d) - C' sqrt (log d) / d ^ (3/2)` and `s + C / d < 1`, where `s = lam / (1 + lam)` and `u = 1 - s`; and
for `rho` in `[s + C / d, 1]` the survival probability is between `c (rho - s)` and `C' (rho - s)`. -/
theorem threshold_arw :
    ThresholdStatement := by
  sorry

/-- For every `lam > 0` and `A, B > 0`, all large `d`, `rho` in `[s, s + B / d]` and `1 ≤ n ≤ A d²`: the probability that
at least `n` sites are visited, and the probability of at least `n` jumps, are between `c n ^ (-1/2)` and
`C n ^ (-1/2)`. -/
theorem critical_arw :
    CriticalStatement := by
  sorry

/-- For every `lam > 0` and all large `d`: `rho_star + C / d < 1`, and for `rho` in `[rho_star + C / d, 1]` the
survival probability is between `c (rho - rho_star)` and `C' (rho - rho_star)`. -/
theorem thetaNearThreshold_arw :
    ThetaNearThresholdStatement := by
  sorry

/-- The two tails of `critical_arw` at the density `rho = rho_star` itself. -/
theorem criticalAtThreshold_arw :
    CriticalAtThresholdStatement := by
  sorry

end ArwThresholdAudit
