import DirectedSandpileAudit.Vocabulary.Statements

/-!
# Convergence of directed sandpiles (statements over Mathlib only)

The statements `MainTheorem`, `MainTheoremSigma`, `MainTheoremField` and `CriticalExample` are spelled out in
`Vocabulary/Statements.lean`, with every definition that they use. This file imports only Mathlib through the two vocabulary
files. Each proof is the one intentional `sorry` of the challenge; `Solution.lean` proves the same theorems from the
library, and the comparator checks that the statements and the definitions they depend on are identical. Permitted
axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open DirectedSandpile

namespace DirectedSandpileAudit

/-- Theorem 1.1, with some closed monotone set in the place of `Σ̄`. -/
theorem mainTheorem :
  MainTheorem := by
  sorry

/-- Theorem 1.1 with the set `Σ̄` of the text. -/
theorem mainTheoremSigma :
  MainTheoremSigma := by
  sorry

/-- Theorem 1.1 for a random background on any probability space. -/
theorem mainTheoremField.{u} :
  MainTheoremField.{u} := by
  sorry

/-- Example 1.2: with `ηmax = 2d` a limit need not be the least solution. -/
theorem criticalExample :
  CriticalExample := by
  sorry

end DirectedSandpileAudit
