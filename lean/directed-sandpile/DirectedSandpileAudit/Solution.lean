import DirectedSandpile.Root

/-!
The statements of `Challenge.lean`, proved from the library.
-/

open DirectedSandpile

namespace DirectedSandpileAudit

/-- Theorem 1.1, with some closed monotone set in the place of `Σ̄`. -/
theorem mainTheorem :
  MainTheorem := by
  exact DirectedSandpile.mainTheorem

/-- Theorem 1.1 with the set `Σ̄` of the text. -/
theorem mainTheoremSigma :
  MainTheoremSigma := by
  exact DirectedSandpile.mainTheoremSigma

/-- Theorem 1.1 for a random background on any probability space. -/
theorem mainTheoremField.{u} :
  MainTheoremField.{u} := by
  exact DirectedSandpile.mainTheoremField

/-- Example 1.2: with `ηmax = 2d` a limit need not be the least solution. -/
theorem criticalExample :
  CriticalExample := by
  exact DirectedSandpile.criticalExample

end DirectedSandpileAudit
