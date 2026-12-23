import ConeSandpile.Main

/-!
The statements of `Challenge.lean`, proved by `ConeSandpile.cone_main`.
-/

open Filter Topology ConeSandpile

namespace ConeSandpileAudit

/-- A configuration stabilizes, in the sense of toppling procedures (LMPU Definition 2.4), exactly
when some `u ≥ 0` has `s + Δu ≤ 1`, the definition used in the text. -/
theorem supersolutionCriterion :
  ∀ s : Site → ℝ, Stabilizes s ↔ ∃ u, Supersolution s u := by
  exact ConeSandpile.cone_main.1

/-- It stabilizes exactly when the odometer of parallel toppling stays bounded at every site. -/
theorem parallelCriterion :
  ∀ s : Site → ℝ, Stabilizes s ↔ ParallelFinite s := by
  exact ConeSandpile.cone_main.2.1

/-- Asking the procedure to be legal does not change which configurations stabilize. -/
theorem legalCriterion :
  ∀ s : Site → ℝ, Stabilizes s ↔ ∃ P : TopplingProcedure, P.Legal s ∧ P.Stabilizing s := by
  exact ConeSandpile.cone_main.2.2.1

/-- Theorem 1 of the text: mass `m` on the cone `{y ≥ a |x|}` stabilizes exactly when `m ≤ 1`, or
`m > 1` and `a ≥ m + √(m² - 1)`. -/
theorem coneTheorem :
  ∀ a m : ℝ, 0 < a → 0 < m →
    (Stabilizes (coneConfig a m) ↔ m ≤ 1 ∨ (1 < m ∧ m + Real.sqrt (m ^ 2 - 1) ≤ a)) := by
  exact ConeSandpile.cone_main.2.2.2.1

/-- The last sentence of Theorem 1: mass 2 stabilizes exactly when `a ≥ 2 + √3`. -/
theorem coneTheoremTwo :
  ∀ a : ℝ, 0 < a → (Stabilizes (coneConfig a 2) ↔ 2 + Real.sqrt 3 ≤ a) := by
  exact ConeSandpile.cone_main.2.2.2.2.1

/-- The cone half of Conjecture 6.4 of LMPU, for the cone `{x ≥ 0, |y| ≤ b x}` with `b ∈ (0, 1]`.
The half of the conjecture on the line source is not stated here. -/
theorem paperConeHalf :
  ∀ b m : ℝ, 0 < b → b ≤ 1 → 0 < m →
    (Stabilizes (paperConeConfig b m) ↔ 2 * m * b / (1 + b ^ 2) ≤ 1) := by
  exact ConeSandpile.cone_main.2.2.2.2.2

end ConeSandpileAudit
