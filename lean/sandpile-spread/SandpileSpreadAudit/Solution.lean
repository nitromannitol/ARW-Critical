import SandpileSpread

/-!
The statement of `Challenge.lean`, proved by the library.
-/

open MeasureTheory
open scoped Classical
open ArwPoint SandpileSpread

namespace SandpileSpreadAudit

/-- The half on the stochastic sandpile of the main theorem of the text (l.60-77), for every `d ≥ 2`. -/
theorem subcritical_sandpile :
  ∀ (d : ℕ) [NeZero d], 2 ≤ d →
    0 < rhoCS d ∧ rhoCS d ≤ 1 ∧
      ConcentrationAt d (rhoCS d) ∧ OdometerTailS d ∧ OdometerMomentsS d ∧ ConfinementS d := by
  exact SandpileSpread.spreadSandpile_holds

end SandpileSpreadAudit
