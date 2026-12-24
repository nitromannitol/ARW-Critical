import SandpilePoint

/-!
The statement of `Challenge.lean`, proved by the library.
-/

open MeasureTheory Filter Topology
open scoped Classical
open ArwMonotonicity ArwPoint

namespace SandpilePointAudit

/-- The point source, the half on the stochastic sandpile of the main theorem of the text (l.67-79), every `d ≥ 2`. -/
theorem point_source_sandpile :
  ∀ (d : ℕ), 2 ≤ d →
    0 < rhoCS d ∧ rhoCS d ≤ 1 ∧
      MainFor d (arrowMeasure d) (sVisited d) (fun n ins => sOdometer d (sSource d n ins)) (rhoCS d) := by
  exact SandpilePoint.mainSandpile_holds

end SandpilePointAudit
