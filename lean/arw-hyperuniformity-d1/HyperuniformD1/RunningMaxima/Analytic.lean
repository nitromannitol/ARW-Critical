import HyperuniformD1.RunningMaxima.Statements
import LatticeProb.Prob.MeasurableSelection.AnalyticUniversalMeasurable

/-!
Activated random walk in dimension one, the part on running maxima: analytic sets are null
measurable for every finite Borel measure on a Polish space.
-/

open MeasureTheory

namespace ArwHyper.RunningMaxima

/-- Analytic sets are measurable for every finite measure. -/
theorem AnalyticPiece_holds : AnalyticPiece := by
  intro α _ _ _ _ μ _ A hA
  exact LatticeProb.AnalyticSet.nullMeasurableSet μ hA

end ArwHyper.RunningMaxima
