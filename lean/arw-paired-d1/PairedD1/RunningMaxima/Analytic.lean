/-
Activated random walk in dimension one, section 8: analytic sets are null measurable for every
finite Borel measure on a Polish space.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.RunningMaxima.Statements
import LatticeProb.Prob.MeasurableSelection.AnalyticUniversalMeasurable

open MeasureTheory

namespace ArwHyper.RunningMaxima

/-- Analytic sets are measurable for every finite measure. -/
theorem AnalyticPiece_holds : AnalyticPiece := by
  intro α _ _ _ _ μ _ A hA
  exact LatticeProb.AnalyticSet.nullMeasurableSet μ hA

end ArwHyper.RunningMaxima
