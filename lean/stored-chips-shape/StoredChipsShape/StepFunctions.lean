import StoredChipsShape.Claims

/-! A field on the lattice, read on the cells of any real scale, is a measurable function on
`ℝ^d`. -/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Classical Topology BoundedContinuousFunction
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule centred Concentration)
open StoredChips.Shape
open HeightStacks.Threshold

namespace HeightStacks.Shape

theorem measurable_step :
    ∀ {d : ℕ} (L : ℝ) (η : Site d → ℝ), Measurable fun x : Pt d => η (cellOf L x) := by
  intro d L η
  have h : Measurable fun x : Pt d => cellOf L x := Measurable.of_eval fun k => by
    have h1 : Measurable fun x : Pt d => L * x k := by fun_prop
    exact h1.floor
  exact (measurable_of_countable η).comp h

end HeightStacks.Shape
