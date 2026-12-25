import StoredChipsShape.SubsequenceCompactness
import StoredChipsShape.LineCalculus
import StoredChipsShape.SubsequenceModes

/-!
`CompactnessAndLine`, put together from the three files imported here: compactness, subsequences,
and the line.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Classical Topology BoundedContinuousFunction
open ArwMonotonicity ArwDensity ArwStacks
open StoredChips (Rule centred Concentration)
open StoredChips.Shape
open HeightStacks.Threshold

namespace HeightStacks.Shape

theorem compactnessAndLine_holds :
    CompactnessAndLine :=
  ⟨exists_uniform_subseq, convModes_of_subseq, line_calculus⟩

end HeightStacks.Shape
