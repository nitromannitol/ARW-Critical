/-
The law of the stochastic sandpile, from the module `HighDim/Ident/Pieces.lean` of critical-densities, restated under
its library name. The code is copied from that module, and the comparator rejects the solution if it differs.
-/
import SandpileSpreadAudit.Vocabulary.PointStatements

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwHighDim

/-- The Poisson field of mean `p` and the directions. -/
noncomputable def sLaw (d : ℕ) [NeZero d] (p : ℝ≥0) : Measure (SStacks d) :=
  (Measure.infinitePi fun _ : Site d => poissonMeasure p).prod (arrowMeasure d)

end ArwHighDim
