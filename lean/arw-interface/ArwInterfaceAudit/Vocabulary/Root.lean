/-
The definitions of the module `ArwInterface/Root.lean` (library `ArwInterface` of this folder) that the statement of the
challenge uses, restated under their library names. The code is copied from that module, and the
comparator rejects the solution if a definition used by the statement differs.
-/
import ArwInterfaceAudit.Vocabulary.OdometerStatements
import ArwInterfaceAudit.Vocabulary.Limit

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace ArwInterface

/-- The limit of the whole profile for the model (`t:main`). -/
def ProfileStatement : Prop :=
  ∀ lam : ℝ, 0 < lam → ∃ h : ∀ n, IsProbabilityMeasure (sampleLaw lam n),
    haveI := h
    SpatialLimit (sampleLaw lam) (fun n ω i => (modelU n i ω : ℝ))

end ArwInterface
