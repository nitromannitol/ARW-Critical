/-
The definitions of the module `ArwInterface/Final.lean` (library `ArwInterface` of this folder) that the statement of the
challenge uses, restated under their library names. The code is copied from that module, and the
comparator rejects the solution if a definition used by the statement differs.
-/
import ArwInterfaceAudit.Vocabulary.Root

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace ArwInterface

/-- For every sleep rate: the run ends almost surely; the mean, the variance, the central limit
theorem, the statement at a fixed site, the remainder and the limit of the profile; and an exponent
as these statements ask for exists. -/
def FinalStatement : Prop :=
  Terminates ∧ MeanStatement ∧ VarStatement ∧ CLTStatement ∧ FixedSiteStatement ∧ RemStatement ∧
    ProfileStatement ∧ ∀ lam : ℝ, 0 < lam → ∃ β : ℝ, Exponent lam β

end ArwInterface
