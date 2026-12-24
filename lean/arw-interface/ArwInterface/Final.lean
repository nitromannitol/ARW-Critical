/-
Activated random walk in dimension one, the driven odometer: the final statement.

`FinalStatement` says that the run ends almost surely, so that the final configuration and the
odometer have their meaning, and adds the parts of `mainTheorem`. The last part, the existence of
an exponent, has no premise here: the bound on the fluctuations is an argument of the theorem
below, and it is a theorem of its own.
-/
import ArwInterface.Root

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace ArwInterface

/-- For every sleep rate: the run ends almost surely; the mean, the variance, the central limit
theorem, the statement at a fixed site, the remainder and the limit of the profile; and an exponent
as these statements ask for exists. -/
def FinalStatement : Prop :=
  Terminates ∧ MeanStatement ∧ VarStatement ∧ CLTStatement ∧ FixedSiteStatement ∧ RemStatement ∧
    ProfileStatement ∧ ∀ lam : ℝ, 0 < lam → ∃ β : ℝ, Exponent lam β

theorem finalStatement_of (run : Terminates) (main : mainTheorem)
    (input : ArwHyper.Fluctuations) : FinalStatement := by
  obtain ⟨mean, var, clt, fixed, rem, profile, exponent⟩ := main
  exact ⟨run, mean, var, clt, fixed, rem, profile, exponent input⟩

end ArwInterface
