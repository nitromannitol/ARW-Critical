import FinalRotors

/-!
# The solution

The statements of `Challenge.lean`, where the definitions are those of the libraries; each proof is the library theorem.
-/

namespace FinalRotorsAudit

theorem density : FinalRotors.finalRotorDensity := by
  exact FinalRotors.finalRotorDensity_holds

theorem process : FinalRotors.finalRotorDensityProcess := by
  exact FinalRotors.finalRotorDensityProcess_holds

theorem release : AlignedRotor.alignedRelease := by
  exact AlignedRotor.alignedRelease_holds

end FinalRotorsAudit
