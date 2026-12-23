import FourSectors

/-!
# The solution

The statements of `Challenge.lean`, where the definitions are those of the libraries; each proof is the library theorem.
-/

namespace FourSectorsAudit

theorem sectors : AlignedRotor.FourSectors.Theorem1 := by
  exact AlignedRotor.FourSectors.theorem1_holds

theorem unique : AlignedRotor.FourSectors.FirstEntryUnique := by
  exact AlignedRotor.FourSectors.firstEntryUnique_holds

theorem rate : AlignedRotor.FourSectors.RateTheorem := by
  exact AlignedRotor.FourSectors.rateTheorem_holds

theorem proportions : AlignedRotor.FourSectors.LimitingProportions := by
  exact AlignedRotor.FourSectors.limitingProportions_holds

theorem release : AlignedRotor.alignedRelease := by
  exact AlignedRotor.alignedRelease_holds

end FourSectorsAudit
