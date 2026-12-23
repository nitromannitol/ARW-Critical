import AlignedRotor

/-!
# The solution

The statements of `Challenge.lean`, where the definitions are those of the libraries; each proof is the library theorem.
-/

namespace AlignedRotorAudit

theorem circularity : AlignedRotor.alignedCircularity := by
  exact AlignedRotor.alignedCircularity_holds

theorem release : AlignedRotor.alignedRelease := by
  exact AlignedRotor.alignedRelease_holds

theorem departures : AlignedRotor.alignedStack_departures := by
  exact AlignedRotor.alignedStack_departures_holds

end AlignedRotorAudit
