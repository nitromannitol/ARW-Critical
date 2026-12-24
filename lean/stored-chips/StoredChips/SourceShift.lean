import StoredChips.Claims.SourceShift
import StoredChips.SelectionProb
import StoredChips.ShiftBijection
import StoredChips.FreshDirections
import StoredChips.TerminalLawSourceFree

/-!
What the shift by the least solution does to the two conditioned laws. The four statements are proved in
`SelectionProb.lean`, `ShiftBijection.lean`, `FreshDirections.lean` and `TerminalLawSourceFree.lean`;
this file puts them together.
-/

open MeasureTheory

namespace HeightStacks

theorem P4a_holds : P4a := by
  intro Ht _ _ _ _ V _ _ A _ _ _ net ν
  have hmeas : AllMeasurable Ht net := AllMeasurable_holds (Ht := Ht) net
  have hsel : SelectionProb net ν := SelectionProb_holds
  have hbij : ShiftBijection net ν :=
    ShiftBijection_holds ArwStacks.CountCocycle_holds (ShiftsPreserve_holds net ν) hmeas
  exact ⟨hsel, hbij, FreshDirections_holds net ν hsel hmeas,
    TerminalLawSourceFree_holds net ν hbij hmeas⟩

#print axioms P4a_holds

end HeightStacks
