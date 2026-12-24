import StoredChips.Claims.ShiftsAndInverseEquation
import StoredChips.AllMeasurable
import StoredChips.PopMeasurable
import StoredChips.ShiftsPreserve
import StoredChips.PopSelection
import StoredChips.InverseEquation
import StoredChips.OrdinaryTranslate
import StoredChips.OrdinaryAction

/-!
The seven statements of `T4a` are proved in `AllMeasurable.lean`, `ShiftsPreserve.lean`,
`InverseEquation.lean`, `OrdinaryAction.lean`, `OrdinaryTranslate.lean`, `PopMeasurable.lean` and
`PopSelection.lean`; this file puts them together.
-/

open MeasureTheory

namespace HeightStacks

theorem T4a_holds : T4a := by
  intro Ht _ _ _ _ V _ _ A _ _ _ net
  exact ⟨AllMeasurable_holds (Ht := Ht) net, PopMeasurable_holds (Ht := Ht) net,
    OrdinaryTranslate_holds, fun ν => ⟨ShiftsPreserve_holds net ν, InverseEquation_holds net ν,
      OrdinaryAction_holds, PopSelection_holds net ν⟩⟩

#print axioms T4a_holds

end HeightStacks
