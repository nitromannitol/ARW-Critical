import StoredChips.Network
import StoredChips.PopSelection
import StoredChips.ShiftBijection
import ArwStacks.CountCocycle
import StoredChips.ShiftsPreserve
import StoredChips.AllMeasurable

/-
Taken from `lean/arw-stacks/ArwStacks/SelectionProb.lean` (commit f59317d) and changed to stacks
of heights. The first comment below is that of the source.
-/

/-
The event of no cycle and the event of minimality both have the determinant as probability.
-/

open MeasureTheory

open ArwStacks

namespace HeightStacks

universe u v

variable {Ht : Type} [Alphabet Ht] [Fintype Ht] [MeasurableSpace Ht]
  [MeasurableSingletonClass Ht]

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]

theorem SelectionProb_holds {net : Net V A} {ν : Measure (Bits Ht V)} : SelectionProb net ν := by
  intro hstat htr
  obtain ⟨hdet, hF⟩ := PopSelection_holds (net := net) (ν := ν) hstat htr
  refine ⟨hdet, hF, ?_⟩
  have key := (Bij.measure_inter_preimage_Phi (net := net) (ν := ν) CountCocycle_holds
    (ShiftsPreserve_holds (net := net) (ν := ν)) (AllMeasurable_holds (Ht := Ht) (net := net)) hstat htr 0).2 Set.univ MeasurableSet.univ
  rw [Set.preimage_univ, Set.inter_univ, Set.inter_univ] at key
  rw [← key, hF]

end HeightStacks
