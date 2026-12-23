/-
The event of no cycle and the event of minimality both have the determinant as probability.
-/
import ArwStacks.PopSelection
import ArwStacks.ShiftBijection
import ArwStacks.CountCocycle
import ArwStacks.ShiftsPreserve
import ArwStacks.AllMeasurable

open MeasureTheory

namespace ArwStacks

universe u v

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]

theorem SelectionProb_holds {net : Net V A} {ν : Measure (Bits V)} : SelectionProb net ν := by
  intro hstat htr
  obtain ⟨hdet, hF⟩ := PopSelection_holds (net := net) (ν := ν) hstat htr
  refine ⟨hdet, hF, ?_⟩
  have key := (Bij.measure_inter_preimage_Phi (net := net) (ν := ν) CountCocycle_holds
    (ShiftsPreserve_holds (net := net) (ν := ν)) (AllMeasurable_holds (net := net)) hstat htr 0).2 Set.univ MeasurableSet.univ
  rw [Set.preimage_univ, Set.inter_univ, Set.inter_univ] at key
  rw [← key, hF]

end ArwStacks
