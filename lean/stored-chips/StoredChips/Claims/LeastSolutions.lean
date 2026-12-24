import StoredChips.Network

/-!
Least solutions of the signed equations, and the comparison with the popped lists.
-/

open MeasureTheory

namespace HeightStacks

/-- Least solutions of the signed equations, and the comparison with the popped lists. -/
def T1b : Prop :=
  ∀ (Ht : Type) [Alphabet Ht] [Fintype Ht] [MeasurableSpace Ht]
    [MeasurableSingletonClass Ht] (V : Type) [Fintype V] [DecidableEq V] (A : V → Type) [∀ i, Fintype (A i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)] (net : Net V A),
    PopCompare Ht net ∧ LeastSolves Ht net ∧ LeastMonotone Ht net ∧ LeastRestrict Ht net ∧
      ∀ ν : Measure (Bits Ht V), LeastExists net ν

end HeightStacks
