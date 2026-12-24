import StoredChips.Network

/-!
Measurability, invariance under shifts, the inverse equation, the action of the walk without storage,
and the probability of the first event.
-/

open MeasureTheory

namespace HeightStacks

/-- Measurability, invariance under shifts, the inverse equation, the action of the walk
without storage, and the probability of the first event. -/
def T4a : Prop :=
  ∀ (Ht : Type) [Alphabet Ht] [Fintype Ht] [MeasurableSpace Ht]
    [MeasurableSingletonClass Ht] (V : Type) [Fintype V] [DecidableEq V] (A : V → Type) [∀ i, Fintype (A i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)] (net : Net V A),
    AllMeasurable Ht net ∧ PopMeasurable Ht net ∧ OrdinaryTranslate Ht net ∧
      ∀ ν : Measure (Bits Ht V), ShiftsPreserve net ν ∧ InverseEquation net ν ∧
        OrdinaryAction net ν ∧ PopSelection net ν

end HeightStacks
