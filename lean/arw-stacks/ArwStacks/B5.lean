import ArwStacks.Sampler

/-!
# Backward cycle popping: the statement as one proposition

The definitions and the five parts are those of `Sampler`. Added here are the
two facts without which the parts would not say enough: measurability (the image of a measure under
a map which is not measurable is `0`, and then `PopLaw` would hold for no reason) and the
probability of the event with no cycle.
-/

open MeasureTheory

namespace ArwStacks

universe u v

variable {V : Type u} [Fintype V] [DecidableEq V] {A : V → Type v}
  [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
variable (net : Net V A) (ν : Measure (Bits V))

def PopMeasurable : Prop :=
  MeasurableSet net.Fev ∧ Measurable net.kappa ∧ Measurable net.popped

def PopSelection : Prop :=
  Stationary ν → net.Transient →
    0 < (1 - net.P).det ∧ net.law ν net.Fev = ENNReal.ofReal (1 - net.P).det

/-- Popping ends (`PopStops`, `PopUnique`), the law after it (`PopSelection`, `PopLaw`), the law of
the counts (`PopTail`) and the comparison of the least supersolutions (`PopCompare`). -/
def BackwardPopping : Prop :=
  PopStops net ∧ PopUnique net ∧ PopMeasurable net ∧ PopSelection net ν ∧ PopLaw net ν ∧
    PopTail net ∧ PopCompare net

end ArwStacks
