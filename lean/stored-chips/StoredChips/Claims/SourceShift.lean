import StoredChips.Network

/-!
What the shift by the least solution does to the two conditioned laws.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal Classical
open ArwMonotonicity ArwDensity
open ArwStacks (Relabels relabel)
open StoredChips (Rule State Heights run ends IsStationary)

namespace HeightStacks

/-- Both events have the probability `det (1 - P)`, the shift carries one conditioned law
to the other, the positive directions stay fresh, and the terminal law does not depend on the
source. -/
def P4a : Prop :=
  ∀ (Ht : Type) [Alphabet Ht] [Fintype Ht] [MeasurableSpace Ht]
    [MeasurableSingletonClass Ht] (V : Type) [Fintype V] [DecidableEq V] (A : V → Type) [∀ i, Fintype (A i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)] (net : Net V A)
    (ν : Measure (Bits Ht V)),
    SelectionProb net ν ∧ ShiftBijection net ν ∧ FreshDirections net ν ∧
      TerminalLawSourceFree net ν

end HeightStacks
