import DivisibleEndpointAudit.Vocabulary.Setting
import Mathlib.Order.CompletePartialOrder

/-!
# The third moment on graphs of bounded degree (statement over Mathlib only)

The statement has no hypotheses beyond those written in it. The definitions that it uses are in the three
files of `Vocabulary/`, which import only Mathlib. The proof here is the one intentional `sorry` of the
challenge; `Solution.lean` proves the same theorem from the library, and the comparator checks that
the statement and the definitions it depends on are identical. Permitted axioms: `propext`,
`Classical.choice`, `Quot.sound`.

`Mathlib.Order.CompletePartialOrder` is imported, after the vocabulary, so that `⨆` over the vertices is
elaborated with the same instance here as in the solution, where the library brings that file in.
-/

open MeasureTheory
open scoped ENNReal

namespace DivisibleEndpointAudit

universe u

/-- On every infinite connected graph of bounded degree, i.i.d. masses with mean in `[-∞, 1)` and a
finite third moment of the positive part give a uniformly bounded expected odometer, and the
sandpile stabilizes almost surely. -/
theorem stabilization_three :
  ∀ {V : Type u} {G : SimpleGraph V} [G.LocallyFinite] [Infinite V] [MeasurableSpace V]
    [MeasurableSingletonClass V], G.Connected → ∀ d : ℕ, RWRS.BoundedDegree G d →
    ∀ ν : Measure ℝ, IsProbabilityMeasure ν → RWRS.extMean ν < 1 →
      RWRS.posMoment ν 3 ≠ ⊤ →
        (⨆ v : V, ∫⁻ σ, RWRS.odometerLimit G σ v ∂(RWRS.iidLaw V ν)) ≠ ⊤ ∧
          RWRS.iidLaw V ν {σ : V → ℝ | RWRS.Stabilizes G σ} = 1 := by
  sorry

end DivisibleEndpointAudit
