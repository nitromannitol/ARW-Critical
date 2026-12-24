import DivisibleEndpoint.Main

/-!
The statement of `Challenge.lean`, proved by `DivisibleEndpoint.stabilization_three`.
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
  exact DivisibleEndpoint.stabilization_three

end DivisibleEndpointAudit
