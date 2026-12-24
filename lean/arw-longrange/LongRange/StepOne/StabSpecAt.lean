/- The mean after stabilizing with a threshold is harmonic and is `f` on the stable states. -/
import LongRange.StepOne.StabShared

open ArwMonotonicity

namespace ArwLongrange.StepOne

universe u

theorem StabSpecAt_holds : StabSpecAt.{u} := fun _ _ _ _ hN _ hθ _ f =>
  ⟨harmonic_stabAt hN hθ f, fun _ h => stabAt_of_stable h f⟩

end ArwLongrange.StepOne
