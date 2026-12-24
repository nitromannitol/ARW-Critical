/- A harmonic function is determined by its values on the states which are stable. -/
import LongRange.StepOne.StabShared

open ArwMonotonicity

namespace ArwLongrange.StepOne

universe u

theorem StabUniqueAt_holds : StabUniqueAt.{u} := fun _ _ _ _ hN _ hθ _ _ _ hH hf =>
  eq_stabAt_of_harmonic hN hθ hH hf

end ArwLongrange.StepOne
