/- The stabilization with a threshold ends with probability one. -/
import LongRange.StepOne.StabShared

open ArwMonotonicity

namespace ArwLongrange.StepOne

universe u

theorem StabMassAt_holds : StabMassAt.{u} := fun _ _ _ _ hN _ hθ _ η =>
  stabAt_const_one hN hθ η

end ArwLongrange.StepOne
