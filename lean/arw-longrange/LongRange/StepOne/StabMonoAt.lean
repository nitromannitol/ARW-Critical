/- The mean after stabilizing with a threshold is monotone in the function. -/
import LongRange.StepOne.StabShared

open Filter ArwMonotonicity

namespace ArwLongrange.StepOne

universe u

theorem StabMonoAt_holds : StabMonoAt.{u} := by
  intro V _ _ N hN θ hθ W f f' h η
  refine le_of_tendsto_of_tendsto' (tendsto_stabAt hN hθ f η) (tendsto_stabAt hN hθ f' η)
    fun n => ?_
  refine iterate_ostepAt_mono_on hN hθ (m := mass η) (fun ζ _ => ?_) n η le_rfl
  unfold onStableAt
  split
  exacts [h ζ, le_rfl]

end ArwLongrange.StepOne
