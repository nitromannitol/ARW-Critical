/- Stabilizing first with a higher threshold, on a part of the sites, changes nothing. -/
import LongRange.StepOne.StabShared

open ArwMonotonicity

namespace ArwLongrange.StepOne

universe u

theorem StabNest_holds : StabNest.{u} := by
  intro V _ _ N hN W W' θ θ' hW hθ hθ' f
  refine eq_stabAt_of_harmonic hN (fun i => (hθ i).trans (hθ' i))
    (fun η i hi ha => ?_) fun _ _ => rfl
  exact harmonic_stabAt hN hθ f η i (hW hi) ((hθ' i).trans ha)

end ArwLongrange.StepOne
