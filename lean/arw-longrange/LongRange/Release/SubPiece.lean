/-
At one site with nothing held, `D(∅, ∅, {v})` is the mean change of the probability of a sleeper
at `v`: stabilization is linear and keeps constants.

Text: lines 182 and 213.
-/
import LongRange.StageBReleaseModel
import LongRange.StageBStepOneEndRoot
import LongRange.StepOne.StabSpecAt
import LongRange.StepOne.StabUniqueAt
import LongRange.StepOne.StabShared

open ArwMonotonicity ArwDensity

namespace ArwLongrange
namespace StageB
namespace Release

theorem SubPiece_holds : SubPiece := by
  intro V _ _ N hN r β v
  unfold bigD pmean
  refine Finset.sum_congr rfl fun a _ => congrArg (patWeight r a * ·) ?_
  have e : obs r ∅ {v} = fun ζ => 1 * asleepAt v ζ + -r * 1 := by
    funext ζ
    simp [obs, asleepAt, sub_eq_add_neg]
  have h1 : ∀ i : V, 1 ≤ (fun _ => 1 : V → ℕ) i := fun _ => le_rfl
  rw [e, StepOne.two_empty, StepOne.stabAt_lin StepOne.StabSpecAt_holds
    StepOne.StabUniqueAt_holds hN h1, StepOne.stabAt_const_one hN h1]
  ring

end Release
end StageB
end ArwLongrange
