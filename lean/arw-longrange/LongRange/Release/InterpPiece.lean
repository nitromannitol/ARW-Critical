/-
Interpolation and freshness: the mean over the states with `j` held of a function of the
coordinates which does not read `j` is the sum of the values of the terms `put`.

Text: line 215.
-/
import LongRange.Release.Interp
import LongRange.Release.PatMean

open ArwMonotonicity ArwDensity

namespace ArwLongrange.StageB.Release

theorem InterpPiece_holds : InterpPiece := by
  intro V _ _ P p lam r β hN _ _ _ _ H j hj f hf
  have hθ : ∀ i, 1 ≤ StepOne.two (insert j H) i := fun i => by
    unfold StepOne.two
    split_ifs <;> omega
  unfold relMean
  rw [funext (interp_point r H j hj f hf), sum_put]
  exact pmean_sum hN.2.2.2 r β hθ _ _ _ _

end ArwLongrange.StageB.Release
