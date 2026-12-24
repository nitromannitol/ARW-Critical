/-
One step which the martingale identity and the moment bound of `ArwInterface.Fresh` share.

This file has statements only.
-/
import ArwInterface.Fresh
import Mathlib.Probability.Martingale.Basic

open MeasureTheory LatticeProb

namespace ArwInterface

/-- Under the assumptions of `FreshSigns`, without the one on the squares, the sums form a
martingale for some filtration. -/
def ReadMartingale : Prop :=
  ∀ (ι α : Type) [Countable ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (ν : Measure α) [IsProbabilityMeasure ν] (h : α → ℝ), (∀ a, |h a| ≤ 1) → ∫ a, h a ∂ν = 0 →
    ∀ idx : ℕ → (ι → α) → ι, IsExploration (X := fun _ => α) idx →
      ReadsOnlyRevealed (X := fun _ => α) idx →
    ∀ w : ℕ → (ι → α) → ℝ, (∀ t, Measurable (w t)) → (∃ B : ℝ, ∀ t ω, |w t ω| ≤ B) →
      Predictable idx w →
    ∃ ℱ : Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (ι → α)),
      Martingale (readSum idx h w) ℱ (Measure.infinitePi fun _ : ι => ν)

end ArwInterface
