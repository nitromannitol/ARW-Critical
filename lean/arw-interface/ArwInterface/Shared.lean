/-
Facts used by more than one file.

This file has statements only.
-/
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

open MeasureTheory Filter
open scoped Topology

namespace ArwInterface

/-- Slutsky's theorem when the `n`-th variables live on their own probability space: if `X n`
converges in distribution to `Z` and the distance of `X n` and `Y n` goes to `0` in probability,
then `Y n` converges in distribution to `Z`. -/
def SlutskyAcross : Prop :=
  ∀ (E : Type) [SeminormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] (Ω : ℕ → Type) [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (Ω' : Type) [MeasurableSpace Ω'] (P' : Measure Ω')
    [IsProbabilityMeasure P'] (X Y : ∀ n, Ω n → E) (Z : Ω' → E),
    TendstoInDistribution X atTop Z P P' →
    (∀ n, AEMeasurable (Y n) (P n)) →
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n => P n {ω | ε ≤ ‖Y n ω - X n ω‖}) atTop (𝓝 0)) →
    TendstoInDistribution Y atTop Z P P'

end ArwInterface
