/-
The strict lower bound for the stochastic sandpile in dimension one: the two statements from which,
together with the identification in dimension one and the theorem for `d ≥ 2`, the strict bound
follows in every dimension.
-/
import HighDim.Statements

open MeasureTheory Filter ArwDensity ArwStacks ArwPoint
open scoped Topology NNReal

namespace ArwHighDim.One

/-- The lower bound for the driven density in every dimension, `d = 1` included. -/
def DrivenBoundAll : Prop :=
  ∀ (d : ℕ) [NeZero d], 1 ≤ d → ∀ ρ ∈ Set.Icc (0 : ℝ) 1,
    Concentrates d (fun _ => parityBits) ρ → lowerBound d ≤ ρ

/-- On the line, the stochastic sandpile fixates below the bound. -/
def FixOne : Prop := ∀ r : ℝ≥0, (r : ℝ) < lowerBound 1 → SFixates 1 r

end ArwHighDim.One
