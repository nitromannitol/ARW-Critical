import StoredChips.Defs

/-!
The lower bound for the density. It holds for every `ρ` at which the heights concentrate.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal Classical
open ArwMonotonicity ArwDensity
open ArwStacks (Relabels relabel)
open StoredChips (Rule State Heights run ends IsStationary)

namespace HeightStacks

/-- The lower bound: `K(0,1) P(η_i = 0) ≤ P(η_i = 1)` at every site, so the mean height is at
least `K(0,1) / (1 + K(0,1))`, and so is the density. -/
def SP7 : Prop :=
  ∀ (R : Rule) (d : ℕ) [NeZero d] (ρ : ℝ), BoxConcentration d (fun V => nuK R V) ρ →
    (R.K 0 1).toReal / (1 + (R.K 0 1).toReal) ≤ ρ

end HeightStacks
