import StoredChips.Defs

/-!
The driven chain has at most one stationary law.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal Classical
open ArwMonotonicity ArwDensity
open ArwStacks (Relabels relabel)
open StoredChips (Rule State Heights run ends IsStationary)

namespace HeightStacks

/-- The driven chain on a nonempty finite set has at most one stationary law, because the
state with all heights `B` is reached from every state. -/
def SP6 : Prop :=
  ∀ (R : Rule) (d : ℕ) [NeZero d] (V : Finset (Site d)), V.Nonempty →
    ∀ p q : Heights R V → ℝ, IsStationary p → IsStationary q → p = q

end HeightStacks
