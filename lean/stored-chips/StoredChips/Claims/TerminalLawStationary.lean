import StoredChips.Defs

/-!
The terminal law is a stationary law of the driven chain.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal Classical
open ArwMonotonicity ArwDensity
open ArwStacks (Relabels relabel)
open StoredChips (Rule State Heights run ends IsStationary)

namespace HeightStacks

/-- The terminal law is invariant under an addition at every single site, and so it is a
stationary law of the driven chain, where the site is uniform. -/
def P5b : Prop :=
  ∀ (R : Rule) (d : ℕ) [NeZero d] (V : Finset (Site d)), V.Nonempty →
    (∀ (i : V) (y : Heights R V),
      ∑ x, statVec R V x * ends (x, Pi.single i 1) y = statVec R V y) ∧
    IsStationary (statVec R V)

end HeightStacks
