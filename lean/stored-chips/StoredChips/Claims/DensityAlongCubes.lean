import StoredChips.Defs

/-!
A density along a sequence of cubes.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal Classical
open ArwMonotonicity ArwDensity
open ArwStacks (Relabels relabel)
open StoredChips (Rule State Heights run ends IsStationary)

namespace HeightStacks

/-- A density, between `0` and the bound of the heights, along a sequence of cubes. -/
def SC2 : Prop :=
  ∀ (Ht : Type) [Alphabet Ht] [Fintype Ht] [MeasurableSpace Ht]
    [MeasurableSingletonClass Ht] (κ : Measure (Seq Ht)),
    SiteStationary κ → 1 ≤ topHgt Ht → ∀ (d : ℕ) [NeZero d],
      FirstFrom d fun V => prodLaw κ V

end HeightStacks
