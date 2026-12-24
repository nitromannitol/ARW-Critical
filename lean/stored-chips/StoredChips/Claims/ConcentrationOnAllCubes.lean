import StoredChips.Defs

/-!
Concentration on all large cubes.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal Classical
open ArwMonotonicity ArwDensity
open ArwStacks (Relabels relabel)
open StoredChips (Rule State Heights run ends IsStationary)

namespace HeightStacks

/-- Smallness along one sequence of cubes gives concentration on all large cubes. -/
def SC3 : Prop :=
  ∀ (Ht : Type) [Alphabet Ht] [Fintype Ht] [MeasurableSpace Ht]
    [MeasurableSingletonClass Ht] (κ : Measure (Seq Ht)),
    SiteStationary κ → 1 ≤ topHgt Ht → ∀ (d : ℕ) [NeZero d],
      ThermoFrom d fun V => prodLaw κ V

end HeightStacks
