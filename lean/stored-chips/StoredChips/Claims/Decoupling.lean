import StoredChips.Defs

/-!
The decoupling lemma.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal Classical
open ArwMonotonicity ArwDensity
open ArwStacks (Relabels relabel)
open StoredChips (Rule State Heights run ends IsStationary)

namespace HeightStacks

/-- The decoupling lemma for independent copies of one stationary law. The constant may
depend on the law. -/
def SC0a : Prop :=
  ∀ (Ht : Type) [Alphabet Ht] [Fintype Ht] [MeasurableSpace Ht]
    [MeasurableSingletonClass Ht] (κ : Measure (Seq Ht)),
    SiteStationary κ → 1 ≤ topHgt Ht → ∀ (d : ℕ) [NeZero d], ∃ C : ℝ, 0 < C ∧ TestFrom d C fun V => prodLaw κ V

end HeightStacks
