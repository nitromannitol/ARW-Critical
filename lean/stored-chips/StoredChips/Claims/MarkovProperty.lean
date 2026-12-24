import StoredChips.Defs

/-!
The Markov property of the two-sided chain.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal Classical
open ArwMonotonicity ArwDensity
open ArwStacks (Relabels relabel)
open StoredChips (Rule State Heights run ends IsStationary)

namespace HeightStacks

/-- The Markov property of the two-sided chain at the index `a`: given the present and the
past, the future is the chain of the rule from the present height. `P` is an event of the past with
the present, `F` one of the present with the future. -/
def P3a2 : Prop :=
  ∀ (R : Rule) (a : ℤ) (P F : Set (ℕ → Fin (R.B + 1))), MeasurableSet P → MeasurableSet F →
    siteLaw R {s | (fun n : ℕ => s (a - n)) ∈ P ∧ (fun n : ℕ => s (a + n)) ∈ F}
      = ∫⁻ s in {s : Seq (Fin (R.B + 1)) | (fun n : ℕ => s (a - n)) ∈ P}, chainLaw R (s a) F ∂siteLaw R

end HeightStacks
