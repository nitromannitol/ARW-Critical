import ArwExcursions.Main

/-!
The statements of `Challenge.lean`, proved by the library.
-/

open MeasureTheory ArwMonotonicity ArwDensity ArwPoint ArwExcursions
open scoped Topology NNReal

namespace ArwExcursionsAudit

/-- Theorem `main` of the written proof: for large `n`, outside a set of instructions of probability at most
`exp (-c (log n) ^ 3)`, the event `Good` holds. -/
theorem pointSourceGap :
  ∀ (d : ℕ) (lam : ℝ), 2 ≤ d → 0 < lam →
    0 < rhoC d lam ∧ rhoC d lam ≤ 1 ∧
    ∃ c : ℝ, 0 < c ∧ ∃ (C : ℝ) (n0 : ℕ), ∀ n : ℕ, n0 ≤ n →
      instrMeasure d lam {ins | ¬ Good d lam C n ins}
        ≤ ENNReal.ofReal (Real.exp (-c * (Real.log n) ^ 3)) := by
  exact ArwExcursions.pointSourceGap_holds

/-- The measure under which the bound below is taken is a probability measure. -/
theorem instrMeasure_isProbability :
  ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam → IsProbabilityMeasure (instrMeasure d lam) := by
  intro d lam hd hlam
  have := ArwDensity.isProbabilityMeasure_instrLaw d lam hd hlam
  unfold instrMeasure
  infer_instance

end ArwExcursionsAudit
