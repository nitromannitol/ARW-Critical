import ArwExcursionsAudit.Vocabulary.Excursions

/-!
# The radial gap of point-source activated random walk (statement over Mathlib only)

`n` active particles start at the origin of `ℤ^d`, `d ≥ 2`, with sleep rate `lam > 0`. `Good d lam C n` says that the set
of visited sites is finite and that its outer radius exceeds the inner radius, and the volume radius, of the set with its
holes filled by the orders `log n` stated there. To read this file one needs `Vocabulary/`, which imports only Mathlib.
Each proof is the one intentional `sorry` of the challenge; `Solution.lean` proves the same theorems from the library,
and the comparator checks that the statements and the definitions they depend on are identical. Permitted axioms:
`propext`, `Classical.choice`, `Quot.sound`. No person has read the argument.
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
  sorry

/-- The measure under which the bound below is taken is a probability measure. -/
theorem instrMeasure_isProbability :
  ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam → IsProbabilityMeasure (instrMeasure d lam) := by
  sorry

end ArwExcursionsAudit
