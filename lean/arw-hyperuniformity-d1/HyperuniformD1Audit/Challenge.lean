import HyperuniformD1Audit.Vocabulary

/-!
# Hyperuniformity of activated random walk in dimension one (statement over Mathlib only)

Each proof is the one intentional `sorry` of the challenge; `Solution.lean` proves the same theorems
from the library, and the comparator checks that the statements and the definitions they depend on
are identical. Permitted axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace HyperuniformD1Audit

/-- The limit exists, so the theorems below are not about nothing. -/
theorem exists_wiredLimit :
  ∀ lam : ℝ, 0 < lam → ∃ μ : Measure (ℤ → Bool), IsWiredLimit lam μ := by
  sorry

/-- The variance of the number of particles in `{1, ..., n}` grows slower than `n`. -/
theorem hyperuniform :
  ∀ lam : ℝ, 0 < lam → ∀ μ : Measure (ℤ → Bool), IsWiredLimit lam μ →
    Tendsto (fun n : ℕ => variance (count n) μ / n) atTop (𝓝 0) := by
  sorry

/-- The variance of the number of particles in `{1, ..., n}` is at most a constant times
`n ^ (2 * β)`, where `2 * β < 1`. -/
theorem variance_le_rpow :
  ∀ lam : ℝ, 0 < lam → ∃ β C : ℝ, 0 < β ∧ β < 1 / 2 ∧
    ∀ μ : Measure (ℤ → Bool), IsWiredLimit lam μ → ∀ n : ℕ, 1 ≤ n →
      variance (count n) μ ≤ C * (n : ℝ) ^ (2 * β) := by
  sorry

end HyperuniformD1Audit
