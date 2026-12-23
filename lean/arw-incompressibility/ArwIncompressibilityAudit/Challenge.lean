import ArwIncompressibilityAudit.Vocabulary.Incompressibility

/-!
# Incompressibility of activated random walk (statement over Mathlib only)

Activated random walk on `ℤ^d`, `d ≥ 2`, with sleep rate `lam > 0`. `wired d lam U` is the law of the sleeping particles
when one active particle starts at every site of the finite set `U`, particles leaving `U` are removed and the system
settles. `IsWiredLimit d lam μ` says that `μ` is the limit of these laws as `U` increases, and `dens d μ` is its density.
To read this file one needs `Vocabulary/`, which imports only Mathlib. Each proof is the one intentional `sorry` of the
challenge; `Solution.lean` proves the same theorems from the library, and the comparator checks that the statements and
the definitions they depend on are identical. Permitted axioms: `propext`, `Classical.choice`, `Quot.sound`. No person
has read the argument.
-/

open MeasureTheory Filter Topology
open scoped Classical
open ArwMonotonicity ArwDensity ArwIncompressibility

namespace ArwIncompressibilityAudit

/-- The theorem: for every limit `μ` of the wired laws and every `δ > 0`, both tails of the number of particles in
`{1, …, L}^d` at distance `δ L^d` from the mean are at most `exp (-c L^d)`, under `μ` and under the wired law of every
finite set which contains the cube. Such a limit exists. -/
theorem incompressibility :
  ∀ (d : ℕ) (lam : ℝ), 2 ≤ d → 0 < lam →
    (∃ μ : Measure (Site d → Bool), IsWiredLimit d lam μ) ∧
    ∀ μ : Measure (Site d → Bool), IsWiredLimit d lam μ → ∀ δ : ℝ, 0 < δ →
      ∃ c : ℝ, 0 < c ∧ ∃ L0 : ℕ, 1 ≤ L0 ∧
        (∀ L : ℕ, 1 ≤ L →
          μ.real (upperEv d L (dens d μ + δ)) ≤ Real.exp (-(c * (L : ℝ) ^ d)) ∧
          ∀ U : Finset (Site d), pcube d L ⊆ U →
            wiredPr lam U (upperEv d L (dens d μ + δ)) ≤ Real.exp (-(c * (L : ℝ) ^ d))) ∧
        (∀ L : ℕ, L0 ≤ L →
          μ.real (lowerEv d L (dens d μ - δ)) ≤ Real.exp (-(c * (L : ℝ) ^ d)) ∧
          ∀ U : Finset (Site d), pcube d L ⊆ U →
            wiredPr lam U (lowerEv d L (dens d μ - δ)) ≤ Real.exp (-(c * (L : ℝ) ^ d))) := by
  sorry

/-- The wired law, under which the second bounds are taken, is a probability. -/
theorem wired_isProbability :
  ∀ (d : ℕ) (lam : ℝ) (V : Finset (Site d)), 1 ≤ d → 0 < lam →
    (∀ x, 0 ≤ wired d lam V x) ∧ ∑ x, wired d lam V x = 1 := by
  sorry

end ArwIncompressibilityAudit
