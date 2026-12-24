import ArwThermodynamicAudit.Vocabulary.Thermodynamic
import ArwThermodynamicAudit.Vocabulary.Sandpile

/-!
# The density theorems on cubes (statements over Mathlib only)

Activated random walk on `ℤ^d` with sleep rate `lam > 0`. `driven d lam V` is one step of the driven-dissipative chain
on the finite set `V`: an active particle is added at a uniformly chosen site of `V`, the system settles, and particles
leaving `V` are removed. `rhoC d lam` is the fixation threshold defined from finite boxes. To read this file one needs
`Vocabulary/`, which imports only Mathlib. Each proof is the one intentional `sorry` of the challenge; `Solution.lean`
proves the same theorems from the library, and the comparator checks that the statements and the definitions they depend
on are identical. The last theorem is about the stochastic sandpile;
its driven chain is defined in `Vocabulary/Sandpile.lean`. Permitted axioms: `propext`, `Classical.choice`, `Quot.sound`. No person has read the argument.
-/

open MeasureTheory Filter Topology
open scoped Classical
open ArwMonotonicity ArwDensity ArwThermodynamic

namespace ArwThermodynamicAudit

/-- The theorem: under every stationary law of the driven chain on `{0, …, n-1}^d` the number of particles divided by
`n^d` differs from `rhoC` by more than `δ` with probability at most `exp (-c n^d)`, for all large `n`. There is exactly
one such law. -/
theorem density_theorem :
  ∀ (d : ℕ) (lam : ℝ), 2 ≤ d → 0 < lam →
    (rhoC d lam : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧
      (∀ n : ℕ, 1 ≤ n → ∃! p, IsStationary d lam (cube d n) p) ∧
      ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∃ n0 : ℕ, 1 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
        ∀ p, IsStationary d lam (cube d n) p →
          ∑ x ∈ Finset.univ.filter (fun x => δ < |(occ x : ℝ) / (n : ℝ) ^ d - rhoC d lam|), p x
            ≤ Real.exp (-c * (n : ℝ) ^ d) := by
  sorry

/-- The threshold is positive, so it is not the value `0` which Lean gives to the supremum of an unbounded set. -/
theorem threshold_pos :
  ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam → 0 < rhoC d lam := by
  sorry

/-- The stochastic sandpile: there is a number `ρ` in `[0, 1]`, depending on the dimension only, such that on every cube
`{0, …, n-1}^d` the driven chain has exactly one stationary law, and under it the number of particles divided by `n^d`
differs from `ρ` by more than `δ` with probability at most `exp (-c n^d)`, for all large `n`. It is not claimed that
`ρ` is a critical density. -/
theorem sandpile_density_theorem :
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∃ ρ ∈ Set.Icc (0 : ℝ) 1,
    (∀ n : ℕ, 1 ≤ n → ∃! p : (cube d n → Bool) → ℝ, Sandpile.IsStationary p) ∧
    ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∃ n0 : ℕ, 1 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
      ∀ p : (cube d n → Bool) → ℝ, Sandpile.IsStationary p →
        ∑ x ∈ Finset.univ.filter (fun x => δ < |(occ x : ℝ) / (n : ℝ) ^ d - ρ|), p x
          ≤ Real.exp (-c * (n : ℝ) ^ d) := by
  sorry

end ArwThermodynamicAudit
