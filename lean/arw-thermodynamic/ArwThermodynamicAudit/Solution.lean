import Thermodynamic.Main
import Thermodynamic.Sandpile.Main

/-!
The statements of `Challenge.lean`, proved by the library.
-/

open MeasureTheory Filter Topology
open scoped Classical
open ArwMonotonicity ArwDensity ArwThermodynamic

namespace ArwThermodynamicAudit

/-- The theorem: under every stationary law of the driven chain on `{0, …, n-1}^d` the number of particles divided by
`n^d` differs from `rhoC` by more than `δ` with probability at most `exp (-c n^d)`, for all large `n`. There is exactly
one such law. -/
theorem density_theorem :
  ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam →
    (rhoC d lam : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧
      (∀ n : ℕ, 1 ≤ n → ∃! p, IsStationary d lam (cube d n) p) ∧
      ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∃ n0 : ℕ, 1 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
        ∀ p, IsStationary d lam (cube d n) p →
          ∑ x ∈ Finset.univ.filter (fun x => δ < |(occ x : ℝ) / (n : ℝ) ^ d - rhoC d lam|), p x
            ≤ Real.exp (-c * (n : ℝ) ^ d) := by
  exact ArwThermodynamic.densityTheoremAll

/-- The threshold is positive, so it is not the value `0` which Lean gives to the supremum of an unbounded set. -/
theorem threshold_pos :
  ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam → 0 < rhoC d lam := by
  intro d lam hd hlam
  exact (ArwDensity.density_conjecture_holds d lam hd hlam).1

/-- The stochastic sandpile: there is a number `ρ` in `[0, 1]`, depending on the dimension only, such that on every cube
`{0, …, n-1}^d` the driven chain has exactly one stationary law, and under it the number of particles divided by `n^d`
differs from `ρ` by more than `δ` with probability at most `exp (-c n^d)`, for all large `n`. It is not claimed that
`ρ` is a critical density. -/
theorem sandpile_density_theorem :
  ∀ (d : ℕ) [NeZero d], 1 ≤ d → ∃ ρ ∈ Set.Icc (0 : ℝ) 1,
    (∀ n : ℕ, 1 ≤ n → ∃! p : (cube d n → Bool) → ℝ, Sandpile.IsStationary p) ∧
    ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∃ n0 : ℕ, 1 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
      ∀ p : (cube d n → Bool) → ℝ, Sandpile.IsStationary p →
        ∑ x ∈ Finset.univ.filter (fun x => δ < |(occ x : ℝ) / (n : ℝ) ^ d - ρ|), p x
          ≤ Real.exp (-c * (n : ℝ) ^ d) := by
  exact ArwThermodynamic.Sandpile.sandpileDensityTheorem

end ArwThermodynamicAudit
