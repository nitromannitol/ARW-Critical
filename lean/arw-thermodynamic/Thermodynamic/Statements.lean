/-
Activated random walk on a cube: under the stationary law of the driven chain the density is close
to the fixation threshold, up to a probability exponentially small in the volume.

Definitions and the statement.
-/
import ArwDensity.Defs

open ArwMonotonicity ArwDensity
open scoped Classical

namespace ArwThermodynamic

/-- `p` is a stationary law of the driven chain on `V`. -/
def IsStationary (d : ℕ) (lam : ℝ) (V : Finset (Site d)) (p : (V → Bool) → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1 ∧ driven d lam V p = p

/-- The density theorem in dimension at least two, at every sleep rate: on every cube
`{0, ..., n-1}^d` the driven chain has exactly one stationary law, and under it the number of
particles divided by `n^d` is close to the fixation threshold. -/
def DensityTheorem : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 2 ≤ d → 0 < lam →
    (rhoC d lam : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧
      (∀ n : ℕ, 1 ≤ n → ∃! p, IsStationary d lam (cube d n) p) ∧
      ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∃ n0 : ℕ, 1 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
        ∀ p, IsStationary d lam (cube d n) p →
          ∑ x ∈ Finset.univ.filter (fun x => δ < |(occ x : ℝ) / (n : ℝ) ^ d - rhoC d lam|), p x
            ≤ Real.exp (-c * (n : ℝ) ^ d)

/-- `DensityTheorem` in every dimension. -/
def DensityTheoremAll : Prop :=
  ∀ (d : ℕ) (lam : ℝ), 1 ≤ d → 0 < lam →
    (rhoC d lam : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧
      (∀ n : ℕ, 1 ≤ n → ∃! p, IsStationary d lam (cube d n) p) ∧
      ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∃ n0 : ℕ, 1 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
        ∀ p, IsStationary d lam (cube d n) p →
          ∑ x ∈ Finset.univ.filter (fun x => δ < |(occ x : ℝ) / (n : ℝ) ^ d - rhoC d lam|), p x
            ≤ Real.exp (-c * (n : ℝ) ^ d)

end ArwThermodynamic
