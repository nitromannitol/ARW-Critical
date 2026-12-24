/-
The stochastic sandpile on a cube: under the stationary law of the driven chain the density is close
to a constant, up to a probability exponentially small in the volume.

Definitions and the statement.
-/
import ArwDensity.Defs

open ArwMonotonicity ArwDensity
open scoped Classical

namespace ArwThermodynamic.Sandpile

variable {d : ℕ} {V : Finset (Site d)}

/-- One more particle at the neighbour of `i` in the direction `a`; it is removed if that
neighbour lies outside `V`. -/
def send (i : V) (a : Fin d × Bool) (m : V → ℕ) : V → ℕ :=
  fun j => m j + if (j : Site d) = nbr (i : Site d) a then 1 else 0

/-- The toppling of `i`: two particles leave `i`, in the directions `a` and `b`. -/
def topple (i : V) (a b : Fin d × Bool) (m : V → ℕ) : V → ℕ :=
  send i b (send i a (Function.update m i (m i - 2)))

/-- One step of stabilization: a site holding at least two particles topples, the two directions
being independent and uniform; a stable configuration stays. -/
noncomputable def step [NeZero d] (m : V → ℕ) : PMF (V → ℕ) :=
  if h : ∃ i, 2 ≤ m i then
    (PMF.uniformOfFintype ((Fin d × Bool) × (Fin d × Bool))).map
      fun ab => topple h.choose ab.1 ab.2 m
  else PMF.pure m

/-- The configuration after `k` steps of stabilization. -/
noncomputable def run [NeZero d] : ℕ → (V → ℕ) → PMF (V → ℕ)
  | 0, m => PMF.pure m
  | k + 1, m => (step m).bind (run k)

/-- The stable configuration with occupation pattern `x`. -/
def conf (x : V → Bool) : V → ℕ := fun i => if x i then 1 else 0

/-- The probability that the stabilization of `m` ends with the pattern `y`. The probabilities
under the supremum increase with `k`. -/
noncomputable def ends [NeZero d] (m : V → ℕ) (y : V → Bool) : ℝ :=
  ⨆ k, (run k m (conf y)).toReal

/-- One step of the driven chain: one particle is added at a uniform site of `V`, then `V` is
stabilized. On the empty set the value is `0`. -/
noncomputable def driven [NeZero d] (p : (V → Bool) → ℝ) : (V → Bool) → ℝ :=
  fun y => (∑ i : V, ∑ x, p x * ends (conf x + Pi.single i 1) y) / (V.card : ℝ)

/-- `p` is a stationary law of the driven chain on `V`. -/
def IsStationary [NeZero d] (p : (V → Bool) → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1 ∧ driven p = p

/-- The density theorem for the stochastic sandpile in dimension at least two: there is a number
`ρ` in `[0, 1]`, depending on the dimension only, such that on every cube `{0, ..., n-1}^d` the driven
chain has exactly one stationary law, and under it the number of particles divided by `n^d` is close
to `ρ`. -/
def SandpileDensityTheorem : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∃ ρ ∈ Set.Icc (0 : ℝ) 1,
    (∀ n : ℕ, 1 ≤ n → ∃! p : (cube d n → Bool) → ℝ, IsStationary p) ∧
    ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∃ n0 : ℕ, 1 ≤ n0 ∧ ∀ n : ℕ, n0 ≤ n →
      ∀ p : (cube d n → Bool) → ℝ, IsStationary p →
        ∑ x ∈ Finset.univ.filter (fun x => δ < |(occ x : ℝ) / (n : ℝ) ^ d - ρ|), p x
          ≤ Real.exp (-c * (n : ℝ) ^ d)

end ArwThermodynamic.Sandpile
