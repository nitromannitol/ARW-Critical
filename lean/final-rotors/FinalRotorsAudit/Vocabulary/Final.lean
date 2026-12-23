import FinalRotorsAudit.Vocabulary.Aligned

/-!
# The final rotors, and the statements

The definitions of this library, restated under their names.

`finalRotor v x` is the unit vector that the rotor of `x` points to after `v x` departures from `x`: north if there was
none, and otherwise the step of the last one. `exceptionalSet A v` is the set of occupied sites `x` at which the rotor of
`i x` is not the rotor of `x` turned a quarter turn counterclockwise.
-/

namespace FinalRotors

open LaplacianGrowth LaplacianGrowth.Stack AlignedRotor Filter Topology

/-- Multiplication by `i` on the lattice: `(a, b) ↦ (-b, a)`. -/
def mulI (x : Fin 2 → ℤ) : Fin 2 → ℤ := ![-(x 1), x 0]

/-- The final rotor at `x` as a unit vector, read from the departure counts `v`. -/
def finalRotor (v : (Fin 2 → ℤ) → ℕ) (x : Fin 2 → ℤ) : Fin 2 → ℤ :=
  (zd 2).head x (alignedStack x (v x + 3)) - x

/-- The occupied sites `x` with `ρ(i x) ≠ i ρ(x)`. A site without a departure has its rotor north. -/
def exceptionalSet (A : Set (Fin 2 → ℤ)) (v : (Fin 2 → ℤ) → ℕ) : Set (Fin 2 → ℤ) :=
  {x | x ∈ A ∧ finalRotor v (mulI x) ≠ mulI (finalRotor v x)}

/-- There is an aggregate for every `n`, the exceptional sets are finite, and their sizes are `o(n)`. -/
def finalRotorDensity : Prop :=
  (∀ n : ℕ, ∃ (A : Set (Fin 2 → ℤ)) (v : (Fin 2 → ℤ) → ℕ),
      IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A v) ∧
  ∀ (A : ℕ → Set (Fin 2 → ℤ)) (v : ℕ → (Fin 2 → ℤ) → ℕ),
    (∀ n : ℕ, IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) (A n) (v n)) →
      (∀ n : ℕ, (exceptionalSet (A n) (v n)).Finite) ∧
      Tendsto (fun n : ℕ => ((exceptionalSet (A n) (v n)).ncard : ℝ) / n) atTop (𝓝 0)

/-- The same for the particles released one after another. -/
def finalRotorDensityProcess : Prop :=
  Tendsto (fun n : ℕ =>
    ((exceptionalSet {x | (released n).σ x = 1} (released n).used).ncard : ℝ) / n) atTop (𝓝 0)

end FinalRotors
