/-
Symmetry in final rotors: the statements. Definitions and `def ... : Prop` only, no proof.

The aggregate, the stacks and the one-at-a-time process are those of the library of the aligned rotor aggregation
(`AlignedRotor.alignedStack`, `IsStackAggregate`, `AlignedRotor.released`). Its theorem
`AlignedRotor.alignedRelease_holds` says that the process and the aggregate agree.

This file states `|X_n| = o(n)`, the problem "Symmetry in Final Rotors" of the book. No rate is stated.
-/
import AlignedRotor.Statements

namespace FinalRotors

open LaplacianGrowth LaplacianGrowth.Stack AlignedRotor Filter Topology

/-! ### Definitions -/

/-- Multiplication by `i` on the lattice: `(a, b) ↦ (-b, a)` (`J z = i z`). -/
def mulI (x : Fin 2 → ℤ) : Fin 2 → ℤ := ![-(x 1), x 0]

/-- The final rotor `ρ_n(x)` as a unit vector, read from the departure counts `v`: the step of the last departure from
`x`, and north if there was none. The departure number `k`, counted from `0`, takes the step
`alignedStack x k`, and the stacks have period four, so the last one is `alignedStack x (v x + 3)`; for `v x = 0` this
is the step north, the starting rotor (`finalRotorCheck`). -/
def finalRotor (v : (Fin 2 → ℤ) → ℕ) (x : Fin 2 → ℤ) : Fin 2 → ℤ :=
  (zd 2).head x (alignedStack x (v x + 3)) - x

/-- `X_n = {x ∈ A_n : ρ_n(i x) ≠ i ρ_n(x)}`. A site `i x` outside `A` has made no departure, so its rotor
points north. -/
def exceptionalSet (A : Set (Fin 2 → ℤ)) (v : (Fin 2 → ℤ) → ℕ) : Set (Fin 2 → ℤ) :=
  {x | x ∈ A ∧ finalRotor v (mulI x) ≠ mulI (finalRotor v x)}

/-! ### The theorem -/

/-- **Main theorem.** `|X_n| = o(n)` as `n → ∞` through all `n`.

The first part says that there is an aggregate for every `n`; it is unique (`IsStackAggregate.unique`). The second is
about every sequence of aggregates: each set `X_n` is finite, so `ncard` is its number of elements, and
`|X_n| / n → 0`. The value at `n = 0` (a division by zero) does not enter the limit. -/
def finalRotorDensity : Prop :=
  (∀ n : ℕ, ∃ (A : Set (Fin 2 → ℤ)) (v : (Fin 2 → ℤ) → ℕ),
      IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A v) ∧
  ∀ (A : ℕ → Set (Fin 2 → ℤ)) (v : ℕ → (Fin 2 → ℤ) → ℕ),
    (∀ n : ℕ, IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) (A n) (v n)) →
      (∀ n : ℕ, (exceptionalSet (A n) (v n)).Finite) ∧
      Tendsto (fun n : ℕ => ((exceptionalSet (A n) (v n)).ncard : ℝ) / n) atTop (𝓝 0)

/-- The same for the process of the text, which releases one particle after another. It follows from
`finalRotorDensity` and `AlignedRotor.alignedRelease_holds`.

This statement does not itself say that the sets are finite, and `ncard` of an infinite set is `0`. The finiteness comes
from `AlignedRotor.alignedRelease_holds`, which identifies the sets here with those of the aggregate, and
`finalRotorDensity` states those finite. -/
def finalRotorDensityProcess : Prop :=
  Tendsto (fun n : ℕ =>
    ((exceptionalSet {x | (released n).σ x = 1} (released n).used).ncard : ℝ) / n) atTop (𝓝 0)

/-! ### Checks of the definitions

The four statements below (`finalRotorCheck`, `mulICheck`, `aggregateCard`, `originExceptional`)
are stated for the reader and are not proved in this library. -/

/-- `finalRotor` is north at a site without a departure, and otherwise the step of the last departure. -/
def finalRotorCheck : Prop :=
  ∀ (v : (Fin 2 → ℤ) → ℕ) (x : Fin 2 → ℤ),
    (v x = 0 → finalRotor v x = ![0, 1]) ∧
    ∀ k : ℕ, v x = k + 1 → x + finalRotor v x = (zd 2).head x (alignedStack x k)

/-- `mulI` turns east to north and north to west. -/
def mulICheck : Prop := mulI ![1, 0] = ![0, 1] ∧ mulI ![0, 1] = ![-1, 0]

/-- The aggregate of `n` particles has `n` sites, so the sets in the theorem are not empty of content. -/
def aggregateCard : Prop :=
  ∀ (n : ℕ) (A : Set (Fin 2 → ℤ)) (v : (Fin 2 → ℤ) → ℕ),
    IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A v → A.Finite ∧ A.ncard = n

/-- The source is always exceptional (`i 0 = 0`, and no unit vector is fixed by `i`), so `X_n` is not empty for
`n ≥ 1`. -/
def originExceptional : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (A : Set (Fin 2 → ℤ)) (v : (Fin 2 → ℤ) → ℕ),
    IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A v → (0 : Fin 2 → ℤ) ∈ exceptionalSet A v

end FinalRotors
