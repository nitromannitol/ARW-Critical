/-
The boundary paths of final rotors: the definitions and the statement of the second sentence of Proposition
`prop:cardinal`. Definitions and `def ... : Prop` only.

The aggregate and the stacks are those of the library of the aligned rotor aggregation (`AlignedRotor.alignedStack`,
`IsStackAggregate`), and the set `X_n` is `FinalRotors.exceptionalSet` of the library of symmetry in final rotors.
Nothing of them is defined again here. No theorem from the literature is assumed.

The statement says that an aggregate of `n` particles exists and then speaks of all of them, so that it is not empty of
content.
-/
import FinalRotors.Statements

namespace FinalRotors

open LaplacianGrowth LaplacianGrowth.Stack AlignedRotor

/-! ### Definitions -/

/-- Two sites at distance at most `√2`: each coordinate differs by at most one. The two sites may be equal. -/
def KingStep (x y : Fin 2 → ℤ) : Prop := ∀ i, |y i - x i| ≤ 1

/-- `x` is joined inside `X` to the target `T`: a finite sequence starts at `x`, each further site is in `X` and a
`KingStep` from the one before, and its last site is in `T`. The sequence may consist of `x` alone. -/
def JoinedTo (X T : Set (Fin 2 → ℤ)) (x : Fin 2 → ℤ) : Prop :=
  ∃ y ∈ T, Relation.ReflTransGen (fun p q => q ∈ X ∧ KingStep p q) x y

/-- The sites of `A` with a nearest neighbour outside `A`. -/
def nearestBoundary (A : Set (Fin 2 → ℤ)) : Set (Fin 2 → ℤ) := {x | x ∈ A ∧ ∃ z ∉ A, (zd 2).Adj x z}

/-! ### The exceptions reach the boundary -/

/-- For every `n` every `x ∈ X_n` is joined inside `X_n` to a site of the aggregate with a nearest neighbour outside it.
The steps are those of length at most `√2`; only the last condition uses nearest neighbours. -/
def finalRotorBoundaryPaths : Prop :=
  ∀ n : ℕ,
    (∃ (A : Set (Fin 2 → ℤ)) (v : (Fin 2 → ℤ) → ℕ), IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A v) ∧
    ∀ (A : Set (Fin 2 → ℤ)) (v : (Fin 2 → ℤ) → ℕ), IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A v →
      ∀ x ∈ exceptionalSet A v, JoinedTo (exceptionalSet A v) (nearestBoundary A) x

end FinalRotors
