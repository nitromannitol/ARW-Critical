/-
Symmetry in final rotors, o(n): the first definitions and the types of the first statements.
Only definitions and `def ... : Prop`; nothing is proved here.

`mulI` and `exceptionalSet` come from Statements.lean.

Already in the aligned rotor library and used as they are:
  departures in direction d among the first m   `dep d m`      (N_d(m))
  j(u), the current                             `cur u i x`
  p_d(T(x))                                     `pp u d x`
  b, the error field                            `errField u`
-/
import FinalRotors.Statements
import AlignedRotor.Defs
import AlignedRotor.Circuit

namespace FinalRotors

open LaplacianGrowth LaplacianGrowth.Stack AlignedRotor

/-! ### The second system and the region -/

/-- `v(x) = (u + a)(i x)` with `a` the indicator of the aggregate. -/
noncomputable def rotCount (A : Set (Fin 2 → ℤ)) (u : (Fin 2 → ℤ) → ℕ) (x : Fin 2 → ℤ) : ℕ :=
  u (mulI x) + A.indicator 1 (mulI x)

/-- The half-open square of side `L` about `c`. -/
def boxAt (c : ℂ) (L : ℝ) : Set (Fin 2 → ℤ) :=
  {x | c.re - L / 2 ≤ (x 0 : ℝ) ∧ (x 0 : ℝ) < c.re + L / 2 ∧
       c.im - L / 2 ≤ (x 1 : ℝ) ∧ (x 1 : ℝ) < c.im + L / 2}

/-- The comparison region: away from the source, both
count lists have departures and both fields of top arrows are acyclic. -/
def Region (A : Set (Fin 2 → ℤ)) (u : (Fin 2 → ℤ) → ℕ) (B : Set (Fin 2 → ℤ)) : Prop :=
  (∀ x ∈ B, x ≠ 0 ∧ 0 < u x ∧ 0 < u (mulI x) ∧ mulI (x - ![1, 0]) ∈ A) ∧
  AcyclicOn (fun y => (u y : ℤ)) B ∧ AcyclicOn (fun y => (rotCount A u y : ℤ)) B

/-! ### The first statements -/

/-- Least action for lists of counts. -/
def leastAction_counts : Prop :=
  ∀ (n : ℕ) (A : Set (Fin 2 → ℤ)) (u : (Fin 2 → ℤ) → ℕ),
    IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A u → ∀ v : (Fin 2 → ℤ) → ℕ,
      (∀ x, inflow (fun y => (v y : ℤ)) x + (if x = 0 then (n : ℤ) else 0) ≤ 1) → ∀ x, u x ≤ v x

/-- The rotation identity. The source is taken away on the right, and `a` is read at `i (x - e₁)`. -/
def inflow_rotCount : Prop :=
  ∀ (n : ℕ) (A : Set (Fin 2 → ℤ)) (u : (Fin 2 → ℤ) → ℕ),
    IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A u → ∀ x,
      inflow (fun y => (rotCount A u y : ℤ)) x
        = A.indicator (fun _ => (1 : ℤ)) (mulI (x - ![1, 0])) - (if x = 0 then (n : ℤ) else 0)

/-- The orbit identity. -/
def rotCount_bounds : Prop :=
  ∀ (n : ℕ) (A : Set (Fin 2 → ℤ)) (u : (Fin 2 → ℤ) → ℕ),
    IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A u →
      (∀ x, u x ≤ rotCount A u x ∧ rotCount A u x ≤ u x + 4) ∧
      ∀ x, ∑ k ∈ Finset.range 4, ((rotCount A u (mulI^[k] x) : ℤ) - (u (mulI^[k] x) : ℤ))
        = ∑ k ∈ Finset.range 4, A.indicator (fun _ => (1 : ℤ)) (mulI^[k] x)

/-- Membership in the exceptional set. -/
def mem_exceptional_iff : Prop :=
  ∀ (n : ℕ) (A : Set (Fin 2 → ℤ)) (u : (Fin 2 → ℤ) → ℕ),
    IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A u → ∀ x ∈ A,
      (x ∈ exceptionalSet A u ↔ mulI x ∉ A ∨ ((rotCount A u x : ℤ) - (u x : ℤ)) % 4 ≠ 0)

/-- The top arrows of the rotated counts are acyclic. -/
def acyclicOn_rotCount : Prop :=
  ∀ (n : ℕ) (A : Set (Fin 2 → ℤ)) (u : (Fin 2 → ℤ) → ℕ),
    IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A u →
      AcyclicOn (fun y => (rotCount A u y : ℤ)) {x | 0 < u (mulI x)}

/-- A square inside the inner ball and away from the source is a `Region`. -/
def region_of_large : Prop :=
  ∃ C : ℝ, ∀ (n : ℕ) (A : Set (Fin 2 → ℤ)) (u : (Fin 2 → ℤ) → ℕ),
    IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A u → ∀ B : Set (Fin 2 → ℤ),
      B ⊆ zdBall 2 (Real.sqrt (n / Real.pi) - C) → (0 : Fin 2 → ℤ) ∉ B → Region A u B

/-- `F = j(v) - j(u)` is an edge field with values -1, 0, 1. -/
def diffCurrent : Prop :=
  ∀ (n : ℕ) (A : Set (Fin 2 → ℤ)) (u : (Fin 2 → ℤ) → ℕ),
    IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A u →
      (∀ i x, |cur (fun y => (rotCount A u y : ℤ)) i x - cur (fun y => (u y : ℤ)) i x| ≤ 1) ∧
      ∀ x, divg (fun i y => (cur (fun z => (rotCount A u z : ℤ)) i y : ℝ) - cur (fun z => (u z : ℤ)) i y) x
        = A.indicator (fun _ => (1 : ℝ)) x - A.indicator (fun _ => (1 : ℝ)) (mulI (x - ![1, 0]))

end FinalRotors
