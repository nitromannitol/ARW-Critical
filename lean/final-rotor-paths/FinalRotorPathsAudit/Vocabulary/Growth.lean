import Mathlib

/-!
# Lattice, lists of departures, aggregate

The general definitions, restated under the names that laplacian-growth-lean gives them. This file imports only Mathlib.

* `LaplacianGrowth.zd 2` is the square lattice; the edges out of a site are numbered 0 east, 1 north, 2 west, 3 south.
* `zdNorm` is the Euclidean norm, `zdBall 2 s` the open ball of radius `s` about the origin (empty for `s ≤ 0`).
* `Stacks`: at every site an infinite list of edges, which the successive departures from that site follow.
* `IsStackAggregate ρ σ₀ A v`: starting from the particles `σ₀`, some finite list of departures, each from a site that
  holds at least two particles, leaves at most one particle at every site; `A` is the set of occupied sites at the end
  and `v x` the number of departures from `x`.
-/

namespace LaplacianGrowth

/-- A directed graph: `deg v` edges leave `v`, and the `i`-th of them ends at `head v i`. -/
structure Digraph (V : Type*) where
  /-- The number of edges out of a vertex. -/
  deg : V → ℕ
  /-- The end of the `i`-th edge out of `v`. -/
  head : (v : V) → Fin (deg v) → V

/-- The lattice `ℤ^d`: from `x`, the edge `i < d` goes to `x + e_i` and the edge `d + i` to `x - e_i`. -/
def zd (d : ℕ) : Digraph (Fin d → ℤ) where
  deg _ := 2 * d
  head x k := if h : k.val < d then x + Pi.single ⟨k.val, h⟩ 1 else x - Pi.single ⟨k.val - d, by omega⟩ 1

/-- The Euclidean norm of a lattice site. -/
noncomputable def zdNorm {d : ℕ} (x : Fin d → ℤ) : ℝ := Real.sqrt (∑ i, ((x i : ℤ) : ℝ) ^ 2)

/-- The lattice sites in the open Euclidean ball of radius `r` about the origin. -/
def zdBall (d : ℕ) (r : ℝ) : Set (Fin d → ℤ) := {y | zdNorm y < r}

end LaplacianGrowth

namespace LaplacianGrowth.Stack

open Finset

variable {V : Type*} [DecidableEq V]

/-- For every site the edges that its successive departures follow, numbered from 0. -/
abbrev Stacks (G : Digraph V) := (x : V) → ℕ → Fin (G.deg x)

/-- The number `σ x` of particles at `x`, and the number `used x` of departures made from `x` so far. -/
structure StackState (V : Type*) where
  /-- The number of particles at each site. -/
  σ : V → ℤ
  /-- The number of departures from each site. -/
  used : V → ℕ

/-- The particles `σ₀`, before any departure. -/
def StackState.init (σ₀ : V → ℤ) : StackState V := ⟨σ₀, fun _ => 0⟩

variable {G : Digraph V}

/-- One particle leaves `x` along the next edge of the list at `x`. -/
def move (ρ : Stacks G) (s : StackState V) (x : V) : StackState V where
  σ := s.σ - Pi.single x 1 + Pi.single (G.head x (ρ x (s.used x))) 1
  used := s.used + Pi.single x 1

/-- The state after departures from the sites of `l`, in this order. -/
def moveList (ρ : Stacks G) (s : StackState V) (l : List V) : StackState V := l.foldl (move ρ) s

/-- Every departure of `l` is from a site that holds at least two particles at that moment. -/
def IsLegalSeq (ρ : Stacks G) : StackState V → List V → Prop
  | _, [] => True
  | s, x :: l => 2 ≤ s.σ x ∧ IsLegalSeq ρ (move ρ s x) l

/-- After the departures of `l` every site holds at most one particle. -/
def IsCompleteSeq (ρ : Stacks G) (s : StackState V) (l : List V) : Prop := ∀ x, (moveList ρ s l).σ x ≤ 1

/-- The number of departures from each site. -/
def odometer (l : List V) (x : V) : ℕ := l.count x

/-- `A` is the final set of occupied sites and `v` counts the departures. -/
def IsStackAggregate (ρ : Stacks G) (σ₀ : V → ℤ) (A : Set V) (v : V → ℕ) : Prop :=
  ∃ l : List V, IsLegalSeq ρ (StackState.init σ₀) l ∧ IsCompleteSeq ρ (StackState.init σ₀) l ∧
    A = {x | (moveList ρ (StackState.init σ₀) l).σ x = 1} ∧ v = odometer l

/-- The state and the site of a particle that starts at `z` and follows the lists of edges, after `t` steps. -/
def stackWalk (ρ : Stacks G) (s : StackState V) (z : V) : ℕ → StackState V × V
  | 0 => (s, z)
  | t + 1 =>
    let p := stackWalk ρ s z t
    (move ρ p.1 p.2, G.head p.2 (ρ p.2 (p.1.used p.2)))

end LaplacianGrowth.Stack
