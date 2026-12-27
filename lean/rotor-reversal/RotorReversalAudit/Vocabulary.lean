import Mathlib

open Finset

namespace Rotor

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]

/-- A rotor mechanism on `G`: at each vertex `v`, a cyclic permutation `next v`
of the neighbors of `v`.  `cyclic` says the powers of `next v`
act transitively, which for a finite set is exactly "a single cycle". -/
structure Mechanism where
  /-- `π_v`: the next directed edge out of `v` after a given one. -/
  next : ∀ v : V, Equiv.Perm (G.neighborSet v)
  /-- `π_v` is a cyclic permutation. -/
  cyclic : ∀ (v : V) (a b : G.neighborSet v), ∃ k : ℕ, ((next v) ^ k) a = b
  /-- every vertex has an outgoing directed edge. -/
  nonempty : ∀ v : V, Nonempty (G.neighborSet v)

/-- A rotor configuration: one outgoing directed edge at every vertex. -/
abbrev Config := ∀ v : V, G.neighborSet v

end Rotor

open Finset

namespace Rotor

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]
variable (π : Mechanism G)

/-- A particle-and-rotor state `ξ = (σ, ρ)`. -/
structure RState (G : SimpleGraph V) where
  /-- The particle configuration `σ`. -/
  σ : V → ℕ
  /-- The rotor configuration `ρ`. -/
  ρ : Config G

/-- Actuate the vertex `v`: advance its rotor and move one particle along the
new rotor edge, removing the particle if that edge enters the sink set `S`. -/
def actuate (S : Finset V) (ξ : RState G) (v : V) : RState G :=
  let a := π.next v (ξ.ρ v)
  { σ := fun x => (if x = v then ξ.σ x - 1 else ξ.σ x) + (if x = a.1 ∧ a.1 ∉ S then 1 else 0),
    ρ := Function.update ξ.ρ v a }

/-- The state reached from `ξ` by actuating the vertices of `vs` in order. -/
def run (S : Finset V) : RState G → List V → RState G
  | ξ, [] => ξ
  | ξ, v :: vs => run S (actuate π S ξ v) vs

/-- A state is stable when no particles remain outside `S`. -/
def Stable (S : Finset V) (ξ : RState G) : Prop := ∀ v, v ∉ S → ξ.σ v = 0

/-- The list `vs` is a legal routing from `ξ`: each actuated vertex is outside
`S` and occupied at its turn. -/
def IsLegal (S : Finset V) : RState G → List V → Prop
  | _, [] => True
  | ξ, v :: vs => v ∉ S ∧ 0 < ξ.σ v ∧ IsLegal S (actuate π S ξ v) vs

/-- A complete routing from `ξ`: legal, and its final state is stable. -/
def IsComplete (S : Finset V) (ξ : RState G) (vs : List V) : Prop :=
  IsLegal π S ξ vs ∧ Stable S (run π S ξ vs)

open Classical in
/-- The initial state of a boundary routing of `S`: one particle at `x` for each
directed edge `s → x` with `s ∈ S`, `x ∉ S`, and the given rotors. -/
noncomputable def boundaryInit (S : Finset V) (ρ : Config G) : RState G where
  σ x := if x ∈ S then 0 else (S.filter (fun s => G.Adj s x)).card
  ρ := ρ

/-- The boundary routing of `S` terminates: a complete boundary routing exists. -/
def Terminates (S : Finset V) (ρ : Config G) : Prop :=
  ∃ vs : List V, IsComplete π S (boundaryInit S ρ) vs

open Classical in
/-- The circuit map `Φ` (`eq:phi-definition`), total. -/
noncomputable def Φ (ρ : Config G) (S : Finset V) : Finset V :=
  if h : Terminates π S ρ then S ∪ (Classical.choose h).toFinset else S

/-- The boundary routing of every nonempty finite set terminates. -/
def AllTerminate (ρ : Config G) : Prop :=
  ∀ S : Finset V, S.Nonempty → Terminates π S ρ

/-- The passage time `τ(x, y)`, `eq:passage-definition`. -/
noncomputable def τ (ρ : Config G) (x y : V) : ℕ :=
  by classical exact
    if AllTerminate π ρ then sInf {n : ℕ | y ∈ (Φ π ρ)^[n] {x}} else G.dist x y

end Rotor

open Finset

namespace Rotor
namespace Reversal

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]

def Opposite (π : Mechanism G) (ρ : Config G) (κ : Mechanism G)
    (σ : Config G) : Prop :=
  ∀ (v : V) (i j : ℕ), 0 < i → 0 < j → i + j ≤ G.degree v →
    ((π.next v) ^ i) (ρ v) ≠ ((κ.next v) ^ j) (σ v)

/-- Reverse the cyclic order. -/
def backward (π : Mechanism G) : Mechanism G where
  next v := (π.next v)⁻¹
  cyclic v a b := by
    obtain ⟨k, hk⟩ := π.cyclic v b a
    refine ⟨k, ?_⟩
    rw [← hk, inv_pow, ← Equiv.Perm.mul_apply, inv_mul_cancel] <;> rfl
  nonempty := π.nonempty

/-- The reversed list must start with the original last exit. -/
def backStart (π : Mechanism G) (ρ : Config G) : Config G :=
  fun v => π.next v (ρ v)


end Reversal
end Rotor

namespace Rotor.Reversal


def opposite_backward_statement.{u} : Prop :=
  ∀ {V : Type u} [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]
    (π : Mechanism G) (ρ : Config G),
    Opposite π ρ (backward π) (backStart π ρ)

def one_round_statement.{u} : Prop :=
  ∀ {V : Type u} [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite] {π κ : Mechanism G} {ρ σ : Config G} {S T : Finset V}
    (ho : Opposite π ρ κ σ)
    (hp : Terminates π S ρ) (hq : Terminates κ T σ),
    Disjoint (Φ π ρ S) T ↔ Disjoint S (Φ κ σ T)

def iterate_statement.{u} : Prop :=
  ∀ {V : Type u} [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite] {π κ : Mechanism G} {ρ σ : Config G} {S T : Finset V}
    (ho : Opposite π ρ κ σ)
    (hp : AllTerminate π ρ) (hq : AllTerminate κ σ)
    (hS : S.Nonempty) (hT : T.Nonempty) (n : ℕ),
    Disjoint ((Φ π ρ)^[n] S) T ↔ Disjoint S ((Φ κ σ)^[n] T)

def reach_iff_statement.{u} : Prop :=
  ∀ {V : Type u} [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite] {π κ : Mechanism G} {ρ σ : Config G}
    (ho : Opposite π ρ κ σ)
    (hp : AllTerminate π ρ) (hq : AllTerminate κ σ) (x y : V) (n : ℕ),
    y ∈ (Φ π ρ)^[n] {x} ↔ x ∈ (Φ κ σ)^[n] {y}

def union_property_statement.{u} : Prop :=
  ∀ {V : Type u} [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite] {π κ : Mechanism G} {ρ σ : Config G} {S : Finset V}
    (ho : Opposite π ρ κ σ)
    (hp : AllTerminate π ρ) (hq : AllTerminate κ σ)
    (hS : S.Nonempty) (y : V) (n : ℕ),
    y ∈ (Φ π ρ)^[n] S ↔ ∃ x ∈ S, y ∈ (Φ π ρ)^[n] {x}

def passage_statement.{u} : Prop :=
  ∀ {V : Type u} [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite] {π κ : Mechanism G} {ρ σ : Config G}
    (ho : Opposite π ρ κ σ)
    (hp : AllTerminate π ρ) (hq : AllTerminate κ σ) (x y : V),
    τ π ρ x y = τ κ σ y x

def passage_backward_statement.{u} : Prop :=
  ∀ {V : Type u} [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]
    (π : Mechanism G) (ρ : Config G)
    (hp : AllTerminate π ρ) (hq : AllTerminate (backward π) (backStart π ρ))
    (x y : V),
    τ π ρ x y = τ (backward π) (backStart π ρ) y x

end Rotor.Reversal
