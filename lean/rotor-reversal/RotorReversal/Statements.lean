import RotorReversal.Main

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

theorem opposite_backward_statement_holds : opposite_backward_statement := by
  exact @opposite_backward

theorem one_round_statement_holds : one_round_statement := by
  exact @one_round

theorem iterate_statement_holds : iterate_statement := by
  exact @iterate

theorem reach_iff_statement_holds : reach_iff_statement := by
  exact @reach_iff

theorem union_property_statement_holds : union_property_statement := by
  exact @union_property

theorem passage_statement_holds : passage_statement := by
  exact @passage

theorem passage_backward_statement_holds : passage_backward_statement := by
  exact @passage_backward

end Rotor.Reversal
