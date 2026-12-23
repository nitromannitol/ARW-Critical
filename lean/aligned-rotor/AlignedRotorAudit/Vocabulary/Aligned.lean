import AlignedRotorAudit.Vocabulary.Growth

/-!
# All rotors north, and the statements

The definitions of this library, restated under their names.

`released n`: `n` particles are released at the origin, one after another; each walks until it stands at a site that was
empty before its release.
-/

namespace AlignedRotor

open LaplacianGrowth LaplacianGrowth.Stack

/-- The departures from every site go east, south, west, north, and again. -/
def alignedStack : Stacks (zd 2) := fun _ j =>
  (![0, 3, 2, 1] : Fin 4 → Fin 4) ⟨j % 4, Nat.mod_lt _ (by norm_num)⟩

/-- The order of the departures, as displacements. -/
def alignedStack_departures : Prop :=
  ∀ (x : Fin 2 → ℤ) (k : ℕ),
    (zd 2).head x (alignedStack x (4 * k)) = x + ![1, 0] ∧
    (zd 2).head x (alignedStack x (4 * k + 1)) = x + ![0, -1] ∧
    (zd 2).head x (alignedStack x (4 * k + 2)) = x + ![-1, 0] ∧
    (zd 2).head x (alignedStack x (4 * k + 3)) = x + ![0, 1]

/-- A new particle at the origin, on top of the state `s`: the state and its site after `t` steps. -/
def newWalk (s : StackState (Fin 2 → ℤ)) (t : ℕ) : StackState (Fin 2 → ℤ) × (Fin 2 → ℤ) :=
  stackWalk alignedStack ⟨s.σ + Pi.single 0 1, s.used⟩ 0 t

/-- The first time at which the new particle stands at a site that was empty before its release. -/
noncomputable def stopTime (s : StackState (Fin 2 → ℤ)) : ℕ := sInf {t | s.σ (newWalk s t).2 = 0}

/-- The state after `n` particles have been released and have stopped. -/
noncomputable def released : ℕ → StackState (Fin 2 → ℤ)
  | 0 => StackState.init 0
  | n + 1 => (newWalk (released n) (stopTime (released n))).1

/-- Every particle stops, and the released particles form the aggregate. -/
def alignedRelease : Prop :=
  (∀ n : ℕ, ∃ t, (released n).σ (newWalk (released n) t).2 = 0) ∧
  ∀ n : ℕ, ∃ A : Set (Fin 2 → ℤ), (released n).σ = A.indicator 1 ∧
    IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A (released n).used

/-- Constant-distance circularity: one constant `C` bounds the radial error for every number of particles. -/
def alignedCircularity : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ r : ℝ, r = Real.sqrt (n / Real.pi) →
    (∃ (A : Set (Fin 2 → ℤ)) (v : (Fin 2 → ℤ) → ℕ), IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A v) ∧
    ∀ (A : Set (Fin 2 → ℤ)) (v : (Fin 2 → ℤ) → ℕ), IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A v →
      zdBall 2 (r - C) ⊆ {x | 0 < v x} ∧ {x | 0 < v x} ⊆ A ∧ A ⊆ zdBall 2 (r + C)

end AlignedRotor
