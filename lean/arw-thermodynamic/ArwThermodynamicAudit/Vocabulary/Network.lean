/-
The definitions of the library Activated-Random-Walk-Monotonicity (commit 3e9e292e1ab8) that the statements of the
challenge use, restated under their library names. This file imports only Mathlib. The code is copied from
`ArwMonotonicity/Statements.lean`, `ArwMonotonicity/Absorption.lean` and `ArwMonotonicity/BStatements.lean` of that
library, and the comparator rejects the solution if a definition used by a statement differs.
-/
import Mathlib

open Filter MeasureTheory
open scoped Topology

namespace ArwMonotonicity

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-! ### The finite chain -/

/-- Jump probabilities and sleep rates on a finite vertex set. The sink is not a vertex:
from `i` a particle jumps to the sink with probability `1 - ∑ j, P i j`. -/
structure Data (V : Type u) where
  P : Matrix V V ℝ
  lam : V → ℝ

/-- State of the network. At a vertex, `none` is one sleeping particle and `some k` is `k`
active particles (`some 0` is an empty vertex). A sleeper is always alone. -/
abbrev Conf (V : Type u) := V → Option ℕ

/-- Number of active particles at a vertex. -/
def actives (o : Option ℕ) : ℕ := o.getD 0

/-- No active particle anywhere. -/
def Stable (η : Conf V) : Prop := ∀ i, actives (η i) = 0

instance (η : Conf V) : Decidable (Stable η) := by unfold Stable; infer_instance

/-- One more particle arrives; it wakes a sleeper. -/
def arrive : Option ℕ → Option ℕ
  | none => some 2
  | some k => some (k + 1)

/-- A sleep attempt succeeds only for a lone particle. -/
def sleepTry : Option ℕ → Option ℕ
  | some 1 => none
  | o => o

/-- One active particle leaves `i` (for the sink). -/
def leave (η : Conf V) (i : V) : Conf V := Function.update η i (some (actives (η i) - 1))

/-- One active particle jumps from `i` to `j`. -/
def jump (η : Conf V) (i j : V) : Conf V :=
  Function.update (leave η i) j (arrive (leave η i j))

/-- A sleep attempt at `i`. -/
def attempt (η : Conf V) (i : V) : Conf V := Function.update η i (sleepTry (η i))

/-- Total ringing rate of the active particles at `i`. -/
def rate (N : Data V) (η : Conf V) (i : V) : ℝ := (1 + N.lam i) * actives (η i)

/-- One step of the jump chain acting on functions: `step N f η` is the expectation of `f`
after one step from `η`. Stable states are absorbing. The divisions are by positive numbers
when `N` is admissible and `η` is not stable. -/
noncomputable def step (N : Data V) (f : Conf V → ℝ) (η : Conf V) : ℝ :=
  if Stable η then f η else
    ∑ i, rate N η i / (∑ k, rate N η k) *
      (N.lam i / (1 + N.lam i) * f (attempt η i)
        + (1 - N.lam i / (1 + N.lam i)) *
          (∑ j, N.P i j * f (jump η i j) + (1 - ∑ j, N.P i j) * f (leave η i)))

/-- The stable pattern: `true` for a sleeper, `false` for a vacancy. -/
def pattern (η : Conf V) : V → Bool := fun i => (η i).isNone

/-- The probability that the chain started from the state `η` ends in the stable pattern `x`.
It is the supremum over `n` of the probability of being stable with pattern `x` after `n`
steps. A supremum of an unbounded real family would be `0` in Lean; `LawIsProbability` below
rules out any such accident. -/
noncomputable def lawFrom (N : Data V) (η : Conf V) (x : V → Bool) : ℝ :=
  ⨆ n : ℕ, (step N)^[n] (fun ζ => if Stable ζ ∧ pattern ζ = x then 1 else 0) η

/-- `L_V(h)`: the law of the final pattern when `h v` active particles start at each `v`, none
of them asleep. -/
noncomputable def law (N : Data V) (h : V → ℕ) : (V → Bool) → ℝ :=
  lawFrom N (fun i => some (h i))

/-- The stable state with pattern `x`. -/
def ofPattern (x : V → Bool) : Conf V := fun i => if x i then none else some 0

/-- The addition operator at `i` on laws of stable patterns: add one active particle at `i`
and stabilize. -/
noncomputable def addAt (N : Data V) (i : V) (μ : (V → Bool) → ℝ) (y : V → Bool) : ℝ :=
  ∑ x, μ x * lawFrom N (Function.update (ofPattern x) i (arrive (ofPattern x i))) y

/-! ### `ℤ^d` -/

/-- A site of `ℤ^d`. -/
abbrev Site (d : ℕ) := Fin d → ℤ

/-- Nearest neighbours. -/
def Adj {d : ℕ} (x y : Site d) : Prop := ∑ k, (x k - y k).natAbs = 1

instance {d : ℕ} (x y : Site d) : Decidable (Adj x y) := by unfold Adj; infer_instance

/-- The neighbour of `x` in direction `k`, up or down. -/
def nbr {d : ℕ} (x : Site d) (p : Fin d × Bool) : Site d :=
  Function.update x p.1 (x p.1 + if p.2 then 1 else -1)

/-- The wired network on `V`: symmetric nearest-neighbour walk, constant sleep
rate `lam`, particles killed on leaving `V`. -/
noncomputable def grid (d : ℕ) (lam : ℝ) (V : Finset (Site d)) : Data V :=
  ⟨fun i j => if Adj (i : Site d) (j : Site d) then 1 / (2 * d) else 0, fun _ => lam⟩

/-- `π_V`: one active particle at every site of `V`, then stabilize. -/
noncomputable def wired (d : ℕ) (lam : ℝ) (V : Finset (Site d)) : (V → Bool) → ℝ :=
  law (grid d lam V) (fun _ => 1)

/-! ### Instructions used one at a time -/

/-- The probability that the next instruction at `i` is a sleep attempt. -/
noncomputable def sleepProb (N : Data V) (i : V) : ℝ := N.lam i / (1 + N.lam i)

/-- Use one instruction at `i`, acting on functions of the state. -/
noncomputable def topple (N : Data V) (i : V) (f : Conf V → ℝ) (η : Conf V) : ℝ :=
  sleepProb N i * f (attempt η i) + (1 - sleepProb N i) *
    (∑ j, N.P i j * f (jump η i j) + (1 - ∑ j, N.P i j) * f (leave η i))

/-! ### Stabilization of a set of sites -/

/-- No site of `W` is active. Sites outside `W` are held. -/
def StableOn (W : Finset V) (η : Conf V) : Prop := ∀ i ∈ W, actives (η i) = 0

instance (W : Finset V) (η : Conf V) : Decidable (StableOn W η) := by
  unfold StableOn; infer_instance

/-- One instruction at some chosen active site of `W`, if there is one. -/
noncomputable def ostep (N : Data V) (W : Finset V) (f : Conf V → ℝ) (η : Conf V) : ℝ :=
  open Classical in
  if h : ∃ i, i ∈ W ∧ 0 < actives (η i) then topple N h.choose f η else f η

/-- `f` on the states which are stable on `W`, zero elsewhere. -/
noncomputable def onStable (W : Finset V) (f : Conf V → ℝ) (η : Conf V) : ℝ :=
  if StableOn W η then f η else 0

/-- Mean of `f` over the final state when the sites of `W` are stabilized from `η`. -/
noncomputable def stab (N : Data V) (W : Finset V) (f : Conf V → ℝ) (η : Conf V) : ℝ :=
  limUnder atTop fun n => (ostep N W)^[n] (onStable W f) η

/-- Probability that at least `k` instructions are used at `x`, stabilizing `U` in between. -/
noncomputable def reachX (N : Data V) (x : V) (U : Finset V) : ℕ → Conf V → ℝ
  | 0 => fun _ => 1
  | k + 1 => stab N U (fun ζ => if 0 < actives (ζ x) then topple N x (reachX N x U k) ζ else 0)

end ArwMonotonicity
