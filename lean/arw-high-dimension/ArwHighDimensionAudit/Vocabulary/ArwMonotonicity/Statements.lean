import Mathlib

/-
The definitions of the module `ArwMonotonicity/Statements.lean` (the library of `arw-monotonicity`)
that the statements of the challenge use, restated under their library names. The code is copied
from that module, and the comparator rejects the solution if a definition used by a statement
differs.
-/

open Filter MeasureTheory
open scoped Topology

namespace ArwMonotonicity

universe u

/-- Jump probabilities and sleep rates on a finite vertex set. The sink is not a vertex:
from `i` a particle jumps to the sink with probability `1 - ∑ j, P i j`. -/
structure Data (V : Type u) where
  P : Matrix V V ℝ
  lam : V → ℝ

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- State of the network. At a vertex, `none` is one sleeping particle and `some k` is `k`
active particles (`some 0` is an empty vertex). A sleeper is always alone. -/
abbrev Conf (V : Type u) := V → Option ℕ

/-- Number of active particles at a vertex. -/
def actives (o : Option ℕ) : ℕ := o.getD 0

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

/-- A site of `ℤ^d`. -/
abbrev Site (d : ℕ) := Fin d → ℤ

/-- Nearest neighbours. -/
def Adj {d : ℕ} (x y : Site d) : Prop := ∑ k, (x k - y k).natAbs = 1

instance {d : ℕ} (x y : Site d) : Decidable (Adj x y) := by unfold Adj; infer_instance

/-- The wired network on `V`: symmetric nearest-neighbour walk, constant sleep
rate `lam`, particles killed on leaving `V`. -/
noncomputable def grid (d : ℕ) (lam : ℝ) (V : Finset (Site d)) : Data V :=
  ⟨fun i j => if Adj (i : Site d) (j : Site d) then 1 / (2 * d) else 0, fun _ => lam⟩

end ArwMonotonicity
