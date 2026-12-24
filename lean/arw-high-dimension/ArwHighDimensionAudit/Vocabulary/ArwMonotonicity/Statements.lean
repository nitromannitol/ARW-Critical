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

variable {V : Type u} [Fintype V] [DecidableEq V]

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

/-- A site of `ℤ^d`. -/
abbrev Site (d : ℕ) := Fin d → ℤ

end ArwMonotonicity
