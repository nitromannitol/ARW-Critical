/-
The definitions of the library Activated-Random-Walk-Monotonicity (modules `ArwMonotonicity/Statements.lean` and
`ArwMonotonicity/Grid.lean`) that the statement of the challenge uses, restated under their library names. The code is
copied from those modules, and the comparator rejects the solution if a definition used by the statement differs.
-/
import Mathlib

namespace ArwMonotonicity

/-- The sites of `ℤ^d`. -/
abbrev Site (d : ℕ) := Fin d → ℤ

/-- The neighbour of `x` in direction `k`, up or down. -/
def nbr {d : ℕ} (x : Site d) (p : Fin d × Bool) : Site d :=
  Function.update x p.1 (x p.1 + if p.2 then 1 else -1)

end ArwMonotonicity
