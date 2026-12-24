import ArwHighDimensionAudit.Vocabulary.ArwMonotonicity.Statements

/-
The definitions of the module `ArwMonotonicity/Grid.lean` (the library of `arw-monotonicity`) that
the statements of the challenge use, restated under their library names. The code is copied from
that module, and the comparator rejects the solution if a definition used by a statement differs.
-/

open Filter
open scoped Topology

namespace ArwMonotonicity

/-- The neighbour of `x` in direction `k`, up or down. -/
def nbr {d : ℕ} (x : Site d) (p : Fin d × Bool) : Site d :=
  Function.update x p.1 (x p.1 + if p.2 then 1 else -1)

end ArwMonotonicity
