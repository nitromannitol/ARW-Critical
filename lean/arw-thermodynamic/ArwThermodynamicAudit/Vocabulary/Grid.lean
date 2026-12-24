/-
The definitions of the module `ArwMonotonicity/Grid.lean` (library Activated-Random-Walk-Monotonicity, commit
3e9e292e1ab8) that the statement of the challenge uses, restated under their library names. The code is copied from
that module, and the comparator rejects the solution if a definition used by the statement differs.
-/
import ArwThermodynamicAudit.Vocabulary.Statements

open Filter
open scoped Topology

namespace ArwMonotonicity

set_option linter.unusedSectionVars false

/-- The neighbour of `x` in direction `k`, up or down. -/
def nbr {d : ℕ} (x : Site d) (p : Fin d × Bool) : Site d :=
  Function.update x p.1 (x p.1 + if p.2 then 1 else -1)

end ArwMonotonicity
