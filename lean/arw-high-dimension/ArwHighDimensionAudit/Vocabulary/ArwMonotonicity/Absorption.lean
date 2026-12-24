import ArwHighDimensionAudit.Vocabulary.ArwMonotonicity.Statements

/-
The definitions of the module `ArwMonotonicity/Absorption.lean` (the library of `arw-monotonicity`)
that the statements of the challenge use, restated under their library names. The code is copied
from that module, and the comparator rejects the solution if a definition used by a statement
differs.
-/

open Filter
open scoped Topology

namespace ArwMonotonicity

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

/-- The probability that the next instruction at `i` is a sleep attempt. -/
noncomputable def sleepProb (N : Data V) (i : V) : ℝ := N.lam i / (1 + N.lam i)

/-- Use one instruction at `i`, acting on functions of the state. -/
noncomputable def topple (N : Data V) (i : V) (f : Conf V → ℝ) (η : Conf V) : ℝ :=
  sleepProb N i * f (attempt η i) + (1 - sleepProb N i) *
    (∑ j, N.P i j * f (jump η i j) + (1 - ∑ j, N.P i j) * f (leave η i))

variable {N : Data V}

end ArwMonotonicity
