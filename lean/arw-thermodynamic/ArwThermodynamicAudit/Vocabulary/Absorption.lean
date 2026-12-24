/-
The definitions of the module `ArwMonotonicity/Absorption.lean` (library Activated-Random-Walk-Monotonicity, commit
3e9e292e1ab8) that the statement of the challenge uses, restated under their library names. The code is copied from
that module, and the comparator rejects the solution if a definition used by the statement differs.
-/
import ArwThermodynamicAudit.Vocabulary.Statements

open Filter
open scoped Topology

namespace ArwMonotonicity

set_option linter.unusedSectionVars false

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-! ### Instructions used one at a time -/

/-- The probability that the next instruction at `i` is a sleep attempt. -/
noncomputable def sleepProb (N : Data V) (i : V) : ℝ := N.lam i / (1 + N.lam i)

/-- Use one instruction at `i`, acting on functions of the state. -/
noncomputable def topple (N : Data V) (i : V) (f : Conf V → ℝ) (η : Conf V) : ℝ :=
  sleepProb N i * f (attempt η i) + (1 - sleepProb N i) *
    (∑ j, N.P i j * f (jump η i j) + (1 - ∑ j, N.P i j) * f (leave η i))

end ArwMonotonicity
