/-
The definitions of the module `ArwDensity/Defs.lean` of arw-density that the statement of the challenge uses, restated
under their library names. The code is copied from that module, and the comparator rejects the solution if a definition
used by the statement differs.
-/
import SandpileSpreadAudit.Vocabulary.Grid

open Filter MeasureTheory ArwMonotonicity
open scoped Topology NNReal

namespace ArwDensity

/-- `{-n, ..., n}^d`. -/
def box (d n : ℕ) : Finset (Site d) := Fintype.piFinset fun _ => Finset.Icc (-(n : ℤ)) n

/-- Number of occupied sites of a pattern. -/
def occ {V : Type} [Fintype V] (y : V → Bool) : ℕ :=
  (Finset.univ.filter fun v => y v = true).card

end ArwDensity
