/-
The definitions of the module `Spread/Statements.lean` (library `arw-spread`) that the statement of the challenge
uses, restated under their library names. The code is copied from that module, and the comparator rejects the
solution if a definition used by the statement differs.
Line numbers "l." are those of results/07-subcritical-behavior/spread.tex.
-/
import ArwLocalizationAudit.Vocabulary.Defs

open MeasureTheory ArwMonotonicity ArwDensity
open scoped NNReal ENNReal Classical

namespace ArwSpread

/-- `u(x)`: the number of jumps from `x` when `ℤ^d` is stabilized (l.50-53). Sleep instructions
are not counted. -/
noncomputable def jumpsInf (d : ℕ) (ω : Stacks d) (x : Site d) : ℕ∞ :=
  if odometer d ω x = ⊤ then ⊤ else (jumpsOut d ω x (odometer d ω x).toNat : ℕ∞)

end ArwSpread
