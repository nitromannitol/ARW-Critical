/-
The definitions of the module `Spread/StatementsInner.lean` (library `arw-spread`) that the statement of the
challenge uses, restated under their library names. The code is copied from that module, and the comparator rejects
the solution if a definition used by the statement differs.
Line numbers "l." are those of results/07-subcritical-behavior/spread.tex.
-/
import ArwLocalizationAudit.Vocabulary.SpreadStatements

open MeasureTheory ArwMonotonicity ArwDensity
open scoped NNReal ENNReal Classical

namespace ArwSpread

/-- `u_V(x)` (l.52): the number of jumps from `x` when the finite set `V` is stabilized, `⊤` if
the number of instructions is infinite. It is `(arwModel d lam).jumps V ω.1 ω.2 x` for every
`lam`. -/
noncomputable def jumpsV (d : ℕ) (V : Finset (Site d)) (ω : Stacks d) (x : Site d) : ℕ∞ :=
  if odoV d V ω x = ⊤ then ⊤ else (jumpsOut d ω x (odoV d V ω x).toNat : ℕ∞)

end ArwSpread
