-- "l." and line numbers in this file are lines of the text `directed-limit.tex`.
/-
Definitions used by the statements about Fbar.
-/
import DirectedSandpile.Defs

open MeasureTheory Filter Topology
open scoped ENNReal

namespace DirectedSandpile

open LatticeProb (Site unit)

variable {d : ℕ}

/-- `W₀ = (0, 1] × (-1, 1]^d` (l. 993). -/
def boxW0 (d : ℕ) : Box d :=
  ⟨0, 1, fun _ => -1, fun _ => 1, by norm_num, fun _ => by norm_num⟩

end DirectedSandpile
