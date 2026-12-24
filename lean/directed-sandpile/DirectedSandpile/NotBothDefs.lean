-- "l." and line numbers in this file are lines of the text `directed-limit.tex`.
/-
Definitions used by the statements about NotBoth.
-/
import DirectedSandpile.Defs

open MeasureTheory Filter Topology
open scoped ENNReal

namespace DirectedSandpile

open LatticeProb (Site unit)

variable {d : ℕ}

/-- `W = (-1, 0] × (-1, 1]^d` (l. 910). -/
def unitBox (d : ℕ) : Box d :=
  ⟨-1, 0, fun _ => -1, fun _ => 1, by norm_num, fun _ => by norm_num⟩

/-- `V = (-L⁻², 0] × (-L⁻¹, L⁻¹]^d` (l. 910). -/
noncomputable def smallBox (d L : ℕ) (hL : 0 < L) : Box d :=
  ⟨-(1 / (L : ℝ) ^ 2), 0, fun _ => -(1 / (L : ℝ)), fun _ => 1 / (L : ℝ),
    by
      have : (0 : ℝ) < 1 / (L : ℝ) ^ 2 := by positivity
      linarith,
    fun _ => by
      have : (0 : ℝ) < 1 / (L : ℝ) := by positivity
      linarith⟩

end DirectedSandpile
