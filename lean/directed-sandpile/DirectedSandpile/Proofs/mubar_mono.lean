-- "l." and line numbers in this file are lines of the text `directed-limit.tex`.
/-
eq. mubar-monotone (l. 845–848).
-/
import DirectedSandpile.Defs
import DirectedSandpile.FbarDefs
import DirectedSandpile.Proofs.mu_mono

open MeasureTheory Filter Topology
open scoped ENNReal

namespace DirectedSandpile

open LatticeProb (Site unit)

variable {d : ℕ}

theorem mubar_mono (P : Measure (Config d)) (M M' : SymMat d) (h h' s : ℝ)
    (hM : (M.1 - M'.1).PosSemidef) (hh : h ≤ h') :
    muBar P M' h' s ≤ muBar P M h s ∧ muStarBar P M h s ≤ muStarBar P M' h' s := by
  constructor
  · refine limsup_le_limsup (Eventually.of_forall fun k => ?_)
    exact ENNReal.div_le_div_right
      (lintegral_mono fun η => (mu_mono (cube d k) η M M' h h' s hM hh).1) _
  · refine limsup_le_limsup (Eventually.of_forall fun k => ?_)
    exact ENNReal.div_le_div_right
      (lintegral_mono fun η => (mu_mono (cube d k) η M M' h h' s hM hh).2) _

end DirectedSandpile
