-- "l." and line numbers in this file are lines of the text `directed-limit.tex`.
/-
eq. mubar-zero (l. 840–843).
-/
import DirectedSandpile.Defs
import DirectedSandpile.FbarDefs
import DirectedSandpile.Proofs.mu_le_sum

open MeasureTheory Filter Topology
open scoped ENNReal

namespace DirectedSandpile

open LatticeProb (Site unit)

variable {d : ℕ}

theorem mubar_zero (P : Measure (Config d)) (ηmin ηmax : ℤ) (hP : Hyp P ηmin ηmax)
    (M : SymMat d) (h s : ℝ) :
    ((ηmax : ℝ) + Matrix.trace M.1 - (2 * (d : ℝ) + 1) * h ≤ (3 * (d : ℝ) + 1) * s →
        muBar P M h s = 0) ∧
      ((3 * (d : ℝ) + 1) * s ≤ (ηmin : ℝ) - 2 * d + Matrix.trace M.1 - (2 * (d : ℝ) + 1) * h →
        muStarBar P M h s = 0) := by
  constructor
  · intro hs
    have h0 : ∀ k : ℕ, ∫⁻ η, mu (cube d k) η M h s ∂P = 0 := fun k => by
      rw [← lintegral_zero (μ := P)]
      refine lintegral_congr_ae ?_
      filter_upwards [hP.bounds] with η hη
      exact (mu_eq_zero (cube d k) η M h s ηmin ηmax).1 (fun z _ => (hη z).2) hs
    simp [muBar, h0]
  · intro hs
    have h0 : ∀ k : ℕ, ∫⁻ η, muStar (cube d k) η M h s ∂P = 0 := fun k => by
      rw [← lintegral_zero (μ := P)]
      refine lintegral_congr_ae ?_
      filter_upwards [hP.bounds] with η hη
      exact (mu_eq_zero (cube d k) η M h s ηmin ηmax).2 (fun z _ => (hη z).1) hs
    simp [muStarBar, h0]

end DirectedSandpile
