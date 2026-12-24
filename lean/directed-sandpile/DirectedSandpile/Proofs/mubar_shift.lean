-- "l." and line numbers in this file are lines of the text `directed-limit.tex`.
/-
The shift by `s` and monotonicity in `s` (l. 849).
-/
import DirectedSandpile.Defs
import DirectedSandpile.FbarDefs
import DirectedSandpile.Proofs.MuTranslate

open MeasureTheory Filter Topology
open scoped ENNReal

namespace DirectedSandpile

open LatticeProb (Site unit)

variable {d : ℕ}

theorem mubar_shift (P : Measure (Config d)) (M : SymMat d) (h s : ℝ) :
    muBar P M h s = muBar P (addId M (-s)) (h + s) 0 ∧
      muStarBar P M h s = muStarBar P (addId M (-s)) (h + s) 0 ∧
      Antitone (fun s => muBar P M h s) ∧ Monotone (fun s => muStarBar P M h s) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e : ∀ (k : ℕ) (η : Config d),
        mu (cube d k) η M h s = mu (cube d k) η (addId M (-s)) (h + s) 0 :=
      fun k η => (mu_shift (cube d k) η M h s).1
    simp only [muBar, e]
  · have e : ∀ (k : ℕ) (η : Config d),
        muStar (cube d k) η M h s = muStar (cube d k) η (addId M (-s)) (h + s) 0 :=
      fun k η => (mu_shift (cube d k) η M h s).2.1
    simp only [muStarBar, e]
  · intro a b hab
    refine limsup_le_limsup (Eventually.of_forall fun k => ?_)
    exact ENNReal.div_le_div_right
      (lintegral_mono fun η => (mu_shift (cube d k) η M h 0).2.2.1 hab) _
  · intro a b hab
    refine limsup_le_limsup (Eventually.of_forall fun k => ?_)
    exact ENNReal.div_le_div_right
      (lintegral_mono fun η => (mu_shift (cube d k) η M h 0).2.2.2 hab) _

end DirectedSandpile
