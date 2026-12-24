/-
The two facts about the sandpile on the line which Root.lean takes as arguments, from
critical-densities.
-/
import HighDim.One.Proof

open ArwHighDim ArwPoint

namespace SpreadLine

theorem identOne : IdentSSMOne := One.identSSMOne_holds

theorem posOne : 0 < rhoCS 1 := by
  have h := One.strictAll_holds.2 1 le_rfl
  have h0 : (0 : ℝ) < lowerBound 1 := by
    have h2 : Real.log 2 < 3 / 4 := by linarith [Real.log_two_lt_d9]
    have : (0 : ℝ) < (3 / 4 - Real.log 2) / (36 * (1 : ℕ)) := by
      apply div_pos <;> [linarith; norm_num]
    unfold lowerBound
    linarith
  exact_mod_cast h0.trans_le h

end SpreadLine
