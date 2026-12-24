/-
The box of radius `n` in dimension one has `2n + 1` sites.
-/
import PairedD1.Density.Statements

open ArwMonotonicity ArwDensity ArwStacks ArwPoint

namespace ArwPaired

lemma card_box_line (n : ℕ) : (box 1 n).card = 2 * n + 1 := by
  unfold box
  rw [Fintype.card_piFinset, Fin.prod_univ_one, Int.card_Icc]
  omega

end ArwPaired
