/-
The two directions of a fair coin have probability one half.
-/
import ArwStacks.Sampler

open MeasureTheory ArwStacks
open scoped ENNReal

namespace ArwPaired

lemma coin_apply_half (b : Bool) : (coin (1 / 2)).toMeasure {b} = 2⁻¹ := by
  have h : ENNReal.ofReal (1 / 2) = 2⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  have h1 : (2⁻¹ : ℝ≥0∞) ≤ 1 := ENNReal.inv_le_one.2 one_le_two
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b)]
  unfold coin
  rw [PMF.ofFintype_apply, h, min_eq_left h1]
  cases b
  · exact ENNReal.one_sub_inv_two
  · rfl

end ArwPaired
