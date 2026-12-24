import HyperuniformD1.Balanced.Statements
import HyperuniformD1.LimitFamily.Basics
import HyperuniformD1.Balanced.Count

/-! # The return comparison for the number of terminal sleepers -/

open MeasureTheory ArwStacks ArwDensity ArwMonotonicity

namespace ArwHyper

/-- The error of the comparison is exponentially small in `n`. -/
private lemma NeedReturnStmt_err (lam : ℝ) (hlam : 0 < lam) (n : ℕ) :
    (1 / (1 + lam)) ^ (n / 2)
      ≤ Real.exp (Real.log (1 + lam) / 2) * Real.exp (-(Real.log (1 + lam) / 2 * n)) := by
  have hL : 0 ≤ Real.log (1 + lam) := Real.log_nonneg (by linarith)
  have hr : 1 / (1 + lam) = Real.exp (-Real.log (1 + lam)) := by
    rw [Real.exp_neg, Real.exp_log (by linarith), one_div]
  have h2 : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (by omega : n ≤ 2 * (n / 2) + 1)
  rw [hr, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left h2 hL]

theorem NeedReturnStmt_holds : NeedReturnStmt := by
  intro hG hZ hR lam hlam
  have hc : 0 < Real.log (1 + lam) / 2 := div_pos (Real.log_pos (by linarith)) two_pos
  refine ⟨Real.log (1 + lam) / 2, Real.exp (Real.log (1 + lam) / 2), hc, Real.exp_pos _,
    fun n hn m a => ?_⟩
  rw [Lib_Count_tailV]
  refine (hR lam hlam n hn _).trans (add_le_add (le_of_eq ?_) (NeedReturnStmt_err lam hlam n))
  congr 1
  refine measureReal_congr (Filter.eventuallyEqSet_iff.2 ?_)
  filter_upwards [hG lam hlam] with ω hω
  have h := (hZ ω hω 0 n).2.2.2.2 rfl
  simp only [h]

end ArwHyper
