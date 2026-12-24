import PairedD1.Common.ModelMeasure
import PairedD1.Balanced.Statements
import PairedD1.LimitFamily.Basics
import PairedD1.Balanced.Count

/-! # The return comparison for the number of terminal sleepers -/

open MeasureTheory ArwStacks ArwDensity ArwMonotonicity

namespace ArwHyper

/-- A number below `1` that bounds the chance of an empty site, and is not `0`. -/
private noncomputable def NeedReturnStmt_q (lam : Model) : ℝ :=
  max (lam.bits.real {s | s 0 = false}) (1 / 2)

private lemma NeedReturnStmt_q_pos (lam : Model) : 0 < NeedReturnStmt_q lam :=
  lt_of_lt_of_le (by norm_num) (le_max_right _ _)

private lemma NeedReturnStmt_q_lt (lam : Model) : NeedReturnStmt_q lam < 1 := by
  refine max_lt ?_ (by norm_num)
  have h := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.one_ne_top).2 lam.hole
  simpa [measureReal_def] using h

/-- The error of the comparison is exponentially small in `n`. -/
private lemma NeedReturnStmt_err (lam : Model) (n : ℕ) :
    (lam.bits.real {s | s 0 = false}) ^ (n / 2)
      ≤ Real.exp (-Real.log (NeedReturnStmt_q lam) / 2)
        * Real.exp (-(-Real.log (NeedReturnStmt_q lam) / 2 * n)) := by
  have hq0 := NeedReturnStmt_q_pos lam
  have hL : 0 ≤ -Real.log (NeedReturnStmt_q lam) :=
    neg_nonneg.2 (Real.log_nonpos hq0.le (NeedReturnStmt_q_lt lam).le)
  have hr : NeedReturnStmt_q lam = Real.exp (-(-Real.log (NeedReturnStmt_q lam))) := by
    rw [neg_neg, Real.exp_log hq0]
  have h2 : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (by omega : n ≤ 2 * (n / 2) + 1)
  refine (pow_le_pow_left₀ measureReal_nonneg (le_max_left _ (1 / 2)) _).trans ?_
  change NeedReturnStmt_q lam ^ (n / 2) ≤ _
  nth_rw 1 [hr]
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left h2 hL]

theorem NeedReturnStmt_holds (𝓜 : Set Model) : NeedReturnStmt 𝓜 := by
  intro hG hZ hR lam hlam
  have hc : 0 < -Real.log (NeedReturnStmt_q lam) / 2 := div_pos
    (neg_pos.2 (Real.log_neg (NeedReturnStmt_q_pos lam) (NeedReturnStmt_q_lt lam))) two_pos
  refine ⟨-Real.log (NeedReturnStmt_q lam) / 2, Real.exp (-Real.log (NeedReturnStmt_q lam) / 2),
    hc, Real.exp_pos _,
    fun n hn m a => ?_⟩
  rw [Lib_Count_tailV]
  refine (hR lam hlam n hn _).trans (add_le_add (le_of_eq ?_) (NeedReturnStmt_err lam n))
  congr 1
  refine measureReal_congr (Filter.eventuallyEqSet_iff.2 ?_)
  filter_upwards [hG lam hlam] with ω hω
  have h := (hZ ω hω 0 n).2.2.2.2 rfl
  simp only [h]

end ArwHyper

#print axioms ArwHyper.NeedReturnStmt_holds
