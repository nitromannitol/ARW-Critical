import ArwDensity.MissPieces

/-!
The law of one instruction has mass one, and so does the law of the stacks.
-/

open MeasureTheory ArwMonotonicity
open scoped NNReal ENNReal

namespace ArwDensity

theorem isProbabilityMeasure_instrLaw (d : ℕ) (lam : ℝ) (hd : 1 ≤ d) (hlam : 0 < lam) :
    IsProbabilityMeasure (instrLaw d lam) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : (0 : ℝ) ≤ lam / (1 + lam) := by positivity
  have h2 : (0 : ℝ) ≤ 1 / ((1 + lam) * (2 * d)) := by positivity
  have hsum : lam / (1 + lam) + (2 * d : ℕ) * (1 / ((1 + lam) * (2 * d))) = 1 := by
    have : (1 + lam) ≠ 0 := by positivity
    have : (d : ℝ) ≠ 0 := hd0.ne'
    push_cast
    field_simp
    ring
  constructor
  unfold instrLaw
  simp only [Measure.add_apply, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
    measure_univ, smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast (d * 2), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add h1 (by positivity), ← ENNReal.ofReal_one, mul_comm d 2, hsum]

theorem stackProb_holds : StackProb := by
  intro d lam r hd hlam
  have := isProbabilityMeasure_instrLaw d lam hd hlam
  unfold stackMeasure
  infer_instance

end ArwDensity
