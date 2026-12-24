import HyperuniformD1.FirstBound.Steps

/-! The tree law is a probability measure. -/

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

theorem measurable_setArrows (n b : ℕ) : Measurable (setArrows n b) := by
  refine Measurable.prodMk (Measurable.of_eval fun x => Measurable.of_eval fun k => ?_)
    measurable_snd
  by_cases h : k = 0 ∧ 1 ≤ x ∧ x ≤ (n : ℤ)
  · simp only [ite_eq_left h]
    exact measurable_const
  · simp only [ite_eq_right h]
    exact (measurable_pi_apply k).comp ((measurable_pi_apply x).comp measurable_fst)

/-- The tree law is a probability measure. -/
theorem isProbabilityMeasure_lawTree (lam : ℝ) (n : ℕ) : IsProbabilityMeasure (lawTree lam n) := by
  constructor
  have : IsProbabilityMeasure (lawLeft lam) := by
    unfold lawLeft; infer_instance
  have h : ∀ b, (lawLeft lam).map (setArrows n b) Set.univ = 1 := fun b => by
    rw [Measure.map_apply (measurable_setArrows n b) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]
  rw [lawTree, Measure.smul_apply, Measure.finsetSum_apply,
    Finset.sum_congr rfl fun b _ => h b, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one, smul_eq_mul, Nat.cast_add, Nat.cast_one,
    ENNReal.inv_mul_cancel (by simp) (by simp)]

end ArwHyper
