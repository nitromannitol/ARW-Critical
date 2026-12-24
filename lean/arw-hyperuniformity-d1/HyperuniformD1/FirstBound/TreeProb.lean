import HyperuniformD1.FirstBound.Steps
import HyperuniformD1.Common.TreeLaw

/-!
The tree law is a probability and the law with all arrows at index zero pointing left is at most `n
+ 1` times it.
-/

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwMonotonicity ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

/-- Under `P^L` every arrow at index zero points left. -/
private theorem p1tp_pinned (lam : ℝ) : ∀ᵐ ω ∂lawLeft lam, ∀ x : ℤ, ω.1 x 0 = false := by
  refine ae_all_iff.2 fun x => ?_
  have h0 : MeasurePreserving (fun ω : LineEnv => ω.1 x 0) (lawLeft lam)
      (arrowPMF 0).toMeasure := by
    unfold lawLeft
    exact (measurePreserving_eval_infinitePi (fun k : ℤ => (arrowPMF k).toMeasure) 0).comp
      ((measurePreserving_eval_infinitePi
        (fun _ : ℤ => Measure.infinitePi fun k : ℤ => (arrowPMF k).toMeasure) x).comp
        measurePreserving_fst)
  have h1 : ∀ᵐ b ∂(arrowPMF 0).toMeasure, b = false := by
    have : arrowPMF 0 = PMF.pure false := ite_eq_left rfl
    rw [this, PMF.toMeasure_pure, ae_dirac_eq]
    exact rfl
  exact ae_of_ae_map h0.measurable.aemeasurable (h0.map_eq.symm ▸ h1)

theorem P1_TreeProb_holds : P1_TreeProb := by
  intro lam _ n
  have hL : IsProbabilityMeasure (lawLeft lam) := by unfold lawLeft; infer_instance
  have hP : ∀ b, IsProbabilityMeasure ((lawLeft lam).map (setArrows n b)) := fun b => by
    have := (measurable_setArrows n b).aemeasurable (μ := lawLeft lam)
    infer_instance
  have hn0 : (n : ℝ≥0∞) + 1 ≠ 0 := by simp
  have hnt : (n : ℝ≥0∞) + 1 ≠ ⊤ := by simp
  refine ⟨⟨?_⟩, fun E => ?_⟩
  · simp only [lawTree, Measure.smul_apply, Measure.finsetSum_apply, measure_univ,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, smul_eq_mul, Nat.cast_add,
      Nat.cast_one]
    exact ENNReal.inv_mul_cancel hn0 hnt
  · have hlast : (lawLeft lam).map (setArrows n n) = lawLeft lam := by
      have h : setArrows n n =ᵐ[lawLeft lam] id := by
        filter_upwards [p1tp_pinned lam] with ω hω
        refine Prod.ext (funext fun x => funext fun k => ?_) rfl
        change (if k = 0 ∧ 1 ≤ x ∧ x ≤ (n : ℤ) then decide ((n : ℤ) < x) else ω.1 x k) = ω.1 x k
        split_ifs with hc
        · rw [hc.1, hω x]; exact decide_eq_false (not_lt.2 hc.2.2)
        · rfl
      rw [Measure.map_congr h, Measure.map_id]
    rw [lawTree, Measure.smul_apply, smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel hn0 hnt,
      one_mul, Measure.finsetSum_apply]
    calc lawLeft lam E = (lawLeft lam).map (setArrows n n) E := by rw [hlast]
      _ ≤ ∑ b ∈ Finset.range (n + 1), (lawLeft lam).map (setArrows n b) E :=
          Finset.single_le_sum (f := fun b => (lawLeft lam).map (setArrows n b) E)
            (fun _ _ => zero_le) (Finset.self_mem_range_succ n)

end ArwHyper
