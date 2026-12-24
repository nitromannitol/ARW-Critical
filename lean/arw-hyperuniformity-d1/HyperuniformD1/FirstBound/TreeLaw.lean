import HyperuniformD1.FirstBound.Steps
import HyperuniformD1.Common.TreeLaw

/-! First facts on the tree law. -/

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

/-- A map that keeps `P^L` and does not see the arrows set by the tree law keeps `P^tree`. -/
theorem libTreeLaw_preserving (lam : ℝ) (n : ℕ) {f : LineEnv → LineEnv}
    (hf : MeasurePreserving f (lawLeft lam) (lawLeft lam))
    (hc : ∀ b ω, f (setArrows n b ω) = setArrows n b (f ω)) :
    MeasurePreserving f (lawTree lam n) (lawTree lam n) := by
  refine ⟨hf.measurable, ?_⟩
  have h : ∀ b, ((lawLeft lam).map (setArrows n b)).map f = (lawLeft lam).map (setArrows n b) := by
    intro b
    have e : f ∘ setArrows n b = setArrows n b ∘ f := funext (hc b)
    rw [Measure.map_map hf.measurable (measurable_setArrows n b), e,
      ← Measure.map_map (measurable_setArrows n b) hf.measurable, hf.map_eq]
  ext s hs
  rw [Measure.map_apply hf.measurable hs, lawTree, Measure.smul_apply, Measure.smul_apply,
    Measure.finsetSum_apply, Measure.finsetSum_apply]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Measure.map_apply hf.measurable hs, h b]

/-- Under the tree law the arrows at index zero point left up to some site and right after it. -/
theorem libTreeLaw_ae_arrows (lam : ℝ) (n : ℕ) :
    ∀ᵐ ω ∂lawTree lam n,
      ∃ b : ℕ, b ≤ n ∧ ∀ x : ℤ, 1 ≤ x → x ≤ (n : ℤ) → ω.1 x 0 = decide ((b : ℤ) < x) := by
  have hm : MeasurableSet {ω : LineEnv |
      ∃ b : ℕ, b ≤ n ∧ ∀ x : ℤ, 1 ≤ x → x ≤ (n : ℤ) → ω.1 x 0 = decide ((b : ℤ) < x)} := by
    have h : ∀ x : ℤ, Measurable fun ω : LineEnv => ω.1 x 0 := fun x =>
      (measurable_pi_apply (0 : ℤ)).comp ((measurable_pi_apply x).comp measurable_fst)
    refine measurableSet_setOfPred.2 (Measurable.exists fun b => measurable_const.and
      (Measurable.forall fun x => measurable_const.imp (measurable_const.imp ?_)))
    exact measurableSet_setOfPred.1 (h x (measurableSet_singleton _))
  rw [ae_iff, lawTree, Measure.smul_apply, Measure.finsetSum_apply,
    Finset.sum_eq_zero, smul_zero]
  intro b hb
  rw [← Set.compl_ofPred, Measure.map_apply (measurable_setArrows n b) hm.compl]
  refine measure_mono_null (t := ∅) (fun ω hω => ?_) measure_empty
  refine hω ⟨b, Nat.lt_succ_iff.1 (Finset.mem_range.1 hb), fun x h1 h2 => ?_⟩
  simp [setArrows, h1, h2]

end ArwHyper
