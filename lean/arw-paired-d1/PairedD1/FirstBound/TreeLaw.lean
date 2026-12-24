/-
Activated random walk in dimension one: first facts on the tree law.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.FirstBound.Steps

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

theorem libTreeLaw_measurable_setArrows (n b : ℕ) : Measurable (setArrows n b) := by
  refine Measurable.prodMk (Measurable.of_eval fun x => Measurable.of_eval fun k => ?_)
    measurable_snd
  by_cases h : k = 0 ∧ 1 ≤ x ∧ x ≤ (n : ℤ)
  · simp only [ite_eq_left h]
    exact measurable_const
  · simp only [ite_eq_right h]
    exact (measurable_pi_apply k).comp ((measurable_pi_apply x).comp measurable_fst)

/-- The tree law is a probability measure. -/
theorem libTreeLaw_prob (lam : Model) (n : ℕ) : IsProbabilityMeasure (lawTree lam n) := by
  constructor
  have : IsProbabilityMeasure (lawLeft lam) := by
    unfold lawLeft; infer_instance
  have h : ∀ b, (lawLeft lam).map (setArrows n b) Set.univ = 1 := fun b => by
    rw [Measure.map_apply (libTreeLaw_measurable_setArrows n b) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]
  rw [lawTree, Measure.smul_apply, Measure.finsetSum_apply,
    Finset.sum_congr rfl fun b _ => h b, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one, smul_eq_mul, Nat.cast_add, Nat.cast_one,
    ENNReal.inv_mul_cancel (by simp) (by simp)]

/-- A map that keeps `P^L` and does not see the arrows set by the tree law keeps `P^tree`. -/
theorem libTreeLaw_preserving (lam : Model) (n : ℕ) {f : LineEnv → LineEnv}
    (hf : MeasurePreserving f (lawLeft lam) (lawLeft lam))
    (hc : ∀ b ω, f (setArrows n b ω) = setArrows n b (f ω)) :
    MeasurePreserving f (lawTree lam n) (lawTree lam n) := by
  refine ⟨hf.measurable, ?_⟩
  have h : ∀ b, ((lawLeft lam).map (setArrows n b)).map f = (lawLeft lam).map (setArrows n b) := by
    intro b
    have e : f ∘ setArrows n b = setArrows n b ∘ f := funext (hc b)
    rw [Measure.map_map hf.measurable (libTreeLaw_measurable_setArrows n b), e,
      ← Measure.map_map (libTreeLaw_measurable_setArrows n b) hf.measurable, hf.map_eq]
  ext s hs
  rw [Measure.map_apply hf.measurable hs, lawTree, Measure.smul_apply, Measure.smul_apply,
    Measure.finsetSum_apply, Measure.finsetSum_apply]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Measure.map_apply hf.measurable hs, h b]

/-- Under the tree law the arrows at index zero point left up to some site and right after it. -/
theorem libTreeLaw_ae_arrows (lam : Model) (n : ℕ) :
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
  rw [← Set.compl_ofPred, Measure.map_apply (libTreeLaw_measurable_setArrows n b) hm.compl]
  refine measure_mono_null (t := ∅) (fun ω hω => ?_) measure_empty
  refine hω ⟨b, Nat.lt_succ_iff.1 (Finset.mem_range.1 hb), fun x h1 h2 => ?_⟩
  simp [setArrows, h1, h2]

end ArwHyper
