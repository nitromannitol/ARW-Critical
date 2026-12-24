import HyperuniformD1.Balanced.Statements

/-! Drawing one coordinate of a product law afresh keeps the law. -/

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity
open scoped Topology ENNReal NNReal

namespace ArwHyper

/-- Drawing one coordinate afresh keeps a product law. -/
lemma measurePreserving_update_infinitePi {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ]
    (s0 : ℤ) :
    MeasurePreserving (fun p : (ℤ → X) × X => Function.update p.1 s0 p.2)
      ((Measure.infinitePi fun _ : ℤ => μ).prod μ) (Measure.infinitePi fun _ : ℤ => μ) := by
  have hm : Measurable fun p : (ℤ → X) × X => Function.update p.1 s0 p.2 := by
    refine measurable_pi_iff.2 fun s => ?_
    by_cases h : s = s0
    · subst h
      simp only [Function.update_self]
      exact measurable_snd
    · simp only [Function.update_of_ne h]
      exact (measurable_pi_apply s).comp measurable_fst
  refine ⟨hm, Measure.eq_infinitePi _ fun S t ht => ?_⟩
  rw [Measure.map_apply hm (MeasurableSet.pi S.countable_toSet fun s _ => ht s)]
  by_cases h : s0 ∈ S
  · have e : (fun p : (ℤ → X) × X => Function.update p.1 s0 p.2) ⁻¹' ((S : Set ℤ).pi t)
        = ((S.erase s0 : Finset ℤ) : Set ℤ).pi t ×ˢ t s0 := by
      ext p
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, Finset.coe_erase, Set.mem_sdiff,
        Finset.mem_coe, Set.mem_singleton_iff]
      constructor
      · intro H
        refine ⟨fun s hs => ?_, ?_⟩
        · have := H s hs.1
          rwa [Function.update_of_ne hs.2] at this
        · have := H s0 h
          rwa [Function.update_self] at this
      · intro H s hs
        by_cases hss : s = s0
        · subst hss
          rw [Function.update_self]
          exact H.2
        · rw [Function.update_of_ne hss]
          exact H.1 s ⟨hs, hss⟩
    rw [e, Measure.prod_prod, Measure.infinitePi_pi _ fun s _ => ht s,
      Finset.prod_erase_mul S (fun s => μ (t s)) h]
  · have e : (fun p : (ℤ → X) × X => Function.update p.1 s0 p.2) ⁻¹' ((S : Set ℤ).pi t)
        = (S : Set ℤ).pi t ×ˢ Set.univ := by
      ext p
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, Set.mem_univ, and_true,
        Finset.mem_coe]
      refine forall₂_congr fun s hs => ?_
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hs h)]
    rw [e, Measure.prod_prod, Measure.infinitePi_pi _ fun s _ => ht s, measure_univ, mul_one]

end ArwHyper
