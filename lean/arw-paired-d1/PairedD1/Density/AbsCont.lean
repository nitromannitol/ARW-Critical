/-
`AbsCont` (l.358): adding the fixed source keeps small probabilities small, since the law of the
particles with the source is absolutely continuous with respect to the law without it.
-/
import PairedD1.Density.Statements

open MeasureTheory ProbabilityTheory Filter ArwMonotonicity ArwDensity ArwPoint
open scoped Topology NNReal ENNReal Classical

namespace ArwPaired

/-- Two more particles at the sites of `S`. -/
private def raise (S : Finset (Site 1)) (ν : Site 1 → ℕ) : Site 1 → ℕ :=
  fun x => ν x + if x ∈ S then 2 else 0

private lemma measurable_raise (S : Finset (Site 1)) : Measurable (raise S) :=
  Measurable.of_eval fun x =>
    (measurable_of_countable fun n : ℕ => n + if x ∈ S then 2 else 0).comp (measurable_pi_apply x)

private lemma shift_two_ac (r : ℝ≥0) (hr : 0 < r) :
    (poissonMeasure r).map (fun n => n + 2) ≪ poissonMeasure r := by
  refine Measure.AbsolutelyContinuous.mk fun N _ h0 => ?_
  have : N = ∅ := Set.eq_empty_of_forall_notMem fun n hn => by
    have h1 : poissonMeasure r {n} = 0 := measure_mono_null (Set.singleton_subset_iff.2 hn) h0
    have h2 := poissonMeasure_real_singleton_pos n hr
    rw [measureReal_def, h1] at h2
    simp at h2
  rw [this, measure_empty]

/-- Redrawing the number at one site does not change the law. -/
private lemma redraw (r : ℝ≥0) (z : Site 1) :
    ((poissonMeasure r).prod (Measure.infinitePi fun _ : Site 1 => poissonMeasure r)).map
        (fun p => Function.update p.2 z p.1)
      = Measure.infinitePi fun _ : Site 1 => poissonMeasure r := by
  have hg : Measurable fun p : ℕ × (Site 1 → ℕ) => Function.update p.2 z p.1 := by
    refine Measurable.of_eval fun x => ?_
    by_cases h : x = z
    · subst h
      simp only [Function.update_self]
      exact measurable_fst
    · simp only [Function.update_of_ne h]
      exact (measurable_pi_apply x).comp measurable_snd
  refine Measure.eq_infinitePi (μ := fun _ : Site 1 => poissonMeasure r) fun s t ht => ?_
  have hpre : (fun p : ℕ × (Site 1 → ℕ) => Function.update p.2 z p.1) ⁻¹' Set.pi (↑s) t
      = (if z ∈ s then t z else Set.univ) ×ˢ Set.pi (↑(s.erase z)) t := by
    ext ⟨n, ν⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Finset.mem_erase]
    constructor
    · intro h
      refine ⟨?_, fun i hi => ?_⟩
      · split_ifs with hz
        · simpa using h z hz
        · trivial
      · simpa [Function.update_of_ne hi.1] using h i hi.2
    · rintro ⟨h1, h2⟩ i hi
      by_cases hiz : i = z
      · subst hiz
        rw [ite_eq_left hi] at h1
        simpa using h1
      · rw [Function.update_of_ne hiz]
        exact h2 i ⟨hiz, hi⟩
  rw [Measure.map_apply hg (MeasurableSet.pi s.countable_toSet fun i _ => ht i), hpre,
    Measure.prod_prod, Measure.infinitePi_pi _ fun i _ => ht i]
  split_ifs with hz
  · exact Finset.mul_prod_erase s (fun i => poissonMeasure r (t i)) hz
  · rw [measure_univ, one_mul, Finset.erase_eq_of_notMem hz]

private lemma raise_ac (r : ℝ≥0) (hr : 0 < r) (S : Finset (Site 1)) :
    (Measure.infinitePi fun _ : Site 1 => poissonMeasure r).map (raise S)
      ≪ Measure.infinitePi fun _ : Site 1 => poissonMeasure r := by
  set P := Measure.infinitePi fun _ : Site 1 => poissonMeasure r with hP
  induction S using Finset.induction_on with
  | empty =>
    have : raise ∅ = id := funext fun ν => funext fun x => by simp [raise]
    rw [this, Measure.map_id]
  | insert z S hz ih =>
    set τ : (Site 1 → ℕ) → Site 1 → ℕ := raise {z} with hτ
    set g : ℕ × (Site 1 → ℕ) → Site 1 → ℕ := fun p => Function.update p.2 z p.1 with hg
    have hτm : Measurable τ := measurable_raise _
    have hgm : Measurable g := by
      refine Measurable.of_eval fun x => ?_
      by_cases h : x = z
      · subst h
        simp only [hg, Function.update_self]
        exact measurable_fst
      · simp only [hg, Function.update_of_ne h]
        exact (measurable_pi_apply x).comp measurable_snd
    have hcomp : τ ∘ g = g ∘ Prod.map (fun n => n + 2) id := by
      funext p x
      by_cases h : x = z
      · subst h
        simp [hτ, hg, raise]
      · simp [hτ, hg, raise, h]
    have hone : P.map τ ≪ P := by
      have h2 : Measurable fun n : ℕ => n + 2 := measurable_of_countable _
      have hred : ((poissonMeasure r).prod P).map g = P := redraw r z
      have e : P.map τ = (((poissonMeasure r).map (fun n => n + 2)).prod P).map g := by
        calc P.map τ = (((poissonMeasure r).prod P).map g).map τ := by rw [hred]
          _ = _ := by
            rw [Measure.map_map hτm hgm, hcomp, ← Measure.map_map hgm (h2.prodMap measurable_id),
              ← Measure.map_prod_map _ _ h2 measurable_id, Measure.map_id]
      have h3 := ((shift_two_ac r hr).prod (Measure.AbsolutelyContinuous.rfl (μ := P))).map hgm
      rwa [← e, hred] at h3
    have hsplit : raise (insert z S) = τ ∘ raise S := by
      funext ν x
      by_cases h : x = z
      · subst h
        simp [hτ, raise, hz]
      · simp [hτ, raise, h]
    rw [hsplit, ← Measure.map_map hτm (measurable_raise S)]
    exact (ih.map hτm).trans hone

theorem AbsCont_holds : AbsCont := by
  intro r hr s A hA
  set S := box 1 s
  set μ := pileLaw r with hμ
  have hT : Measurable (addTwo S) :=
    ((measurable_raise S).comp measurable_fst).prodMk measurable_snd
  have hac : μ.map (addTwo S) ≪ μ := by
    have e : addTwo S = Prod.map (raise S) id := rfl
    rw [hμ, pileLaw, e,
      ← Measure.map_prod_map _ _ (measurable_raise S) measurable_id, Measure.map_id]
    exact (raise_ac r hr S).prod Measure.AbsolutelyContinuous.rfl
  have : IsProbabilityMeasure μ := by
    rw [hμ]
    infer_instance
  have : IsFiniteMeasure (μ.map (addTwo S)) := Measure.isFiniteMeasure_map μ (addTwo S)
  have : (μ.map (addTwo S)).HaveLebesgueDecomposition μ :=
    Measure.haveLebesgueDecomposition_of_finiteMeasure
  have hB : Tendsto (μ ∘ fun n => toMeasurable μ (A n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, measure_toMeasurable] using hA
  have h := tendsto_setLIntegral_zero (μ := μ) (f := (μ.map (addTwo S)).rnDeriv μ)
    (Measure.lintegral_rnDeriv_lt_top _ _).ne hB
  simp_rw [Measure.setLIntegral_rnDeriv hac] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun n => ?_
  rw [Measure.map_apply hT (measurableSet_toMeasurable _ _)]
  exact measure_mono (Set.preimage_mono (subset_toMeasurable _ _))

end ArwPaired

#print axioms ArwPaired.AbsCont_holds
