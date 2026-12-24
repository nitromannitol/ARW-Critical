/-
Line 922: countably many tight real variables have a subsequence with copies that
converge almost surely. Prokhorov's theorem on the countable product of lines, then the
representation theorem of Skorokhod. No model here.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Common.LimitSteps
import LatticeProb.Prob.WeakConvergenceAndTightness.SkorokhodRepresentation

open Filter MeasureTheory Set
open scoped Topology ENNReal NNReal

namespace ArwHyper

/-- One tight coordinate has a bound that holds at every level, not only eventually. -/
private lemma L5b_bound {E : Type} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
    (Z : ℕ → E → ℝ) (hZ : ∀ j, Measurable (Z j))
    (ht : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ᶠ j in atTop, μ {e | K < |Z j e|} ≤ ENNReal.ofReal ε)
    (ε : ℝ) (hε : 0 < ε) : ∃ K : ℝ, ∀ j, μ {e | K < |Z j e|} ≤ ENNReal.ofReal ε := by
  have one : ∀ j, ∃ K : ℝ, μ {e | K < |Z j e|} ≤ ENNReal.ofReal ε := by
    intro j
    have hanti : Antitone fun n : ℕ => {e | (n : ℝ) < |Z j e|} := by
      intro m n hmn e he
      exact lt_of_le_of_lt (by exact_mod_cast hmn : (m : ℝ) ≤ n) he
    have hempty : ⋂ n : ℕ, {e | (n : ℝ) < |Z j e|} = ∅ := by
      ext e
      simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall]
      obtain ⟨n, hn⟩ := exists_nat_ge |Z j e|
      exact ⟨n, not_lt.mpr hn⟩
    have hlim := tendsto_measure_iInter_atTop (μ := μ)
      (s := fun n : ℕ => {e | (n : ℝ) < |Z j e|})
      (fun n => (measurableSet_lt measurable_const (hZ j).abs).nullMeasurableSet)
      hanti ⟨0, measure_ne_top _ _⟩
    rw [hempty, measure_empty] at hlim
    obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))).exists
    exact ⟨n, hn.le⟩
  choose K hK using one
  obtain ⟨K₀, hK₀⟩ := ht ε hε
  obtain ⟨J, hJ⟩ := eventually_atTop.mp hK₀
  obtain ⟨M, hM⟩ := ((Finset.range J).image K).bddAbove
  refine ⟨max K₀ M, fun j => ?_⟩
  by_cases hj : J ≤ j
  · have h1 : {e | max K₀ M < |Z j e|} ⊆ {e | K₀ < |Z j e|} :=
      fun e he => lt_of_le_of_lt (le_max_left K₀ M) he
    exact le_trans (measure_mono h1) (hJ j hj)
  · have hmem : K j ∈ (Finset.range J).image K :=
      Finset.mem_image_of_mem _ (Finset.mem_range.mpr (not_le.mp hj))
    have h2 : {e | max K₀ M < |Z j e|} ⊆ {e | K j < |Z j e|} :=
      fun e he => lt_of_le_of_lt (le_trans (hM hmem) (le_max_right K₀ M)) he
    exact le_trans (measure_mono h2) (hK j)

theorem L5b_holds : L5b := by
  intro E ι _ _ μ _ X hX ht
  let : PseudoMetricSpace (ι → ℝ) := TopologicalSpace.pseudoMetrizableSpacePseudoMetric _
  have hpr : ∀ j, IsProbabilityMeasure (μ.map (X j)) :=
    fun j => (Measure.isProbabilityMeasure_map_iff (hX j).aemeasurable).2 inferInstance
  let ν : ℕ → ProbabilityMeasure (ι → ℝ) := fun j => ⟨μ.map (X j), hpr j⟩
  have tight : IsTightMeasureSet
      {x : Measure (ι → ℝ) | ∃ m ∈ range ν, (m : Measure (ι → ℝ)) = x} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_sum_of_countable hε.ne' ι
    have hK : ∀ i, ∃ K : ℝ, ∀ j, μ {e | K < |X j e i|} ≤ (δ i : ℝ≥0∞) := by
      intro i
      obtain ⟨K, hK⟩ := L5b_bound μ (fun j e => X j e i)
        (fun j => (measurable_pi_apply i).comp (hX j)) (ht i) (δ i) (by exact_mod_cast hδ i)
      exact ⟨K, fun j => by simpa using hK j⟩
    choose K hK using hK
    refine ⟨univ.pi fun i => Icc (-K i) (K i), isCompact_univ_pi fun i => isCompact_Icc, ?_⟩
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    have hbox : MeasurableSet (univ.pi fun i => Icc (-K i) (K i)) :=
      MeasurableSet.univ_pi fun i => measurableSet_Icc
    change μ.map (X j) (univ.pi fun i => Icc (-K i) (K i))ᶜ ≤ ε
    rw [Measure.map_apply (hX j) hbox.compl]
    have hsub : X j ⁻¹' (univ.pi fun i => Icc (-K i) (K i))ᶜ ⊆ ⋃ i, {e | K i < |X j e i|} := by
      intro e he
      simp only [mem_preimage, mem_compl_iff, mem_univ_pi, not_forall] at he
      obtain ⟨i, hi⟩ := he
      exact mem_iUnion.mpr ⟨i, not_le.mp fun h => hi (abs_le.mp h)⟩
    exact le_trans (measure_mono hsub)
      (le_trans (measure_iUnion_le _) (le_trans (ENNReal.tsum_le_tsum fun i => hK i j) hsum.le))
  obtain ⟨m, -, φ, hφ, hlim⟩ := (isCompact_closure_of_isTightMeasureSet tight).tendsto_subseq
    (x := ν) (fun j => subset_closure (mem_range_self j))
  obtain ⟨Ω, mΩ, P, hP, Yd, Y, hYd, hY, hlaw, -, hconv⟩ :=
    LatticeProb.Skorokhod.exists_skorokhod_representation (μs := ν ∘ φ) hlim
  exact ⟨φ, hφ, Ω, mΩ, P, hP, Yd, Y, hYd, hY, fun j => hlaw j, hconv⟩

#print axioms L5b_holds

end ArwHyper
