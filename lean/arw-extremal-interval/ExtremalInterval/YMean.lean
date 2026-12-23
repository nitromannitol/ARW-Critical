/-
The mean of `Y_n / n` tends to one (l.529-545 of the text).
-/
import ExtremalInterval.Pieces
import ArwDensity.StackProb

namespace ArwExtremal

open MeasureTheory Filter ArwDensity ArwMonotonicity
open scoped Topology

private lemma card_eq_sum_indicator (N : ℕ) (P : ℕ → Instrs → Prop) (I : Instrs)
    [DecidablePred fun j => P j I] :
    (((Finset.range N).filter fun j => P j I).card : ℝ)
      = ∑ j ∈ Finset.range N, Set.indicator {I | P j I} (fun _ => (1 : ℝ)) I := by
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : P j I <;> simp [h]

theorem pYMean_holds : pYMean := by
  intro hdes hblock hlost hrefl hchain hY hmeas hlaw lam hlam
  classical
  have hl0 : 0 < lam := lt_of_lt_of_le (by norm_num) hlam
  have hprob : IsProbabilityMeasure (instrMeasure lam) := (hlaw lam hl0).1
  have hinstr := isProbabilityMeasure_instrLaw 1 lam le_rfl hl0
  have hsite : IsProbabilityMeasure (siteLaw lam) := by unfold siteLaw; infer_instance
  have hrich : ∀ᵐ I ∂instrMeasure lam, ∀ x, Rich (I x) := by
    rw [ae_all_iff]
    intro x
    have h : MeasurePreserving (Function.eval x) (instrMeasure lam) (siteLaw lam) :=
      measurePreserving_eval_infinitePi (fun _ : Site 1 => siteLaw lam) x
    exact h.quasiMeasurePreserving.ae (hblock lam hl0).1
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ,
      a = fun j => ∫ g, (1 - pG lam) ^ (chain g j + 1) ∂geoSeq (pG lam) := ⟨_, rfl⟩
  have ha0 : Tendsto a atTop (𝓝 0) := by rw [ha]; exact hchain lam hlam
  have hm : ∀ j, MeasurableSet {I : Instrs | Lost I j} := fun j => (hlost lam hl0 j).1
  have hv : ∀ j, (instrMeasure lam).real {I | Lost I j} = a j := fun j => by
    rw [ha]
    exact (hlost lam hl0 j).2
  have hann : ∀ j, 0 ≤ a j := fun j => hv j ▸ measureReal_nonneg
  -- the mean number of lost sites, in both directions
  have hsum : ∀ (N : ℕ) (f : Instrs → Instrs),
      MeasurePreserving f (instrMeasure lam) (instrMeasure lam) →
      Integrable (fun I => ∑ j ∈ Finset.range N,
          Set.indicator (f ⁻¹' {I | Lost I j}) (fun _ => (1 : ℝ)) I) (instrMeasure lam) ∧
        ∫ I, ∑ j ∈ Finset.range N, Set.indicator (f ⁻¹' {I | Lost I j}) (fun _ => (1 : ℝ)) I
          ∂instrMeasure lam = ∑ j ∈ Finset.range N, a j := by
    intro N f hf
    have hmf : ∀ j, MeasurableSet (f ⁻¹' {I | Lost I j}) := fun j => hf.measurable (hm j)
    have hint : ∀ j, Integrable (Set.indicator (f ⁻¹' {I | Lost I j}) (fun _ => (1 : ℝ)))
        (instrMeasure lam) := fun j => (integrable_const 1).indicator (hmf j)
    refine ⟨integrable_finsetSum _ fun j _ => hint j, ?_⟩
    rw [integral_finsetSum _ fun j _ => hint j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_indicator_const _ (hmf j), hf.measureReal_preimage (hm j).nullMeasurableSet, hv,
      smul_eq_mul, mul_one]
  have hbound : ∀ n : ℕ,
      (n : ℝ) - 2 - 2 * ∑ j ∈ Finset.range n, a j ≤ ∫ I, (Yn n I : ℝ) ∂instrMeasure lam ∧
        ∫ I, (Yn n I : ℝ) ∂instrMeasure lam ≤ n := by
    intro n
    obtain ⟨hi1, he1⟩ := hsum (n - 2) id (MeasurePreserving.id _)
    obtain ⟨hi2, he2⟩ := hsum (n - 2) (reflI n) (hrefl lam hl0 n)
    have hYm : Measurable fun I => (Yn n I : ℝ) := (measurable_from_nat).comp (hmeas n).2
    have hle : ∀ᵐ I ∂instrMeasure lam, (Yn n I : ℝ) ≤ n := by
      filter_upwards [hY lam hl0] with I hI
      exact_mod_cast (hI n).1
    have hYi : Integrable (fun I => (Yn n I : ℝ)) (instrMeasure lam) := by
      refine Integrable.of_bound hYm.aestronglyMeasurable (n : ℝ) ?_
      filter_upwards [hle] with I hI
      rwa [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    constructor
    · have hlow : ∀ᵐ I ∂instrMeasure lam,
          (n : ℝ) - 2
              - (∑ j ∈ Finset.range (n - 2),
                  Set.indicator (id ⁻¹' {I | Lost I j}) (fun _ => (1 : ℝ)) I)
              - (∑ j ∈ Finset.range (n - 2),
                  Set.indicator (reflI n ⁻¹' {I | Lost I j}) (fun _ => (1 : ℝ)) I)
            ≤ (Yn n I : ℝ) := by
        filter_upwards [hrich, hY lam hl0] with I hr hI
        obtain ⟨z, hz, hav, hn⟩ := hdes n I hr
        have h1 := (hI n).2 z hz hav
        have h2 : n ≤ Yn n I + 2 + ((Finset.range (n - 2)).filter (Lost I)).card
            + ((Finset.range (n - 2)).filter (Lost (reflI n I))).card := by omega
        have e1 : (((Finset.range (n - 2)).filter (Lost I)).card : ℝ)
            = ∑ j ∈ Finset.range (n - 2),
                Set.indicator (id ⁻¹' {I | Lost I j}) (fun _ => (1 : ℝ)) I :=
          card_eq_sum_indicator (n - 2) (fun j I => Lost I j) I
        have e2 : (((Finset.range (n - 2)).filter (Lost (reflI n I))).card : ℝ)
            = ∑ j ∈ Finset.range (n - 2),
                Set.indicator (reflI n ⁻¹' {I | Lost I j}) (fun _ => (1 : ℝ)) I :=
          card_eq_sum_indicator (n - 2) (fun j I => Lost (reflI n I) j) I
        have h3 : (n : ℝ) ≤ (Yn n I : ℝ) + 2 + ((Finset.range (n - 2)).filter (Lost I)).card
            + ((Finset.range (n - 2)).filter (Lost (reflI n I))).card := by exact_mod_cast h2
        rw [e1, e2] at h3
        linarith
      have hc : Integrable (fun _ : Instrs => (n : ℝ) - 2) (instrMeasure lam) := integrable_const _
      have h := integral_mono_ae ((hc.sub hi1).sub hi2) hYi hlow
      rw [integral_sub' (hc.sub hi1) hi2, integral_sub' hc hi1, he1, he2, integral_const,
        probReal_univ, one_smul] at h
      have hS : ∑ j ∈ Finset.range (n - 2), a j ≤ ∑ j ∈ Finset.range n, a j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le n 2))
          fun j _ _ => hann j
      linarith
    · have h := integral_mono_ae hYi (integrable_const (n : ℝ)) hle
      rwa [integral_const, probReal_univ, one_smul] at h
  have hlim : Tendsto (fun n : ℕ => 1 - 2 / (n : ℝ)
      - 2 * ((n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, a j)) atTop (𝓝 (1 - 0 - 2 * 0)) :=
    (tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat 2)).sub (ha0.cesaro.const_mul 2)
  rw [show (1 : ℝ) - 0 - 2 * 0 = 1 by ring] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [le_div_iff₀ hn']
    have e : (1 - 2 / (n : ℝ) - 2 * ((n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, a j)) * n
        = (n : ℝ) - 2 - 2 * ∑ j ∈ Finset.range n, a j := by
      field_simp
    rw [e]
    exact (hbound n).1
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_le_one hn']
    exact (hbound n).2

end ArwExtremal
