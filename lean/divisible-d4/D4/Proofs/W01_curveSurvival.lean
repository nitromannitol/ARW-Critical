-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
import D4.Pieces.Walk
import LatticeProb.Prob.BrownianPathLaws.BrownianLevyReflection
import LatticeProb.Prob.BrownianExitEstimates.BrownianExit

/-! W01 (l.553-554): the crude bound for the survival below a logarithmic curve. -/

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- A version with measurable values, continuous paths and `B 0 = 0` everywhere. -/
lemma W01_version (hB : IsBrownianReal B P) :
    ∃ C : ℝ≥0 → Ω → ℝ, (∀ t, Measurable (C t)) ∧ IsPreBrownianReal C P ∧
      (∀ ω, Continuous fun t => C t ω) ∧ (∀ ω, C 0 ω = 0) ∧ ∀ᵐ ω ∂P, ∀ t, B t ω = C t ω := by
  classical
  obtain ⟨C, hCm, hC, hBC⟩ := LatticeProb.exists_measurable_indistinguishable hB
  set N : Set Ω := toMeasurable P {ω | ¬ Continuous fun t => C t ω} with hN
  have hN0 : P N = 0 := by
    rw [hN, measure_toMeasurable]; exact ae_iff.1 hC.cont
  set D : ℝ≥0 → Ω → ℝ := fun t ω => if ω ∈ N then 0 else C t ω - C 0 ω with hD
  have hCD : ∀ᵐ ω ∂P, ∀ t, C t ω = D t ω := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0,
      hC.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω h1 h2 t
    simp only [hD]
    rw [ite_eq_right h1, h2, sub_zero]
  refine ⟨D, fun t => ?_, ?_, fun ω => ?_, fun ω => ?_, ?_⟩
  · exact Measurable.ite (measurableSet_toMeasurable _ _) measurable_const
      ((hCm t).sub (hCm 0))
  · exact hC.toIsPreBrownianReal.congr fun t => by
      filter_upwards [hCD] with ω h using h t
  · by_cases h : ω ∈ N
    · simp only [hD, ite_eq_left h]; exact continuous_const
    · simp only [hD, ite_eq_right h]
      have h' : Continuous fun t => C t ω := by
        by_contra h'
        exact h (subset_toMeasurable _ _ h')
      exact h'.sub continuous_const
  · simp only [hD, sub_self, ite_self]
  · filter_upwards [hBC, hCD] with ω h1 h2 t
    rw [h1 t, h2 t]

/-- A centred Gaussian variable is symmetric. -/
lemma W01_symm {X : Ω → ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) P) (c : ℝ) :
    P {ω | c < X ω} = P {ω | X ω < -c} := by
  have h1 : P {ω | c < X ω} = gaussianReal 0 v (Set.Ioi c) := by
    rw [← hX.map_eq, Measure.map_apply_of_aemeasurable hX.aemeasurable measurableSet_Ioi]
    rfl
  have h2 : P {ω | X ω < -c} = gaussianReal 0 v (Set.Iio (-c)) := by
    rw [← hX.map_eq, Measure.map_apply_of_aemeasurable hX.aemeasurable measurableSet_Iio]
    rfl
  have hneg : (gaussianReal 0 v).map (fun x => -x) = gaussianReal 0 v := by
    rw [gaussianReal_map_neg, neg_zero]
  rw [h1, h2]
  conv_rhs => rw [← hneg]
  rw [Measure.map_apply measurable_neg measurableSet_Iio]
  congr 1
  ext x
  simp

/-- The reflection principle on a grid, from below, up to the oscillation of one step. -/
lemma W01_grid [IsProbabilityMeasure P] (hB : IsPreBrownianReal B P)
    (hm : ∀ t, Measurable (B t)) (h0 : ∀ ω, B 0 ω = 0) (N : ℕ) (t : ℕ → ℝ≥0)
    (hmono : Monotone t) (ht0 : t 0 = 0) {a η : ℝ} (ha : 0 ≤ a) (hη : 0 ≤ η) :
    2 * P {ω | a + 2 * η < B (t N) ω} ≤ P {ω | ∃ k ≤ N, a < B (t k) ω}
      + 2 * P {ω | ∃ k < N, η < |B (t (k + 1)) ω - B (t k) ω|} := by
  classical
  set D : ℕ → Ω → ℝ := fun i ω => B (t (i + 1)) ω - B (t i) ω with hD
  have hDm : ∀ i, Measurable (D i) := fun i => (hm _).sub (hm _)
  have hind : iIndepFun D P := hB.hasIndepIncrements.nat hmono
  set m : ℕ → MeasurableSpace Ω := fun i => MeasurableSpace.comap (D i) inferInstance with hmdef
  have hle : ∀ i, m i ≤ (inferInstance : MeasurableSpace Ω) := fun i => (hDm i).comap_le
  have hiIndep : iIndep m P := hind
  have hIndepk : ∀ k : ℕ, Indep (⨆ i ∈ Set.Iio k, m i) (⨆ i ∈ Set.Ici k, m i) P := fun k =>
    indep_iSup_of_disjoint hle hiIndep (Set.Iio_disjoint_Ici le_rfl)
  have hmeas_sum : ∀ (I : Set ℕ) (s : Finset ℕ), (∀ i ∈ s, i ∈ I) →
      Measurable[⨆ i ∈ I, m i] (fun ω => ∑ i ∈ s, D i ω) := by
    intro I s hs
    refine Finset.measurable_sum s (fun i hi => ?_)
    exact Measurable.mono (measurable_iff_comap_le.2 le_rfl) (le_biSup m (hs i hi)) le_rfl
  set S : ℕ → Ω → ℝ := fun j ω => B (t j) ω with hS
  have hS0 : ∀ ω, S 0 ω = 0 := fun ω => by simp only [hS, ht0, h0]
  have hSsum : ∀ j, (fun ω => ∑ i ∈ Finset.range j, D i ω) = S j := by
    intro j
    funext ω
    have := Finset.sum_range_sub (fun i => B (t i) ω) j
    simp only [ht0, h0, sub_zero] at this
    exact this
  have hSmeas : ∀ k j, j ≤ k → Measurable[⨆ i ∈ Set.Iio k, m i] (S j) := by
    intro k j hjk
    rw [← hSsum j]
    exact hmeas_sum _ _ (fun i hi => lt_of_lt_of_le (Finset.mem_range.1 hi) hjk)
  set A : ℕ → Set Ω := fun k =>
    {ω | a < S k ω} ∩ ⋂ j ∈ Finset.range k, {ω | S j ω ≤ a} with hA
  set G : ℕ → Set Ω := fun k => {ω | η < B (t N) ω - B (t k) ω} with hG
  set H : ℕ → Set Ω := fun k => {ω | B (t N) ω - B (t k) ω < -η} with hH
  have hAmeas : ∀ k, MeasurableSet[⨆ i ∈ Set.Iio k, m i] (A k) := by
    intro k
    refine MeasurableSet.inter
      (measurableSet_lt measurable_const (hSmeas k k le_rfl)) ?_
    refine MeasurableSet.biInter (Finset.range k).countable_toSet (fun j hj => ?_)
    exact measurableSet_le
      (hSmeas k j (le_of_lt (Finset.mem_range.1 hj))) measurable_const
  have hDiff : ∀ k, k ≤ N →
      Measurable[⨆ i ∈ Set.Ici k, m i] (fun ω => B (t N) ω - B (t k) ω) := by
    intro k hk
    have heq : (fun ω => ∑ i ∈ Finset.Ico k N, D i ω) = fun ω => B (t N) ω - B (t k) ω := by
      funext ω
      exact LatticeProb.sum_Ico_sub_telescope (fun i => B (t i) ω) hk
    rw [← heq]
    exact hmeas_sum _ _ (fun i hi => (Finset.mem_Ico.1 hi).1)
  have hAm : ∀ k, MeasurableSet (A k) := fun k =>
    (iSup₂_le fun i (_ : i ∈ Set.Iio k) => hle i) _ (hAmeas k)
  have hHm : ∀ k, MeasurableSet (H k) := fun k =>
    measurableSet_lt ((hm _).sub (hm _)) measurable_const
  have hGm : ∀ k, MeasurableSet (G k) := fun k =>
    measurableSet_lt measurable_const ((hm _).sub (hm _))
  have hhalf : ∀ k ∈ Finset.range (N + 1), 2 * P (A k ∩ G k) ≤ P (A k) := by
    intro k hk
    have hkN : k ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hG' : MeasurableSet[⨆ i ∈ Set.Ici k, m i] (G k) :=
      measurableSet_lt measurable_const (hDiff k hkN)
    have hH' : MeasurableSet[⨆ i ∈ Set.Ici k, m i] (H k) :=
      measurableSet_lt (hDiff k hkN) measurable_const
    have e1 : P (A k ∩ G k) = P (A k) * P (G k) :=
      ((hIndepk k).indepSet_of_measurableSet (hAmeas k) hG').measure_inter_eq_mul
    have e2 : P (A k ∩ H k) = P (A k) * P (H k) :=
      ((hIndepk k).indepSet_of_measurableSet (hAmeas k) hH').measure_inter_eq_mul
    have e3 : P (G k) = P (H k) := W01_symm (hB.hasLaw_sub (t N) (t k)) η
    have e4 : P (A k ∩ H k) = P (A k ∩ G k) := by rw [e1, e2, e3]
    have hdis : Disjoint (A k ∩ G k) (A k ∩ H k) := by
      rw [Set.disjoint_left]
      rintro ω ⟨-, h1⟩ ⟨-, h2⟩
      simp only [hG, hH, Set.mem_ofPred_eq] at h1 h2
      linarith
    calc 2 * P (A k ∩ G k) = P (A k ∩ G k) + P (A k ∩ H k) := by rw [e4, two_mul]
      _ = P (A k ∩ G k ∪ A k ∩ H k) := (measure_union hdis ((hAm k).inter (hHm k))).symm
      _ ≤ P (A k) := measure_mono (Set.union_subset Set.inter_subset_left Set.inter_subset_left)
  have hdisj : ∀ j k : ℕ, j ≠ k → Disjoint (A j) (A k) := by
    intro j k hjk
    rw [Set.disjoint_left]
    rintro ω ⟨hωj, hωj'⟩ ⟨hωk, hωk'⟩
    simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hωj' hωk' hωj hωk
    rcases lt_or_gt_of_ne hjk with h | h
    · exact absurd hωj (not_lt.2 (hωk' j (Finset.mem_range.2 h)))
    · exact absurd hωk (not_lt.2 (hωj' k (Finset.mem_range.2 h)))
  have hdisjA : (↑(Finset.range (N + 1)) : Set ℕ).PairwiseDisjoint A := by
    intro j _ k _ hjk
    exact hdisj j k hjk
  have hsub : {ω | a + 2 * η < B (t N) ω} ⊆ (⋃ k ∈ Finset.range (N + 1), A k ∩ G k)
      ∪ {ω | ∃ k < N, η < |B (t (k + 1)) ω - B (t k) ω|} := by
    intro ω hω
    have hω' : a + 2 * η < S N ω := hω
    have hex : ∃ j, a < S j ω := ⟨N, by linarith⟩
    have hk0 : a < S (Nat.find hex) ω := Nat.find_spec hex
    have hk0le : Nat.find hex ≤ N := Nat.find_le (by linarith)
    have hmin : ∀ j < Nat.find hex, S j ω ≤ a := fun j hj => not_lt.1 (Nat.find_min hex hj)
    have hk00 : Nat.find hex ≠ 0 := by
      intro h
      rw [h, hS0] at hk0
      linarith
    by_cases hover : a + η < S (Nat.find hex) ω
    · refine Or.inr ⟨Nat.find hex - 1, by omega, ?_⟩
      have h1 := hmin (Nat.find hex - 1) (by omega)
      rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega]
      refine lt_of_lt_of_le ?_ (le_abs_self _)
      simp only [hS] at h1 hover ⊢
      linarith
    · refine Or.inl (Set.mem_biUnion (Finset.mem_range.2 (Nat.lt_succ_of_le hk0le)) ⟨⟨hk0, ?_⟩, ?_⟩)
      · simp only [Set.mem_iInter, Set.mem_ofPred_eq]
        intro j hj
        exact hmin j (Finset.mem_range.1 hj)
      · have h1 := not_lt.1 hover
        simp only [hG, Set.mem_ofPred_eq]
        simp only [hS] at h1 hω'
        linarith
  have hAE : (⋃ k ∈ Finset.range (N + 1), A k) ⊆ {ω | ∃ k ≤ N, a < B (t k) ω} := by
    refine Set.iUnion₂_subset fun k hk ω hω => ?_
    exact ⟨k, Nat.lt_succ_iff.1 (Finset.mem_range.1 hk), hω.1⟩
  calc 2 * P {ω | a + 2 * η < B (t N) ω}
      ≤ 2 * (∑ k ∈ Finset.range (N + 1), P (A k ∩ G k)
          + P {ω | ∃ k < N, η < |B (t (k + 1)) ω - B (t k) ω|}) := by
        refine mul_le_mul_right ?_ _
        refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
        exact add_le_add_left (measure_biUnion_finset_le _ _) _
    _ = ∑ k ∈ Finset.range (N + 1), 2 * P (A k ∩ G k)
          + 2 * P {ω | ∃ k < N, η < |B (t (k + 1)) ω - B (t k) ω|} := by
        rw [mul_add, Finset.mul_sum]
    _ ≤ ∑ k ∈ Finset.range (N + 1), P (A k)
          + 2 * P {ω | ∃ k < N, η < |B (t (k + 1)) ω - B (t k) ω|} :=
        add_le_add_left (Finset.sum_le_sum hhalf) _
    _ ≤ _ := by
        rw [← measure_biUnion_finset hdisjA (fun k _ => hAm k)]
        exact add_le_add_left (measure_mono hAE) _

/-- Survival below a constant level. -/
lemma W01_level [IsProbabilityMeasure P] (hB : IsPreBrownianReal B P)
    (hm : ∀ t, Measurable (B t)) (hc : ∀ ω, Continuous fun t => B t ω) (h0 : ∀ ω, B 0 ω = 0)
    {T : ℝ≥0} (hT : 0 < T) {a : ℝ} (ha : 0 < a) :
    P {ω | ∀ s ≤ T, B s ω ≤ a} ≤ ENNReal.ofReal (a / Real.sqrt T) := by
  set η : ℝ := a / 10 with hη
  have hη0 : 0 < η := by positivity
  set c : ℝ := a + 2 * η with hcdef
  have hc0 : 0 ≤ c := by positivity
  set t : ℕ → ℕ → ℝ≥0 := fun n k => min ((k : ℝ≥0) / 2 ^ n) T with ht
  set N : ℕ → ℕ := fun n => ⌈T * 2 ^ n⌉₊ with hN
  have hmono : ∀ n, Monotone (t n) := by
    intro n i j hij
    simp only [ht]
    refine min_le_min ?_ le_rfl
    exact div_le_div_of_nonneg_right (by exact_mod_cast hij) zero_le
  have ht0 : ∀ n, t n 0 = 0 := by
    intro n
    simp only [ht, Nat.cast_zero, zero_div]
    exact min_eq_left zero_le
  have htN : ∀ n, t n (N n) = T := by
    intro n
    simp only [ht]
    refine min_eq_right ?_
    rw [le_div_iff₀ (by positivity)]
    exact Nat.le_ceil _
  set Osc : ℕ → Set Ω := fun n =>
    {ω | ∃ k < N n, η < |B (t n (k + 1)) ω - B (t n k) ω|} with hOsc
  have hOm : ∀ n, MeasurableSet (Osc n) := by
    intro n
    have : Osc n = ⋃ k ∈ Finset.range (N n),
        {ω | η < |B (t n (k + 1)) ω - B (t n k) ω|} := by
      ext ω; simp [hOsc]
    rw [this]
    refine Finset.measurableSet_biUnion _ fun k _ => ?_
    exact measurableSet_lt measurable_const
      (continuous_abs.measurable.comp ((hm _).sub (hm _)))
  have hOsc0 : Tendsto (fun n => P (Osc n)) atTop (𝓝 0) := by
    have h := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := P) atTop
      (A := (∅ : Set Ω)) (As := Osc) MeasurableSet.empty hOm (Eventually.of_forall fun ω => ?_)
    · rwa [measure_empty] at h
    have huc := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).uniformContinuousOn_of_continuous
      (hc ω).continuousOn
    obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1 huc η hη0
    have hsmall : ∀ᶠ n : ℕ in atTop, ((1 : ℝ) / 2) ^ n < δ :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).eventually_lt_const hδ
    filter_upwards [hsmall] with n hn
    refine iff_of_false ?_ (Set.notMem_empty ω)
    rintro ⟨k, -, hk⟩
    have hmem : ∀ j, t n j ∈ Set.Icc (0 : ℝ≥0) T := fun j => ⟨zero_le, min_le_right _ _⟩
    have hdist : dist (t n (k + 1)) (t n k) < δ := by
      refine lt_of_le_of_lt ?_ hn
      rw [NNReal.dist_eq]
      have h1 : (t n k : ℝ) ≤ (t n (k + 1) : ℝ) := by exact_mod_cast hmono n (Nat.le_succ k)
      rw [abs_of_nonneg (by linarith)]
      have h2 : (t n (k + 1) : ℝ) = min (((k : ℝ) + 1) / 2 ^ n) (T : ℝ) := by
        simp only [ht]; push_cast; rfl
      have h3 : (t n k : ℝ) = min ((k : ℝ) / 2 ^ n) (T : ℝ) := by
        simp only [ht]; push_cast; rfl
      have h4 : ((k : ℝ) + 1) / 2 ^ n = (k : ℝ) / 2 ^ n + (1 / 2) ^ n := by
        rw [div_pow, one_pow, add_div]
      have h5 : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
      rw [h2, h3, h4]
      rcases le_total ((k : ℝ) / 2 ^ n) (T : ℝ) with h | h
      · rw [min_eq_left h]
        linarith [min_le_left ((k : ℝ) / 2 ^ n + (1 / 2) ^ n) (T : ℝ)]
      · rw [min_eq_right h]
        linarith [min_le_right ((k : ℝ) / 2 ^ n + (1 / 2) ^ n) (T : ℝ)]
    have := hδ' _ (hmem (k + 1)) _ (hmem k) hdist
    rw [Real.dist_eq] at this
    linarith
  have hlaw : HasLaw (B T) (gaussianReal 0 T) P := hB.hasLaw_eval T
  have hmeasP : ∀ s : Set ℝ, MeasurableSet s → P (B T ⁻¹' s) = gaussianReal 0 T s := by
    intro s hs
    rw [← hlaw.map_eq, Measure.map_apply_of_aemeasurable hlaw.aemeasurable hs]
  have hsum : gaussianReal 0 T (Set.Icc (-c) c) + 2 * gaussianReal 0 T (Set.Ioi c) = 1 := by
    have h1 : gaussianReal 0 T (Set.Ioi c) = gaussianReal 0 T (Set.Iio (-c)) := by
      have := W01_symm (P := gaussianReal 0 T) (X := id) (v := T) HasLaw.id c
      exact this
    have h2 : (Set.Icc (-c) c)ᶜ = Set.Iio (-c) ∪ Set.Ioi c := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, Set.mem_union, Set.mem_Iio,
        Set.mem_Ioi]
    have h3 : Disjoint (Set.Iio (-c)) (Set.Ioi c) := by
      rw [Set.disjoint_left]
      intro x hx hx'
      simp only [Set.mem_Iio, Set.mem_Ioi] at hx hx'
      linarith
    have h4 := measure_add_measure_compl (μ := gaussianReal 0 T)
      (measurableSet_Icc (a := -c) (b := c))
    rw [h2, measure_union h3 measurableSet_Ioi, ← h1, ← two_mul, measure_univ] at h4
    exact h4
  have hbound : ∀ n, P {ω | ∀ s ≤ T, B s ω ≤ a}
      ≤ gaussianReal 0 T (Set.Icc (-c) c) + 2 * P (Osc n) := by
    intro n
    set E : Set Ω := {ω | ∃ k ≤ N n, a < B (t n k) ω} with hE
    have hEm : MeasurableSet E := by
      have : E = ⋃ k ∈ Finset.range (N n + 1), {ω | a < B (t n k) ω} := by
        ext ω; simp [hE]
      rw [this]
      exact Finset.measurableSet_biUnion _ fun k _ => measurableSet_lt measurable_const (hm _)
    have hg := W01_grid hB hm h0 (N n) (t n) (hmono n) (ht0 n) ha.le hη0.le
    rw [htN n] at hg
    have hBT : P {ω | a + 2 * η < B T ω} = gaussianReal 0 T (Set.Ioi c) :=
      hmeasP _ measurableSet_Ioi
    rw [hBT] at hg
    have hsurv : P {ω | ∀ s ≤ T, B s ω ≤ a} + P E ≤ 1 := by
      have hsub : {ω | ∀ s ≤ T, B s ω ≤ a} ⊆ Eᶜ := by
        rintro ω hω ⟨k, -, hk⟩
        exact absurd (hω _ (min_le_right _ _)) (not_le.2 hk)
      refine (add_le_add_left (measure_mono hsub) _).trans_eq ?_
      rw [add_comm, measure_add_measure_compl hEm, measure_univ]
    have h1 : P {ω | ∀ s ≤ T, B s ω ≤ a} + P E
        ≤ (gaussianReal 0 T (Set.Icc (-c) c) + 2 * P (Osc n)) + P E := by
      refine hsurv.trans ?_
      rw [← hsum, add_right_comm]
      rw [add_assoc]
      refine add_le_add_right ?_ _
      exact hg
    exact (ENNReal.add_le_add_iff_right (measure_ne_top P E)).1 h1
  have hlim : Tendsto (fun n => gaussianReal 0 T (Set.Icc (-c) c) + 2 * P (Osc n)) atTop
      (𝓝 (gaussianReal 0 T (Set.Icc (-c) c) + 2 * 0)) :=
    tendsto_const_nhds.add (ENNReal.Tendsto.const_mul hOsc0 (Or.inr ENNReal.ofNat_ne_top))
  rw [mul_zero, add_zero] at hlim
  refine (ge_of_tendsto' hlim hbound).trans ?_
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT
  have hsT : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.2 hTR
  have hsq : 0 < Real.sqrt (2 * Real.pi * (T : ℝ)) := by
    have := Real.pi_pos
    exact Real.sqrt_pos.2 (by positivity)
  have hdens : ∀ x, gaussianPDF 0 T x
      ≤ ENNReal.ofReal (Real.sqrt (2 * Real.pi * (T : ℝ)))⁻¹ := by
    intro x
    rw [gaussianPDF]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [gaussianPDFReal_def]
    refine mul_le_of_le_one_right (inv_nonneg.2 hsq.le) (Real.exp_le_one_iff.2 ?_)
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity)
  rw [gaussianReal_apply 0 hT.ne']
  refine (lintegral_mono hdens).trans ?_
  rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (inv_nonneg.2 hsq.le)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h24 : 12 / 5 * Real.sqrt (T : ℝ) ≤ Real.sqrt (2 * Real.pi * (T : ℝ)) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt hTR.le]
    refine mul_le_mul_of_nonneg_right ?_ hTR.le
    linarith [Real.pi_gt_three]
  rw [inv_mul_eq_div, div_le_div_iff₀ hsq hsT]
  have e1 : (c - -c) * Real.sqrt (T : ℝ) = a * (12 / 5 * Real.sqrt (T : ℝ)) := by
    rw [hcdef, hη]; ring
  rw [e1]
  exact mul_le_mul_of_nonneg_left h24 ha.le

/-- The crude bound, for a version with everywhere continuous paths. -/
lemma W01_crude [IsProbabilityMeasure P] (hB : IsPreBrownianReal B P)
    (hm : ∀ t, Measurable (B t)) (hc : ∀ ω, Continuous fun t => B t ω) (h0 : ∀ ω, B 0 ω = 0)
    (d : ℝ) (t : ℝ≥0) (hd : 0 ≤ d) :
    P {ω | ∀ s ≤ t, B s ω ≤ d + 4 * Real.log (1 + s)} ≤
      ENNReal.ofReal (8 * (d + 1 + Real.log (1 + t)) * (1 + (t : ℝ)) ^ (-(1 : ℝ) / 2)) := by
  have htR : (0 : ℝ) ≤ t := t.coe_nonneg
  set L : ℝ := Real.log (1 + t) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  have hs1 : 0 < Real.sqrt (1 + (t : ℝ)) := Real.sqrt_pos.2 (by linarith)
  have hpow : (1 + (t : ℝ)) ^ (-(1 : ℝ) / 2) = (Real.sqrt (1 + (t : ℝ)))⁻¹ := by
    rw [neg_div, Real.rpow_neg (by linarith), ← Real.sqrt_eq_rpow]
  rw [hpow]
  rcases lt_or_ge (t : ℝ) 1 with h1 | h1
  · refine prob_le_one.trans (ENNReal.one_le_ofReal.2 ?_)
    rw [← div_eq_mul_inv, le_div_iff₀ hs1, one_mul]
    have h2 : Real.sqrt (1 + (t : ℝ)) ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; linarith
    linarith
  have ht0 : 0 < t := by exact_mod_cast lt_of_lt_of_le one_pos h1
  have hLpos : 0 < L := Real.log_pos (by linarith)
  have ha : 0 < d + 4 * L := by linarith
  have hsub : {ω | ∀ s ≤ t, B s ω ≤ d + 4 * Real.log (1 + s)}
      ⊆ {ω | ∀ s ≤ t, B s ω ≤ d + 4 * L} := by
    intro ω hω s hs
    refine (hω s hs).trans ?_
    have h2 : Real.log (1 + (s : ℝ)) ≤ L := by
      refine Real.log_le_log (by positivity) ?_
      have : (s : ℝ) ≤ t := by exact_mod_cast hs
      linarith
    linarith
  refine (measure_mono hsub).trans ((W01_level hB hm hc h0 ht0 ha).trans
    (ENNReal.ofReal_le_ofReal ?_))
  have hsT : 0 < Real.sqrt (t : ℝ) := Real.sqrt_pos.2 (by linarith)
  have h3 : Real.sqrt (1 + (t : ℝ)) ≤ 2 * Real.sqrt t := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt htR]
    linarith
  rw [← div_eq_mul_inv, div_le_div_iff₀ hsT hs1]
  have h4 := mul_le_mul_of_nonneg_left h3 ha.le
  have h5 : (d + 4 * L) * 2 ≤ 8 * (d + 1 + L) := by linarith
  have h6 := mul_le_mul_of_nonneg_right h5 hsT.le
  linarith [show (d + 4 * L) * (2 * Real.sqrt t) = (d + 4 * L) * 2 * Real.sqrt t by ring]

theorem W01_curveSurvival_holds : W01_curveSurvival := by
  intro Ω _ P _ B hB
  refine ⟨8, fun d t hd => ?_⟩
  obtain ⟨C, hCm, hC, hCc, hC0, hBC⟩ := W01_version hB
  have e : {ω | ∀ s ≤ t, B s ω ≤ d + 4 * Real.log (1 + s)}
      =ᵐ[P] {ω | ∀ s ≤ t, C s ω ≤ d + 4 * Real.log (1 + s)} := by
    refine eventuallyEqSet_iff.2 ?_
    filter_upwards [hBC] with ω h
    simp only [h]
  rw [measure_congr e]
  exact W01_crude hC hCm hCc hC0 d t hd

end D4
