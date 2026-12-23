/-
The maximum of the walk with increments `1 - G` tends to infinity when `G` is geometric with
parameter at least one half: the central limit theorem and the zero-one law.
-/
import ExtremalInterval.Pieces

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal

namespace ArwExtremal

private lemma isProb_geoLaw {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (geoLaw p) := by
  constructor
  have h0 : 0 ≤ 1 - p := by linarith
  have h1 : 1 - p < 1 := by linarith
  have hs : Summable fun n : ℕ => p * (1 - p) ^ n :=
    (summable_geometric_of_lt_one h0 h1).mul_left p
  have e : ∑' n : ℕ, p * (1 - p) ^ n = 1 := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one h0 h1, sub_sub_cancel,
      mul_inv_cancel₀ hp.ne']
  simp only [geoLaw, Measure.sum_apply _ MeasurableSet.univ, Measure.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg hp.le (pow_nonneg h0 n)) hs, e,
    ENNReal.ofReal_one]

private lemma geoLaw_singleton (p : ℝ) (m : ℕ) :
    geoLaw p {m} = ENNReal.ofReal (p * (1 - p) ^ m) := by
  rw [geoLaw, Measure.sum_apply _ (measurableSet_singleton m), tsum_eq_single m]
  · simp
  · intro n hn
    simp [hn]

private lemma integrable_geoLaw {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (f : ℕ → ℝ)
    (hf : Summable fun n => p * (1 - p) ^ n * ‖f n‖) : Integrable f (geoLaw p) := by
  have h0 : 0 ≤ 1 - p := by linarith
  refine ⟨(measurable_of_countable f).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm, lintegral_countable']
  have e : ∀ n, ENNReal.ofReal ‖f n‖ * geoLaw p {n}
      = ENNReal.ofReal (p * (1 - p) ^ n * ‖f n‖) := by
    intro n
    rw [geoLaw_singleton, mul_comm, ← ENNReal.ofReal_mul (mul_nonneg hp.le (pow_nonneg h0 n))]
  rw [tsum_congr e, ← ENNReal.ofReal_tsum_of_nonneg
    (fun n => mul_nonneg (mul_nonneg hp.le (pow_nonneg h0 n)) (norm_nonneg _)) hf]
  exact ENNReal.ofReal_lt_top

private lemma summable_poly {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (k : ℕ) :
    Summable fun n : ℕ => (n : ℝ) ^ k * (1 - p) ^ n := by
  refine summable_pow_mul_geometric_of_norm_lt_one k ?_
  rw [Real.norm_of_nonneg (by linarith)]
  linarith

/-- The increment of the walk. -/
private def inc (n : ℕ) : ℝ := 1 - (n : ℝ)

private lemma memLp_inc {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) : MemLp inc 2 (geoLaw p) := by
  rw [memLp_two_iff_integrable_sq (measurable_of_countable inc).aestronglyMeasurable]
  refine integrable_geoLaw hp hp1 _ ?_
  have h0 : 0 ≤ 1 - p := by linarith
  have hs := (((summable_poly hp hp1 2).add ((summable_poly hp hp1 0).sub
    ((summable_poly hp hp1 1).mul_left 2))).mul_left p)
  refine hs.congr fun n => ?_
  rw [Real.norm_of_nonneg (sq_nonneg _), inc]
  ring

private lemma integral_inc {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    ∫ n, inc n ∂geoLaw p = 1 - (1 - p) / p := by
  have := isProb_geoLaw hp hp1
  have h0 : 0 ≤ 1 - p := by linarith
  have hr : ‖1 - p‖ < 1 := by
    rw [Real.norm_of_nonneg h0]
    linarith
  have hn : Integrable (fun n : ℕ => (n : ℝ)) (geoLaw p) := by
    refine integrable_geoLaw hp hp1 _ (((summable_poly hp hp1 1).mul_left p).congr fun n => ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg n)]
    ring
  have hm : ∫ n, (n : ℝ) ∂geoLaw p = (1 - p) / p := by
    rw [integral_countable hn]
    have e : ∀ n : ℕ, (geoLaw p).real {n} • (n : ℝ) = p * ((n : ℝ) * (1 - p) ^ n) := by
      intro n
      rw [measureReal_def, geoLaw_singleton,
        ENNReal.toReal_ofReal (mul_nonneg hp.le (pow_nonneg h0 n)), smul_eq_mul]
      ring
    rw [tsum_congr e, tsum_mul_left, tsum_coe_mul_geometric_of_norm_lt_one hr, sub_sub_cancel]
    field_simp
  unfold inc
  rw [integral_sub (integrable_const _) hn, hm]
  simp

private lemma variance_inc_pos {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    0 < Var[inc; geoLaw p] := by
  have := isProb_geoLaw hp hp1.le
  refine lt_of_le_of_ne (variance_nonneg _ _) fun h => ?_
  have hae := ae_eq_integral_of_variance_eq_zero (memLp_inc hp hp1.le) h.symm
  replace hae : ∀ᵐ m ∂geoLaw p, inc m = ∫ n, inc n ∂geoLaw p := hae
  rw [ae_iff_of_countable] at hae
  have hq : 0 < 1 - p := by linarith
  have key : ∀ m, inc m = ∫ n, inc n ∂geoLaw p := by
    intro m
    refine hae m ?_
    rw [geoLaw_singleton]
    exact (ENNReal.ofReal_pos.2 (mul_pos hp (pow_pos hq m))).ne'
  have h01 := (key 0).trans (key 1).symm
  simp [inc] at h01

/-- The central limit theorem gives a probability of passing `L` which does not depend on `L`. -/
private lemma eventually_ge {p : ℝ} (hp : 1 / 2 ≤ p) (hp1 : p < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ L : ℕ, ∀ᶠ k in atTop, c ≤ (geoSeq p).real {g | (L : ℤ) ≤ walk g k} := by
  have hp0 : 0 < p := by linarith
  have := isProb_geoLaw hp0 hp1.le
  have : IsProbabilityMeasure (geoSeq p) := by unfold geoSeq; infer_instance
  set X : ℕ → (ℕ → ℕ) → ℝ := fun i g => inc (g i) with hX
  have hinc : Measurable inc := measurable_of_countable _
  have hXm : ∀ i, Measurable (X i) := fun i => hinc.comp (measurable_pi_apply i)
  have hmap : ∀ i, (geoSeq p).map (fun g => g i) = geoLaw p := fun i =>
    Measure.infinitePi_map_eval (fun _ : ℕ => geoLaw p) i
  have hmp : MeasurePreserving (fun g : ℕ → ℕ => g 0) (geoSeq p) (geoLaw p) :=
    ⟨measurable_pi_apply 0, hmap 0⟩
  have hind : iIndepFun X (geoSeq p) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => geoLaw p) (X := fun _ => inc) fun _ => hinc
  have hid : ∀ i, IdentDistrib (X i) (X 0) (geoSeq p) (geoSeq p) := by
    intro i
    refine ⟨(hXm i).aemeasurable, (hXm 0).aemeasurable, ?_⟩
    have e : ∀ j, (geoSeq p).map (X j) = (geoLaw p).map inc := by
      intro j
      rw [← hmap j, Measure.map_map hinc (measurable_pi_apply j)]
      rfl
    rw [e i, e 0]
  have hL2 : MemLp (X 0) 2 (geoSeq p) := (memLp_inc hp0 hp1.le).comp_measurePreserving hmp
  have hmean : (geoSeq p)[X 0] = 1 - (1 - p) / p := by
    rw [← integral_inc hp0 hp1.le, ← hmap 0, integral_map (measurable_pi_apply 0).aemeasurable
      hinc.aestronglyMeasurable]
  have hm0 : 0 ≤ 1 - (1 - p) / p := by
    rw [sub_nonneg, div_le_one hp0]
    linarith
  have hvar : Var[X 0; geoSeq p] = Var[inc; geoLaw p] := by
    rw [← hmap 0, variance_map hinc.aemeasurable (measurable_pi_apply 0).aemeasurable]
    rfl
  set v : ℝ≥0 := Var[X 0; geoSeq p].toNNReal with hv
  have hv0 : v ≠ 0 := by
    rw [hv, hvar]
    exact (Real.toNNReal_pos.2 (variance_inc_pos hp0 hp1)).ne'
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub (P := geoSeq p) (X := X)
    (P' := gaussianReal 0 v) (Y := id) HasLaw.id hL2 hind hid
  have hgauss : 0 < gaussianReal 0 v (Set.Ioi 1) := by
    refine pos_iff_ne_zero.2 fun h => ?_
    have := gaussianReal_absolutelyContinuous' 0 hv0 h
    simp at this
  have hport := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hclt.tendsto
    (isOpen_Ioi (a := (1 : ℝ)))
  simp only [ProbabilityMeasure.coe_mk, Measure.map_id] at hport
  obtain ⟨c, hc0, hc⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hgauss
  refine ⟨c, by exact_mod_cast hc0, fun L => ?_⟩
  have hev := eventually_lt_of_lt_liminf (hc.trans_le hport)
  filter_upwards [hev, eventually_ge_atTop (L ^ 2 + 1)] with k hk hkL
  have hsub : (fun g => (√(k : ℝ))⁻¹ * (∑ i ∈ Finset.range k, X i g - k * (geoSeq p)[X 0]))
      ⁻¹' Set.Ioi 1 ⊆ {g | (L : ℤ) ≤ walk g k} := by
    intro g hg
    rw [Set.mem_preimage, Set.mem_Ioi, hmean] at hg
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hs : 0 < √(k : ℝ) := Real.sqrt_pos.2 hk0
    rw [lt_inv_mul_iff₀ hs, mul_one] at hg
    have hLs : (L : ℝ) ≤ √(k : ℝ) := by
      refine Real.le_sqrt_of_sq_le ?_
      exact_mod_cast (by omega : L ^ 2 ≤ k)
    have hsum : ∑ i ∈ Finset.range k, X i g = (walk g k : ℝ) := by
      simp only [hX, inc, walk]
      push_cast
      rfl
    have hkm : 0 ≤ (k : ℝ) * (1 - (1 - p) / p) := mul_nonneg hk0.le hm0
    have : (L : ℝ) ≤ (walk g k : ℝ) := by
      rw [hsum] at hg
      linarith
    exact_mod_cast this
  rw [Measure.map_apply_of_aemeasurable (hclt.forall_aemeasurable k) measurableSet_Ioi] at hk
  have h := hk.le.trans (measure_mono (μ := geoSeq p) hsub)
  have := ENNReal.toReal_mono (measure_ne_top _ _) h
  simpa [measureReal_def] using this

private lemma measurable_walk (k : ℕ) : Measurable fun g : ℕ → ℕ => walk g k :=
  Finset.measurable_sum _ fun i _ =>
    (measurable_of_countable fun n : ℕ => 1 - (n : ℤ)).comp (measurable_pi_apply i)

/-- The walk is not bounded above. This is a tail event. -/
private lemma ae_unbounded {p : ℝ} (hp : 1 / 2 ≤ p) (hp1 : p < 1) :
    ∀ᵐ g ∂geoSeq p, ∀ L : ℕ, ∃ k, (L : ℤ) ≤ walk g k := by
  have hp0 : 0 < p := by linarith
  have := isProb_geoLaw hp0 hp1.le
  have : IsProbabilityMeasure (geoSeq p) := by unfold geoSeq; infer_instance
  set E : ℕ → Set (ℕ → ℕ) := fun L => {g | ∃ k, (L : ℤ) ≤ walk g k} with hE
  have hEm : ∀ L, MeasurableSet (E L) := by
    intro L
    simp only [hE, Set.ofPred_exists]
    exact MeasurableSet.iUnion fun k => measurableSet_le measurable_const (measurable_walk k)
  have hanti : Antitone E := by
    rintro a b hab g ⟨k, hk⟩
    exact ⟨k, le_trans (by exact_mod_cast hab) hk⟩
  have hA : MeasurableSet (⋂ L, E L) := MeasurableSet.iInter hEm
  obtain ⟨c, hc0, hc⟩ := eventually_ge hp hp1
  have hpos : (geoSeq p) (⋂ L, E L) ≠ 0 := by
    have hlim := tendsto_measure_iInter_atTop (μ := geoSeq p)
      (fun L => (hEm L).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
    have hle : ENNReal.ofReal c ≤ (geoSeq p) (⋂ L, E L) := by
      refine ge_of_tendsto' hlim fun L => ?_
      obtain ⟨k, hk⟩ := (hc L).exists
      refine le_trans ?_ (measure_mono (show {g | (L : ℤ) ≤ walk g k} ⊆ E L from
        fun g hg => ⟨k, hg⟩))
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal hk
    exact ((ENNReal.ofReal_pos.2 hc0).trans_le hle).ne'
  -- the event does not depend on finitely many coordinates
  set s : ℕ → MeasurableSpace (ℕ → ℕ) := fun i => MeasurableSpace.comap (fun g => g i)
    inferInstance with hs
  have htail : MeasurableSet[limsup s atTop] (⋂ L, E L) := by
    rw [limsup_eq_iInf_iSup_of_nat, MeasurableSpace.measurableSet_iInf]
    intro n
    have e : (⋂ L, E L)
        = ⋂ L : ℕ, ⋃ k : ℕ, {g | (L : ℤ) ≤ ∑ i ∈ Finset.Ico n k, (1 - (g i : ℤ))} := by
      ext g
      simp only [hE, Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq]
      set M : ℕ := ∑ j ∈ Finset.range (n + 1), (walk g j).natAbs with hM
      have hbd : ∀ j ≤ n, (walk g j).natAbs ≤ M := fun j hj =>
        Finset.single_le_sum (f := fun j => (walk g j).natAbs) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.2 (by omega))
      have hIco : ∀ k, n ≤ k →
          ∑ i ∈ Finset.Ico n k, (1 - (g i : ℤ)) = walk g k - walk g n := fun k hk =>
        Finset.sum_Ico_eq_sub _ hk
      have hn := hbd n le_rfl
      constructor
      · intro h L
        obtain ⟨k, hk⟩ := h (L + 2 * M + 1)
        push_cast at hk
        have hnk : n ≤ k := by
          by_contra hlt
          have := hbd k (by omega)
          omega
        exact ⟨k, by rw [hIco k hnk]; omega⟩
      · intro h L
        obtain ⟨k, hk⟩ := h (L + M + 1)
        push_cast at hk
        have hnk : n ≤ k := by
          by_contra hlt
          rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty] at hk
          omega
        rw [hIco k hnk] at hk
        exact ⟨k, by omega⟩
    rw [e]
    have hcoord : ∀ i, n ≤ i → Measurable[⨆ j ≥ n, s j] fun g : ℕ → ℕ => g i := by
      intro i hi
      exact Measurable.of_comap_le (le_iSup₂ (f := fun j (_ : j ≥ n) => s j) i hi)
    refine MeasurableSet.iInter fun L => MeasurableSet.iUnion fun k => ?_
    refine measurableSet_le measurable_const (Finset.measurable_sum _ fun i hi => ?_)
    exact (measurable_of_countable fun m : ℕ => 1 - (m : ℤ)).comp
      (hcoord i (Finset.mem_Ico.1 hi).1)
  have hindep : iIndep s (geoSeq p) :=
    (iIndepFun_iff_iIndep _ _ _).1
      (iIndepFun_infinitePi (P := fun _ : ℕ => geoLaw p) (X := fun _ => id) fun _ => measurable_id)
  have h01 := measure_zero_or_one_of_measurableSet_limsup_atTop
    (fun i => (measurable_pi_apply i).comap_le) hindep htail
  have h1 : (geoSeq p) (⋂ L, E L) = 1 := h01.resolve_left hpos
  have hae := (prob_compl_eq_zero_iff hA).2 h1
  rw [← mem_ae_iff] at hae
  filter_upwards [hae] with g hg
  exact Set.mem_iInter.1 hg

theorem pUnbounded_holds : pUnbounded := by
  intro p hp hp1 L
  have hp0 : 0 < p := by linarith
  have := isProb_geoLaw hp0 hp1.le
  have : IsProbabilityMeasure (geoSeq p) := by unfold geoSeq; infer_instance
  set B : ℕ → Set (ℕ → ℕ) := fun k => {g | maxw g k < L} with hB
  have hBm : ∀ k, MeasurableSet (B k) := by
    intro k
    have e : B k = ⋂ j ∈ Finset.range (k + 1), {g | (walk g j).toNat < L} ∩ {_g | 0 < L} := by
      ext g
      simp only [hB, maxw, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff]
      constructor
      · intro h j hj
        have := Finset.le_sup (f := fun j => (walk g j).toNat) hj
        omega
      · intro h
        have h0 := (h 0 (Finset.mem_range.2 (by omega))).2
        exact (Finset.sup_lt_iff h0).2 fun j hj => (h j hj).1
    rw [e]
    refine Finset.measurableSet_biInter _ fun j _ => MeasurableSet.inter ?_ (MeasurableSet.const _)
    exact measurableSet_lt ((measurable_of_countable Int.toNat).comp (measurable_walk j))
      measurable_const
  have hanti : Antitone B := by
    intro a b hab g hg
    have hb : maxw g b < L := hg
    refine lt_of_le_of_lt ?_ hb
    exact Finset.sup_mono (Finset.range_mono (by omega))
  have h0 : (geoSeq p) (⋂ k, B k) = 0 := by
    refine measure_mono_null ?_ (ae_iff.1 (ae_unbounded hp hp1))
    intro g hg h
    obtain ⟨k, hk⟩ := h L
    have h1 : maxw g k < L := Set.mem_iInter.1 hg k
    have h2 := Finset.le_sup (f := fun j => (walk g j).toNat)
      (Finset.self_mem_range_succ k)
    unfold maxw at h1
    omega
  have hlim := tendsto_measure_iInter_atTop (μ := geoSeq p)
    (fun k => (hBm k).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  rw [h0] at hlim
  have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
  simpa [Function.comp_def, measureReal_def] using this

end ArwExtremal
