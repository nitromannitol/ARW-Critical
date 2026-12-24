/-
General lemmas for `E09_represent`: a subsequence with almost sure convergence, the
Skorokhod coupling, countably many tests which determine positive functionals,
convergence of laws and measurability.
-/
import D4.Pieces.Evolution
import LatticeProb.Prob.WeakConvergenceAndTightness.SkorokhodRepresentation

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap CompactlySupported

namespace D4

/-- Countably many sequences which tend to `0` in `L¹` tend to `0` almost surely
along one subsequence. -/
lemma E09_represent_ae_subseq {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : ℕ → ℕ → Ω → ℝ) (hint : ∀ m k, Integrable (Y m k) P)
    (h : ∀ m, Tendsto (fun k => ∫ ω, |Y m k ω| ∂P) atTop (𝓝 0)) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∀ᵐ ω ∂P, ∀ m, Tendsto (fun k => Y m (τ k) ω) atTop (𝓝 0) := by
  have hstep : ∀ k : ℕ, ∀ᶠ n in atTop, ∀ m ∈ Finset.range (k + 1),
      ∫ ω, |Y m n ω| ∂P < (1 / 4 : ℝ) ^ k := by
    intro k
    rw [eventually_all_finset]
    exact fun m _ => (h m).eventually (gt_mem_nhds (by positivity))
  obtain ⟨τ, hτ, hτk⟩ := extraction_forall_of_eventually' (P := fun k n =>
    ∀ m ∈ Finset.range (k + 1), ∫ ω, |Y m n ω| ∂P < (1 / 4 : ℝ) ^ k)
    (fun k => eventually_atTop.1 (hstep k))
  refine ⟨τ, hτ, ?_⟩
  rw [ae_all_iff]
  intro m
  -- the sum of `2^k |Y|` has a finite integral
  have hsum : ∫⁻ ω, ∑' k, ENNReal.ofReal (2 ^ k * |Y m (τ (k + m)) ω|) ∂P ≠ ∞ := by
    have hmk : ∀ k, AEMeasurable (fun ω => ENNReal.ofReal (2 ^ k * |Y m (τ (k + m)) ω|)) P :=
      fun k => (((hint m _).abs.const_mul _).aestronglyMeasurable.aemeasurable).ennreal_ofReal
    rw [lintegral_tsum hmk]
    have hle : ∀ k, ∫⁻ ω, ENNReal.ofReal (2 ^ k * |Y m (τ (k + m)) ω|) ∂P
        ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
      intro k
      rw [← ofReal_integral_eq_lintegral_ofReal ((hint m _).abs.const_mul _)
        (Eventually.of_forall fun ω => by positivity), integral_const_mul]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 := hτk (k + m) m (Finset.mem_range.2 (by omega))
      have h2 : (1 / 4 : ℝ) ^ (k + m) ≤ (1 / 4) ^ k :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      refine (mul_le_mul_of_nonneg_left (h1.le.trans h2) (by positivity)).trans_eq ?_
      rw [← mul_pow]
      norm_num
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hle)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) summable_geometric_two]
    exact ENNReal.ofReal_ne_top
  have hae := ae_lt_top' (AEMeasurable.tsum fun k =>
    (((hint m _).abs.const_mul _).aestronglyMeasurable.aemeasurable).ennreal_ofReal) hsum
  filter_upwards [hae] with ω hω
  have h0 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
  have h1 : Tendsto (fun k => 2 ^ k * |Y m (τ (k + m)) ω|) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h0
    refine this.congr fun k => ?_
    simp [Function.comp]
  have h2 : Tendsto (fun k => Y m (τ (k + m)) ω) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k => ?_) h1
    rw [Real.norm_eq_abs]
    exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ one_le_two)
  exact (tendsto_add_atTop_iff_nat m).1 h2

/-- A map into a space of continuous functions is measurable if its values are. -/
lemma E09_represent_measurable_C {Ω Y : Type*} [MeasurableSpace Ω] [TopologicalSpace Y]
    [LocallyCompactSpace Y] [SecondCountableTopology Y] [Nonempty Y] [MeasurableSpace C(Y, ℝ)]
    [BorelSpace C(Y, ℝ)] [PolishSpace C(Y, ℝ)] (g : Ω → C(Y, ℝ))
    (hg : ∀ y, Measurable fun ω => g ω y) : Measurable g := by
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq Y
  set e : C(Y, ℝ) → ℕ → ℝ := fun f n => f (d n) with he
  have hec : Continuous e := continuous_pi fun n => ContinuousEvalConst.continuous_eval_const (d n)
  have hinj : Function.Injective e := fun f f' h =>
    DFunLike.coe_injective (hd.equalizer f.continuous f'.continuous h)
  exact ((hec.measurableEmbedding hinj).measurable_comp_iff).1
    (measurable_pi_iff.2 fun n => hg (d n))

/-- **Tightness and representation.**  `U k` converges almost surely in a Polish space
and `Z k` is bounded in `L¹`; along a subsequence the pairs have copies which converge
almost surely. -/
lemma E09_represent_skorokhod {A : Type} [TopologicalSpace A] [PolishSpace A]
    [MeasurableSpace A] [BorelSpace A] {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (U : ℕ → Ω → A) (V : Ω → A) (hU : ∀ k, Measurable (U k))
    (hV : Measurable V) (hae : ∀ᵐ ω ∂P, Tendsto (fun k => U k ω) atTop (𝓝 (V ω)))
    (Z : ℕ → Ω → ℕ → ℝ) (hZ : ∀ k, Measurable (Z k)) (C : ℕ → ℝ)
    (hint : ∀ k m, Integrable (fun ω => Z k ω m) P) (hb : ∀ k m, ∫ ω, |Z k ω m| ∂P ≤ C m) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω')
      (_ : IsProbabilityMeasure P') (Y : ℕ → Ω' → A × (ℕ → ℝ)) (Y₀ : Ω' → A × (ℕ → ℝ)),
      (∀ k, Measurable (Y k)) ∧ Measurable Y₀ ∧
      (∀ k, IdentDistrib (fun ω => (U (σ k) ω, Z (σ k) ω)) (Y k) P P') ∧
      IdentDistrib V (fun ω => (Y₀ ω).1) P P' ∧
      ∀ᵐ ω ∂P', Tendsto (fun k => Y k ω) atTop (𝓝 (Y₀ ω)) := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable A
  let := TopologicalSpace.upgradeIsCompletelyMetrizable (A × (ℕ → ℝ))
  have hW : ∀ k, Measurable fun ω => (U k ω, Z k ω) := fun k => (hU k).prodMk (hZ k)
  set μ : ℕ → ProbabilityMeasure (A × (ℕ → ℝ)) := fun k =>
    ⟨P.map (fun ω => (U k ω, Z k ω)), inferInstance⟩ with hμ
  -- the laws of `U k` converge, so they are tight
  have hdist : TendstoInDistribution U atTop V (fun _ => P) P :=
    tendstoInDistribution_of_ae_tendsto (fun k => (hU k).aemeasurable) hV.aemeasurable hae
  set ν : ℕ → ProbabilityMeasure A := fun k =>
    ⟨P.map (U k), inferInstance⟩ with hν
  have hνc : IsCompact (closure (Set.range ν)) := by
    have h := hdist.tendsto.isCompact_insert_range
    exact h.of_isClosed_subset isClosed_closure
      (closure_minimal (Set.subset_insert _ _) h.isClosed)
  have hνt := isTightMeasureSet_of_isCompact_closure hνc
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hνt
  have htight : IsTightMeasureSet
      {((m : ProbabilityMeasure (A × (ℕ → ℝ))) : Measure (A × (ℕ → ℝ))) | m ∈ Set.range μ} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    rcases eq_or_ne ε ∞ with rfl | hεtop
    · exact ⟨∅, isCompact_empty, fun _ _ => le_top⟩
    obtain ⟨K1, hK1, h1⟩ := hνt (ε / 2) (ENNReal.half_pos hε.ne')
    set e : ℝ := ε.toReal with he
    have he0 : 0 < e := ENNReal.toReal_pos hε.ne' hεtop
    have hC0 : ∀ m, 0 ≤ C m := fun m => (integral_nonneg fun ω => abs_nonneg _).trans (hb 0 m)
    set M : ℕ → ℝ := fun m => (C m + 1) * 4 * 2 ^ m / e with hM
    have hM0 : ∀ m, 0 < M m := fun m => by
      have := hC0 m
      exact div_pos (by positivity) he0
    set K2 : Set (ℕ → ℝ) := Set.pi Set.univ fun m => Set.Icc (-(M m)) (M m) with hK2
    have hK2c : IsCompact K2 := isCompact_univ_pi fun _ => isCompact_Icc
    refine ⟨K1 ×ˢ K2, hK1.prod hK2c, ?_⟩
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    have h2 : P {ω | Z k ω ∉ K2} ≤ ε / 2 := by
      have hsub : {ω | Z k ω ∉ K2} ⊆ ⋃ m, {ω | M m ≤ |Z k ω m|} := by
        intro ω hω
        by_contra hcon
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hcon
        exact hω fun m _ => abs_le.1 (hcon m).le
      have hm : ∀ m, P {ω | M m ≤ |Z k ω m|} ≤ ENNReal.ofReal (e / 4 * (1 / 2) ^ m) := by
        intro m
        have h3 := mul_meas_ge_le_integral_of_nonneg (μ := P) (f := fun ω => |Z k ω m|)
          (Eventually.of_forall fun ω => abs_nonneg _) (hint k m).abs (M m)
        have h4 : (P {ω | M m ≤ |Z k ω m|}).toReal ≤ e / 4 * (1 / 2) ^ m := by
          have h5 : M m * (P {ω | M m ≤ |Z k ω m|}).toReal ≤ C m + 1 :=
            h3.trans ((hb k m).trans (by linarith))
          have h6 : M m * (e / 4 * (1 / 2) ^ m) = C m + 1 := by
            rw [hM]
            simp only [div_pow, one_pow]
            field_simp
          exact le_of_mul_le_mul_left (h5.trans_eq h6.symm) (hM0 m)
        rw [← ENNReal.ofReal_toReal (measure_ne_top P {ω | M m ≤ |Z k ω m|})]
        exact ENNReal.ofReal_le_ofReal h4
      refine (measure_mono hsub).trans ((measure_iUnion_le _).trans
        ((ENNReal.tsum_le_tsum hm).trans ?_))
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity)
        (summable_geometric_two.mul_left _), tsum_mul_left, tsum_geometric_two]
      have : e / 4 * 2 = e / 2 := by ring
      rw [this, ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_toReal hεtop,
        ENNReal.ofReal_ofNat]
    have h1' : P {ω | U k ω ∉ K1} ≤ ε / 2 := by
      have h := h1 (ν k : Measure A) ⟨ν k, ⟨k, rfl⟩, rfl⟩
      rwa [hν, ProbabilityMeasure.coe_mk, Measure.map_apply (hU k) hK1.measurableSet.compl] at h
    rw [hμ, ProbabilityMeasure.coe_mk,
      Measure.map_apply (hW k) (hK1.prod hK2c).measurableSet.compl]
    have hsub : (fun ω => (U k ω, Z k ω)) ⁻¹' (K1 ×ˢ K2)ᶜ
        ⊆ {ω | U k ω ∉ K1} ∪ {ω | Z k ω ∉ K2} := by
      intro ω hω
      by_contra hcon
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hcon
      exact hω ⟨hcon.1, hcon.2⟩
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans
      ((add_le_add h1' h2).trans_eq (ENNReal.add_halves ε)))
  -- Prokhorov and Skorokhod
  obtain ⟨m, -, σ, hσ, hm⟩ := (isCompact_closure_of_isTightMeasureSet htight).tendsto_subseq
    (x := μ) fun k => subset_closure ⟨k, rfl⟩
  obtain ⟨Ω', mΩ', P', hP', Y, Y₀, hY, hY₀, hYlaw, hY₀law, hYae⟩ :=
    LatticeProb.Skorokhod.exists_skorokhod_representation hm
  have hlaw : ∀ k, IdentDistrib (fun ω => (U (σ k) ω, Z (σ k) ω)) (Y k) P P' := fun k =>
    ⟨(hW _).aemeasurable, (hY k).aemeasurable, (hYlaw k).symm⟩
  refine ⟨σ, hσ, Ω', mΩ', P', hP', Y, Y₀, hY, hY₀, hlaw, ?_, hYae⟩
  have h1 : TendstoInDistribution (fun k ω => (Y k ω).1) atTop (fun ω => (Y₀ ω).1)
      (fun _ => P') P' :=
    tendstoInDistribution_of_ae_tendsto (fun k => (hY k).fst.aemeasurable) hY₀.fst.aemeasurable
      (hYae.mono fun ω h => (continuous_fst.tendsto _).comp h)
  have h2 : TendstoInDistribution (fun k ω => (Y k ω).1) atTop V (fun _ => P') P :=
    { forall_aemeasurable := fun k => (hY k).fst.aemeasurable
      aemeasurable_limit := hV.aemeasurable
      tendsto := by
        refine (hdist.tendsto.comp hσ.tendsto_atTop).congr fun k => Subtype.ext ?_
        exact ((hlaw k).comp measurable_fst).map_eq }
  refine ⟨hV.aemeasurable, hY₀.fst.aemeasurable, ?_⟩
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique h2.tendsto h1.tendsto)

/-- There are countably many tests which decide the vague convergence of positive
functionals. -/
lemma E09_represent_dense {Y : Type*} [MetricSpace Y] [ProperSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [Nonempty Y] :
    ∃ E : ℕ → C_c(Y, ℝ), ∀ Λ : ℕ → C_c(Y, ℝ) →ₗ[ℝ] ℝ,
      (∀ k (f : C_c(Y, ℝ)), (∀ y, 0 ≤ f y) → 0 ≤ Λ k f) →
      (∀ m, ∃ l, Tendsto (fun k => Λ k (E m)) atTop (𝓝 l)) →
      ∀ f : C_c(Y, ℝ), ∃ l, Tendsto (fun k => Λ k f) atTop (𝓝 l) := by
  obtain ⟨x0⟩ := ‹Nonempty Y›
  have hcut : ∀ n : ℕ, ∃ η : C_c(Y, ℝ), (∀ x, 0 ≤ η x) ∧
      ∀ x ∈ Metric.closedBall x0 (n : ℝ), η x = 1 := by
    intro n
    obtain ⟨η, h1, -, hs, h01⟩ := exists_continuous_one_zero_of_isCompact
      (isCompact_closedBall x0 (n : ℝ)) isClosed_empty (Set.disjoint_empty _)
    exact ⟨⟨η, hs⟩, fun x => (h01 x).1, fun x hx => h1 hx⟩
  choose η hη0 hη1 using hcut
  have hdense : ∀ n : ℕ, ∃ D : Set C_c(Y, ℝ), D.Countable ∧
      (∀ d ∈ D, ∀ x ∉ Metric.closedBall x0 (n : ℝ), d x = 0) ∧
      ∀ f : C_c(Y, ℝ), (∀ x ∉ Metric.closedBall x0 (n : ℝ), f x = 0) → ∀ ε > (0 : ℝ),
        ∃ d ∈ D, ∀ x, |f x - d x| ≤ ε := by
    intro n
    set Q : Set Y := Metric.closedBall x0 (n : ℝ)
    have : CompactSpace Q := isCompact_iff_compactSpace.1 (isCompact_closedBall x0 (n : ℝ))
    set V : Set C_c(Y, ℝ) := {f | ∀ x ∉ Q, f x = 0}
    set res : V → C(Q, ℝ) := fun f => (f.1 : C(Y, ℝ)).restrict Q with hres
    obtain ⟨c, hc, hcd⟩ := TopologicalSpace.exists_countable_dense (Set.range res)
    choose pre hpre using fun y : Set.range res => y.2
    refine ⟨(fun y => (pre y).1) '' c, hc.image _, ?_, ?_⟩
    · rintro d ⟨y, -, rfl⟩ x hx
      exact (pre y).2 x hx
    · intro f hf ε hε
      obtain ⟨y, hy, hyc⟩ := Metric.dense_iff.1 hcd ⟨res ⟨f, hf⟩, Set.mem_range_self _⟩ ε hε
      refine ⟨(pre y).1, ⟨y, hyc, rfl⟩, fun x => ?_⟩
      by_cases hx : x ∈ Q
      · have h1 : dist (res (pre y)) (res ⟨f, hf⟩) < ε := by
          rw [hpre y]
          exact Metric.mem_ball.1 hy
        have h2 := (ContinuousMap.dist_apply_le_dist (f := res (pre y))
          (g := res ⟨f, hf⟩) ⟨x, hx⟩).trans h1.le
        rw [dist_comm, Real.dist_eq] at h2
        exact h2
      · rw [hf x hx, (pre y).2 x hx, sub_zero, abs_zero]
        exact hε.le
  choose D hDc hDs hDd using hdense
  set E : Set C_c(Y, ℝ) := (⋃ n, D n) ∪ Set.range η with hE
  have hEc : E.Countable := (Set.countable_iUnion hDc).union (Set.countable_range η)
  have hEn : E.Nonempty := ⟨η 0, Or.inr ⟨0, rfl⟩⟩
  obtain ⟨en, hen⟩ := hEc.exists_eq_range hEn
  refine ⟨en, fun Λ hpos hE' f => cauchySeq_tendsto_of_complete ?_⟩
  have hconv : ∀ d ∈ E, ∃ l, Tendsto (fun k => Λ k d) atTop (𝓝 l) := by
    intro d hd
    rw [hen] at hd
    obtain ⟨m, rfl⟩ := hd
    exact hE' m
  obtain ⟨R, hR⟩ := f.hasCompactSupport.isCompact.isBounded.subset_closedBall x0
  obtain ⟨n, hn⟩ := exists_nat_ge R
  have hf : ∀ x ∉ Metric.closedBall x0 (n : ℝ), f x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (Metric.closedBall_subset_closedBall hn (hR h))
  obtain ⟨lη, hlη⟩ := hconv (η n) (Or.inr ⟨n, rfl⟩)
  obtain ⟨Cn, hCn⟩ := hlη.bddAbove_range
  have hCn' : ∀ k, Λ k (η n) ≤ Cn := fun k => hCn ⟨k, rfl⟩
  have hclose : ∀ (k : ℕ) (g h : C_c(Y, ℝ)) (ε : ℝ), 0 ≤ ε →
      (∀ x, |g x - h x| ≤ ε * η n x) → |Λ k g - Λ k h| ≤ ε * Cn := by
    intro k g h ε hε hgh
    have h1 := hpos k (ε • η n - (g - h)) (fun x => by
      have := (abs_le.1 (hgh x)).2
      simpa using this)
    have h2 := hpos k (ε • η n + (g - h)) (fun x => by
      have := (abs_le.1 (hgh x)).1
      simp only [CompactlySupportedContinuousMap.coe_add, Pi.add_apply,
        CompactlySupportedContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul,
        CompactlySupportedContinuousMap.coe_sub, Pi.sub_apply]
      linarith)
    simp only [map_sub, map_add, map_smul, smul_eq_mul] at h1 h2
    have h3 : ε * Λ k (η n) ≤ ε * Cn := mul_le_mul_of_nonneg_left (hCn' k) hε
    rw [abs_le]
    constructor <;> linarith
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hC0 : 0 ≤ Cn := (hpos 0 _ (hη0 n)).trans (hCn' 0)
  have hε' : 0 < ε / (4 * (Cn + 1)) := div_pos hε (by positivity)
  obtain ⟨d, hd, hfd⟩ := hDd n f hf _ hε'
  have hfd' : ∀ k, |Λ k f - Λ k d| ≤ ε / 4 := by
    intro k
    refine (hclose k f d _ hε'.le fun x => ?_).trans ?_
    · by_cases hx : x ∈ Metric.closedBall x0 (n : ℝ)
      · rw [hη1 n x hx, mul_one]
        exact hfd x
      · rw [hf x hx, hDs n d hd x hx, sub_zero, abs_zero]
        exact mul_nonneg hε'.le (hη0 n x)
    · rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
  obtain ⟨ld, hld⟩ := hconv d (Or.inl (Set.mem_iUnion.2 ⟨n, hd⟩))
  obtain ⟨N0, hN0⟩ := Metric.cauchySeq_iff.1 hld.cauchySeq (ε / 4) (by positivity)
  refine ⟨N0, fun p hp q hq => ?_⟩
  have h1 := abs_le.1 (hfd' p)
  have h2 := abs_le.1 (hfd' q)
  have h3 := hN0 p hp q hq
  rw [Real.dist_eq, abs_lt] at h3 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- The interleaved form: convergence to a given positive functional on the tests
gives it everywhere. -/
lemma E09_represent_dense_to {Y : Type*} [MetricSpace Y] [ProperSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [Nonempty Y] :
    ∃ E : ℕ → C_c(Y, ℝ), ∀ (Λ : ℕ → C_c(Y, ℝ) →ₗ[ℝ] ℝ) (L : C_c(Y, ℝ) →ₗ[ℝ] ℝ),
      (∀ k (f : C_c(Y, ℝ)), (∀ y, 0 ≤ f y) → 0 ≤ Λ k f) →
      (∀ f : C_c(Y, ℝ), (∀ y, 0 ≤ f y) → 0 ≤ L f) →
      (∀ m, Tendsto (fun k => Λ k (E m)) atTop (𝓝 (L (E m)))) →
      ∀ f : C_c(Y, ℝ), Tendsto (fun k => Λ k f) atTop (𝓝 (L f)) := by
  obtain ⟨E, hE⟩ := E09_represent_dense (Y := Y)
  refine ⟨E, fun Λ L hΛ hL h f => ?_⟩
  set M : ℕ → C_c(Y, ℝ) →ₗ[ℝ] ℝ := fun k => if Even k then Λ (k / 2) else L with hM
  have h2 : Tendsto (fun k : ℕ => 2 * k) atTop atTop :=
    tendsto_atTop_mono (fun k => by simp only [id_eq]; omega) tendsto_id
  have h21 : Tendsto (fun k : ℕ => 2 * k + 1) atTop atTop :=
    tendsto_atTop_mono (fun k => by simp only [id_eq]; omega) tendsto_id
  have hev : ∀ k, M (2 * k) = Λ k := fun k => by
    simp only [hM, even_two_mul, ite_true]
    congr 1
    omega
  have hod : ∀ k, M (2 * k + 1) = L := fun k => by
    simp only [hM, ite_eq_right (Nat.not_even_two_mul_add_one k)]
  have hhalf : Tendsto (fun k : ℕ => k / 2) atTop atTop :=
    tendsto_atTop_atTop.2 fun n => ⟨2 * n, fun k hk => by omega⟩
  obtain ⟨l, hl⟩ : ∃ l, Tendsto (fun k => M k f) atTop (𝓝 l) := by
    refine hE M (fun k g hg => ?_) (fun m => ⟨L (E m), ?_⟩) f
    · simp only [hM]
      split_ifs
      exacts [hΛ _ g hg, hL g hg]
    · rw [Metric.tendsto_nhds]
      intro ε hε
      have := hhalf.eventually (Metric.tendsto_nhds.1 (h m) ε hε)
      filter_upwards [this] with k hk
      simp only [hM]
      split_ifs
      · exact hk
      · rwa [dist_self]
  have h1 : Tendsto (fun _ : ℕ => L f) atTop (𝓝 l) :=
    (hl.comp h21).congr fun k => by simp only [Function.comp, hod]
  have h3 : L f = l := tendsto_nhds_unique tendsto_const_nhds h1
  rw [h3]
  exact (hl.comp h2).congr fun k => by simp only [Function.comp, hev]

/-- A lower integral against a measurable family of locally finite measures is
measurable. -/
lemma E09_represent_lintegral_measurable {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] (μ : Ω → Measure E4) (hμ : Measurable μ)
    (hfin : ∀ ω, IsLocallyFiniteMeasure (μ ω)) (G : Ω × α → E4 → ℝ≥0∞)
    (hG : Measurable (Function.uncurry G)) :
    Measurable fun p : Ω × α => ∫⁻ y, G p y ∂μ p.1 := by
  set B : ℕ → Set E4 := fun n => Metric.closedBall 0 (n : ℝ) with hB
  have hBm : ∀ n, MeasurableSet (B n) := fun n => Metric.isClosed_closedBall.measurableSet
  have hκ : ∀ n m : ℕ, Measurable fun p : Ω × α =>
      if μ p.1 (B n) ≤ (m : ℝ≥0∞) then (μ p.1).restrict (B n) else 0 := by
    intro n m
    refine Measurable.ite (measurableSet_le
      ((Measure.measurable_coe (hBm n)).comp (hμ.comp measurable_fst)) measurable_const) ?_
      measurable_const
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [Measure.restrict_apply hs]
    exact (Measure.measurable_coe (hs.inter (hBm n))).comp (hμ.comp measurable_fst)
  set κ : ℕ → ℕ → Kernel (Ω × α) E4 := fun n m => ⟨_, hκ n m⟩ with hκdef
  have hfk : ∀ n m, IsFiniteKernel (κ n m) := by
    intro n m
    refine ⟨⟨(m : ℝ≥0∞), ENNReal.natCast_lt_top m, fun p => ?_⟩⟩
    change (if μ p.1 (B n) ≤ (m : ℝ≥0∞) then (μ p.1).restrict (B n) else 0) Set.univ ≤ _
    split_ifs with h
    · rwa [Measure.restrict_apply_univ]
    · simp
  have hmeas : ∀ n m, Measurable fun p => ∫⁻ y, G p y ∂κ n m p := by
    intro n m
    have := hfk n m
    exact Measurable.lintegral_kernel_prod_right (κ := κ n m) hG
  have heq : ∀ p : Ω × α, ∫⁻ y, G p y ∂μ p.1 = ⨆ n, ⨆ m, ∫⁻ y, G p y ∂κ n m p := by
    intro p
    have := hfin p.1
    have hGp : Measurable (G p) := hG.comp measurable_prodMk_left
    have hm : ∀ n, ⨆ m, ∫⁻ y, G p y ∂κ n m p = ∫⁻ y in B n, G p y ∂μ p.1 := by
      intro n
      have happ : ∀ m : ℕ, κ n m p
          = if μ p.1 (B n) ≤ (m : ℝ≥0∞) then (μ p.1).restrict (B n) else 0 := fun _ => rfl
      refine le_antisymm (iSup_le fun m => ?_) ?_
      · rw [happ]
        split_ifs
        · exact le_rfl
        · simp
      · obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt
          ((isCompact_closedBall (0 : E4) (n : ℝ)).measure_lt_top (μ := μ p.1)).ne
        exact le_iSup_of_le m (by rw [happ, ite_eq_left hm.le])
    simp only [hm]
    have hmono : Monotone fun n => (B n).indicator (G p) := by
      intro n n' h y
      exact Set.indicator_le_indicator_of_subset
        (Metric.closedBall_subset_closedBall (Nat.cast_le.2 h)) (fun _ => zero_le) y
    simp only [← lintegral_indicator (hBm _)]
    rw [← lintegral_iSup (fun n => hGp.indicator (hBm n)) hmono]
    refine lintegral_congr fun y => le_antisymm ?_
      (iSup_le fun n => Set.indicator_le_self _ _ _)
    obtain ⟨n, hn⟩ := exists_nat_ge ‖y‖
    refine le_iSup_of_le n ?_
    rw [Set.indicator_of_mem (show y ∈ B n by simpa [hB] using hn)]
  simp only [heq]
  exact .iSup fun n => .iSup fun m => hmeas n m

/-- A measurable bounded function of variables with one law: if the variables converge
almost surely then the values converge in `L¹`. -/
lemma E09_represent_law_conv {Ω B : Type*} [MeasurableSpace Ω] [TopologicalSpace B]
    [PolishSpace B] [MeasurableSpace B] [BorelSpace B] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure B) [IsProbabilityMeasure ν] (W : ℕ → Ω → B) (W₀ : Ω → B)
    (hW : ∀ k, Measurable (W k)) (hW₀ : Measurable W₀) (hlaw : ∀ k, P.map (W k) = ν)
    (hlaw₀ : P.map W₀ = ν) (hae : ∀ᵐ ω ∂P, Tendsto (fun k => W k ω) atTop (𝓝 (W₀ ω)))
    (Φ : B → ℝ) (hΦ : Measurable Φ) (C : ℝ) (hC : ∀ β, |Φ β| ≤ C) :
    Tendsto (fun k => ∫ ω, |Φ (W k ω) - Φ (W₀ ω)| ∂P) atTop (𝓝 0) := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable B
  have hΦi : Integrable Φ ν := Integrable.of_bound hΦ.aestronglyMeasurable C
    (Eventually.of_forall fun β => (Real.norm_eq_abs _).le.trans (hC β))
  have hint : ∀ (g : B → ℝ), Integrable g ν → ∀ (V : Ω → B), Measurable V → P.map V = ν →
      Integrable (fun ω => g (V ω)) P ∧ ∫ ω, g (V ω) ∂P = ∫ β, g β ∂ν := by
    intro g hg V hV hVl
    rw [← hVl] at hg
    refine ⟨hg.comp_measurable hV, ?_⟩
    rw [← hVl, integral_map hV.aemeasurable hg.aestronglyMeasurable]
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨g, hg, hgi⟩ := hΦi.exists_boundedContinuous_integral_sub_le (ε := ε / 4) (by positivity)
  have hgW : ∀ (V : Ω → B), Measurable V → Integrable (fun ω => g (V ω)) P := fun V hV =>
    Integrable.of_bound (g.continuous.measurable.comp hV).aestronglyMeasurable ‖g‖
      (Eventually.of_forall fun ω => g.norm_coe_le_norm _)
  have hmid : Tendsto (fun k => ∫ ω, |g (W k ω) - g (W₀ ω)| ∂P) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := P)
      (F := fun k ω => |g (W k ω) - g (W₀ ω)|) (f := fun _ => (0 : ℝ)) (fun _ => ‖g‖ + ‖g‖)
      (fun k => ((hgW _ (hW k)).sub (hgW _ hW₀)).abs.aestronglyMeasurable)
      (integrable_const _)
      (fun k => Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_abs, ← Real.norm_eq_abs]
        exact (norm_sub_le _ _).trans
          (add_le_add (g.norm_coe_le_norm _) (g.norm_coe_le_norm _)))
      (hae.mono fun ω h => by
        have h1 := (g.continuous.tendsto (W₀ ω)).comp h
        simpa only [Function.comp, sub_self, abs_zero] using (h1.sub_const (g (W₀ ω))).abs)
    simpa using this
  have hdiff : Integrable (fun β => |Φ β - g β|) ν := (hΦi.sub hgi).abs
  have hsmall : ∫ β, |Φ β - g β| ∂ν ≤ ε / 4 := by
    simpa only [Real.norm_eq_abs] using hg
  filter_upwards [Metric.tendsto_nhds.1 hmid (ε / 4) (by positivity)] with k hk
  rw [Real.dist_0_eq_abs, abs_of_nonneg (integral_nonneg fun ω => abs_nonneg _)] at hk ⊢
  have h1 := hint _ hdiff (W k) (hW k) (hlaw k)
  have h2 := hint _ hdiff W₀ hW₀ hlaw₀
  have h3 := ((hgW _ (hW k)).sub (hgW _ hW₀)).abs
  calc ∫ ω, |Φ (W k ω) - Φ (W₀ ω)| ∂P
      ≤ ∫ ω, (|Φ (W k ω) - g (W k ω)| + |g (W k ω) - g (W₀ ω)|
          + |Φ (W₀ ω) - g (W₀ ω)|) ∂P := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun ω => abs_nonneg _)
          ((h1.1.add h3).add h2.1) (Eventually.of_forall fun ω => ?_)
        dsimp only
        have := abs_sub_le (Φ (W k ω)) (g (W k ω)) (Φ (W₀ ω))
        have := abs_sub_le (g (W k ω)) (g (W₀ ω)) (Φ (W₀ ω))
        rw [abs_sub_comm (g (W₀ ω)) (Φ (W₀ ω))] at this
        linarith
    _ = (∫ β, |Φ β - g β| ∂ν) + (∫ ω, |g (W k ω) - g (W₀ ω)| ∂P)
          + ∫ β, |Φ β - g β| ∂ν := by
        have e1 : ∫ ω, (|Φ (W k ω) - g (W k ω)| + |g (W k ω) - g (W₀ ω)|
              + |Φ (W₀ ω) - g (W₀ ω)|) ∂P
            = (∫ ω, (|Φ (W k ω) - g (W k ω)| + |g (W k ω) - g (W₀ ω)|) ∂P)
              + ∫ ω, |Φ (W₀ ω) - g (W₀ ω)| ∂P := integral_add (h1.1.add h3) h2.1
        have e2 : ∫ ω, (|Φ (W k ω) - g (W k ω)| + |g (W k ω) - g (W₀ ω)|) ∂P
            = (∫ ω, |Φ (W k ω) - g (W k ω)| ∂P) + ∫ ω, |g (W k ω) - g (W₀ ω)| ∂P :=
          integral_add h1.1 h3
        rw [e1, e2, h1.2, h2.2]
    _ < ε := by linarith

/-! ### The sources: bounds and measurability in the data -/

lemma E09_represent_walkPow_eq (i : ℕ) (f : Z4 → ℝ) (x : Z4) :
    walkPow i f x = ∑ y ∈ Sandpile.boxFinset x i, pk i x y * f y := by
  refine tsum_eq_sum fun y hy => ?_
  have h0 : pk i x y = 0 := by
    by_contra hc
    refine hy (Sandpile.mem_boxFinset ?_)
    refine Finset.sup_le fun k _ => ?_
    have hb : Sandpile.boxDist x y ≤ i := by
      by_contra h
      exact hc (Sandpile.heatKernel_eq_zero_of_lt i x y (by omega))
    exact le_trans (Finset.le_sup (f := fun k => (x k - y k).natAbs) (Finset.mem_univ k)) hb
  rw [h0, zero_mul]

lemma E09_represent_rho_bounds (h11 : E01_duhamel) (H : Z4 → ℝ) (hH : ∀ x, 0 ≤ H x)
    (C : ℝ) (hC : ∀ x, H x ≤ C) (j : ℕ) (x : Z4) : 0 ≤ rho H j x ∧ rho H j x ≤ H x := by
  have h := (h11 H C fun x => ⟨hH x, hC x⟩).2.1
  refine ⟨(h j x).1, ?_⟩
  have hanti : Antitone fun j => rho H j x := antitone_nat_of_succ_le fun j => (h j x).2
  exact hanti (Nat.zero_le j)

lemma E09_represent_measurable_rho {Ω : Type*} [MeasurableSpace Ω] (h11 : E01_duhamel)
    (H : Ω → Z4 → ℝ) (hHm : ∀ x, Measurable fun ω => H ω x) (hH : ∀ ω x, 0 ≤ H ω x)
    (C : Ω → ℝ) (hC : ∀ ω x, H ω x ≤ C ω) (j : ℕ) (x : Z4) :
    Measurable fun ω => rho (H ω) j x := by
  have hd : ∀ ω j x, Sval (H ω) j x
      = ∑ i ∈ Finset.range (j + 1), walkPow i (rho (H ω) (j - i)) x := fun ω =>
    (h11 (H ω) (C ω) fun x => ⟨hH ω x, hC ω x⟩).2.2.1
  have hwm : ∀ (i : ℕ) (g : Ω → Z4 → ℝ), (∀ y, Measurable fun ω => g ω y) → ∀ x,
      Measurable fun ω => walkPow i (g ω) x := by
    intro i g hg x
    simp only [E09_represent_walkPow_eq]
    exact Finset.measurable_sum _ fun y _ => measurable_const.mul (hg y)
  induction j using Nat.strong_induction_on generalizing x with
  | _ j ih =>
    cases j with
    | zero => exact hHm x
    | succ k =>
      have hSm : ∀ y, Measurable fun ω => Sval (H ω) k y := by
        intro y
        simp only [hd]
        exact Finset.measurable_sum _ fun i _ =>
          hwm i (fun ω => rho (H ω) (k - i)) (fun z => ih (k - i) (by omega) z) y
      change Measurable fun ω => max (H ω x - walkPow 1 (Sval (H ω) k) x) 0
      exact ((hHm x).sub (hwm 1 _ hSm x)).max measurable_const

/-! ### Measures given by their integrals -/

/-- A family of locally finite measures whose integrals of compactly supported
continuous functions are measurable is measurable. -/
lemma E09_represent_measurable_measure {Ω Y : Type*} [MeasurableSpace Ω]
    [MetricSpace Y] [ProperSpace Y] [MeasurableSpace Y] [BorelSpace Y] [Nonempty Y]
    (μ : Ω → Measure Y) [hfin : ∀ ω, IsLocallyFiniteMeasure (μ ω)]
    (h : ∀ f : Y → ℝ, Continuous f → HasCompactSupport f → Measurable fun ω => ∫ y, f y ∂μ ω) :
    Measurable μ := by
  obtain ⟨y0⟩ := ‹Nonempty Y›
  have hK : ∀ K : Set Y, IsCompact K → Measurable fun ω => μ ω K := by
    intro K hK
    have happ : ∀ n : ℕ, ∃ g : Y → ℝ, Continuous g ∧ HasCompactSupport g ∧
        (∀ y, 0 ≤ g y ∧ g y ≤ 1) ∧ (∀ y ∈ K, g y = 1) ∧
        (∀ y, y ∉ Metric.thickening (1 / (n + 1 : ℝ)) K → g y = 0) := by
      intro n
      have hδ : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
      obtain ⟨g, h1, h0, hs, h01⟩ := exists_continuous_one_zero_of_isCompact hK
        (t := (Metric.thickening (1 / (n + 1 : ℝ)) K)ᶜ)
        Metric.isOpen_thickening.isClosed_compl
        (Set.disjoint_compl_right_iff_subset.2 (Metric.self_subset_thickening hδ K))
      exact ⟨g, g.continuous, hs, fun y => h01 y, fun y hy => h1 hy, fun y hy => h0 hy⟩
    choose g hgc hgs hg01 hg1 hg0 using happ
    have hlim : ∀ ω, Tendsto (fun n => ∫ y, g n y ∂μ ω) atTop (𝓝 (μ ω K).toReal) := by
      intro ω
      have hKm : MeasurableSet K := hK.isClosed.measurableSet
      have hbig : IsCompact (Metric.cthickening 1 K) := hK.cthickening
      have hsub : ∀ n : ℕ, Metric.thickening (1 / (n + 1 : ℝ)) K ⊆ Metric.cthickening 1 K := by
        intro n
        refine (Metric.thickening_subset_cthickening _ _).trans (Metric.cthickening_mono ?_ _)
        rw [div_le_one (by positivity)]
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      have : (μ ω K).toReal = ∫ y, K.indicator (fun _ => (1 : ℝ)) y ∂μ ω := by
        rw [integral_indicator_const _ hKm, smul_eq_mul, mul_one]
        rfl
      rw [this]
      refine tendsto_integral_of_dominated_convergence
        ((Metric.cthickening 1 K).indicator fun _ => (1 : ℝ))
        (fun n => (hgc n).aestronglyMeasurable) ?_ (fun n => Eventually.of_forall fun y => ?_)
        (Eventually.of_forall fun y => ?_)
      · exact (integrable_indicator_iff hbig.isClosed.measurableSet).2
          (integrableOn_const hbig.measure_lt_top.ne)
      · rw [Real.norm_eq_abs, abs_of_nonneg (hg01 n y).1]
        by_cases hy : y ∈ Metric.cthickening 1 K
        · rw [Set.indicator_of_mem hy]
          exact (hg01 n y).2
        · rw [Set.indicator_of_notMem hy, hg0 n y fun h => hy (hsub n h)]
      · by_cases hy : y ∈ K
        · rw [Set.indicator_of_mem hy]
          exact tendsto_const_nhds.congr fun n => (hg1 n y hy).symm
        · rw [Set.indicator_of_notMem hy]
          rcases K.eq_empty_or_nonempty with rfl | hne
          · exact tendsto_const_nhds.congr fun n => (hg0 n y (by simp)).symm
          have hd : 0 < Metric.infDist y K := (hK.isClosed.notMem_iff_infDist_pos hne).1 hy
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
            (gt_mem_nhds hd)] with n hn
          refine (hg0 n y fun h => ?_).symm
          obtain ⟨z, hz, hzy⟩ := Metric.mem_thickening_iff.1 h
          exact absurd (Metric.infDist_le_dist_of_mem hz) (not_le.2 (hzy.trans hn))
    have hm : Measurable fun ω => (μ ω K).toReal :=
      measurable_of_tendsto_metrizable (fun n => h _ (hgc n) (hgs n)) (tendsto_pi_nhds.2 hlim)
    have : (fun ω => μ ω K) = fun ω => ENNReal.ofReal (μ ω K).toReal :=
      funext fun ω => (ENNReal.ofReal_toReal hK.measure_lt_top.ne).symm
    rw [this]
    exact hm.ennreal_ofReal
  set B : ℕ → Set Y := fun n => Metric.closedBall y0 (n : ℝ) with hB
  have hBc : ∀ n, IsCompact (B n) := fun n => isCompact_closedBall _ _
  have hfinB : ∀ n, Measurable fun ω => (μ ω).restrict (B n) := by
    intro n
    have : ∀ ω, IsFiniteMeasure ((μ ω).restrict (B n)) := fun ω =>
      isFiniteMeasure_restrict.2 (hBc n).measure_lt_top.ne
    refine Measurable.measure_of_isPiSystem (S := {K : Set Y | IsCompact K}) ?_ ?_ ?_ ?_
    · rw [BorelSpace.measurable_eq (α := Y)]
      refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun K hK => ?_)
      swap
      · rw [← BorelSpace.measurable_eq (α := Y)]
        exact hK.isClosed.measurableSet
      rw [borel_eq_generateFrom_isClosed]
      refine MeasurableSpace.generateFrom_le fun F hF => ?_
      have : F = ⋃ n : ℕ, F ∩ Metric.closedBall y0 n := by
        rw [← Set.inter_iUnion, Metric.iUnion_closedBall_nat, Set.inter_univ]
      rw [this]
      exact .iUnion fun m => MeasurableSpace.measurableSet_generateFrom
        ((isCompact_closedBall y0 (m : ℝ)).inter_left hF)
    · exact fun s hs t ht _ => hs.inter_right ht.isClosed
    · intro K hKc
      simp only [Measure.restrict_apply hKc.isClosed.measurableSet]
      exact hK _ (hKc.inter (hBc n))
    · simp only [Measure.restrict_apply_univ]
      exact hK _ (hBc n)
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have hsup : (fun ω => μ ω s) = fun ω => ⨆ n, (μ ω).restrict (B n) s := by
    funext ω
    have hmono : Monotone fun n => s ∩ B n := fun n n' h =>
      Set.inter_subset_inter_right _ (Metric.closedBall_subset_closedBall (Nat.cast_le.2 h))
    simp only [Measure.restrict_apply hs]
    rw [← hmono.measure_iUnion, ← Set.inter_iUnion, Metric.iUnion_closedBall_nat,
      Set.inter_univ]
  rw [hsup]
  exact .iSup fun n => (Measure.measurable_coe hs).comp (hfinB n)

/-- A product with Lebesgue time which has a measurable density depends measurably
on the parameter. -/
lemma E09_represent_measurable_density {B : Type*} [MeasurableSpace B] (T : ℝ)
    (Dh : B → Measure E4) (hDhm : Measurable Dh) (hfin : ∀ β, IsLocallyFiniteMeasure (Dh β))
    (w : B → ℝ × E4 → ℝ≥0∞) (hwm : Measurable fun p : B × ℝ × E4 => w p.1 p.2) :
    Measurable fun β => ((volume.restrict (Set.Icc 0 T)).prod (Dh β)).withDensity (w β) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have e : ∀ β, (((volume.restrict (Set.Icc 0 T)).prod (Dh β)).withDensity (w β)) s
      = ∫⁻ t in Set.Icc 0 T, ∫⁻ y, s.indicator (w β) (t, y) ∂Dh β := by
    intro β
    have := hfin β
    have hwβ : Measurable (w β) := hwm.comp (measurable_const.prodMk measurable_id)
    rw [withDensity_apply _ hs, ← lintegral_indicator hs,
      lintegral_prod _ (hwβ.indicator hs).aemeasurable]
  simp only [e]
  refine Measurable.lintegral_prod_right' (ν := volume.restrict (Set.Icc 0 T))
    (f := fun p : B × ℝ => ∫⁻ y, s.indicator (w p.1) (p.2, y) ∂Dh p.1) ?_
  refine E09_represent_lintegral_measurable Dh hDhm hfin
    (fun (p : B × ℝ) y => s.indicator (w p.1) (p.2, y)) ?_
  have : (Function.uncurry fun (p : B × ℝ) (y : E4) => s.indicator (w p.1) (p.2, y))
      = ((fun q : (B × ℝ) × E4 => (q.1.2, q.2)) ⁻¹' s).indicator
        (fun q => w q.1.1 (q.1.2, q.2)) := by
    funext q
    rfl
  rw [this]
  refine Measurable.indicator ?_ (((measurable_snd.comp measurable_fst).prodMk measurable_snd) hs)
  exact hwm.comp ((measurable_fst.comp measurable_fst).prodMk
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd))

end D4
