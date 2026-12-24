import PairedD1.Common.ModelMeasure
import PairedD1.Lengths.Statements
import PairedD1.LimitFamily.Basics

/-! `lengths:le:nonzero`, compactness at contact lengths (lines 1222 to 1232). -/

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity ArwMonotonicity Set
open scoped Topology ENNReal NNReal BoundedContinuousFunction

namespace ArwHyper.Lengths

/-! ### The two ratio bounds -/

noncomputable def RescaleLimitPiece_lo (r : ℝ) : ℝ := min (r ^ (9 / 20 : ℝ)) (r ^ (11 / 20 : ℝ))

noncomputable def RescaleLimitPiece_hi (r : ℝ) : ℝ := max (r ^ (9 / 20 : ℝ)) (r ^ (11 / 20 : ℝ))

lemma RescaleLimitPiece_lo_pos {r : ℝ} (hr : 0 < r) : 0 < RescaleLimitPiece_lo r :=
  lt_min (Real.rpow_pos_of_pos hr _) (Real.rpow_pos_of_pos hr _)

lemma RescaleLimitPiece_lo_tendsto {β : Type*} {l : Filter β} {f : β → ℝ}
    (hf : Tendsto f l (𝓝 1)) : Tendsto (fun x => RescaleLimitPiece_lo (f x)) l (𝓝 1) := by
  have h1 := hf.rpow_const (p := (9 / 20 : ℝ)) (Or.inr (by norm_num))
  have h2 := hf.rpow_const (p := (11 / 20 : ℝ)) (Or.inr (by norm_num))
  rw [Real.one_rpow] at h1 h2
  have := h1.min h2
  rwa [min_self] at this

lemma RescaleLimitPiece_hi_tendsto {β : Type*} {l : Filter β} {f : β → ℝ} {a : ℝ}
    (hf : Tendsto f l (𝓝 a)) :
    Tendsto (fun x => RescaleLimitPiece_hi (f x)) l (𝓝 (RescaleLimitPiece_hi a)) :=
  (hf.rpow_const (Or.inr (by norm_num))).max (hf.rpow_const (Or.inr (by norm_num)))

lemma RescaleLimitPiece_ratio {dz q : ℝ → ℝ} (hq : UnitFn dz q) {s t : ℝ} (hs : 0 < s)
    (ht : 0 < t) :
    RescaleLimitPiece_lo (t / s) ≤ q t / q s ∧ q t / q s ≤ RescaleLimitPiece_hi (t / s) := by
  rcases le_total s t with h | h
  · obtain ⟨h1, h2⟩ := hq.ratio s t hs h
    have e : ∀ x : ℝ, (s / t) ^ x = ((t / s) ^ x)⁻¹ := fun x => by
      rw [← Real.inv_rpow (div_pos ht hs).le, inv_div]
    have hqs := hq.pos s hs
    have hqt := hq.pos t ht
    rw [e, ← inv_div (q t)] at h1 h2
    have h3 := (inv_le_inv₀ (Real.rpow_pos_of_pos (div_pos ht hs) _) (div_pos hqt hqs)).1 h1
    have h4 := (inv_le_inv₀ (div_pos hqt hqs) (Real.rpow_pos_of_pos (div_pos ht hs) _)).1 h2
    exact ⟨(min_le_left _ _).trans h4, h3.trans (le_max_right _ _)⟩
  · obtain ⟨h1, h2⟩ := hq.ratio t s ht h
    exact ⟨(min_le_right _ _).trans h1, h2.trans (le_max_left _ _)⟩

/-! ### Limits of the ratios of `q` -/

/-- `q (t l) / q t`. -/
noncomputable def RescaleLimitPiece_g (q : ℝ → ℝ) (t : ℕ → ℝ) (j : ℕ) (l : ℝ) : ℝ :=
  q (t j * l) / q (t j)

lemma RescaleLimitPiece_g_bounds {dz q : ℝ → ℝ} (hq : UnitFn dz q) {t : ℕ → ℝ}
    (ht : ∀ j, 0 < t j) (j : ℕ) {l : ℝ} (hl : 0 < l) :
    RescaleLimitPiece_lo l ≤ RescaleLimitPiece_g q t j l ∧
      RescaleLimitPiece_g q t j l ≤ RescaleLimitPiece_hi l := by
  have := RescaleLimitPiece_ratio hq (ht j) (mul_pos (ht j) hl)
  rwa [mul_div_cancel_left₀ _ (ht j).ne'] at this

lemma RescaleLimitPiece_g_step {dz q : ℝ → ℝ} (hq : UnitFn dz q) {t : ℕ → ℝ}
    (ht : ∀ j, 0 < t j) (j : ℕ) {l l' : ℝ} (hl : 0 < l) (hl' : 0 < l') :
    ∃ c, RescaleLimitPiece_lo (l' / l) ≤ c ∧ c ≤ RescaleLimitPiece_hi (l' / l) ∧
      RescaleLimitPiece_g q t j l' = RescaleLimitPiece_g q t j l * c := by
  have h := RescaleLimitPiece_ratio hq (mul_pos (ht j) hl) (mul_pos (ht j) hl')
  rw [mul_div_mul_left _ _ (ht j).ne'] at h
  refine ⟨_, h.1, h.2, ?_⟩
  unfold RescaleLimitPiece_g
  have := (hq.pos _ (mul_pos (ht j) hl)).ne'
  field_simp

lemma RescaleLimitPiece_g_cauchy {dz q : ℝ → ℝ} (hq : UnitFn dz q) {t : ℕ → ℝ}
    (ht : ∀ j, 0 < t j)
    (hrat : ∀ r : ℚ, 0 < r → ∃ L, Tendsto (fun j => RescaleLimitPiece_g q t j r) atTop (𝓝 L))
    {l : ℝ} (hl : 0 < l) : ∃ L, Tendsto (fun j => RescaleLimitPiece_g q t j l) atTop (𝓝 L) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨u, -, hu1, hu'⟩ :=
    (Rat.denseRange_cast (𝕜 := ℝ)).exists_seq_strictAnti_tendsto Rat.cast_mono l
  have hu : Tendsto (fun n => (u n : ℝ)) atTop (𝓝 l) := hu'
  have hr : Tendsto (fun n => l / (u n : ℝ)) atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := l)).div hu hl.ne'
    rwa [div_self hl.ne'] at this
  have hb : Tendsto (fun n => RescaleLimitPiece_hi (u n) *
      max (RescaleLimitPiece_hi (l / u n) - 1) (1 - RescaleLimitPiece_lo (l / u n))) atTop
      (𝓝 (RescaleLimitPiece_hi l * max (RescaleLimitPiece_hi 1 - 1) (1 - 1))) :=
    (RescaleLimitPiece_hi_tendsto hu).mul (((RescaleLimitPiece_hi_tendsto hr).sub_const 1).max
      ((RescaleLimitPiece_lo_tendsto hr).const_sub 1))
  have h1 : RescaleLimitPiece_hi 1 = 1 := by simp [RescaleLimitPiece_hi]
  rw [h1, sub_self, max_self, mul_zero] at hb
  obtain ⟨n, hn⟩ := (hb.eventually_lt_const (show (0 : ℝ) < ε / 3 by positivity)).exists
  have hun : (0 : ℝ) < u n := hl.trans (hu1 n)
  have hun' : (0 : ℚ) < u n := by exact_mod_cast hun
  obtain ⟨L, hL⟩ := hrat (u n) hun'
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hL.cauchySeq (ε / 3) (by positivity)
  have key : ∀ j, dist (RescaleLimitPiece_g q t j l) (RescaleLimitPiece_g q t j (u n)) < ε / 3 := by
    intro j
    obtain ⟨c, hc1, hc2, hc⟩ := RescaleLimitPiece_g_step hq ht j hun hl
    have hg := RescaleLimitPiece_g_bounds hq ht j hun
    have hg0 := (RescaleLimitPiece_lo_pos hun).le.trans hg.1
    rw [hc, Real.dist_eq, ← mul_sub_one, abs_mul, abs_of_nonneg hg0]
    refine lt_of_le_of_lt (mul_le_mul hg.2 ?_ (abs_nonneg _) (hg0.trans hg.2)) hn
    rw [abs_le]
    have m1 := le_max_left (RescaleLimitPiece_hi (l / u n) - 1) (1 - RescaleLimitPiece_lo (l / u n))
    have m2 := le_max_right (RescaleLimitPiece_hi (l / u n) - 1) (1 - RescaleLimitPiece_lo (l / u n))
    exact ⟨by linarith, by linarith⟩
  refine ⟨N, fun j hj k hk => ?_⟩
  have h3 := dist_triangle4 (RescaleLimitPiece_g q t j l) (RescaleLimitPiece_g q t j (u n))
    (RescaleLimitPiece_g q t k (u n)) (RescaleLimitPiece_g q t k l)
  have a := key j
  have b := key k
  rw [dist_comm] at b
  have c := hN j hj k hk
  linarith

lemma RescaleLimitPiece_g_seq {dz q : ℝ → ℝ} (hq : UnitFn dz q) {t : ℕ → ℝ}
    (ht : ∀ j, 0 < t j) {l L : ℝ} (hl : 0 < l)
    (hL : Tendsto (fun j => RescaleLimitPiece_g q t j l) atTop (𝓝 L)) (u : ℕ → ℝ)
    (hu : Tendsto u atTop (𝓝 l)) :
    Tendsto (fun j => RescaleLimitPiece_g q t j (u j)) atTop (𝓝 L) := by
  have hr : Tendsto (fun j => u j / l) atTop (𝓝 1) := by
    have := hu.div_const l
    rwa [div_self hl.ne'] at this
  have hc : Tendsto (fun j => RescaleLimitPiece_g q t j (u j) / RescaleLimitPiece_g q t j l)
      atTop (𝓝 1) := by
    have hhi := RescaleLimitPiece_hi_tendsto hr
    have h1 : RescaleLimitPiece_hi 1 = 1 := by simp [RescaleLimitPiece_hi]
    rw [h1] at hhi
    have hpos : ∀ᶠ j in atTop, 0 < u j := hu.eventually_const_lt hl
    have hg : ∀ j, 0 < RescaleLimitPiece_g q t j l := fun j =>
      (RescaleLimitPiece_lo_pos hl).trans_le (RescaleLimitPiece_g_bounds hq ht j hl).1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (RescaleLimitPiece_lo_tendsto hr) hhi ?_ ?_
    · filter_upwards [hpos] with j hj
      obtain ⟨c, hc1, -, hc⟩ := RescaleLimitPiece_g_step hq ht j hl hj
      rwa [hc, mul_div_cancel_left₀ _ (hg j).ne']
    · filter_upwards [hpos] with j hj
      obtain ⟨c, -, hc2, hc⟩ := RescaleLimitPiece_g_step hq ht j hl hj
      rwa [hc, mul_div_cancel_left₀ _ (hg j).ne']
  have := hL.mul hc
  rw [mul_one] at this
  refine this.congr fun j => ?_
  have : RescaleLimitPiece_g q t j l ≠ 0 := ((RescaleLimitPiece_lo_pos hl).trans_le
    (RescaleLimitPiece_g_bounds hq ht j hl).1).ne'
  field_simp

/-! ### Uniform form of a sequential convergence -/

lemma RescaleLimitPiece_unif (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (a : ℕ → ℕ → ℝ)
    (f : ℝ → ℝ) (hf : ContinuousOn f (Ioi 0))
    (h : ∀ (m : ℕ → ℕ) (l : ℝ), 0 < l → Tendsto (fun i => (m i : ℝ) / N i) atTop (𝓝 l) →
      Tendsto (fun i => a i (m i)) atTop (𝓝 (f l)))
    {α β ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ m : ℕ, (m : ℝ) / N i ∈ Icc α β → |a i m - f ((m : ℝ) / N i)| < ε := by
  by_contra hc
  rw [not_eventually] at hc
  obtain ⟨κ, hκ, hP⟩ := extraction_of_frequently_atTop hc
  push Not at hP
  choose m hm hbad using hP
  obtain ⟨t, ht, μ, hμ, hlim⟩ :=
    (isCompact_Icc (a := α) (b := β)).tendsto_subseq (x := fun k => (m k : ℝ) / N (κ k)) hm
  have ht0 : 0 < t := hα.trans_le ht.1
  have hinj : Function.Injective (κ ∘ μ) := (hκ.comp hμ).injective
  set M : ℕ → ℕ := Function.extend (κ ∘ μ) (m ∘ μ) (fun i => ⌊t * N i⌋₊) with hM
  have hMr : ∀ k, M (κ (μ k)) = m (μ k) := fun k => hinj.extend_apply _ _ k
  have hNr : Tendsto (fun i => (N i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hfl : Tendsto (fun i => (⌊t * N i⌋₊ : ℝ) / N i) atTop (𝓝 t) :=
    (tendsto_nat_floor_mul_div_atTop ht0.le).comp hNr
  have hMt : Tendsto (fun i => (M i : ℝ) / N i) atTop (𝓝 t) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hlim δ hδ
    obtain ⟨I, hI⟩ := Metric.tendsto_atTop.1 hfl δ hδ
    refine ⟨max I (κ (μ K)), fun i hi => ?_⟩
    by_cases hr : ∃ k, (κ ∘ μ) k = i
    · obtain ⟨k, rfl⟩ := hr
      have hk : K ≤ k := (hκ.comp hμ).le_iff_le.1 ((le_max_right _ _).trans hi)
      have := hK k hk
      simpa only [Function.comp_apply, hMr] using this
    · have : M i = ⌊t * N i⌋₊ := Function.extend_apply' _ _ _ hr
      rw [this]
      exact hI i ((le_max_left _ _).trans hi)
  have h1 := (h M t ht0 hMt).comp (hκ.comp hμ).tendsto_atTop
  have h2 : Tendsto (fun k => f ((m (μ k) : ℝ) / N (κ (μ k)))) atTop (𝓝 (f t)) :=
    ((hf.continuousAt (Ioi_mem_nhds ht0)).tendsto).comp hlim
  have h3 : Tendsto (fun k => |a (κ (μ k)) (m (μ k)) - f ((m (μ k) : ℝ) / N (κ (μ k)))|) atTop
      (𝓝 0) := by
    have := (h1.sub h2).abs
    rw [sub_self, abs_zero] at this
    refine this.congr fun k => ?_
    simp only [Function.comp_apply, hMr]
  obtain ⟨k, hk⟩ := (h3.eventually_lt_const hε).exists
  exact absurd (hbad (μ k)) (not_le.2 hk)

/-! ### Closeness in probability and test functions -/

/-- `X` and `Y` differ by `o_P(1)`. -/
def RescaleLimitPiece_close {Ω V : Type*} [MeasurableSpace Ω] [PseudoMetricSpace V]
    (μ : Measure Ω) (X Y : ℕ → Ω → V) : Prop :=
  ∀ η > (0 : ℝ), Tendsto (fun n => μ.real {ω | η < dist (X n ω) (Y n ω)}) atTop (𝓝 0)

lemma RescaleLimitPiece_close_trans {Ω V : Type*} [MeasurableSpace Ω] [PseudoMetricSpace V]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X Y Z : ℕ → Ω → V}
    (h1 : RescaleLimitPiece_close μ X Y) (h2 : RescaleLimitPiece_close μ Y Z) :
    RescaleLimitPiece_close μ X Z := by
  intro η hη
  have h := (h1 (η / 2) (by positivity)).add (h2 (η / 2) (by positivity))
  rw [add_zero] at h
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) h
  refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
  intro ω hω
  by_contra hc
  simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hc hω
  have := dist_triangle (X n ω) (Y n ω) (Z n ω)
  linarith [hc.1, hc.2]

lemma RescaleLimitPiece_close_pi {Ω V : Type*} [MeasurableSpace Ω] [PseudoMetricSpace V]
    {μ : Measure Ω} [IsFiniteMeasure μ] {k : ℕ} {X Y : ℕ → Ω → Fin k → V}
    (h : ∀ i, RescaleLimitPiece_close μ (fun n ω => X n ω i) (fun n ω => Y n ω i)) :
    RescaleLimitPiece_close μ X Y := by
  intro η hη
  have hs := tendsto_finsetSum (Finset.univ : Finset (Fin k)) (fun i _ => h i η hη)
  rw [Finset.sum_const_zero] at hs
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) hs
  refine le_trans (measureReal_mono (h₂ := measure_ne_top _ _) ?_)
    (measureReal_iUnion_fintype_le _)
  intro ω hω
  rw [mem_iUnion]
  by_contra hc
  simp only [mem_ofPred_eq, not_exists, not_lt] at hc hω
  exact absurd ((dist_pi_le_iff hη.le).2 hc) (not_le.2 hω)

lemma RescaleLimitPiece_integral_diff {Ω V : Type*} [MeasurableSpace Ω] [PseudoMetricSpace V]
    [MeasurableSpace V] [OpensMeasurableSpace V]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → V} (hX : AEStronglyMeasurable X μ)
    (hY : AEStronglyMeasurable Y μ) {f : V → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) {M : ℝ}
    (hM : ∀ v, |f v| ≤ M) {η p : ℝ} (hη : 0 ≤ η)
    (hp : μ.real {ω | η < dist (X ω) (Y ω)} ≤ p) :
    |∫ ω, f (X ω) ∂μ - ∫ ω, f (Y ω) ∂μ| ≤ L * η + 2 * M * p := by
  have hM0 : 0 ≤ M := by
    obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure μ
    exact (abs_nonneg _).trans (hM (X ω))
  have hi : ∀ Z : Ω → V, AEStronglyMeasurable Z μ → Integrable (fun ω => f (Z ω)) μ :=
    fun Z hZ => Integrable.of_bound (hf.continuous.comp_aestronglyMeasurable hZ) M
      (Eventually.of_forall fun ω => hM _)
  set s := toMeasurable μ {ω | η < dist (X ω) (Y ω)} with hs
  have hsm : MeasurableSet s := measurableSet_toMeasurable _ _
  have hsp : μ.real s ≤ p := by
    rwa [measureReal_def, hs, measure_toMeasurable, ← measureReal_def]
  have hg : Integrable (fun ω => L * η + s.indicator (fun _ => 2 * M) ω) μ :=
    (integrable_const _).add ((integrable_const _).indicator hsm)
  rw [← integral_sub (hi X hX) (hi Y hY), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hg (Eventually.of_forall fun ω => ?_)).trans ?_
  · rw [Real.norm_eq_abs]
    by_cases h : ω ∈ s
    · rw [indicator_of_mem h]
      have := abs_sub (f (X ω)) (f (Y ω))
      have := mul_nonneg L.coe_nonneg hη
      linarith [hM (X ω), hM (Y ω)]
    · rw [indicator_of_notMem h, add_zero]
      have hd : dist (X ω) (Y ω) ≤ η :=
        not_lt.1 fun h' => h (subset_toMeasurable _ _ h')
      rw [← Real.dist_eq]
      exact (hf.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left hd L.coe_nonneg)
  · rw [integral_add (integrable_const _) ((integrable_const _).indicator hsm),
      integral_const, integral_indicator_const _ hsm]
    simp only [probReal_univ, smul_eq_mul]
    have := mul_le_mul_of_nonneg_left hsp (show (0 : ℝ) ≤ 2 * M by positivity)
    linarith

/-- Convergence of the integrals of one test function passes along closeness. -/
lemma RescaleLimitPiece_close_integral {Ω V : Type*} [MeasurableSpace Ω] [PseudoMetricSpace V]
    [MeasurableSpace V] [OpensMeasurableSpace V]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : ℕ → Ω → V}
    (hX : ∀ n, AEStronglyMeasurable (X n) μ) (hY : ∀ n, AEStronglyMeasurable (Y n) μ)
    (h : RescaleLimitPiece_close μ X Y) {f : V → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) {M : ℝ}
    (hM : ∀ v, |f v| ≤ M) {c : ℝ} (hc : Tendsto (fun n => ∫ ω, f (X n ω) ∂μ) atTop (𝓝 c)) :
    Tendsto (fun n => ∫ ω, f (Y n ω) ∂μ) atTop (𝓝 c) := by
  have hd : Tendsto (fun n => ∫ ω, f (Y n ω) ∂μ - ∫ ω, f (X n ω) ∂μ) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hη : (0 : ℝ) < ε / (2 * (L + 1)) := by positivity
    have h0 := (h _ hη).const_mul (2 * M)
    rw [mul_zero] at h0
    filter_upwards [h0.eventually_lt_const (show (0 : ℝ) < ε / 2 by positivity)] with n hn
    rw [Real.dist_0_eq_abs, abs_sub_comm]
    refine lt_of_le_of_lt
      (RescaleLimitPiece_integral_diff (hX n) (hY n) hf hM hη.le le_rfl) ?_
    have : (L : ℝ) * (ε / (2 * (L + 1))) ≤ ε / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
      nlinarith [L.coe_nonneg]
    linarith
  have := hd.add hc
  rw [zero_add] at this
  simpa only [sub_add_cancel] using this

/-- A sequence that converges in law is tight. -/
lemma RescaleLimitPiece_tight {Ω Ω' V : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [NormedAddCommGroup V] [MeasurableSpace V] [OpensMeasurableSpace V]
    [SecondCountableTopology V] {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Measure Ω'}
    [IsProbabilityMeasure P] {X : ℕ → Ω → V} {Z : Ω' → V} (hX : ∀ n, Measurable (X n))
    (hZ : Measurable Z)
    (h : ∀ f : V → ℝ, (∃ L, LipschitzWith L f) → (∀ v, |f v| ≤ 1) →
      Tendsto (fun n => ∫ ω, f (X n ω) ∂μ) atTop (𝓝 (∫ ω, f (Z ω) ∂P)))
    {ε : ℝ} (hε : 0 < ε) : ∃ R : ℝ, 0 < R ∧ ∀ᶠ n in atTop, μ.real {ω | R < ‖X n ω‖} ≤ ε := by
  set g : ℕ → V → ℝ := fun m v => max 0 (min 1 (‖v‖ - m)) with hg
  have hgL : ∀ m, LipschitzWith 1 (g m) := fun m => by
    have : LipschitzWith 1 (fun v : V => ‖v‖ - m) := by
      refine LipschitzWith.of_dist_le_mul fun v w => ?_
      rw [NNReal.coe_one, one_mul, Real.dist_eq, sub_sub_sub_cancel_right, dist_eq_norm]
      exact abs_norm_sub_norm_le v w
    exact (this.const_min 1).const_max 0
  have hg0 : ∀ m v, 0 ≤ g m v := fun m v => le_max_left _ _
  have hg1 : ∀ m v, g m v ≤ 1 := fun m v => max_le zero_le_one (min_le_left _ _)
  have hgb : ∀ m v, |g m v| ≤ 1 := fun m v => by rw [abs_of_nonneg (hg0 m v)]; exact hg1 m v
  have hintP : ∀ m, Integrable (fun ω => g m (Z ω)) P := fun m => Integrable.of_bound
    ((hgL m).continuous.comp_aestronglyMeasurable hZ.aestronglyMeasurable) 1
    (Eventually.of_forall fun ω => hgb m _)
  have hint : ∀ n m, Integrable (fun ω => g m (X n ω)) μ := fun n m => Integrable.of_bound
    ((hgL m).continuous.comp_aestronglyMeasurable (hX n).aestronglyMeasurable) 1
    (Eventually.of_forall fun ω => hgb m _)
  have hlim : Tendsto (fun m => ∫ ω, g m (Z ω) ∂P) atTop (𝓝 (∫ _, (0 : ℝ) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun m => (hintP m).aestronglyMeasurable) (integrable_const _)
      (fun m => Eventually.of_forall fun ω => hgb m _) (Eventually.of_forall fun ω => ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖Z ω‖] with m hm
    exact (max_eq_left ((min_le_right _ _).trans (by linarith))).symm
  rw [integral_zero] at hlim
  obtain ⟨m, hm⟩ := (hlim.eventually_lt_const hε).exists
  refine ⟨m + 1, by positivity, ?_⟩
  filter_upwards [(h (g m) ⟨1, hgL m⟩ (hgb m)).eventually_lt_const hm] with n hn
  have hms : MeasurableSet {ω | (m : ℝ) + 1 < ‖X n ω‖} :=
    measurableSet_lt measurable_const (hX n).norm
  refine le_trans ?_ hn.le
  rw [← integral_indicator_one hms]
  refine integral_mono ((integrable_const (1 : ℝ)).indicator hms) (hint n m) fun ω => ?_
  by_cases hω : ω ∈ {ω | (m : ℝ) + 1 < ‖X n ω‖}
  · rw [indicator_of_mem hω]
    have hω' : (m : ℝ) + 1 < ‖X n ω‖ := hω
    show (1 : ℝ) ≤ max 0 (min 1 (‖X n ω‖ - m))
    exact le_max_of_le_right (le_min le_rfl (by linarith))
  · rw [indicator_of_notMem hω]
    exact hg0 _ _

lemma RescaleLimitPiece_close_smul {Ω V : Type*} [MeasurableSpace Ω] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {μ : Measure Ω} [IsFiniteMeasure μ] {W : ℕ → Ω → V} {c : ℕ → ℝ}
    (hc : Tendsto c atTop (𝓝 1))
    (ht : ∀ ε > (0 : ℝ), ∃ R : ℝ, 0 < R ∧ ∀ᶠ n in atTop, μ.real {ω | R < ‖W n ω‖} ≤ ε) :
    RescaleLimitPiece_close μ W (fun n ω => c n • W n ω) := by
  intro η hη
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨R, hR, h⟩ := ht (ε / 2) (by positivity)
  have hc' : ∀ᶠ n in atTop, |1 - c n| < η / R := by
    filter_upwards [Metric.tendsto_nhds.1 hc (η / R) (div_pos hη hR)] with n hn
    rwa [abs_sub_comm, ← Real.dist_eq]
  filter_upwards [h, hc'] with n h1 h2
  rw [Real.dist_0_eq_abs, abs_of_nonneg measureReal_nonneg]
  refine lt_of_le_of_lt (le_trans (measureReal_mono ?_) h1) (half_lt_self hε)
  intro ω hω
  have hω' : η < ‖(1 - c n) • W n ω‖ := by
    rwa [sub_smul, one_smul, ← dist_eq_norm]
  rw [norm_smul, Real.norm_eq_abs] at hω'
  show R < ‖W n ω‖
  by_contra hr
  have := mul_le_mul h2.le (not_lt.1 hr) (norm_nonneg _) (div_nonneg hη.le hR.le)
  rw [div_mul_cancel₀ _ hR.ne'] at this
  linarith

/-! ### The discrete side -/

/-- The number of sites of `(x, y]` at spatial unit `n`, as `discAt` has it. -/
def RescaleLimitPiece_width (n : ℕ) (x y : ℚ) : ℕ := (⌊(n : ℚ) * y⌋ - ⌊(n : ℚ) * x⌋).toNat

lemma RescaleLimitPiece_width_err (n : ℕ) {x y : ℚ} (h : x < y) :
    |(RescaleLimitPiece_width n x y : ℝ) - n * ((y : ℝ) - x)| ≤ 1 := by
  have h0 : ⌊(n : ℚ) * x⌋ ≤ ⌊(n : ℚ) * y⌋ :=
    Int.floor_le_floor (mul_le_mul_of_nonneg_left h.le (Nat.cast_nonneg n))
  have e : (RescaleLimitPiece_width n x y : ℤ) = ⌊(n : ℚ) * y⌋ - ⌊(n : ℚ) * x⌋ :=
    Int.toNat_of_nonneg (sub_nonneg.2 h0)
  have e' : (RescaleLimitPiece_width n x y : ℝ) = (⌊(n : ℚ) * y⌋ : ℝ) - (⌊(n : ℚ) * x⌋ : ℝ) := by
    exact_mod_cast e
  have fl : ∀ z : ℚ, (⌊(n : ℚ) * z⌋ : ℝ) ≤ n * z ∧ (n : ℝ) * z < ⌊(n : ℚ) * z⌋ + 1 := by
    intro z
    have a := Int.floor_le ((n : ℚ) * z)
    have b := Int.lt_floor_add_one ((n : ℚ) * z)
    exact ⟨by exact_mod_cast a, by exact_mod_cast b⟩
  rw [e', abs_le, mul_sub]
  exact ⟨by linarith [(fl y).2, (fl x).1], by linarith [(fl y).1, (fl x).2]⟩

/-- A bounded error divided by a quantity that grows. -/
lemma RescaleLimitPiece_err {u v w : ℕ → ℝ} {C c : ℝ} (hw : Tendsto w atTop atTop)
    (he : ∀ᶠ n in atTop, |u n - v n| ≤ C) (hv : Tendsto (fun n => v n / w n) atTop (𝓝 c)) :
    Tendsto (fun n => u n / w n) atTop (𝓝 c) := by
  have h0 : Tendsto (fun n => (u n - v n) / w n) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := C)).div_atTop hw)
    filter_upwards [he, hw.eventually_gt_atTop 0] with n h1 h2
    rw [Real.norm_eq_abs, abs_div, abs_of_pos h2]
    exact div_le_div_of_nonneg_right h1 h2.le
  have := h0.add hv
  rw [zero_add] at this
  refine this.congr fun n => ?_
  rw [← add_div, sub_add_cancel]

lemma RescaleLimitPiece_width_lim {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) {x y : ℚ} (h : x < y) :
    Tendsto (fun j => (RescaleLimitPiece_width (n j) x y : ℝ) / n j) atTop (𝓝 ((y : ℝ) - x)) := by
  have hn' : Tendsto (fun j => (n j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  refine RescaleLimitPiece_err (v := fun j => n j * ((y : ℝ) - x)) (C := 1) hn'
    (Eventually.of_forall fun j => RescaleLimitPiece_width_err (n j) h) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hn'.eventually_gt_atTop 0] with j hj
  rw [mul_div_cancel_left₀ _ hj.ne']

lemma RescaleLimitPiece_floor_err (z : ℝ) : |(⌊z⌋ : ℝ) - z| ≤ 1 := by
  rw [abs_le]
  exact ⟨by linarith [Int.lt_floor_add_one z], by linarith [Int.floor_le z]⟩

/-- An integer input `A` over the input unit of an interval of `m` sites. -/
lemma RescaleLimitPiece_input {A : ℕ → ℤ} {m n : ℕ → ℕ} {Λ Qm : ℕ → ℝ} {a w c : ℝ}
    (hn : Tendsto (fun j => (n j : ℝ)) atTop atTop) (hΛ : ∀ᶠ j in atTop, 0 < Λ j)
    (hm : Tendsto (fun j => (m j : ℝ) / n j) atTop (𝓝 w)) (hw : 0 < w)
    (hQ : Tendsto (fun j => Qm j / Λ j) atTop (𝓝 c)) (hc : 0 < c)
    (hA : Tendsto (fun j => (A j : ℝ) / (n j * Λ j)) atTop (𝓝 a)) :
    Tendsto (fun j => (A j : ℝ) / (((m j : ℝ) + 1) * Qm j)) atTop (𝓝 (a / (w * c))) := by
  have hm1 : Tendsto (fun j => ((m j : ℝ) + 1) / n j) atTop (𝓝 w) :=
    RescaleLimitPiece_err (v := fun j => (m j : ℝ)) (C := 1) hn
      (Eventually.of_forall fun j => by simp) hm
  refine (hA.div (hm1.mul hQ) (mul_pos hw hc).ne').congr' ?_
  filter_upwards [hΛ, hn.eventually_gt_atTop 0] with j h1 h2
  simp only [Pi.div_apply]
  field_simp

lemma RescaleLimitPiece_dist (Λ : ℝ) (hΛ : 0 < Λ) (p p' : ℝ × ℝ) :
    dist (Λ⁻¹ • p) (Λ⁻¹ • p') = bigger (p - p') / Λ := by
  rw [dist_smul₀, Real.norm_of_nonneg (inv_nonneg.2 hΛ.le), div_eq_inv_mul]
  congr 1

lemma RescaleLimitPiece_disc (lam : Model) (θ : ℝ) (S : Scales) (j : ℕ) (e : Eval) (ω : LineEnv) :
    disc lam θ S j e ω = (S.unit j)⁻¹ • resp lam θ ω ⌊(S.n j : ℚ) * e.x⌋
      (RescaleLimitPiece_width (S.n j) e.x e.y) ⌊S.inUnit j * e.a⌋ ⌊S.inUnit j * e.c⌋ := by
  unfold disc discAt RescaleLimitPiece_width
  ext <;> simp [div_eq_inv_mul]

/-- `critical:eq:osc` on the interval of `m` sites at any site. -/
lemma RescaleLimitPiece_osc (𝓜 : Set Model) (hOsc : OscStmt 𝓜) (hLS : LineShiftStmt 𝓜) {lam : Model} (hl : lam ∈ 𝓜)
    (α γ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (δ Q0 : ℝ) (m0 : ℕ), 0 < δ ∧ ∀ (Q : ℕ → ℝ) (m : ℕ),
      ScalesUpTo lam (9 / 20) (11 / 20) Q m → Q0 ≤ Q 1 → m0 ≤ m → 1 ≤ m →
      ∀ (θ : ℝ) (u a c a' c' : ℤ),
        |(a : ℝ) / bigD Q m - α| ≤ δ → |(c : ℝ) / bigD Q m - γ| ≤ δ →
        |(a' : ℝ) / bigD Q m - α| ≤ δ → |(c' : ℝ) / bigD Q m - γ| ≤ δ →
        (lawLeft lam).real {ω | ε * Q m < bigger (resp lam θ ω u m a c - resp lam θ ω u m a' c')}
          ≤ ε := by
  obtain ⟨δ, Q0, m0, hδ, h⟩ := hOsc lam (9 / 20) (11 / 20)
    ⟨hl, by norm_num, by norm_num, by norm_num⟩ α γ ε hε
  refine ⟨δ, Q0, m0, hδ, fun Q m hS hQ hm0 hm1 θ u a c a' c' ha hc ha' hc' => ?_⟩
  obtain ⟨hmeas, hpres, hid⟩ := hLS lam hl
  have hD : 0 < bigD Q m := mul_pos (by positivity) (hS.pos m hm1 le_rfl)
  have near : ∀ (b : ℤ) (β : ℝ), |(b : ℝ) / bigD Q m - β| ≤ δ →
      |(b : ℝ) - β * bigD Q m| ≤ δ * bigD Q m := by
    intro b β hb
    have e : (b : ℝ) - β * bigD Q m = ((b : ℝ) / bigD Q m - β) * bigD Q m := by field_simp
    rw [e, abs_mul, abs_of_pos hD]
    exact mul_le_mul_of_nonneg_right hb hD.le
  set θ' : ℝ := θ + u * lam.rho with hθ'
  set E : Set LineEnv :=
    {ω | ε * Q m < bigger (resp lam θ' ω 0 m a c - resp lam θ' ω 0 m a' c')} with hE
  have hEm : MeasurableSet E := by
    have hd := (hmeas θ' 0 m a c).sub (hmeas θ' 0 m a' c')
    exact measurableSet_lt measurable_const
      ((measurable_fst.comp hd).abs.max (measurable_snd.comp hd).abs)
  have hset : {ω | ε * Q m < bigger (resp lam θ ω u m a c - resp lam θ ω u m a' c')}
      = trans u ⁻¹' E := by
    ext ω
    simp only [hE, mem_preimage, mem_ofPred_eq]
    rw [hid θ ω u m a c, hid θ ω u m a' c']
  have hE' : (lawLeft lam) E ≤ ENNReal.ofReal ε := by
    refine le_trans (measure_mono ?_) (h m Q hS hQ m hm0 hm1 le_rfl θ')
    intro ω hω
    exact ⟨a, c, a', c', near a α ha, near c γ hc, near a' α ha', near c' γ hc', hω⟩
  rw [hset, measureReal_def, (hpres u).measure_preimage hEm.nullMeasurableSet]
  exact ENNReal.toReal_le_of_le_ofReal hε.le hE'

/-- `critical:eq:osc` for a sequence of levels, in the units `Λ j`. -/
lemma RescaleLimitPiece_oscq (𝓜 : Set Model) (hOsc : OscStmt 𝓜) (hLS : LineShiftStmt 𝓜) {lam : Model} (hl : lam ∈ 𝓜)
    (α γ : ℝ) {η C : ℝ} (hη : 0 < η) (hC : 0 < C) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (Q : ℕ → ℕ → ℝ) (m : ℕ → ℕ) (Λ θ : ℕ → ℝ) (u a c a' c' : ℕ → ℤ),
      (∀ j k, ScalesUpTo lam (9 / 20) (11 / 20) (Q j) k) →
      Tendsto (fun j => Q j 1) atTop atTop → Tendsto m atTop atTop → (∀ j, 0 < Λ j) →
      (∀ᶠ j in atTop, Q j (m j) ≤ C * Λ j) →
      (∀ᶠ j in atTop, |(a j : ℝ) / bigD (Q j) (m j) - α| ≤ δ) →
      (∀ᶠ j in atTop, |(c j : ℝ) / bigD (Q j) (m j) - γ| ≤ δ) →
      (∀ᶠ j in atTop, |(a' j : ℝ) / bigD (Q j) (m j) - α| ≤ δ) →
      (∀ᶠ j in atTop, |(c' j : ℝ) / bigD (Q j) (m j) - γ| ≤ δ) →
      ∀ᶠ j in atTop, (lawLeft lam).real {ω | η < dist
        ((Λ j)⁻¹ • resp lam (θ j) ω (u j) (m j) (a j) (c j))
        ((Λ j)⁻¹ • resp lam (θ j) ω (u j) (m j) (a' j) (c' j))} ≤ η := by
  have hε : 0 < min η (η / C) := lt_min hη (div_pos hη hC)
  obtain ⟨δ, Q0, m0, hδ, h⟩ := RescaleLimitPiece_osc 𝓜 hOsc hLS hl α γ hε
  refine ⟨δ, hδ, ?_⟩
  intro Q m Λ θ u a c a' c' hS hQ1 hm hΛ hQC ha hc ha' hc'
  filter_upwards [hQ1.eventually_ge_atTop Q0, hm.eventually_ge_atTop (max m0 1), hQC, ha, hc,
    ha', hc'] with j h1 h2 h3 h4 h5 h6 h7
  have hm1 : 1 ≤ m j := (le_max_right _ _).trans h2
  have hQm : 0 < Q j (m j) := (hS j (m j)).pos _ hm1 le_rfl
  refine le_trans (measureReal_mono (h₂ := measure_ne_top _ _) ?_)
    ((h (Q j) (m j) (hS j (m j)) h1 ((le_max_left _ _).trans h2) hm1 (θ j) (u j) _ _ _ _
      h4 h5 h6 h7).trans (min_le_left _ _))
  intro ω hω
  rw [mem_ofPred_eq, RescaleLimitPiece_dist _ (hΛ j), lt_div_iff₀ (hΛ j)] at hω
  rw [mem_ofPred_eq]
  refine lt_of_le_of_lt ?_ hω
  calc min η (η / C) * Q j (m j) ≤ η / C * (C * Λ j) :=
        mul_le_mul (min_le_right _ _) h3 hQm.le (div_pos hη hC).le
    _ = η * Λ j := by field_simp

/-- Inputs with the same limit give responses that are close in probability. -/
lemma RescaleLimitPiece_oscclose (𝓜 : Set Model) (hOsc : OscStmt 𝓜) (hLS : LineShiftStmt 𝓜) {lam : Model} (hl : lam ∈ 𝓜)
    {α γ C : ℝ} (hC : 0 < C) {Q : ℕ → ℕ → ℝ} {m : ℕ → ℕ} {Λ θ : ℕ → ℝ} {u a c a' c' : ℕ → ℤ}
    (hS : ∀ j k, ScalesUpTo lam (9 / 20) (11 / 20) (Q j) k)
    (hQ1 : Tendsto (fun j => Q j 1) atTop atTop) (hm : Tendsto m atTop atTop)
    (hΛ : ∀ j, 0 < Λ j) (hQC : ∀ᶠ j in atTop, Q j (m j) ≤ C * Λ j)
    (ha : Tendsto (fun j => (a j : ℝ) / bigD (Q j) (m j)) atTop (𝓝 α))
    (hc : Tendsto (fun j => (c j : ℝ) / bigD (Q j) (m j)) atTop (𝓝 γ))
    (ha' : Tendsto (fun j => (a' j : ℝ) / bigD (Q j) (m j)) atTop (𝓝 α))
    (hc' : Tendsto (fun j => (c' j : ℝ) / bigD (Q j) (m j)) atTop (𝓝 γ)) :
    RescaleLimitPiece_close (lawLeft lam)
      (fun j ω => (Λ j)⁻¹ • resp lam (θ j) ω (u j) (m j) (a j) (c j))
      (fun j ω => (Λ j)⁻¹ • resp lam (θ j) ω (u j) (m j) (a' j) (c' j)) := by
  intro η hη
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hη' : 0 < min η (ε / 2) := lt_min hη (by positivity)
  obtain ⟨δ, hδ, h⟩ := RescaleLimitPiece_oscq 𝓜 hOsc hLS hl α γ hη' hC
  have near : ∀ {f : ℕ → ℝ} {β : ℝ}, Tendsto f atTop (𝓝 β) → ∀ᶠ j in atTop, |f j - β| ≤ δ := by
    intro f β hf
    have := (hf.sub_const β).abs
    rw [sub_self, abs_zero] at this
    exact this.eventually_le_const hδ
  filter_upwards [h Q m Λ θ u a c a' c' hS hQ1 hm hΛ hQC (near ha) (near hc) (near ha')
    (near hc')] with j hj
  rw [Real.dist_0_eq_abs, abs_of_nonneg measureReal_nonneg]
  refine lt_of_le_of_lt (le_trans (measureReal_mono (h₂ := measure_ne_top _ _) ?_)
    (hj.trans (min_le_right _ _))) (half_lt_self hε)
  intro ω hω
  rw [mem_ofPred_eq] at hω ⊢
  exact lt_of_le_of_lt (min_le_left _ _) hω

/-! ### The diagonal sequence -/

theorem RescaleLimitPiece_holds (𝓜 : Set Model) : RescaleLimitPiece 𝓜 := by
  intro hLF _hMF hOsc hStr _hUM hPaths hUF hNS hLS
    lam ε S hrec φ hφ Ω _ P _ F G R hfam dz hdz s hs hcontact
  have hl : lam ∈ 𝓜 := hrec.lam_mem
  have hq : UnitFn dz (qOf dz) := hUF dz hdz.cont hdz.nonneg hdz.one hdz.le_sqrt
  obtain ⟨j₀, hunit, hT⟩ := hNS lam ε S hrec φ hφ Ω P F G R hfam dz hdz
  generalize hqdef : qOf dz = q at hq hcontact hT ⊢
  set T : Scales := newScales lam S (fun i => φ (i + j₀)) with hTdef
  have hN : Tendsto T.n atTop atTop := hT.n_top
  have hNr : Tendsto (fun i => (T.n i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hNpos : ∀ i, 1 ≤ T.n i := fun i => hrec.n_pos _
  have hU : ∀ i, 0 < T.unit i := fun i => hT.pos i _ (hNpos i)
  have low_le : ∀ (i m : ℕ), 1 ≤ m → T.Q i 1 ≤ T.Q i m := by
    intro i m hm
    have h := (hT.ratio i 1 m le_rfl hm).2
    have h1 : ((1 : ℕ) : ℝ) / m ≤ 1 := by
      rw [Nat.cast_one, div_le_one (by exact_mod_cast hm)]
      exact_mod_cast hm
    have h2 := h.trans (Real.rpow_le_one (by positivity) h1 (by norm_num))
    rwa [div_le_one (hT.pos i m hm)] at h2
  have hUtop : Tendsto (fun i => T.unit i) atTop atTop :=
    tendsto_atTop_mono (fun i => low_le i _ (hNpos i)) hT.low_top
  have U1 : ∀ {α β η : ℝ}, 0 < α → 0 < η → ∀ᶠ i in atTop, ∀ m : ℕ,
      (m : ℝ) / T.n i ∈ Icc α β → |T.Q i m / T.unit i - q ((m : ℝ) / T.n i)| < η :=
    fun hα hη => RescaleLimitPiece_unif T.n hN (fun i m => T.Q i m / T.unit i) q hq.cont
      hT.conv hα hη
  have hdconv : ∀ (m : ℕ → ℕ) (l : ℝ), 0 < l →
      Tendsto (fun i => (m i : ℝ) / T.n i) atTop (𝓝 l) →
      Tendsto (fun i => dNorm lam (m i) / T.unit i) atTop (𝓝 (dz l)) := by
    intro m l hl0 hm
    have h' : Tendsto (fun j => (m (j - j₀) : ℝ) / S.n (φ j)) atTop (𝓝 l) := by
      rw [← tendsto_add_atTop_iff_nat j₀]
      refine hm.congr fun i => ?_
      rw [Nat.add_sub_cancel]
      rfl
    have := (hdz.conv (fun j => m (j - j₀)) l hl0 h').comp (tendsto_add_atTop_nat j₀)
    refine this.congr fun i => ?_
    simp only [Function.comp_apply, Nat.add_sub_cancel]
    rw [hunit]
  have U2 : ∀ {α β η : ℝ}, 0 < α → 0 < η → ∀ᶠ i in atTop, ∀ m : ℕ,
      (m : ℝ) / T.n i ∈ Icc α β → |dNorm lam m / T.unit i - dz ((m : ℝ) / T.n i)| < η :=
    fun hα hη => RescaleLimitPiece_unif T.n hN (fun i m => dNorm lam m / T.unit i) dz hdz.cont
      hdconv hα hη
  -- the subsequence of contact lengths
  have hs0 : ∀ j, (0 : ℝ) < s j := fun j => by exact_mod_cast hs j
  have hρ0 : ∀ j, dz (s j) / q (s j) ∈ Icc (1 / 2 : ℝ) 1 := by
    intro j
    have h0 := hq.pos _ (hs0 j)
    rw [mem_Icc, le_div_iff₀ h0, div_le_one h0]
    exact ⟨by linarith [hcontact j], hq.dz_le _ (hs0 j)⟩
  set v : ℕ → (ℚ → ℝ) × ℝ := fun j =>
    (fun r => if 0 < r then RescaleLimitPiece_g q (fun j => (s j : ℝ)) j r else 0,
      dz (s j) / q (s j)) with hv
  have hK : IsCompact ((Set.univ.pi fun r : ℚ =>
      Icc (0 : ℝ) (if 0 < r then RescaleLimitPiece_hi r else 0)) ×ˢ Icc (1 / 2 : ℝ) 1) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).prod isCompact_Icc
  have hvK : ∀ j, v j ∈ (Set.univ.pi fun r : ℚ =>
      Icc (0 : ℝ) (if 0 < r then RescaleLimitPiece_hi r else 0)) ×ˢ Icc (1 / 2 : ℝ) 1 := by
    intro j
    refine ⟨fun r _ => ?_, hρ0 j⟩
    simp only [hv]
    split_ifs with h
    · have h' : (0 : ℝ) < r := by exact_mod_cast h
      have hb := RescaleLimitPiece_g_bounds hq hs0 j h'
      exact ⟨(RescaleLimitPiece_lo_pos h').le.trans hb.1, hb.2⟩
    · exact ⟨le_rfl, le_rfl⟩
  obtain ⟨A, hA, τ, hτ, hvt⟩ := hK.tendsto_subseq hvK
  obtain ⟨κ, hκdef⟩ : ∃ κ, κ = A.2 := ⟨_, rfl⟩
  have hκ : 1 / 2 ≤ κ := hκdef ▸ hA.2.1
  set t : ℕ → ℝ := fun j => (s (τ j) : ℝ) with htdef
  have ht : ∀ j, 0 < t j := fun j => hs0 _
  have hrat : ∀ r : ℚ, 0 < r →
      ∃ L, Tendsto (fun j => RescaleLimitPiece_g q t j r) atTop (𝓝 L) := by
    intro r hr
    refine ⟨A.1 r, (tendsto_pi_nhds.1 hvt.fst_nhds r).congr fun j => ?_⟩
    simp only [hv, Function.comp_apply, ite_eq_left hr]
    rfl
  have hρ : Tendsto (fun j => dz (t j) / q (t j)) atTop (𝓝 κ) := hκdef ▸ hvt.snd_nhds
  set q₀ : ℝ → ℝ := fun l => limUnder atTop (fun j => RescaleLimitPiece_g q t j l) with hq₀
  have hq0 : ∀ l : ℝ, 0 < l →
      Tendsto (fun j => RescaleLimitPiece_g q t j l) atTop (𝓝 (q₀ l)) := fun l hl0 =>
    tendsto_nhds_limUnder (RescaleLimitPiece_g_cauchy hq ht hrat hl0)
  have hq0one : q₀ 1 = 1 := by
    refine tendsto_nhds_unique (hq0 1 one_pos) (tendsto_const_nhds.congr fun j => ?_)
    rw [RescaleLimitPiece_g, mul_one, div_self (hq.pos _ (ht j)).ne']
  have hq0pos : ∀ l : ℝ, 0 < l → 0 < q₀ l := fun l hl0 =>
    (RescaleLimitPiece_lo_pos hl0).trans_le (ge_of_tendsto (hq0 l hl0)
      (Eventually.of_forall fun j => (RescaleLimitPiece_g_bounds hq ht j hl0).1))
  have hq0le : ∀ r : ℝ, 1 ≤ r → q₀ r ≤ r ^ (11 / 20 : ℝ) := by
    intro r hr
    have hr0 : 0 < r := one_pos.trans_le hr
    refine le_of_tendsto (hq0 r hr0) (Eventually.of_forall fun j => ?_)
    exact (RescaleLimitPiece_g_bounds hq ht j hr0).2.trans
      (max_le (Real.rpow_le_rpow_of_exponent_le hr (by norm_num)) le_rfl)
  -- near maximal phases
  set n : ℕ → ℕ → ℕ := fun j i => ⌊t j * T.n i⌋₊ with hndef
  have hgap : ∀ j i : ℕ, ∃ θ : ℝ, dNorm lam (n j i) - T.unit i * q (t j) / (j + 1)
      < normExp (lawLeft lam) (fun ω => errZero lam θ ω (n j i)) := by
    intro j i
    have h1 := hU i
    have h2 := hq.pos _ (ht j)
    have h3 : 0 < T.unit i * q (t j) / (j + 1) := by positivity
    exact exists_lt_of_lt_ciSup (sub_lt_self (dNorm lam (n j i)) h3)
  choose ϑ hϑ using hgap
  -- the evaluations
  set sc : ℕ → Eval → Eval := fun j e => ⟨s (τ j) * e.x, s (τ j) * e.y,
    mul_lt_mul_of_pos_left e.hxy (hs (τ j)), t j * q (t j) * e.a, t j * q (t j) * e.c⟩ with hsc
  set Y : ℕ → ℕ → ℝ → Eval → LineEnv → ℝ × ℝ := fun j i θ e ω =>
    (q (t j))⁻¹ • disc lam θ S (φ (i + j₀)) (sc j e) ω with hY
  set Z : ℕ → Eval → Ω → ℝ × ℝ := fun j e ω => (q (t j))⁻¹ • val F G (sc j e) ω with hZ
  have hDm : ∀ (θ : ℝ) (S₁ : Scales) (j : ℕ) (e : Eval),
      Measurable fun ω => disc lam θ S₁ j e ω := by
    intro θ S₁ j e
    simp only [RescaleLimitPiece_disc]
    exact ((hLS lam hl).1 _ _ _ _ _).const_smul (S₁.unit j)⁻¹
  have hYm : ∀ j i θ e, Measurable (Y j i θ e) := fun j i θ e =>
    (hDm θ S (φ (i + j₀)) (sc j e)).const_smul (q (t j))⁻¹
  have hZm : ∀ j e, Measurable (Z j e) := by
    intro j e
    have h1 : Measurable fun ω => F (sc j e).x (sc j e).y (sc j e).a (sc j e).c ω :=
      (hfam.measF _ _ (sc j e).hxy).comp
        (measurable_const (a := ((sc j e).a, (sc j e).c)).prodMk measurable_id)
    have h2 : Measurable fun ω => G (sc j e).x (sc j e).y (sc j e).a (sc j e).c ω :=
      (hfam.measG _ _ (sc j e).hxy).comp
        (measurable_const (a := ((sc j e).a, (sc j e).c)).prodMk measurable_id)
    exact (h1.prodMk h2).const_smul (q (t j))⁻¹
  have hconvY : ∀ (j : ℕ) (θf : ℕ → ℝ) (k : ℕ) (e : Fin k → Eval)
      (f : (Fin k → ℝ × ℝ) →ᵇ ℝ),
      Tendsto (fun i => ∫ ω, f (fun m => Y j i (θf i) (e m) ω) ∂lawLeft lam) atTop
        (𝓝 (∫ ω, f (fun m => Z j (e m) ω) ∂P)) := by
    intro j θf k e f
    have hinj : Function.Injective fun i => φ (i + j₀) :=
      hφ.injective.comp (add_left_injective j₀)
    set θs : ℕ → ℝ := Function.extend (fun i => φ (i + j₀)) θf 0 with hθs
    have hθ : ∀ i, θs (φ (i + j₀)) = θf i := fun i => hinj.extend_apply _ _ i
    set g : (Fin k → ℝ × ℝ) →ᵇ ℝ := f.compContinuous
      ⟨fun w m => (q (t j))⁻¹ • w m, by fun_prop⟩ with hg
    have := (hfam.anyPhase θs k (fun m => sc j (e m)) g).comp (tendsto_add_atTop_nat j₀)
    refine this.congr fun i => ?_
    simp only [Function.comp_apply, hθ]
    rfl
  set μ : (j i k : ℕ) → (Fin k → Eval) → ProbabilityMeasure (Fin k → ℝ × ℝ) := fun j i k e =>
    ⟨(lawLeft lam).map (fun ω m => Y j i (ϑ j i) (e m) ω), (Measure.isProbabilityMeasure_map_iff
      (show Measurable fun ω (m : Fin k) => Y j i (ϑ j i) (e m) ω from
        Measurable.of_eval fun m => hYm _ _ _ _).aemeasurable).2 inferInstance⟩ with hμ
  set ν : (j k : ℕ) → (Fin k → Eval) → ProbabilityMeasure (Fin k → ℝ × ℝ) := fun j k e =>
    ⟨P.map (fun ω m => Z j (e m) ω), (Measure.isProbabilityMeasure_map_iff
      (show Measurable fun ω (m : Fin k) => Z j (e m) ω from
        Measurable.of_eval fun m => hZm _ _).aemeasurable).2 inferInstance⟩ with hν
  have hμint : ∀ (j i k : ℕ) (e : Fin k → Eval) (f : (Fin k → ℝ × ℝ) → ℝ), Continuous f →
      ∫ w, f w ∂(μ j i k e : Measure (Fin k → ℝ × ℝ))
        = ∫ ω, f (fun m => Y j i (ϑ j i) (e m) ω) ∂lawLeft lam := fun j i k e f hf =>
    integral_map (show Measurable fun ω (m : Fin k) => Y j i (ϑ j i) (e m) ω from
      Measurable.of_eval fun m => hYm _ _ _ _).aemeasurable
      hf.aestronglyMeasurable
  have hνint : ∀ (j k : ℕ) (e : Fin k → Eval) (f : (Fin k → ℝ × ℝ) → ℝ), Continuous f →
      ∫ w, f w ∂(ν j k e : Measure (Fin k → ℝ × ℝ))
        = ∫ ω, f (fun m => Z j (e m) ω) ∂P := fun j k e f hf =>
    integral_map (show Measurable fun ω (m : Fin k) => Z j (e m) ω from
      Measurable.of_eval fun m => hZm _ _).aemeasurable hf.aestronglyMeasurable
  have hμν : ∀ (j k : ℕ) (e : Fin k → Eval),
      Tendsto (fun i => μ j i k e) atTop (𝓝 (ν j k e)) := by
    intro j k e
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    rw [hνint j k e f f.continuous]
    exact (hconvY j (ϑ j) k e f).congr fun i => (hμint j i k e f f.continuous).symm
  let : ∀ k, PseudoMetricSpace (ProbabilityMeasure (Fin k → ℝ × ℝ)) := fun k =>
    TopologicalSpace.pseudoMetrizableSpacePseudoMetric _
  -- the levels
  have : Nonempty (Σ k : ℕ, Fin k → {p : ℚ × ℚ × ℚ × ℚ // p.1 < p.2.1}) := ⟨⟨0, Fin.elim0⟩⟩
  obtain ⟨en, hen⟩ := exists_surjective_nat
    (Σ k : ℕ, Fin k → {p : ℚ × ℚ × ℚ × ℚ // p.1 < p.2.1})
  set ev : {p : ℚ × ℚ × ℚ × ℚ // p.1 < p.2.1} → Eval := fun p =>
    ⟨p.1.1, p.1.2.1, p.2, (p.1.2.2.1 : ℝ), (p.1.2.2.2 : ℝ)⟩ with hev
  have hE : ∀ j : ℕ, ∀ᶠ i in atTop, j ≤ i ∧ j + 1 ≤ n j i ∧
      |(n j i : ℝ) / T.n i / t j - 1| ≤ 1 / (j + 1) ∧
      (n j i : ℝ) / T.n i ∈ Icc (t j / (j + 2)) (t j * (j + 2)) ∧
      (∀ m : ℕ, (m : ℝ) / T.n i ∈ Icc (t j / (j + 2)) (t j * (j + 2)) →
        |T.Q i m / T.unit i - q ((m : ℝ) / T.n i)| ≤ q (t j) / (j + 1)) ∧
      |dNorm lam (n j i) / T.unit i - dz ((n j i : ℝ) / T.n i)| ≤ q (t j) / (j + 1) ∧
      |dz ((n j i : ℝ) / T.n i) - dz (t j)| ≤ q (t j) / (j + 1) ∧
      ∀ m ∈ {m : ℕ | m ≤ j}, dist (μ j i (en m).1 (fun a => ev ((en m).2 a)))
        (ν j (en m).1 (fun a => ev ((en m).2 a))) < 1 / (j + 1) := by
    intro j
    have hfrac : Tendsto (fun i => (n j i : ℝ) / T.n i) atTop (𝓝 (t j)) :=
      (tendsto_nat_floor_mul_div_atTop (ht j).le).comp hNr
    have hntop : Tendsto (n j) atTop atTop :=
      tendsto_nat_floor_atTop.comp (hNr.const_mul_atTop (ht j))
    have hr1 : Tendsto (fun i => (n j i : ℝ) / T.n i / t j) atTop (𝓝 1) := by
      have := hfrac.div_const (t j)
      rwa [div_self (ht j).ne'] at this
    have h2 : (1 : ℝ) < j + 2 := by
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      linarith
    have hI : Icc (t j / (j + 2)) (t j * (j + 2)) ∈ 𝓝 (t j) :=
      Icc_mem_nhds (div_lt_self (ht j) h2) (lt_mul_of_one_lt_right (ht j) h2)
    have hα : 0 < t j / (j + 2) := div_pos (ht j) (one_pos.trans h2)
    have hη : 0 < q (t j) / (j + 1) := div_pos (hq.pos _ (ht j)) (by positivity)
    have hj : (0 : ℝ) < 1 / (j + 1) := by positivity
    filter_upwards [eventually_ge_atTop j, hntop.eventually_ge_atTop (j + 1),
      Metric.tendsto_nhds.1 hr1 _ hj, hfrac.eventually hI,
      U1 (β := t j * (j + 2)) hα hη, U2 (β := t j * (j + 2)) hα hη,
      Metric.tendsto_nhds.1
        (((hdz.cont.continuousAt (Ioi_mem_nhds (ht j))).tendsto).comp hfrac) _ hη,
      (Set.finite_le_nat j).eventually_all.2 fun m _ =>
        Metric.tendsto_nhds.1 (hμν j (en m).1 (fun a => ev ((en m).2 a))) _ hj]
      with i c1 c2 c3 c4 c5 c6 c7 c8
    exact ⟨c1, c2, (by rw [← Real.dist_eq]; exact c3.le), c4, fun m hm => (c5 m hm).le,
      (c6 _ c4).le, (by rw [← Real.dist_eq]; exact c7.le), c8⟩
  choose i hi using fun j => (hE j).exists
  -- the diagonal scales
  have hij : ∀ j, j ≤ i j := fun j => (hi j).1
  have hitop : Tendsto i atTop atTop := tendsto_atTop_mono hij tendsto_id
  set S' : Scales := ⟨fun j => n j (i j), fun j m => T.Q (i j) m, fun j => ϑ j (i j)⟩ with hS'def
  have hn'top : Tendsto S'.n atTop atTop :=
    tendsto_atTop_mono (fun j => (Nat.le_succ j).trans (hi j).2.1) tendsto_id
  have hn'R : Tendsto (fun j => (S'.n j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn'top
  have hn'1 : ∀ j, 1 ≤ S'.n j := fun j => le_trans (Nat.le_add_left 1 j) (hi j).2.1
  have hU' : ∀ j, 0 < S'.unit j := fun j => hT.pos (i j) _ (hn'1 j)
  have hqt : ∀ j, 0 < q (t j) := fun j => hq.pos _ (ht j)
  have hSU : ∀ i₁ m : ℕ, ScalesUpTo lam (9 / 20) (11 / 20) (T.Q i₁) m := fun i₁ _ =>
    ⟨fun m hm _ => hT.pos i₁ m hm, fun k m hk hkm _ => hT.ratio i₁ k m hk hkm,
      fun m hm _ θ => hT.moment i₁ m hm θ⟩
  have hinv : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hr1 : Tendsto (fun j => (S'.n j : ℝ) / T.n (i j) / t j) atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun j => (hi j).2.2.1) hinv
  have hQlim : ∀ (m : ℕ → ℕ) (l : ℝ), 0 < l →
      Tendsto (fun j => (m j : ℝ) / T.n (i j) / t j) atTop (𝓝 l) →
      Tendsto (fun j => T.Q (i j) (m j) / (T.unit (i j) * q (t j))) atTop (𝓝 (q₀ l)) := by
    intro m l hl0 hm
    have hg := RescaleLimitPiece_g_seq hq ht hl0 (hq0 l hl0) _ hm
    have he : Tendsto (fun j => T.Q (i j) (m j) / (T.unit (i j) * q (t j))
        - RescaleLimitPiece_g q t j ((m j : ℝ) / T.n (i j) / t j)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hinv
      filter_upwards [hm.eventually (Ioo_mem_nhds (half_lt_self hl0) (lt_two_mul_self hl0)),
        tendsto_natCast_atTop_atTop.eventually_ge_atTop (max (2 / l) (2 * l))] with j h1 h2
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      have hk : (0 : ℝ) < j + 2 := by linarith
      have h3 : 1 / ((j : ℝ) + 2) ≤ l / 2 := by
        rw [div_le_iff₀ hk]
        have h4 := (div_le_iff₀ hl0).1 ((le_max_left _ _).trans h2)
        nlinarith
      have h5 : 2 * l ≤ (j : ℝ) + 2 := by linarith [(le_max_right _ _).trans h2]
      have hN0 : (0 : ℝ) < T.n (i j) := by exact_mod_cast hNpos (i j)
      have e1 : t j * ((m j : ℝ) / T.n (i j) / t j) = (m j : ℝ) / T.n (i j) :=
        mul_div_cancel₀ _ (ht j).ne'
      have hmem : (m j : ℝ) / T.n (i j) ∈ Icc (t j / (j + 2)) (t j * (j + 2)) := by
        rw [← e1, div_eq_mul_one_div (t j)]
        exact ⟨mul_le_mul_of_nonneg_left (h3.trans h1.1.le) (ht j).le,
          mul_le_mul_of_nonneg_left (h1.2.le.trans h5) (ht j).le⟩
      have h6 := (hi j).2.2.2.2.1 (m j) hmem
      have e2 : T.Q (i j) (m j) / (T.unit (i j) * q (t j))
          - RescaleLimitPiece_g q t j ((m j : ℝ) / T.n (i j) / t j)
          = (T.Q (i j) (m j) / T.unit (i j) - q ((m j : ℝ) / T.n (i j))) / q (t j) := by
        rw [RescaleLimitPiece_g, e1, ← div_div, ← sub_div]
      rw [e2, Real.norm_eq_abs, abs_div, abs_of_pos (hqt j), div_le_iff₀ (hqt j),
        one_div_mul_eq_div]
      exact h6
    have := he.add hg
    rw [zero_add] at this
    exact this.congr fun j => sub_add_cancel _ _
  have hconvN : ∀ (m : ℕ → ℕ) (l : ℝ), Tendsto (fun j => (m j : ℝ) / S'.n j) atTop (𝓝 l) →
      Tendsto (fun j => (m j : ℝ) / T.n (i j) / t j) atTop (𝓝 l) := by
    intro m l hm
    have := hm.mul hr1
    rw [mul_one] at this
    refine this.congr fun j => ?_
    have h1 : (S'.n j : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 (hn'1 j))
    field_simp
  set lm : ℕ → ℝ := fun j => S'.unit j / (T.unit (i j) * q (t j)) with hlm
  have hlm1 : Tendsto lm atTop (𝓝 1) := by
    have := hQlim S'.n 1 one_pos hr1
    rwa [hq0one] at this
  have hconv' : ∀ (m : ℕ → ℕ) (l : ℝ), 0 < l →
      Tendsto (fun j => (m j : ℝ) / S'.n j) atTop (𝓝 l) →
      Tendsto (fun j => S'.Q j (m j) / S'.unit j) atTop (𝓝 (q₀ l)) := by
    intro m l hl0 hm
    have := (hQlim m l hl0 (hconvN m l hm)).div hlm1 one_ne_zero
    rw [div_one] at this
    refine this.congr fun j => ?_
    have h1 : T.unit (i j) * q (t j) ≠ 0 := (mul_pos (hU _) (hqt j)).ne'
    exact div_div_div_cancel_right₀ h1 _ _
  have hρ' : Tendsto (fun j => normExp (lawLeft lam) (fun ω => errZero lam (ϑ j (i j)) ω (S'.n j))
      / (T.unit (i j) * q (t j))) atTop (𝓝 κ) := by
    have he : Tendsto (fun j => normExp (lawLeft lam) (fun ω => errZero lam (ϑ j (i j)) ω (S'.n j))
        / (T.unit (i j) * q (t j)) - dz (t j) / q (t j)) atTop (𝓝 0) := by
      have h3 := hinv.const_mul 3
      rw [mul_zero] at h3
      refine squeeze_zero_norm (fun j => ?_) h3
      have hn1 := hn'1 j
      have hle : normExp (lawLeft lam) (fun ω => errZero lam (ϑ j (i j)) ω (S'.n j))
          ≤ dNorm lam (S'.n j) := by
        refine le_ciSup (f := fun θ => normExp (lawLeft lam) fun ω => errZero lam θ ω (S'.n j))
          ?_ (ϑ j (i j))
        refine ⟨T.Q (i j) (S'.n j), ?_⟩
        rintro _ ⟨θ, rfl⟩
        exact csInf_le ⟨0, fun v hv => hv.1.le⟩ ⟨hT.pos _ _ hn1, hT.moment _ _ hn1 θ⟩
      have hlt : dNorm lam (S'.n j) - T.unit (i j) * q (t j) / (j + 1)
          < normExp (lawLeft lam) (fun ω => errZero lam (ϑ j (i j)) ω (S'.n j)) := hϑ j (i j)
      have h6 : |dNorm lam (S'.n j) / T.unit (i j) - dz ((S'.n j : ℝ) / T.n (i j))|
          ≤ q (t j) / (j + 1) := (hi j).2.2.2.2.2.1
      have h7 : |dz ((S'.n j : ℝ) / T.n (i j)) - dz (t j)| ≤ q (t j) / (j + 1) :=
        (hi j).2.2.2.2.2.2.1
      have hQ0 := hqt j
      have hU0 := hU (i j)
      have hA : |dNorm lam (S'.n j) / (T.unit (i j) * q (t j)) - dz (t j) / q (t j)|
          ≤ 2 * (1 / (j + 1)) := by
        rw [← div_div, ← sub_div, abs_div, abs_of_pos hQ0, div_le_iff₀ hQ0]
        refine (abs_sub_le _ (dz ((S'.n j : ℝ) / T.n (i j))) _).trans
          ((add_le_add h6 h7).trans_eq ?_)
        ring
      have hB : normExp (lawLeft lam) (fun ω => errZero lam (ϑ j (i j)) ω (S'.n j))
          / (T.unit (i j) * q (t j)) ≤ dNorm lam (S'.n j) / (T.unit (i j) * q (t j)) :=
        div_le_div_of_nonneg_right hle (mul_pos hU0 hQ0).le
      have hC' : dNorm lam (S'.n j) / (T.unit (i j) * q (t j)) - 1 / (j + 1)
          ≤ normExp (lawLeft lam) (fun ω => errZero lam (ϑ j (i j)) ω (S'.n j))
            / (T.unit (i j) * q (t j)) := by
        have h8 := div_le_div_of_nonneg_right hlt.le (mul_pos hU0 hQ0).le
        rw [sub_div, div_div (T.unit (i j) * q (t j)),
          mul_comm ((j : ℝ) + 1) (T.unit (i j) * q (t j)), ← div_div (T.unit (i j) * q (t j)),
          div_self (mul_pos hU0 hQ0).ne'] at h8
        exact h8
      have h9 : (0 : ℝ) ≤ 1 / (j + 1) := by positivity
      have h10 := abs_le.1 hA
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [h10.1], by linarith [h10.2]⟩
    have := he.add hρ
    rw [zero_add] at this
    exact this.congr fun j => sub_add_cancel _ _
  have hS' : ScaleHyp 𝓜 lam (9 / 20) (11 / 20) κ q₀ S' :=
    { lam_mem := hl
      b_pos := hT.b_pos
      b_le := hT.b_le
      B_lt := hT.B_lt
      pos := fun j m hm => hT.pos (i j) m hm
      ratio := fun j k m => hT.ratio (i j) k m
      moment := fun j m hm θ => hT.moment (i j) m hm θ
      n_top := hn'top
      low_top := hT.low_top.comp hitop
      conv := hconv'
      norm := by
        have := hρ'.div hlm1 one_ne_zero
        rw [div_one] at this
        refine this.congr fun j => ?_
        have h1 : T.unit (i j) * q (t j) ≠ 0 := (mul_pos (hU _) (hqt j)).ne'
        exact div_div_div_cancel_right₀ h1 _ _ }
  obtain ⟨φ', hφ', Ω', mΩ', P', hP', F', G', R', hfam'⟩ := hLF lam _ _ κ q₀ S' hS'
  have hpaths := hPaths lam _ _ κ q₀ S' hS' φ' hφ' Ω' P' F' G' R' hfam'
  have hφt : Tendsto φ' atTop atTop := hφ'.tendsto_atTop
  refine ⟨fun j => τ (φ' j), hτ.comp hφ', q₀, κ, Ω', mΩ', P', hP', F', G', hpaths, hκ, hq0le,
    ?_, ?_⟩
  · intro l hl0
    have hl1 : (0 : ℝ) < l := by exact_mod_cast hl0
    exact (hq0 l hl1).comp hφt
  -- the two discrete families at the chosen levels
  set Xd : ℕ → Eval → LineEnv → ℝ × ℝ := fun j e ω => disc lam (ϑ j (i j)) S' j e ω with hXd
  have hXdm : ∀ j e, Measurable (Xd j e) := fun j e => hDm _ _ _ _
  have hXdr : ∀ j e ω, Xd j e ω = (S'.unit j)⁻¹ • resp lam (ϑ j (i j)) ω ⌊(S'.n j : ℚ) * e.x⌋
      (RescaleLimitPiece_width (S'.n j) e.x e.y) ⌊S'.inUnit j * e.a⌋ ⌊S'.inUnit j * e.c⌋ :=
    fun j e ω => RescaleLimitPiece_disc _ _ _ _ _ _
  have hYr : ∀ (j i₁ : ℕ) (θ : ℝ) (e : Eval) (ω : LineEnv), Y j i₁ θ e ω
      = (T.unit i₁ * q (t j))⁻¹ • resp lam θ ω ⌊(T.n i₁ : ℚ) * (s (τ j) * e.x)⌋
        (RescaleLimitPiece_width (T.n i₁) (s (τ j) * e.x) (s (τ j) * e.y))
        ⌊(T.n i₁ : ℝ) * T.unit i₁ * (t j * q (t j) * e.a)⌋
        ⌊(T.n i₁ : ℝ) * T.unit i₁ * (t j * q (t j) * e.c)⌋ := by
    intro j i₁ θ e ω
    have h1 : S.unit (φ (i₁ + j₀)) = T.unit i₁ := (hunit i₁).symm
    have h2 : S.inUnit (φ (i₁ + j₀)) = (T.n i₁ : ℝ) * T.unit i₁ := by
      rw [Scales.inUnit, h1]
      rfl
    simp only [hY, hsc, RescaleLimitPiece_disc, h1, h2]
    rw [smul_smul, mul_inv, mul_comm (q (t j))⁻¹]
    rfl
  have hD : ∀ (k : ℕ) (e : Fin k → Eval) (g : (Fin k → ℝ × ℝ) → ℝ), Continuous g →
      ∀ M : ℝ, (∀ w, |g w| ≤ M) →
      Tendsto (fun a => ∫ ω, g (fun m => Xd (φ' a) (e m) ω) ∂lawLeft lam) atTop
        (𝓝 (∫ ω, g (fun m => val F' G' (e m) ω) ∂P')) := fun k e g hg M hM =>
    hfam'.anyPhase S'.θ k e (BoundedContinuousFunction.ofNormedAddCommGroup g hg M
      (fun w => (Real.norm_eq_abs _).trans_le (hM w)))
  have hVm : ∀ e : Eval, Measurable fun ω => val F' G' e ω := by
    intro e
    have h1 : Measurable fun ω => F' e.x e.y e.a e.c ω :=
      (hfam'.measF _ _ e.hxy).comp (measurable_const (a := (e.a, e.c)).prodMk measurable_id)
    have h2 : Measurable fun ω => G' e.x e.y e.a e.c ω :=
      (hfam'.measG _ _ e.hxy).comp (measurable_const (a := (e.a, e.c)).prodMk measurable_id)
    exact h1.prodMk h2
  -- the integer inputs in the units of the interval
  have hinU : Tendsto (fun j => (S'.n j : ℝ) * S'.unit j) atTop atTop := by
    have h1 : Tendsto (fun j => S'.unit j) atTop atTop :=
      tendsto_atTop_mono (fun j => low_le (i j) _ (hn'1 j)) (hT.low_top.comp hitop)
    exact hn'R.atTop_mul_atTop₀ h1
  have hmtop : ∀ (m : ℕ → ℕ) (w : ℝ), 0 < w →
      Tendsto (fun j => (m j : ℝ) / S'.n j) atTop (𝓝 w) → Tendsto m atTop atTop := by
    intro m w hw hm
    refine tendsto_natCast_atTop_iff.1 ((hm.pos_mul_atTop hw hn'R).congr fun j => ?_)
    have h1 : (S'.n j : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 (hn'1 j))
    exact div_mul_cancel₀ _ h1
  have hXin : ∀ (m : ℕ → ℕ) (w : ℝ), 0 < w →
      Tendsto (fun j => (m j : ℝ) / S'.n j) atTop (𝓝 w) → ∀ b : ℝ,
      Tendsto (fun j => (⌊S'.inUnit j * b⌋ : ℝ) / bigD (T.Q (i j)) (m j)) atTop
        (𝓝 (b / (w * q₀ w))) := by
    intro m w hw hm b
    refine RescaleLimitPiece_input (Qm := fun j => T.Q (i j) (m j)) hn'R
      (Eventually.of_forall hU') hm hw (hconv' m w hw hm) (hq0pos w hw) ?_
    refine RescaleLimitPiece_err (v := fun j => (S'.n j : ℝ) * S'.unit j * b) (C := 1) hinU
      (Eventually.of_forall fun j => RescaleLimitPiece_floor_err _) ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hinU.eventually_gt_atTop 0] with j hj
    rw [mul_div_cancel_left₀ _ hj.ne']
  have hRin : ∀ (m : ℕ → ℕ) (w : ℝ), 0 < w →
      Tendsto (fun j => (m j : ℝ) / S'.n j) atTop (𝓝 w) → ∀ b : ℝ,
      Tendsto (fun j => (⌊(T.n (i j) : ℝ) * T.unit (i j) * (t j * q (t j) * b)⌋ : ℝ)
        / bigD (T.Q (i j)) (m j)) atTop (𝓝 (b / (w * q₀ w))) := by
    intro m w hw hm b
    refine RescaleLimitPiece_input (Qm := fun j => T.Q (i j) (m j)) hn'R
      (Eventually.of_forall hU') hm hw (hconv' m w hw hm) (hq0pos w hw) ?_
    refine RescaleLimitPiece_err
      (v := fun j => (T.n (i j) : ℝ) * T.unit (i j) * (t j * q (t j) * b)) (C := 1) hinU
      (Eventually.of_forall fun j => RescaleLimitPiece_floor_err _) ?_
    have := ((hr1.inv₀ one_ne_zero).mul (hlm1.inv₀ one_ne_zero)).mul_const b
    rw [inv_one, one_mul, one_mul] at this
    refine this.congr fun j => ?_
    have h1 : (S'.n j : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 (hn'1 j))
    have h2 : (T.n (i j) : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 (hNpos _))
    have h3 := (ht j).ne'
    have h4 := (hqt j).ne'
    have h5 := (hU (i j)).ne'
    have h6 := (hU' j).ne'
    simp only [hlm]
    field_simp
  have hlo : ∀ j, T.Q (i j) 1 ≤ S'.unit j := fun j => low_le (i j) _ (hn'1 j)
  have hQC : ∀ (m : ℕ → ℕ) (w : ℝ), 0 < w → Tendsto (fun j => (m j : ℝ) / S'.n j) atTop (𝓝 w) →
      ∀ᶠ j in atTop, T.Q (i j) (m j) ≤ (q₀ w + 1) * S'.unit j := by
    intro m w hw hm
    filter_upwards [(hconv' m w hw hm).eventually_le_const (lt_add_one (q₀ w))] with j hj
    rwa [div_le_iff₀ (hU' j)] at hj
  -- the record family at the chosen level is close to the limit system
  have hC : ∀ e : Eval, RescaleLimitPiece_close (lawLeft lam)
      (fun a ω => Xd (φ' a) e ω) (fun a ω => Y (φ' a) (i (φ' a)) (ϑ (φ' a) (i (φ' a))) e ω) := by
    intro e
    set w : ℝ := (e.y : ℝ) - e.x with hwdef
    have hw : 0 < w := sub_pos.2 (by exact_mod_cast e.hxy)
    set u : ℕ → ℤ := fun j => ⌊(S'.n j : ℚ) * e.x⌋ with hu
    set m : ℕ → ℕ := fun j => RescaleLimitPiece_width (S'.n j) e.x e.y with hm
    set u' : ℕ → ℤ := fun j => ⌊(T.n (i j) : ℚ) * (s (τ j) * e.x)⌋ with hu'
    set m' : ℕ → ℕ := fun j =>
      RescaleLimitPiece_width (T.n (i j)) (s (τ j) * e.x) (s (τ j) * e.y) with hm'
    have hmn : Tendsto (fun j => (m j : ℝ) / S'.n j) atTop (𝓝 w) :=
      RescaleLimitPiece_width_lim hn'top e.hxy
    have htN : ∀ j, |(S'.n j : ℝ) - t j * T.n (i j)| ≤ 1 := by
      intro j
      have h0 : 0 ≤ t j * T.n (i j) := mul_nonneg (ht j).le (Nat.cast_nonneg _)
      have h1 : (S'.n j : ℝ) ≤ t j * T.n (i j) := Nat.floor_le h0
      have h2 : t j * T.n (i j) < S'.n j + 1 := Nat.lt_floor_add_one _
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    have hmul : ∀ (j : ℕ) (z : ℝ), |(S'.n j : ℝ) * z - (T.n (i j) : ℝ) * (t j * z)| ≤ |z| := by
      intro j z
      have e1 : (S'.n j : ℝ) * z - (T.n (i j) : ℝ) * (t j * z)
          = ((S'.n j : ℝ) - t j * T.n (i j)) * z := by ring
      rw [e1, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (htN j)
    have hsmall : ∀ (d : ℕ → ℝ) (B : ℝ), (∀ j, |d j| ≤ B) →
        Tendsto (fun j => d j / S'.n j) atTop (𝓝 0) := by
      intro d B hd
      refine squeeze_zero_norm (fun j => ?_) ((tendsto_const_nhds (x := B)).div_atTop hn'R)
      rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
      exact div_le_div_of_nonneg_right (hd j) (Nat.cast_nonneg _)
    have huu : Tendsto (fun j => ((u' j - u j : ℤ) : ℝ) / S'.n j) atTop (𝓝 0) := by
      refine hsmall _ (|(e.x : ℝ)| + 2) fun j => ?_
      have h1 : |(u j : ℝ) - (S'.n j : ℝ) * e.x| ≤ 1 := by
        have h := RescaleLimitPiece_floor_err (((S'.n j : ℚ) * e.x : ℚ) : ℝ)
        rw [Rat.floor_cast] at h
        push_cast at h
        exact h
      have h2 : |(u' j : ℝ) - (T.n (i j) : ℝ) * (t j * e.x)| ≤ 1 := by
        have h := RescaleLimitPiece_floor_err (((T.n (i j) : ℚ) * (s (τ j) * e.x) : ℚ) : ℝ)
        rw [Rat.floor_cast] at h
        push_cast at h
        exact h
      have h3 := abs_le.1 (hmul j e.x)
      have h4 := abs_le.1 h1
      have h5 := abs_le.1 h2
      push_cast
      rw [abs_le]
      exact ⟨by linarith [h3.1, h3.2, h4.1, h4.2, h5.1, h5.2],
        by linarith [h3.1, h3.2, h4.1, h4.2, h5.1, h5.2]⟩
    have hmm : Tendsto (fun j => ((m' j : ℝ) - m j) / S'.n j) atTop (𝓝 0) := by
      refine hsmall _ (|w| + 2) fun j => ?_
      have h1 : |(m j : ℝ) - (S'.n j : ℝ) * w| ≤ 1 := RescaleLimitPiece_width_err _ e.hxy
      have h2 : |(m' j : ℝ) - (T.n (i j) : ℝ) * (t j * w)| ≤ 1 := by
        have h := RescaleLimitPiece_width_err (T.n (i j))
          (mul_lt_mul_of_pos_left e.hxy (hs (τ j)))
        push_cast at h
        rw [← mul_sub] at h
        exact h
      have h3 := abs_le.1 (hmul j w)
      have h4 := abs_le.1 h1
      have h5 := abs_le.1 h2
      rw [abs_le]
      exact ⟨by linarith [h3.1, h3.2, h4.1, h4.2, h5.1, h5.2],
        by linarith [h3.1, h3.2, h4.1, h4.2, h5.1, h5.2]⟩
    have hm'n : Tendsto (fun j => (m' j : ℝ) / S'.n j) atTop (𝓝 w) := by
      have := hmm.add hmn
      rw [zero_add] at this
      refine this.congr fun j => ?_
      rw [← add_div, sub_add_cancel]
    set Z1 : ℕ → LineEnv → ℝ × ℝ := fun j ω => (S'.unit j)⁻¹ • resp lam (ϑ j (i j)) ω (u' j) (m' j)
      ⌊S'.inUnit j * e.a⌋ ⌊S'.inUnit j * e.c⌋ with hZ1
    set W : ℕ → LineEnv → ℝ × ℝ := fun j ω => (S'.unit j)⁻¹ • resp lam (ϑ j (i j)) ω (u' j) (m' j)
      ⌊(T.n (i j) : ℝ) * T.unit (i j) * (t j * q (t j) * e.a)⌋
      ⌊(T.n (i j) : ℝ) * T.unit (i j) * (t j * q (t j) * e.c)⌋ with hW
    have hWm : ∀ j, Measurable (W j) := fun j =>
      ((hLS lam hl).1 _ _ _ _ _).const_smul (S'.unit j)⁻¹
    have h12 : RescaleLimitPiece_close (lawLeft lam) (fun j ω => Xd j e ω) Z1 := by
      intro η hη
      have h := hStr lam _ _ κ q₀ S' hS' e.a e.c u u' m m' w hw hmn huu hmm
        (fun j => ϑ j (i j)) η hη
      have h' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
      rw [ENNReal.toReal_zero] at h'
      refine h'.congr fun j => ?_
      refine congrArg (lawLeft lam).real ?_
      ext ω
      rw [mem_ofPred_eq, mem_ofPred_eq, dist_comm]
      simp only [hXdr, hZ1]
      rw [RescaleLimitPiece_dist _ (hU' j)]
    have h2W : RescaleLimitPiece_close (lawLeft lam) Z1 W :=
      RescaleLimitPiece_oscclose 𝓜 hOsc hLS hl (α := e.a / (w * q₀ w)) (γ := e.c / (w * q₀ w))
        (C := q₀ w + 1) (by have := hq0pos w hw; positivity) (Q := fun j => T.Q (i j))
        (fun j k => hSU (i j) k) (hT.low_top.comp hitop) (hmtop m' w hw hm'n) hU'
        (hQC m' w hw hm'n) (hXin m' w hw hm'n e.a) (hXin m' w hw hm'n e.c)
        (hRin m' w hw hm'n e.a) (hRin m' w hw hm'n e.c)
    have hXW : RescaleLimitPiece_close (lawLeft lam) (fun a ω => Xd (φ' a) e ω)
        (fun a => W (φ' a)) := fun η hη =>
      (RescaleLimitPiece_close_trans h12 h2W η hη).comp hφt
    have htight : ∀ ε > (0 : ℝ), ∃ R : ℝ, 0 < R ∧ ∀ᶠ a in atTop,
        (lawLeft lam).real {ω | R < ‖W (φ' a) ω‖} ≤ ε := by
      intro ε hε
      refine RescaleLimitPiece_tight (P := P') (Z := fun ω => val F' G' e ω)
        (fun a => hWm (φ' a)) (hVm e) (fun f hf hf1 => ?_) hε
      obtain ⟨L, hfL⟩ := hf
      refine RescaleLimitPiece_close_integral (X := fun a ω => Xd (φ' a) e ω)
        (fun a => (hXdm _ _).aestronglyMeasurable) (fun a => (hWm _).aestronglyMeasurable)
        hXW hfL hf1 ?_
      exact hD 1 (fun _ => e) (fun v => f (v 0)) (hfL.continuous.comp (continuous_apply 0)) 1
        (fun v => hf1 _)
    have hWY := RescaleLimitPiece_close_smul (μ := lawLeft lam) (W := fun a => W (φ' a))
      (c := fun a => lm (φ' a)) (hlm1.comp hφt) htight
    have heq : (fun a ω => Y (φ' a) (i (φ' a)) (ϑ (φ' a) (i (φ' a))) e ω)
        = fun a ω => lm (φ' a) • W (φ' a) ω := by
      funext a ω
      have h1 := (hU' (φ' a)).ne'
      rw [hYr, hW]
      simp only [hlm, smul_smul]
      congr 1
      field_simp
    rw [heq]
    exact RescaleLimitPiece_close_trans hXW hWY
  -- the limit laws
  set ν' : (k : ℕ) → (Fin k → Eval) → ProbabilityMeasure (Fin k → ℝ × ℝ) := fun k e =>
    ⟨P'.map (fun ω m => val F' G' (e m) ω), (Measure.isProbabilityMeasure_map_iff
      (show Measurable fun ω (m : Fin k) => val F' G' (e m) ω from
        Measurable.of_eval fun m => hVm _).aemeasurable).2 inferInstance⟩ with hν'
  have hν'int : ∀ (k : ℕ) (e : Fin k → Eval) (g : (Fin k → ℝ × ℝ) → ℝ), Continuous g →
      ∫ w, g w ∂(ν' k e : Measure (Fin k → ℝ × ℝ))
        = ∫ ω, g (fun m => val F' G' (e m) ω) ∂P' := fun k e g hg =>
    integral_map (show Measurable fun ω (m : Fin k) => val F' G' (e m) ω from
      Measurable.of_eval fun m => hVm _).aemeasurable hg.aestronglyMeasurable
  have hbdd : ∀ (k : ℕ) (g : (Fin k → ℝ × ℝ) → ℝ), (∃ C : ℝ, ∀ x y, dist (g x) (g y) ≤ C) →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ v, |g v| ≤ M := by
    intro k g ⟨C, hgC⟩
    have h0 : 0 ≤ C := dist_nonneg.trans (hgC 0 0)
    refine ⟨|g 0| + C, by positivity, fun v => ?_⟩
    have h1 := hgC v 0
    rw [Real.dist_eq] at h1
    linarith [abs_sub_abs_le_abs_sub (g v) (g 0)]
  -- rational evaluations
  have hR : ∀ (k : ℕ) (er : Fin k → {p : ℚ × ℚ × ℚ × ℚ // p.1 < p.2.1}),
      Tendsto (fun a => ν (φ' a) k (fun l => ev (er l))) atTop
        (𝓝 (ν' k (fun l => ev (er l)))) := by
    intro k er
    obtain ⟨m0, hm0⟩ := hen ⟨k, er⟩
    have hd : Tendsto (fun j => dist (μ j (i j) k (fun l => ev (er l)))
        (ν j k (fun l => ev (er l)))) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hinv
      filter_upwards [eventually_ge_atTop m0] with j hj
      have := (hi j).2.2.2.2.2.2.2 m0 hj
      rw [hm0] at this
      exact this.le
    refine Filter.Tendsto.congr_dist (f₁ := fun a => μ (φ' a) (i (φ' a)) k (fun l => ev (er l)))
      ?_ (hd.comp hφt)
    rw [tendsto_iff_forall_lipschitz_integral_tendsto]
    intro g hg ⟨L, hgL⟩
    obtain ⟨M, _, hM⟩ := hbdd k g hg
    rw [hν'int k _ g hgL.continuous]
    have hXm : ∀ a, Measurable fun ω (l : Fin k) => Xd (φ' a) (ev (er l)) ω := fun a =>
      Measurable.of_eval fun l => hXdm _ _
    have hYm' : ∀ a, Measurable fun ω (l : Fin k) =>
        Y (φ' a) (i (φ' a)) (ϑ (φ' a) (i (φ' a))) (ev (er l)) ω := fun a =>
      Measurable.of_eval fun l => hYm _ _ _ _
    have := RescaleLimitPiece_close_integral (μ := lawLeft lam)
      (X := fun a ω (l : Fin k) => Xd (φ' a) (ev (er l)) ω)
      (Y := fun a ω (l : Fin k) => Y (φ' a) (i (φ' a)) (ϑ (φ' a) (i (φ' a))) (ev (er l)) ω)
      (fun a => (hXm a).aestronglyMeasurable) (fun a => (hYm' a).aestronglyMeasurable)
      (RescaleLimitPiece_close_pi fun l => hC (ev (er l))) hgL hM
      (hD k (fun l => ev (er l)) g hgL.continuous M hM)
    exact this.congr fun a => (hμint _ _ k _ g hgL.continuous).symm
  -- real inputs
  have hO : ∀ (e : Eval) (η : ℝ), 0 < η → ∃ ar cr : ℚ,
      (∀ᶠ j in atTop, ∀ᶠ i₁ in atTop, (lawLeft lam).real {ω | η < dist
        (Y j i₁ (ϑ j i₁) ⟨e.x, e.y, e.hxy, ar, cr⟩ ω) (Y j i₁ (ϑ j i₁) e ω)} ≤ η) ∧
      (∀ᶠ j in atTop, (lawLeft lam).real {ω | η < dist
        (Xd j ⟨e.x, e.y, e.hxy, ar, cr⟩ ω) (Xd j e ω)} ≤ η) := by
    intro e η hη
    set w : ℝ := (e.y : ℝ) - e.x with hwdef
    have hw : 0 < w := sub_pos.2 (by exact_mod_cast e.hxy)
    have hc0 : 0 < q₀ w := hq0pos w hw
    have hwc : 0 < w * q₀ w := mul_pos hw hc0
    obtain ⟨δ, hδ, h⟩ := RescaleLimitPiece_oscq 𝓜 hOsc hLS hl (e.a / (w * q₀ w))
      (e.c / (w * q₀ w)) hη (show 0 < q₀ w + 1 by positivity)
    have hrat' : ∀ b : ℝ, ∃ r : ℚ, |(r : ℝ) / (w * q₀ w) - b / (w * q₀ w)| < δ := by
      intro b
      obtain ⟨r, h1, h2⟩ := exists_rat_btwn (lt_add_of_pos_right b (mul_pos hδ hwc))
      refine ⟨r, ?_⟩
      rw [← sub_div, abs_div, abs_of_pos hwc, abs_of_pos (sub_pos.2 h1), div_lt_iff₀ hwc]
      linarith
    obtain ⟨ar, har⟩ := hrat' e.a
    obtain ⟨cr, hcr⟩ := hrat' e.c
    refine ⟨ar, cr, ?_, ?_⟩
    · have hg : Tendsto (fun j => RescaleLimitPiece_g q t j w) atTop (𝓝 (q₀ w)) := hq0 w hw
      have hlim : ∀ b β : ℝ, |b / (w * q₀ w) - β| < δ →
          ∀ᶠ j in atTop, |b / (w * RescaleLimitPiece_g q t j w) - β| < δ := fun b β hb =>
        (((tendsto_const_nhds.div (hg.const_mul w) hwc.ne').sub_const β).abs).eventually_lt_const hb
      have hself : ∀ b : ℝ, |b - b| < δ := fun b => by rwa [sub_self, abs_zero]
      filter_upwards [hlim ar _ har, hlim cr _ hcr, hlim e.a _ (hself _), hlim e.c _ (hself _),
        hg.eventually_lt_const (lt_add_one (q₀ w))] with j h1 h2 h3 h4 h5
      set g := RescaleLimitPiece_g q t j w with hgdef
      have hg0 : 0 < g :=
        (RescaleLimitPiece_lo_pos hw).trans_le (RescaleLimitPiece_g_bounds hq ht j hw).1
      set m : ℕ → ℕ := fun i₁ =>
        RescaleLimitPiece_width (T.n i₁) (s (τ j) * e.x) (s (τ j) * e.y) with hm
      have htw : 0 < t j * w := mul_pos (ht j) hw
      have hmn : Tendsto (fun i₁ => (m i₁ : ℝ) / T.n i₁) atTop (𝓝 (t j * w)) := by
        have h := RescaleLimitPiece_width_lim hN (mul_lt_mul_of_pos_left e.hxy (hs (τ j)))
        push_cast at h
        rw [← mul_sub] at h
        exact h
      have hmt : Tendsto m atTop atTop := by
        refine tendsto_natCast_atTop_iff.1 ((hmn.pos_mul_atTop htw hNr).congr fun i₁ => ?_)
        have h1 : (T.n i₁ : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 (hNpos i₁))
        exact div_mul_cancel₀ _ h1
      have hΛ : ∀ i₁, 0 < T.unit i₁ * q (t j) := fun i₁ => mul_pos (hU _) (hqt j)
      have hQm : Tendsto (fun i₁ => T.Q i₁ (m i₁) / (T.unit i₁ * q (t j))) atTop (𝓝 g) := by
        have h := (hT.conv m (t j * w) htw hmn).div_const (q (t j))
        have e1 : q (t j * w) / q (t j) = g := rfl
        rw [e1] at h
        exact h.congr fun i₁ => div_div _ _ _
      have hNU : Tendsto (fun i₁ => (T.n i₁ : ℝ) * (T.unit i₁ * q (t j))) atTop atTop :=
        hNr.atTop_mul_atTop₀ (hUtop.atTop_mul_const (hqt j))
      have hin : ∀ b : ℝ, Tendsto
          (fun i₁ => (⌊(T.n i₁ : ℝ) * T.unit i₁ * (t j * q (t j) * b)⌋ : ℝ)
            / bigD (T.Q i₁) (m i₁)) atTop (𝓝 (b / (w * g))) := by
        intro b
        have hA : Tendsto (fun i₁ => (⌊(T.n i₁ : ℝ) * T.unit i₁ * (t j * q (t j) * b)⌋ : ℝ)
            / ((T.n i₁ : ℝ) * (T.unit i₁ * q (t j)))) atTop (𝓝 (t j * b)) := by
          refine RescaleLimitPiece_err
            (v := fun i₁ => (T.n i₁ : ℝ) * T.unit i₁ * (t j * q (t j) * b)) (C := 1) hNU
            (Eventually.of_forall fun i₁ => RescaleLimitPiece_floor_err _) ?_
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hNU.eventually_gt_atTop 0] with i₁ hi₁
          rw [eq_div_iff hi₁.ne']
          ring
        have := RescaleLimitPiece_input (Qm := fun i₁ => T.Q i₁ (m i₁))
          (Λ := fun i₁ => T.unit i₁ * q (t j)) hNr (Eventually.of_forall hΛ) hmn htw hQm hg0 hA
        have e1 : t j * b / (t j * w * g) = b / (w * g) := by
          rw [mul_assoc, mul_div_mul_left _ _ (ht j).ne']
        rw [e1] at this
        exact this
      have near : ∀ {f : ℕ → ℝ} {β γ : ℝ}, Tendsto f atTop (𝓝 β) → |β - γ| < δ →
          ∀ᶠ i₁ in atTop, |f i₁ - γ| ≤ δ := fun hf hb =>
        ((hf.sub_const _).abs).eventually_le_const hb
      have hQle : ∀ᶠ i₁ in atTop, T.Q i₁ (m i₁) ≤ (q₀ w + 1) * (T.unit i₁ * q (t j)) := by
        filter_upwards [hQm.eventually_le_const h5] with i₁ hi₁
        rwa [div_le_iff₀ (hΛ i₁)] at hi₁
      have := h (fun i₁ => T.Q i₁) m (fun i₁ => T.unit i₁ * q (t j)) (ϑ j)
        (fun i₁ => ⌊(T.n i₁ : ℚ) * (s (τ j) * e.x)⌋) _ _ _ _ (fun i₁ k => hSU i₁ k) hT.low_top
        hmt hΛ hQle (near (hin ar) h1) (near (hin cr) h2) (near (hin e.a) h3)
        (near (hin e.c) h4)
      refine this.mono fun i₁ hi₁ => ?_
      simp only [hYr]
      exact hi₁
    · set m : ℕ → ℕ := fun j => RescaleLimitPiece_width (S'.n j) e.x e.y with hm
      have hmn : Tendsto (fun j => (m j : ℝ) / S'.n j) atTop (𝓝 w) :=
        RescaleLimitPiece_width_lim hn'top e.hxy
      have near : ∀ {f : ℕ → ℝ} {β γ : ℝ}, Tendsto f atTop (𝓝 β) → |β - γ| < δ →
          ∀ᶠ j in atTop, |f j - γ| ≤ δ := fun hf hb =>
        ((hf.sub_const _).abs).eventually_le_const hb
      have hself : ∀ b : ℝ, |b - b| < δ := fun b => by rwa [sub_self, abs_zero]
      have := h (fun j => T.Q (i j)) m (fun j => S'.unit j) (fun j => ϑ j (i j))
        (fun j => ⌊(S'.n j : ℚ) * e.x⌋) _ _ _ _ (fun j k => hSU (i j) k)
        (hT.low_top.comp hitop) (hmtop m w hw hmn) hU' (hQC m w hw hmn)
        (near (hXin m w hw hmn ar) har) (near (hXin m w hw hmn cr) hcr)
        (near (hXin m w hw hmn e.a) (hself _)) (near (hXin m w hw hmn e.c) (hself _))
      refine this.mono fun j hj => ?_
      simp only [hXdr]
      exact hj
  -- conclusion
  intro k e f
  have hZval : ∀ (j : ℕ) (e₁ : Eval) (ω : Ω),
      val (rescale F (s (τ j)) (q (s (τ j)))) (rescale G (s (τ j)) (q (s (τ j)))) e₁ ω
        = Z j e₁ ω := by
    intro j e₁ ω
    simp only [val, rescale, hZ, hsc, Prod.smul_mk, smul_eq_mul, div_eq_inv_mul]
    rfl
  have hfin : Tendsto (fun a => ν (φ' a) k e) atTop (𝓝 (ν' k e)) := by
    rw [tendsto_iff_forall_lipschitz_integral_tendsto]
    intro g hg ⟨L, hgL⟩
    obtain ⟨M, hM0, hM⟩ := hbdd k g hg
    rw [hν'int k e g hgL.continuous, Metric.tendsto_nhds]
    intro ε hε
    set η : ℝ := ε / (4 * (L + 2 * M + 1)) with hηdef
    have hη : 0 < η := by positivity
    have hk : (0 : ℝ) < k + 1 := by positivity
    have hη' : 0 < η / (k + 1) := div_pos hη hk
    choose ar cr hrec' hdiag using fun l => hO (e l) _ hη'
    set er : Fin k → {p : ℚ × ℚ × ℚ × ℚ // p.1 < p.2.1} :=
      fun l => ⟨((e l).x, (e l).y, ar l, cr l), (e l).hxy⟩ with her
    have hpi : ∀ X X' : Fin k → LineEnv → ℝ × ℝ,
        (∀ l, (lawLeft lam).real {ω | η / (k + 1) < dist (X l ω) (X' l ω)} ≤ η / (k + 1)) →
        (lawLeft lam).real {ω | η < dist (fun l => X l ω) (fun l => X' l ω)} ≤ η := by
      intro X X' h
      have hsub : {ω | η < dist (fun l => X l ω) (fun l => X' l ω)}
          ⊆ ⋃ l, {ω | η / (k + 1) < dist (X l ω) (X' l ω)} := by
        intro ω hω
        rw [mem_iUnion]
        by_contra hc
        simp only [mem_ofPred_eq, not_exists, not_lt] at hc hω
        have h1 : η / (k + 1) ≤ η := div_le_self hη.le (by linarith [Nat.cast_nonneg (α := ℝ) k])
        exact hω.not_ge ((dist_pi_le_iff hη.le).2 fun l => (hc l).trans h1)
      refine (measureReal_mono (h₂ := measure_ne_top _ _) hsub).trans
        ((measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun l _ => h l).trans ?_))
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_div_assoc,
        div_le_iff₀ hk]
      nlinarith
    have hsmall : (L : ℝ) * η + 2 * M * η ≤ ε / 4 := by
      have h1 : 0 < 4 * ((L : ℝ) + 2 * M + 1) := by positivity
      have h2 : η * (4 * ((L : ℝ) + 2 * M + 1)) = ε := div_mul_cancel₀ _ h1.ne'
      nlinarith
    have hbound : ∀ X X' : LineEnv → Fin k → ℝ × ℝ, Measurable X → Measurable X' →
        (lawLeft lam).real {ω | η < dist (X ω) (X' ω)} ≤ η →
        |∫ ω, g (X ω) ∂lawLeft lam - ∫ ω, g (X' ω) ∂lawLeft lam| ≤ ε / 4 :=
      fun X X' hX hX' h => (RescaleLimitPiece_integral_diff hX.aestronglyMeasurable
        hX'.aestronglyMeasurable hgL hM hη.le h).trans hsmall
    set g' : (Fin k → ℝ × ℝ) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup g
      hgL.continuous M (fun v => (Real.norm_eq_abs _).trans_le (hM v)) with hg'
    have h1 : ∀ᶠ j in atTop, |∫ ω, g (fun l => Z j (ev (er l)) ω) ∂P
        - ∫ ω, g (fun l => Z j (e l) ω) ∂P| ≤ ε / 4 := by
      filter_upwards [eventually_all.2 hrec'] with j hj
      refine le_of_tendsto ((hconvY j (ϑ j) k (fun l => ev (er l)) g').sub
        (hconvY j (ϑ j) k e g')).abs ?_
      filter_upwards [eventually_all.2 hj] with i₁ hi₁
      exact hbound _ _ (Measurable.of_eval fun l => hYm _ _ _ _)
        (Measurable.of_eval fun l => hYm _ _ _ _) (hpi _ _ hi₁)
    have h2 : ∀ᶠ j in atTop, |∫ ω, g (fun l => Xd j (ev (er l)) ω) ∂lawLeft lam
        - ∫ ω, g (fun l => Xd j (e l) ω) ∂lawLeft lam| ≤ ε / 4 := by
      filter_upwards [eventually_all.2 hdiag] with j hj
      exact hbound _ _ (Measurable.of_eval fun l => hXdm _ _)
        (Measurable.of_eval fun l => hXdm _ _) (hpi _ _ hj)
    have h3 : |∫ ω, g (fun l => val F' G' (ev (er l)) ω) ∂P'
        - ∫ ω, g (fun l => val F' G' (e l) ω) ∂P'| ≤ ε / 4 :=
      le_of_tendsto ((hD k (fun l => ev (er l)) g hgL.continuous M hM).sub
        (hD k e g hgL.continuous M hM)).abs (hφt.eventually h2)
    have h4 : Tendsto (fun a => ∫ ω, g (fun l => Z (φ' a) (ev (er l)) ω) ∂P) atTop
        (𝓝 (∫ ω, g (fun l => val F' G' (ev (er l)) ω) ∂P')) := by
      have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 (hR k er) g'
      have e1 : ∫ v, g' v ∂(ν' k (fun l => ev (er l)) : Measure (Fin k → ℝ × ℝ))
          = ∫ ω, g (fun l => val F' G' (ev (er l)) ω) ∂P' := hν'int k _ g hgL.continuous
      rw [e1] at h
      exact h.congr fun a => hνint _ k _ g hgL.continuous
    filter_upwards [Metric.tendsto_nhds.1 h4 (ε / 4) (by positivity), hφt.eventually h1]
      with a ha hb
    rw [hνint _ k _ g hgL.continuous]
    rw [Real.dist_eq] at ha ⊢
    have t1 := abs_le.1 hb
    have t2 := abs_le.1 h3
    have t3 := abs_lt.1 ha
    rw [abs_lt]
    exact ⟨by linarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2],
      by linarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2]⟩
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hfin f
  rw [hν'int k e f f.continuous] at h
  refine h.congr fun a => ?_
  rw [hνint _ k _ f f.continuous]
  simp only [hZval]

#print axioms RescaleLimitPiece_holds

end ArwHyper.Lengths
