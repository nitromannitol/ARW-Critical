import D4.Pieces.Scales
import D4.Proofs.Shared.KernelBasic
import LatticeProb.Gauss.BrownianCont
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

namespace P05

/-! ### Path events at countably many times -/

/-- The rationals up to `t`, and `t`. -/
def times (t : ℝ≥0) : Set ℝ≥0 := {q | q ≤ t ∧ (q = t ∨ ∃ r : ℚ, (r : ℝ) = q)}

lemma times_countable (t : ℝ≥0) : (times t).Countable := by
  refine Set.Countable.mono (s₂ := insert t (Set.range fun r : ℚ => (r : ℝ).toNNReal)) ?_
    ((Set.countable_range _).insert t)
  rintro q ⟨-, h | ⟨r, hr⟩⟩
  · exact Set.mem_insert_iff.2 (Or.inl h)
  · exact Set.mem_insert_of_mem _ ⟨r, by simp [hr]⟩

lemma self_mem_times (t : ℝ≥0) : t ∈ times t := ⟨le_rfl, Or.inl rfl⟩

lemma forall_le_iff_times {f : ℝ≥0 → ℝ} (hf : Continuous f) (t : ℝ≥0) (c : ℝ) :
    (∀ s ≤ t, f s ≤ c) ↔ ∀ q ∈ times t, f q ≤ c := by
  refine ⟨fun h q hq => h q hq.1, fun h s hs => ?_⟩
  rcases eq_or_lt_of_le hs with rfl | hst
  · exact h _ (self_mem_times _)
  by_contra hc
  rw [not_le] at hc
  have hopen : IsOpen {x | c < f x} := isOpen_lt continuous_const hf
  obtain ⟨u, hsu, hu⟩ : ∃ u, s < u ∧ Set.Ico s u ⊆ {x | c < f x} :=
    exists_Ico_subset_of_mem_nhds (hopen.mem_nhds hc) ⟨t, hst⟩
  have hlt : (s : ℝ) < min (u : ℝ) t :=
    lt_min (NNReal.coe_lt_coe.2 hsu) (NNReal.coe_lt_coe.2 hst)
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hlt
  have hr0 : (0 : ℝ) ≤ r := le_trans s.coe_nonneg hr1.le
  set q : ℝ≥0 := ⟨r, hr0⟩ with hq
  have hqs : s ≤ q := NNReal.coe_le_coe.1 (show (s : ℝ) ≤ r from hr1.le)
  have hqu : q < u := NNReal.coe_lt_coe.1 (show (r : ℝ)
      < u from lt_of_lt_of_le hr2 (min_le_left _ _))
  have hqt : q ≤ t :=
    NNReal.coe_le_coe.1 (show (r : ℝ) ≤ t from (lt_of_lt_of_le hr2 (min_le_right _ _)).le)
  have h1 := h q ⟨hqt, Or.inr ⟨r, rfl⟩⟩
  have h2 : c < f q := hu ⟨hqs, hqu⟩
  linarith

/-! ### Laws of centred Gaussian processes with the Brownian covariance -/

open ProbabilityTheory.BrownianReal WithLp in
lemma restrict_law {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (I : Finset ℝ≥0) (hm : ∀ s, Measurable (X s))
    (hg : HasGaussianLaw (fun ω => I.restrict (X · ω)) P) (h2 : ∀ s, ∫ ω, X s ω ∂P = 0)
    (h3 : ∀ s ∈ I, ∀ t ∈ I, s ≤ t → covariance (X s) (X t) P = s) :
    P.map (fun ω => I.restrict (X · ω)) = BrownianReal.projectiveFamily I := by
  apply (MeasurableEquiv.toLp 2 (_ → ℝ)).map_measurableEquiv_injective
  rw [MeasurableEquiv.coe_toLp, ← PiLp.coe_symm_continuousLinearEquiv 2 ℝ]
  have := hg.isGaussian_map
  apply IsGaussian.ext
  · rw [integral_map, integral_map, integral_map]
    · simp only [id_eq]
      rw [ContinuousLinearEquiv.integral_comp_id_comm,
        ContinuousLinearEquiv.integral_comp_comm]
      simp only [PiLp.continuousLinearEquiv_symm_apply, integral_id_projectiveFamily,
        WithLp.toLp_zero, WithLp.toLp_eq_zero]
      congr with i
      rw [eval_integral]
      · simpa using h2 _
      · exact fun j => (hg.eval j).integrable
    any_goals fun_prop
    exact (Measurable.of_eval fun i => hm _).aemeasurable
  · rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_of_isSymm isPosSemidef_covarianceBilin.isSymm
      isPosSemidef_covarianceBilin.isSymm fun x => ?_
    simp only [ContinuousLinearMap.toBilinForm_apply]
    rw [PiLp.coe_symm_continuousLinearEquiv, covarianceBilin_apply_pi, covarianceBilin_apply_pi]
    · congrm ∑ i, ∑ j, _ * ?_
      rw [covariance_eval_projectiveFamily, covariance_map]
      · wlog hij : i.1 ≤ j.1 generalizing i j
        · rw [covariance_comm, this j i (le_of_not_ge hij), min_comm]
        rw [min_eq_left hij]
        exact h3 i i.2 j j.2 hij
      any_goals exact Measurable.aestronglyMeasurable (by fun_prop)
      exact (Measurable.of_eval fun i => hm _).aemeasurable
    · exact fun i => (IsGaussian.hasGaussianLaw_id.eval i).memLp_two
    · exact fun i => (hg.isGaussian_map.hasGaussianLaw_id.eval i).memLp_two

lemma law_times {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (W : ℝ≥0 → Ω → ℝ) (B : ℝ≥0 → Ω' → ℝ) (t : ℝ≥0) (hm : ∀ s, Measurable (W s))
    (hBm : ∀ s, Measurable (B s)) (hg : IsGaussianProcess W P) (h2 : ∀ s, ∫ ω, W s ω ∂P = 0)
    (h3 : ∀ s s', s ≤ s' → s' ≤ t → covariance (W s) (W s') P = s)
    (hB : IsPreBrownianReal B P') :
    P.map (fun ω (q : times t) => W q ω) = P'.map (fun ω (q : times t) => B q ω) := by
  classical
  have hX : AEMeasurable (fun ω (q : times t) => W q ω) P :=
    (Measurable.of_eval fun q : times t => hm q).aemeasurable
  have hY : AEMeasurable (fun ω (q : times t) => B q ω) P' :=
    (Measurable.of_eval fun q : times t => hBm q).aemeasurable
  have hfin : (fun I : Finset (times t) => P.map (fun ω => I.restrict (fun q : times t => W q ω)))
      = fun I => P'.map (fun ω => I.restrict (fun q : times t => B q ω)) := by
    funext I
    set J : Finset ℝ≥0 := I.map (Function.Embedding.subtype _) with hJ
    have hmem : ∀ i : I, (i.1.1 : ℝ≥0) ∈ J := fun i => Finset.mem_map.2 ⟨i.1, i.2, rfl⟩
    let r : (J → ℝ) → (I → ℝ) := fun w i => w ⟨_, hmem i⟩
    have hr : Measurable r := Measurable.of_eval fun i => measurable_pi_apply _
    have hJt : ∀ s ∈ J, s ≤ t := by
      intro s hs
      obtain ⟨q, -, rfl⟩ := Finset.mem_map.1 hs
      exact q.2.1
    have h1 := restrict_law W J hm (hg.hasGaussianLaw J) h2
      (fun s _ s' hs' h => h3 s s' h (hJt s' hs'))
    have h4 := hB.hasLaw J
    have hWJ : Measurable (fun ω => J.restrict (W · ω)) := Measurable.of_eval fun i => hm _
    have hBJ : Measurable (fun ω => J.restrict (B · ω)) := Measurable.of_eval fun i => hBm _
    have e1 : (fun ω => I.restrict (fun q : times t => W q ω))
        = r ∘ (fun ω => J.restrict (W · ω)) := rfl
    have e2 : (fun ω => I.restrict (fun q : times t => B q ω))
        = r ∘ (fun ω => J.restrict (B · ω)) := rfl
    rw [e1, e2, ← Measure.map_map hr hWJ, ← Measure.map_map hr hBJ, h1, h4.map_eq]
  have l1 := isProjectiveLimit_map (X := fun q : times t => W q) hX
  have l2 := isProjectiveLimit_map (X := fun q : times t => B q) hY
  rw [hfin] at l1
  exact l1.unique l2

/-- The killed density, for any centred Gaussian process with continuous paths and the
Brownian covariance on `[0, t]`. -/
lemma killed (h3 : P03_killed) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (hm : ∀ s, Measurable (W s))
    (_hcont : ∀ ω, Continuous fun s => W s ω) (hg : IsGaussianProcess W P)
    (h2 : ∀ s, ∫ ω, W s ω ∂P = 0)
    (hcov : ∀ s s', s ≤ s' → s' ≤ t → covariance (W s) (W s') P = s)
    (a c : ℝ) (hc : 0 < c) (ht : 0 < t) (g : ℝ → ℝ≥0∞) (hgm : Measurable g) :
    ∫⁻ ω in {ω | ∀ q ∈ times t, W q ω - a * q ≤ c}, g (c + a * t - W t ω) ∂P =
      ∫⁻ r in Set.Ioi 0,
        ENNReal.ofReal (Real.exp (a * (r - c) - a ^ 2 * t / 2) * killedDensity t c r) * g r := by
  obtain ⟨Ω', mΩ', P', B, hBm, hB⟩ := LatticeProb.exists_isBrownianReal
  have hP' : IsProbabilityMeasure P' := by
    have h0 := hB.hasLaw ∅
    constructor
    have := congrArg (fun m : Measure _ => m Set.univ) h0.map_eq
    rw [Measure.map_apply_of_aemeasurable h0.aemeasurable MeasurableSet.univ,
      Set.preimage_univ] at this
    rw [this]
    exact measure_univ
  rw [← h3 Ω' P' B hB a c t hc ht g hgm]
  have hlaw := law_times W B t hm hBm hg h2 hcov hB.toIsPreBrownianReal
  set E : Set (times t → ℝ) := {w | ∀ q : times t, w q - a * (q : ℝ≥0) ≤ c} with hE
  have hEm : MeasurableSet E := by
    have : Countable (times t) := (times_countable t).to_subtype
    have : E = ⋂ q : times t, {w | w q - a * (q : ℝ≥0) ≤ c} := by
      ext w; simp [hE]
    rw [this]
    exact .iInter fun q => measurableSet_le (by fun_prop) measurable_const
  set Φ : (times t → ℝ) → ℝ≥0∞ :=
    E.indicator fun w => g (c + a * t - w ⟨t, self_mem_times t⟩) with hΦ
  have hΦm : Measurable Φ := (hgm.comp (by fun_prop)).indicator hEm
  have hXm : Measurable (fun ω (q : times t) => W q ω) :=
    Measurable.of_eval fun q : times t => hm q
  have hYm : Measurable (fun ω (q : times t) => B q ω) :=
    Measurable.of_eval fun q : times t => hBm q
  have hW : MeasurableSet {ω | ∀ q ∈ times t, W q ω - a * q ≤ c} := by
    have : {ω | ∀ q ∈ times t, W q ω - a * q ≤ c} = (fun ω (q : times t) => W q ω) ⁻¹' E := by
      ext ω; simp [hE]
    rw [this]; exact hXm hEm
  have e1 : ∫⁻ ω in {ω | ∀ q ∈ times t, W q ω - a * q ≤ c}, g (c + a * t - W t ω) ∂P
      = ∫⁻ ω, Φ (fun q : times t => W q ω) ∂P := by
    rw [← lintegral_indicator hW]
    refine lintegral_congr fun ω => ?_
    have hiff : ω ∈ {ω | ∀ q ∈ times t, W q ω - a * q ≤ c} ↔ (fun q : times t => W q ω) ∈ E :=
      ⟨fun h q => h q q.2, fun h q hq => h ⟨q, hq⟩⟩
    by_cases h : ω ∈ {ω | ∀ q ∈ times t, W q ω - a * q ≤ c}
    · rw [Set.indicator_of_mem h, hΦ, Set.indicator_of_mem (hiff.1 h)]
    · rw [Set.indicator_of_notMem h, hΦ, Set.indicator_of_notMem (mt hiff.2 h)]
  have hsetB : ∀ᵐ ω ∂P', (ω ∈ {ω | ∀ s ≤ t, B s ω - a * s ≤ c} ↔
      (fun q : times t => B q ω) ∈ E) := by
    filter_upwards [hB.cont] with ω hω
    have := forall_le_iff_times (f := fun s : ℝ≥0 => B s ω - a * s) (by fun_prop) t c
    exact this.trans ⟨fun h q => h q q.2, fun h q hq => h ⟨q, hq⟩⟩
  have e2 : ∫⁻ ω in {ω | ∀ s ≤ t, B s ω - a * s ≤ c}, g (c + a * t - B t ω) ∂P'
      = ∫⁻ ω, Φ (fun q : times t => B q ω) ∂P' := by
    have hset : {ω | ∀ s ≤ t, B s ω - a * s ≤ c}
        =ᵐ[P'] (fun ω (q : times t) => B q ω) ⁻¹' E := by
      filter_upwards [hsetB] with ω hω
      exact propext hω
    rw [setLIntegral_congr hset, ← lintegral_indicator (hYm hEm)]
    rfl
  rw [e1, e2, ← lintegral_map hΦm hXm, ← lintegral_map hΦm hYm, hlaw]

/-! ### The two Brownian estimates -/

lemma rpow_32 {x : ℝ} (hx : 0 < x) : x ^ (-(3 : ℝ) / 2) = (x * Real.sqrt x)⁻¹ := by
  rw [show -(3 : ℝ) / 2 = -(1 + 1 / 2) by ring, Real.rpow_neg hx.le, Real.rpow_add hx,
    Real.rpow_one, Real.sqrt_eq_rpow]

lemma one_le_of_le_one {l : ℝ} (hl : 0 ≤ l) (h1 : l ≤ 1) : 1 ≤ 3 * (1 + l) ^ (-(3 : ℝ) / 2) := by
  have hx : (0 : ℝ) < 1 + l := by linarith
  have hs : Real.sqrt (1 + l) ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; nlinarith
  have hp : (1 + l) * Real.sqrt (1 + l) ≤ 3 := by
    calc (1 + l) * Real.sqrt (1 + l) ≤ 2 * (3 / 2) :=
          mul_le_mul (by linarith) hs (Real.sqrt_nonneg _) (by norm_num)
      _ = 3 := by norm_num
  have hpos : 0 < (1 + l) * Real.sqrt (1 + l) := mul_pos hx (Real.sqrt_pos.2 hx)
  rw [rpow_32 hx, ← div_eq_mul_inv, le_div_iff₀ hpos]
  linarith

lemma rpow_le_of_one_le {l : ℝ} (h1 : 1 ≤ l) :
    l ^ (-(3 : ℝ) / 2) ≤ 3 * (1 + l) ^ (-(3 : ℝ) / 2) := by
  have hl : (0 : ℝ) < l := by linarith
  have hx : (0 : ℝ) < 1 + l := by linarith
  have hs : Real.sqrt (1 + l) ≤ 3 / 2 * Real.sqrt l := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hl.le]
    nlinarith
  have hp : (1 + l) * Real.sqrt (1 + l) ≤ 3 * (l * Real.sqrt l) := by
    calc (1 + l) * Real.sqrt (1 + l) ≤ (2 * l) * (3 / 2 * Real.sqrt l) :=
          mul_le_mul (by linarith) hs (Real.sqrt_nonneg _) (by linarith)
      _ = 3 * (l * Real.sqrt l) := by ring
  have hpos : 0 < (1 + l) * Real.sqrt (1 + l) := mul_pos hx (Real.sqrt_pos.2 hx)
  have hpos' : 0 < l * Real.sqrt l := mul_pos hl (Real.sqrt_pos.2 hl)
  rw [rpow_32 hx, rpow_32 hl, ← div_eq_mul_inv, le_div_iff₀ hpos, inv_mul_le_iff₀ hpos']
  linarith

lemma killed_le (h9 : P09_killedBound) {t d r : ℝ} (ht : 0 < t) (hd : 0 ≤ d) (hr : 0 ≤ r) :
    killedDensity t d r ≤ d * r * t ^ (-(3 : ℝ) / 2) := by
  refine (h9.1 t d r ht hd hr).2.trans ?_
  have hs : Real.sqrt (2 / Real.pi) ≤ 1 := by
    rw [Real.sqrt_le_one, div_le_one Real.pi_pos]
    exact Real.two_le_pi
  have h0 : 0 ≤ d * r * t ^ (-(3 : ℝ) / 2) :=
    mul_nonneg (mul_nonneg hd hr) (Real.rpow_nonneg ht.le _)
  calc Real.sqrt (2 / Real.pi) * d * r * t ^ (-(3 : ℝ) / 2)
      = Real.sqrt (2 / Real.pi) * (d * r * t ^ (-(3 : ℝ) / 2)) := by ring
    _ ≤ 1 * (d * r * t ^ (-(3 : ℝ) / 2)) := mul_le_mul_of_nonneg_right hs h0
    _ = d * r * t ^ (-(3 : ℝ) / 2) := one_mul _

/-- From a gap `d` at the start, the probability to stay below the barrier and to end within
`B` of it. -/
lemma cont_bound (h3 : P03_killed) (h9 : P09_killedBound) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ) (l : ℝ≥0) (hl : 0 < l)
    (hm : ∀ s, Measurable (W s)) (hcont : ∀ ω, Continuous fun s => W s ω)
    (hg : IsGaussianProcess W P) (h2 : ∀ s, ∫ ω, W s ω ∂P = 0)
    (hcov : ∀ s s', s ≤ s' → s' ≤ l → covariance (W s) (W s') P = s)
    (a B d : ℝ) (ha0 : 0 ≤ a) (ha2 : a ≤ 2) (hB : 0 ≤ B) (hd : 0 ≤ d) :
    P {ω | (∀ q ∈ times l, W q ω - a * q ≤ d) ∧ d + a * l - W l ω ∈ Set.Icc 0 B} ≤
      ENNReal.ofReal (3 * (B + 1) ^ 2 * Real.exp (2 * (B + 1))
        * Real.exp (-a ^ 2 * l / 2 - a * d) * (1 + d) * (1 + (l : ℝ)) ^ (-(3 : ℝ) / 2)) := by
  set c : ℝ := d + 1 with hc
  set B' : ℝ := B + 1 with hB'
  have hc0 : 0 < c := by positivity
  have hB'1 : 1 ≤ B' := by linarith
  have hlr : (0 : ℝ) < l := by exact_mod_cast hl
  set g : ℝ → ℝ≥0∞ := (Set.Icc 0 B').indicator 1 with hg'
  have hgm : Measurable g := measurable_const.indicator measurableSet_Icc
  have hmono : P {ω | (∀ q ∈ times l, W q ω - a * q ≤ d) ∧ d + a * l - W l ω ∈ Set.Icc 0 B}
      ≤ ∫⁻ ω in {ω | ∀ q ∈ times l, W q ω - a * q ≤ c}, g (c + a * l - W l ω) ∂P := by
    have hS : MeasurableSet {ω | ∀ q ∈ times l, W q ω - a * q ≤ c} := by
      have : {ω | ∀ q ∈ times l, W q ω - a * q ≤ c}
          = ⋂ q ∈ times l, {ω | W q ω - a * q ≤ c} := by
        ext ω; simp
      rw [this]
      exact .biInter (times_countable l) fun q _ =>
        measurableSet_le ((hm q).sub_const _) measurable_const
    have hTm : MeasurableSet
        {ω | (∀ q ∈ times l, W q ω - a * q ≤ d) ∧ d + a * l - W l ω ∈ Set.Icc 0 B} := by
      have : {ω | (∀ q ∈ times l, W q ω - a * q ≤ d) ∧ d + a * l - W l ω ∈ Set.Icc 0 B}
          = (⋂ q ∈ times l, {ω | W q ω - a * q ≤ d})
            ∩ (fun ω => d + a * l - W l ω) ⁻¹' Set.Icc 0 B := by
        ext ω; simp
      rw [this]
      exact (MeasurableSet.biInter (times_countable l) fun q _ =>
          measurableSet_le ((hm q).sub_const _) measurable_const).inter
        (measurableSet_Icc.preimage ((hm l).const_sub _))
    rw [← lintegral_indicator hS, ← lintegral_indicator_one hTm]
    refine lintegral_mono fun ω => ?_
    by_cases hω : ω ∈ {ω | (∀ q ∈ times l, W q ω - a * q ≤ d)
        ∧ d + a * l - W l ω ∈ Set.Icc 0 B}
    swap
    · rw [Set.indicator_of_notMem hω]; exact zero_le
    rw [Set.indicator_of_mem hω]
    have h1 : ω ∈ {ω | ∀ q ∈ times l, W q ω - a * q ≤ c} := fun q hq =>
      (hω.1 q hq).trans (by rw [hc]; linarith)
    have h2 : c + a * l - W l ω ∈ Set.Icc 0 B' := by
      have h3 := hω.2.1
      have h4 := hω.2.2
      exact ⟨by rw [hc]; linarith, by rw [hc, hB']; linarith⟩
    rw [Set.indicator_of_mem h1, hg', Set.indicator_of_mem h2]
    exact le_of_eq rfl
  refine hmono.trans ?_
  rw [killed h3 W l hm hcont hg h2 hcov a c hc0 hl g hgm]
  set K : ℝ := Real.exp (2 * B') * Real.exp (-a ^ 2 * l / 2 - a * d) with hK
  have hK0 : 0 ≤ K := by positivity
  have hstep : ∫⁻ r in Set.Ioi 0,
        ENNReal.ofReal (Real.exp (a * (r - c) - a ^ 2 * l / 2) * killedDensity l c r) * g r
      ≤ ENNReal.ofReal K * ∫⁻ r in Set.Ioc 0 B', ENNReal.ofReal (killedDensity l c r) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
    refine lintegral_mono fun r => ?_
    by_cases hr : r ∈ Set.Ioi (0 : ℝ)
    swap
    · rw [Set.indicator_of_notMem hr]; exact zero_le
    rw [Set.indicator_of_mem hr]
    by_cases hrB : r ≤ B'
    swap
    · have : r ∉ Set.Icc 0 B' := fun h => hrB h.2
      simp [hg', this]
    have hr0 : (0 : ℝ) < r := hr
    rw [Set.indicator_of_mem (show r ∈ Set.Ioc 0 B' from ⟨hr0, hrB⟩)]
    have : g r = 1 := by
      rw [hg', Set.indicator_of_mem (show r ∈ Set.Icc 0 B' from ⟨hr0.le, hrB⟩)]; rfl
    rw [this, mul_one, ← ENNReal.ofReal_mul hK0]
    refine ENNReal.ofReal_le_ofReal ?_
    have hk0 := (h9.1 l c r hlr hc0.le hr0.le).1
    refine mul_le_mul_of_nonneg_right ?_ hk0
    rw [hK, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 : a * r ≤ 2 * B' := mul_le_mul ha2 hrB hr0.le (by norm_num)
    have h4 : a * c = a * d + a := by rw [hc]; ring
    nlinarith
  refine hstep.trans ?_
  have hint : ∫⁻ r in Set.Ioc 0 B', ENNReal.ofReal (killedDensity l c r)
      ≤ ENNReal.ofReal (3 * B' ^ 2 * c * (1 + (l : ℝ)) ^ (-(3 : ℝ) / 2)) := by
    have hrp : 0 ≤ (1 + (l : ℝ)) ^ (-(3 : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
    have hB2 : 1 ≤ B' ^ 2 * c := by
      have : 1 ≤ B' ^ 2 := one_le_pow₀ hB'1
      have : 1 ≤ c := by rw [hc]; linarith
      nlinarith
    by_cases hl1 : (l : ℝ) ≤ 1
    · have h1 : ∫⁻ r in Set.Ioc 0 B', ENNReal.ofReal (killedDensity l c r) ≤ 1 := by
        calc ∫⁻ r in Set.Ioc 0 B', ENNReal.ofReal (killedDensity l c r)
            ≤ ∫⁻ r in Set.Ioc 0 B', gaussianPDF c l r := by
              refine lintegral_mono fun r => ENNReal.ofReal_le_ofReal ?_
              unfold killedDensity gaussianPDFReal
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have : -(c - r) ^ 2 / (2 * (l : ℝ)) = -(r - c) ^ 2 / (2 * (l : ℝ)) := by ring
              rw [this]
              linarith [Real.exp_pos (-(c + r) ^ 2 / (2 * (l : ℝ)))]
          _ ≤ ∫⁻ r, gaussianPDF c l r := setLIntegral_le_lintegral _ _
          _ = 1 := lintegral_gaussianPDF_eq_one c hl.ne'
      refine h1.trans ?_
      rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2' := one_le_of_le_one l.coe_nonneg hl1
      calc (1 : ℝ) ≤ 3 * (1 + (l : ℝ)) ^ (-(3 : ℝ) / 2) := h2'
        _ ≤ (3 * (1 + (l : ℝ)) ^ (-(3 : ℝ) / 2)) * (B' ^ 2 * c) :=
            le_mul_of_one_le_right (by positivity) hB2
        _ = 3 * B' ^ 2 * c * (1 + (l : ℝ)) ^ (-(3 : ℝ) / 2) := by ring
    · have hl1' : (1 : ℝ) ≤ l := (not_le.1 hl1).le
      have h1 : ∫⁻ r in Set.Ioc 0 B', ENNReal.ofReal (killedDensity l c r)
          ≤ ENNReal.ofReal (c * B' * (l : ℝ) ^ (-(3 : ℝ) / 2)) * ENNReal.ofReal B' := by
        calc ∫⁻ r in Set.Ioc 0 B', ENNReal.ofReal (killedDensity l c r)
            ≤ ∫⁻ _ in Set.Ioc 0 B', ENNReal.ofReal (c * B' * (l : ℝ) ^ (-(3 : ℝ) / 2)) := by
              refine setLIntegral_mono measurable_const fun r hr => ENNReal.ofReal_le_ofReal ?_
              refine (killed_le h9 hlr hc0.le hr.1.le).trans ?_
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr.2 hc0.le)
                (Real.rpow_nonneg hlr.le _)
          _ = _ := by rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
      refine h1.trans ?_
      have h0 : 0 ≤ c * B' * (l : ℝ) ^ (-(3 : ℝ) / 2) :=
        mul_nonneg (by positivity) (Real.rpow_nonneg hlr.le _)
      rw [← ENNReal.ofReal_mul h0]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2' := rpow_le_of_one_le hl1'
      calc c * B' * (l : ℝ) ^ (-(3 : ℝ) / 2) * B' = B' ^ 2 * c * (l : ℝ) ^ (-(3 : ℝ) / 2) := by ring
        _ ≤ B' ^ 2 * c * (3 * (1 + (l : ℝ)) ^ (-(3 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left h2' (by positivity)
        _ = 3 * B' ^ 2 * c * (1 + (l : ℝ)) ^ (-(3 : ℝ) / 2) := by ring
  refine (mul_le_mul_right hint _).trans ?_
  rw [← ENNReal.ofReal_mul hK0]
  refine ENNReal.ofReal_le_ofReal ?_
  have hcd : c = 1 + d := by rw [hc]; ring
  rw [hK, hcd]
  exact le_of_eq (by ring)

/-- The past: a Brownian path below `c`, weighted by the exponential of its final gap. -/
lemma past_bound (h3 : P03_killed) (h9 : P09_killedBound) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ) (k : ℝ≥0)
    (hm : ∀ s, Measurable (W s)) (hcont : ∀ ω, Continuous fun s => W s ω)
    (hg : IsGaussianProcess W P) (h2 : ∀ s, ∫ ω, W s ω ∂P = 0)
    (hcov : ∀ s s', s ≤ s' → s' ≤ k → covariance (W s) (W s') P = s)
    (a c : ℝ) (ha : 3 / 2 ≤ a) (hc : 0 < c) :
    ∫⁻ ω in {ω | ∀ q ∈ times k, W q ω ≤ c},
        ENNReal.ofReal ((1 + (c - W k ω)) ^ 2 * Real.exp (-a * (c - W k ω))) ∂P ≤
      ENNReal.ofReal ((162 * c + 12) * (1 + (k : ℝ)) ^ (-(3 : ℝ) / 2)) := by
  have hrp : 0 ≤ (1 + (k : ℝ)) ^ (-(3 : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
  have hS : MeasurableSet {ω | ∀ q ∈ times k, W q ω ≤ c} := by
    have : {ω | ∀ q ∈ times k, W q ω ≤ c} = ⋂ q ∈ times k, {ω | W q ω ≤ c} := by
      ext ω; simp
    rw [this]
    exact .biInter (times_countable k) fun q _ => measurableSet_le (hm q) measurable_const
  by_cases hk1 : (k : ℝ) ≤ 1
  · have h1 : ∫⁻ ω in {ω | ∀ q ∈ times k, W q ω ≤ c},
        ENNReal.ofReal ((1 + (c - W k ω)) ^ 2 * Real.exp (-a * (c - W k ω))) ∂P ≤ 4 := by
      calc _ ≤ ∫⁻ _ in {ω | ∀ q ∈ times k, W q ω ≤ c}, (4 : ℝ≥0∞) ∂P := by
            refine setLIntegral_mono measurable_const fun ω hω => ?_
            have hD : 0 ≤ c - W k ω := sub_nonneg.2 (hω k (self_mem_times k))
            rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num]
            refine ENNReal.ofReal_le_ofReal ?_
            set D := c - W k ω
            have h5 : 1 + D / 2 ≤ Real.exp (D / 2) := by
              rw [add_comm]; exact Real.add_one_le_exp _
            have h6 : (1 + D) ^ 2 ≤ 4 * Real.exp D := by
              have h7 : (1 + D / 2) ^ 2 ≤ Real.exp (D / 2) ^ 2 :=
                pow_le_pow_left₀ (by positivity) h5 2
              rw [← Real.exp_nat_mul] at h7
              have h8 : ((2 : ℕ) : ℝ) * (D / 2) = D := by push_cast; ring
              rw [h8] at h7
              nlinarith
            have h9' : Real.exp (-a * D) ≤ Real.exp (-D) :=
              Real.exp_le_exp.2 (by nlinarith)
            calc (1 + D) ^ 2 * Real.exp (-a * D) ≤ (4 * Real.exp D) * Real.exp (-D) :=
                  mul_le_mul h6 h9' (Real.exp_pos _).le (by positivity)
              _ = 4 := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        _ ≤ 4 := by
            rw [setLIntegral_const]
            exact (mul_le_mul_right prob_le_one _).trans_eq (mul_one _)
    refine h1.trans ?_
    rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2' := one_le_of_le_one k.coe_nonneg hk1
    have : 12 * (1 + (k : ℝ)) ^ (-(3 : ℝ) / 2) ≤ (162 * c + 12) * (1 + (k : ℝ)) ^ (-(3 : ℝ) / 2) :=
      mul_le_mul_of_nonneg_right (by linarith) hrp
    linarith
  · have hk1' : (1 : ℝ) ≤ k := (not_le.1 hk1).le
    have hkr : (0 : ℝ) < k := by linarith
    have hk : 0 < k := by exact_mod_cast hkr
    set g : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal ((1 + r) ^ 2 * Real.exp (-a * r)) with hg'
    have hgm : Measurable g := by rw [hg']; fun_prop
    have hK := killed h3 W k hm hcont hg h2 hcov 0 c hc hk g hgm
    simp only [zero_mul, sub_zero, add_zero] at hK
    have hK' : ∫⁻ ω in {ω | ∀ q ∈ times k, W q ω ≤ c},
          ENNReal.ofReal ((1 + (c - W k ω)) ^ 2 * Real.exp (-a * (c - W k ω))) ∂P
        = ∫⁻ r in Set.Ioi 0,
          ENNReal.ofReal (Real.exp (-0 ^ 2 * (k : ℝ) / 2) * killedDensity k c r) * g r := by
      have := hK
      refine this.trans (lintegral_congr fun r => ?_)
      norm_num
    rw [hK']
    have hle : ∫⁻ r in Set.Ioi 0,
          ENNReal.ofReal (Real.exp (-0 ^ 2 * (k : ℝ) / 2) * killedDensity k c r) * g r
        ≤ ∫⁻ r in Set.Ioi 0,
          ENNReal.ofReal (27 * c * (k : ℝ) ^ (-(3 : ℝ) / 2) * Real.exp (-(1 / 2) * r)) := by
      refine setLIntegral_mono (by fun_prop) fun r hr => ?_
      have hr0 : (0 : ℝ) < r := hr
      have hk0 := (h9.1 k c r hkr hc.le hr0.le).1
      have he : Real.exp (-0 ^ 2 * (k : ℝ) / 2) = 1 := by norm_num
      rw [he, one_mul, hg', ← ENNReal.ofReal_mul hk0]
      refine ENNReal.ofReal_le_ofReal ?_
      have hrp' : 0 ≤ (k : ℝ) ^ (-(3 : ℝ) / 2) := Real.rpow_nonneg hkr.le _
      have h5 : r * (1 + r) ^ 2 ≤ 27 * Real.exp r := by
        have h6 : 1 + r / 3 ≤ Real.exp (r / 3) := by
          rw [add_comm]; exact Real.add_one_le_exp _
        have h7 : (1 + r / 3) ^ 3 ≤ Real.exp (r / 3) ^ 3 := pow_le_pow_left₀ (by positivity) h6 3
        rw [← Real.exp_nat_mul] at h7
        have h8 : ((3 : ℕ) : ℝ) * (r / 3) = r := by push_cast; ring
        rw [h8] at h7
        have h9' : r * (1 + r) ^ 2 ≤ (1 + r) ^ 3 := by
          rw [pow_succ' (1 + r) 2]
          exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        have h10 : (1 + r) ^ 3 ≤ (3 * (1 + r / 3)) ^ 3 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 3
        have h11 : (3 * (1 + r / 3)) ^ 3 = 27 * (1 + r / 3) ^ 3 := by ring
        linarith
      have h12 : Real.exp (-a * r) ≤ Real.exp (-(3 / 2) * r) :=
        Real.exp_le_exp.2 (by nlinarith)
      calc killedDensity k c r * ((1 + r) ^ 2 * Real.exp (-a * r))
          ≤ (c * r * (k : ℝ) ^ (-(3 : ℝ) / 2)) * ((1 + r) ^ 2 * Real.exp (-(3 / 2) * r)) :=
            mul_le_mul (killed_le h9 hkr hc.le hr0.le)
              (mul_le_mul_of_nonneg_left h12 (sq_nonneg _)) (by positivity)
              (mul_nonneg (mul_nonneg hc.le hr0.le) hrp')
        _ = c * (k : ℝ) ^ (-(3 : ℝ) / 2) * ((r * (1 + r) ^ 2) * Real.exp (-(3 / 2) * r)) := by
            ring
        _ ≤ c * (k : ℝ) ^ (-(3 : ℝ) / 2) * ((27 * Real.exp r) * Real.exp (-(3 / 2) * r)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le)
              (mul_nonneg hc.le hrp')
        _ = 27 * c * (k : ℝ) ^ (-(3 : ℝ) / 2) * Real.exp (-(1 / 2) * r) := by
            have : Real.exp r * Real.exp (-(3 / 2) * r) = Real.exp (-(1 / 2) * r) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [mul_assoc 27 (Real.exp r), this]; ring
    refine hle.trans ?_
    have hint : ∫⁻ r in Set.Ioi 0,
          ENNReal.ofReal (27 * c * (k : ℝ) ^ (-(3 : ℝ) / 2) * Real.exp (-(1 / 2) * r))
        = ENNReal.ofReal (54 * c * (k : ℝ) ^ (-(3 : ℝ) / 2)) := by
      have h0 : 0 ≤ 27 * c * (k : ℝ) ^ (-(3 : ℝ) / 2) :=
        mul_nonneg (by positivity) (Real.rpow_nonneg hkr.le _)
      rw [← ofReal_integral_eq_lintegral_ofReal]
      · rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num : (-(1 / 2) : ℝ) < 0)]
        rw [mul_zero, Real.exp_zero]
        congr 1; ring
      · exact (integrableOn_exp_mul_Ioi (by norm_num : (-(1 / 2) : ℝ) < 0) 0).const_mul _
      · exact Eventually.of_forall fun r => mul_nonneg h0 (Real.exp_pos _).le
    rw [hint]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2' := rpow_le_of_one_le hk1'
    calc 54 * c * (k : ℝ) ^ (-(3 : ℝ) / 2)
        ≤ 54 * c * (3 * (1 + (k : ℝ)) ^ (-(3 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left h2' (by positivity)
      _ = 162 * c * (1 + (k : ℝ)) ^ (-(3 : ℝ) / 2) := by ring
      _ ≤ (162 * c + 12) * (1 + (k : ℝ)) ^ (-(3 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right (by linarith) hrp

/-! ### The tilt -/

lemma tilt (h8 : P08_tilt) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ι : Type} (Y : ι → Ω → ℝ) (hg : IsGaussianProcess Y P)
    (hm : ∀ i, Measurable (Y i)) (h0 : ∀ i, ∫ ω, Y i ω ∂P = 0) (i0 : ι) (s : ℝ)
    (F : (ι → ℝ) → ℝ≥0∞) (hF : Measurable F) (c : ι → ℝ)
    (hc : ∀ i, covariance (Y i) (Y i0) P = c i) :
    ∫⁻ ω, F (fun i => Y i ω) ∂P =
      ∫⁻ ω, F (fun i => Y i ω + s * c i)
        * ENNReal.ofReal (Real.exp (-s * Y i0 ω - s ^ 2 * c i0 / 2)) ∂P := by
  have hv : variance (Y i0) P = c i0 := by
    rw [← covariance_self (hm i0).aemeasurable, hc]
  set G : (ι → ℝ) → ℝ≥0∞ :=
    fun w => F w * ENNReal.ofReal (Real.exp (-s * w i0 + s ^ 2 * c i0 / 2)) with hG
  have hGm : Measurable G :=
    hF.mul (ENNReal.measurable_ofReal.comp (by fun_prop))
  have h := h8 Ω P ι Y hg hm h0 i0 s G hGm
  have e1 : ∀ ω, G (fun i => Y i ω)
      * ENNReal.ofReal (Real.exp (s * Y i0 ω - s ^ 2 * variance (Y i0) P / 2))
      = F (fun i => Y i ω) := by
    intro ω
    rw [hv]
    simp only [hG]
    rw [mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    have : -s * Y i0 ω + s ^ 2 * c i0 / 2 + (s * Y i0 ω - s ^ 2 * c i0 / 2) = 0 := by ring
    rw [this, Real.exp_zero, ENNReal.ofReal_one, mul_one]
  simp only [e1] at h
  rw [h]
  refine lintegral_congr fun ω => ?_
  simp only [hG, hc]
  have : -s * (Y i0 ω + s * c i0) + s ^ 2 * c i0 / 2 = -s * Y i0 ω - s ^ 2 * c i0 / 2 := by ring
  rw [this]

/-! ### The kernel -/

lemma measurable_Klat (χ : 𝓢(ℝ, ℝ)) (hχ : ∀ t, 0 ≤ χ t) (x : Z4) :
    Measurable fun t => Klat χ t x := by
  have hθ : Measurable theta := by
    unfold theta lam
    fun_prop
  have hsum : Measurable fun p : ℝ × E4 => ∑' j : ℤ, χ (p.1 * (theta p.2 + 2 * Real.pi * j)) := by
    have e : (fun p : ℝ × E4 => ∑' j : ℤ, χ (p.1 * (theta p.2 + 2 * Real.pi * j)))
        = fun p => (∑' j : ℤ,
            ENNReal.ofReal (χ (p.1 * (theta p.2 + 2 * Real.pi * j)))).toReal := by
      funext p
      rw [ENNReal.tsum_toReal_eq fun j => ENNReal.ofReal_ne_top]
      exact tsum_congr fun j => (ENNReal.toReal_ofReal (hχ _)).symm
    rw [e]
    refine (Measurable.tsum fun j => ?_).ennreal_toReal
    refine ENNReal.measurable_ofReal.comp (χ.continuous.measurable.comp ?_)
    exact measurable_fst.mul ((hθ.comp measurable_snd).add_const _)
  have hF : Measurable fun p : ℝ × E4 => Real.cos (inner ℝ (toE x) p.2) * Khat χ p.1 p.2 := by
    unfold Khat
    refine Measurable.mul (by fun_prop) (Measurable.mul (by fun_prop) hsum)
  unfold Klat
  refine Measurable.const_mul ?_ _
  exact (StronglyMeasurable.integral_prod_right' (ν := volume.restrict torusBox)
    hF.stronglyMeasurable).measurable

lemma poly_le {a e E D : ℝ} (_ha0 : 0 ≤ a) (ha2 : a ≤ 2) (he0 : 0 ≤ e) (heE : e ≤ E)
    (hD : 0 ≤ D) (Z : ℝ) :
    (1 + D) * (1 + (D - Z + a * e)) ≤ (1 + 2 * E) * (1 + D) ^ 2 * Real.exp |Z| := by
  have hE : 0 ≤ E := he0.trans heE
  have h1 : a * e ≤ 2 * E := mul_le_mul ha2 heE he0 zero_le_two
  have h4 : 0 ≤ |Z| := abs_nonneg _
  have h5 : 1 + D + |Z| ≤ (1 + D) * (1 + |Z|) := by linarith only [mul_nonneg hD h4]
  have h6 : (1 : ℝ) ≤ (1 + D) * (1 + |Z|) := by linarith only [mul_nonneg hD h4, hD, h4]
  have h7 : 2 * E * 1 ≤ 2 * E * ((1 + D) * (1 + |Z|)) :=
    mul_le_mul_of_nonneg_left h6 (by linarith only [hE])
  have h2 : 1 + (D - Z + a * e) ≤ (1 + D) * (1 + 2 * E) * (1 + |Z|) := by
    linarith only [h1, neg_le_abs Z, h5, h7]
  have h8 : 1 + |Z| ≤ Real.exp |Z| := by
    rw [add_comm]; exact Real.add_one_le_exp _
  have h9 : 1 + (D - Z + a * e) ≤ (1 + D) * (1 + 2 * E) * Real.exp |Z| :=
    h2.trans (mul_le_mul_of_nonneg_left h8
      (mul_nonneg (by linarith only [hD]) (by linarith only [hE])))
  calc (1 + D) * (1 + (D - Z + a * e))
      ≤ (1 + D) * ((1 + D) * (1 + 2 * E) * Real.exp |Z|) :=
        mul_le_mul_of_nonneg_left h9 (by linarith only [hD])
    _ = (1 + 2 * E) * (1 + D) ^ 2 * Real.exp |Z| := by ring

lemma exp_abs_le {a : ℝ} (ha0 : 0 ≤ a) (ha2 : a ≤ 2) (Z : ℝ) :
    Real.exp |Z| * Real.exp (a * Z) ≤ Real.exp (3 * Z) + Real.exp (-3 * Z) := by
  rw [← Real.exp_add]
  have h4 : a * Z ≤ 2 * |Z| :=
    (mul_le_mul_of_nonneg_left (le_abs_self Z) ha0).trans
      (mul_le_mul_of_nonneg_right ha2 (abs_nonneg _))
  have h5 : Real.exp (|Z| + a * Z) ≤ Real.exp (3 * |Z|) := Real.exp_le_exp.2 (by linarith only [h4])
  refine h5.trans ?_
  rcases le_total 0 Z with hz | hz
  · rw [abs_of_nonneg hz]
    linarith only [Real.exp_pos (-3 * Z)]
  · rw [abs_of_nonpos hz, show 3 * -Z = -3 * Z by ring]
    linarith only [Real.exp_pos (3 * Z)]

end P05

open P05 in
-- One long proof: the default number of heartbeats is not enough for it.
set_option maxHeartbeats 1600000 in
theorem P05_pairPoint_holds (h3 : P03_killed) (h6 : S06_scalebounds) (h8 : P08_tilt)
    (h9 : P09_killedBound) (hS3 : S03_origin) (hS8 : S08_variance) : P05_pairPoint := by
  intro χ hχ b L hb hL R hR hrange
  obtain ⟨-, hmono, hV0, hVtop, hVint, htau, -⟩ := hS8 χ hχ
  obtain ⟨hK0, -⟩ := hS3 χ hχ
  obtain ⟨C6, h6'⟩ := h6 χ hχ
  have hVnn : ∀ r : ℝ, 0 ≤ r → 0 ≤ Vsc χ r := fun r hr => by
    rw [← hV0]; exact hmono.monotoneOn Set.self_mem_Ici hr hr
  set E : ℝ := 2 * Vsc χ 1 + max C6 0 * R ^ 2 / 2 with hE
  have hE0 : 0 ≤ E := by
    have := hVnn 1 zero_le_one
    positivity
  set B : ℝ := b + L with hB
  have hB0 : 0 ≤ B := by linarith
  set C1 : ℝ := 3 * (B + 1) ^ 2 * Real.exp (2 * (B + 1)) with hC1
  have hC10 : 0 ≤ C1 := by positivity
  set cc : ℝ := b + 3 * E with hcc
  have hcc0 : 0 < cc := by linarith
  refine ⟨C1 ^ 2 * (1 + 2 * E) * 2 * Real.exp (21 * E) * (162 * cc + 12), ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hVtop.eventually_ge_atTop 1] with N hN1 hn1
  intro Ω _ P _ h Fl hin y hy0 hyR n l
  have hN0 : (0 : ℝ) ≤ N := by linarith
  have hn0 : 0 < n := lt_of_lt_of_le one_pos hn1
  have hR0 : (0 : ℝ) < R := lt_of_lt_of_le one_pos hR
  set r : ℝ := ‖toE y‖ / R with hr
  have hr0 : 0 < r := div_pos hy0 hR0
  have hrN : r ≤ N := by
    rw [hr, div_le_iff₀ hR0]; linarith
  have hlr : l = Vsc χ r := rfl
  have hl0 : 0 < l := by
    rw [hlr, ← hV0]; exact hmono Set.self_mem_Ici hr0.le hr0
  have hln : l ≤ n := hmono.monotoneOn hr0.le hN0 hrN
  set k : ℝ := n - l with hk
  have hk0 : 0 ≤ k := by linarith
  have hkn : k ≤ n := by linarith
  set a : ℝ := slope n with haa
  have han : a * n = mlat n := by
    rw [haa, slope, div_mul_cancel₀ _ hn0.ne']
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hlogn : Real.log n ≤ n / 2 := by
    have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
    have h1 := Real.log_le_sub_one_of_pos hs
    rw [Real.log_sqrt hn0.le] at h1
    nlinarith [Real.sq_sqrt hn0.le, sq_nonneg (Real.sqrt n - 2)]
  have haeq : a = 2 - 3 / 4 * (Real.log n / n) := by
    rw [haa, slope, mlat]
    field_simp
  have ha2 : a ≤ 2 := by
    rw [haeq]
    have : 0 ≤ Real.log n / n := div_nonneg hlog0 hn0.le
    linarith
  have ha32 : 3 / 2 ≤ a := by
    rw [haeq]
    have : Real.log n / n ≤ 1 / 2 := by
      rw [div_le_iff₀ hn0]; linarith
    linarith
  have ha0 : 0 ≤ a := by linarith
  -- the inverse of the variance
  have htauN : ∀ s, 0 ≤ s → s ≤ n → tau χ s ≤ N := fun s h0 hs => by
    by_contra hlt
    rw [not_le] at hlt
    have := hmono (Set.mem_Ici.2 hN0) (Set.mem_Ici.2 (htau s h0).1) hlt
    rw [(htau s h0).2] at this
    exact absurd (lt_of_lt_of_le this hs) (lt_irrefl _)
  have htaumono : ∀ s s', 0 ≤ s → s ≤ s' → tau χ s ≤ tau χ s' := fun s s' h0 hs => by
    by_contra hlt
    rw [not_le] at hlt
    have := hmono (Set.mem_Ici.2 (htau s' (h0.trans hs)).1) (Set.mem_Ici.2 (htau s h0).1) hlt
    rw [(htau s h0).2, (htau s' (h0.trans hs)).2] at this
    linarith
  have htaul : tau χ l = r := by
    have h0 := hVnn r hr0.le
    exact hmono.injOn (htau _ h0).1 hr0.le (htau _ h0).2
  -- the integrals that give the covariances
  have hKint : ∀ x : Z4, IntegrableOn (fun t => Klat χ t x / t) (Set.Ioc 0 N) := by
    intro x
    refine Integrable.mono' (hVint N (by linarith)) ?_ ?_
    · exact ((measurable_Klat χ hχ.nonneg x).div measurable_id).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_eq_abs, abs_div, abs_of_pos ht.1]
      exact div_le_div_of_nonneg_right ((hK0 t ht.1).2 x) ht.1.le
  set G : ℝ → Z4 → ℝ := fun m x => ∫ t in Set.Ioc (tau χ (n - m)) N, Klat χ t x / t with hG
  have hGint : ∀ m x, m ≤ n →
      IntegrableOn (fun t => Klat χ t x / t) (Set.Ioc (tau χ (n - m)) N) := fun m x hm =>
    (hKint x).mono_set (Set.Ioc_subset_Ioc_left (htau _ (by linarith)).1)
  have hG0 : ∀ m, 0 ≤ m → m ≤ n → G m 0 = m := by
    intro m h0 hm
    have hτ0 := (htau (n - m) (by linarith)).1
    have hτN := htauN (n - m) (by linarith) (by linarith)
    have hsplit := setIntegral_union (μ := volume) (f := fun t => Klat χ t 0 / t)
      (Set.Ioc_disjoint_Ioc_of_le (a := (0 : ℝ)) (d := N) (le_refl (tau χ (n - m))))
      measurableSet_Ioc ((hKint 0).mono_set (Set.Ioc_subset_Ioc_right hτN))
      (hGint m 0 hm)
    rw [Set.Ioc_union_Ioc_eq_Ioc hτ0 hτN] at hsplit
    have h1 : ∫ t in Set.Ioc 0 (tau χ (n - m)), Klat χ t 0 / t = n - m :=
      (htau (n - m) (by linarith)).2
    have h2 : ∫ t in Set.Ioc 0 N, Klat χ t 0 / t = n := rfl
    simp only [hG]
    linarith
  have hGneg : ∀ m x, G m (-x) = G m x := fun m x => by
    simp only [hG, kb_Klat_neg]
  have hGy : ∀ m, k ≤ m → m ≤ n → G m y = G k y := by
    intro m hkm hm
    have hτk : tau χ (n - k) = r := by
      have : n - k = l := by rw [hk]; ring
      rw [this, htaul]
    have hτm : tau χ (n - m) ≤ r := by
      rw [← hτk]; exact htaumono _ _ (by linarith) (by linarith)
    have hτ0 := (htau (n - m) (by linarith)).1
    have hz : ∫ t in Set.Ioc (tau χ (n - m)) r, Klat χ t y / t = 0 := by
      refine setIntegral_eq_zero_of_ae_eq_zero ?_
      have hne : ∀ᵐ t : ℝ ∂volume, t ≠ r := by
        simp [ae_iff, measure_singleton]
      filter_upwards [hne] with t htr ht
      have ht0 : 0 < t := lt_of_le_of_lt hτ0 ht.1
      have htlt : t < r := lt_of_le_of_ne ht.2 htr
      have : R * t < ‖toE y‖ := by
        rw [hr, lt_div_iff₀ hR0] at htlt
        linarith
      rw [hrange t ht0 y this, zero_div]
    have hsplit := setIntegral_union (μ := volume) (f := fun t => Klat χ t y / t)
      (Set.Ioc_disjoint_Ioc_of_le (a := tau χ (n - m)) (d := N) (le_refl r))
      measurableSet_Ioc
      ((hGint m y hm).mono_set (Set.Ioc_subset_Ioc_right hrN))
      ((hGint m y hm).mono_set (Set.Ioc_subset_Ioc_left hτm))
    rw [Set.Ioc_union_Ioc_eq_Ioc hτm hrN, hz, zero_add] at hsplit
    simp only [hG, hτk]
    exact hsplit
  have he : ∀ m, 0 ≤ m → m ≤ k → 0 ≤ m - G m y ∧ m - G m y ≤ E := by
    intro m h0 hmk
    have hm : m ≤ n := hmk.trans hkn
    have hτ0 := (htau (n - m) (by linarith)).1
    set f : ℝ → ℝ := fun t => Klat χ t 0 / t - Klat χ t y / t with hf
    have hsub : m - G m y = ∫ t in Set.Ioc (tau χ (n - m)) N, f t := by
      rw [hf, integral_sub (hGint m 0 hm) (hGint m y hm)]
      conv_lhs => arg 1; rw [← hG0 m h0 hm]
    have hf0 : ∀ t, 0 < t → 0 ≤ f t := by
      intro t ht
      have h1 := (le_abs_self _).trans ((hK0 t ht).2 y)
      have h2 := div_le_div_of_nonneg_right h1 ht.le
      simp only [hf]; linarith
    refine ⟨?_, ?_⟩
    · rw [hsub]
      refine setIntegral_nonneg measurableSet_Ioc fun t ht => ?_
      exact hf0 t (lt_of_le_of_lt hτ0 ht.1)
    have hfint : IntegrableOn f (Set.Ioc 0 N) := (hKint 0).sub (hKint y)
    have hτk : tau χ (n - k) = r := by
      have : n - k = l := by rw [hk]; ring
      rw [this, htaul]
    have hrτ : r ≤ tau χ (n - m) := by
      rw [← hτk]; exact htaumono _ _ (by linarith) (by linarith)
    set r' : ℝ := max r 1 with hr'
    have hr'1 : 1 ≤ r' := le_max_right _ _
    have hr'0 : 0 < r' := lt_of_lt_of_le one_pos hr'1
    have hrr' : r ≤ r' := le_max_left _ _
    have hr'N : r' ≤ N := max_le hrN hN1
    have h1 : m - G m y ≤ ∫ t in Set.Ioc r N, f t := by
      rw [hsub]
      refine setIntegral_mono_set (hfint.mono_set (Set.Ioc_subset_Ioc_left hr0.le)) ?_
        (Set.Ioc_subset_Ioc_left hrτ).eventuallyLE
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact hf0 t (hr0.trans ht.1)
    have h2 : ∫ t in Set.Ioc r N, f t
        = (∫ t in Set.Ioc r r', f t) + ∫ t in Set.Ioc r' N, f t := by
      rw [← setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hfint.mono_set (Set.Ioc_subset_Ioc hr0.le hr'N))
        (hfint.mono_set (Set.Ioc_subset_Ioc_left hr'0.le)),
        Set.Ioc_union_Ioc_eq_Ioc hrr' hr'N]
    have h3' : ∫ t in Set.Ioc r r', f t ≤ 2 * Vsc χ 1 := by
      have hsubset : Set.Ioc r r' ⊆ Set.Ioc 0 1 := by
        intro t ht
        refine ⟨hr0.trans ht.1, ?_⟩
        rcases le_total r 1 with h | h
        · exact ht.2.trans (by rw [hr', max_eq_right h])
        · have : r' = r := by rw [hr', max_eq_left h]
          exact absurd (this ▸ ht.2) (not_le.2 ht.1)
      have hint1 := hVint 1 one_pos
      have hle : ∫ t in Set.Ioc r r', f t ≤ ∫ t in Set.Ioc r r', 2 * (Klat χ t 0 / t) := by
        refine setIntegral_mono_on (hfint.mono_set (Set.Ioc_subset_Ioc hr0.le hr'N))
          ((hint1.mono_set hsubset).const_mul 2) measurableSet_Ioc fun t ht => ?_
        have ht0 := hr0.trans ht.1
        have h4 : -Klat χ t y ≤ Klat χ t 0 := (neg_le_abs _).trans ((hK0 t ht0).2 y)
        have h5 := div_le_div_of_nonneg_right h4 ht0.le
        rw [neg_div] at h5
        simp only [hf]; linarith
      have hmon : ∫ t in Set.Ioc r r', 2 * (Klat χ t 0 / t)
          ≤ ∫ t in Set.Ioc (0 : ℝ) 1, 2 * (Klat χ t 0 / t) := by
        refine setIntegral_mono_set (hint1.const_mul 2) ?_ hsubset.eventuallyLE
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact mul_nonneg zero_le_two (div_nonneg (hK0 t ht.1).1.le ht.1.le)
      rw [integral_const_mul (2 : ℝ) (fun t => Klat χ t 0 / t)
        (μ := volume.restrict (Set.Ioc 0 1))] at hmon
      exact hle.trans hmon
    have h4' : ∫ t in Set.Ioc r' N, f t ≤ max C6 0 * R ^ 2 / 2 := by
      set A : ℝ := max C6 0 * ‖toE y‖ ^ 2 with hA
      have hA0 : 0 ≤ A := mul_nonneg (le_max_right _ _) (sq_nonneg _)
      have hint3 : IntegrableOn (fun t : ℝ => A * t ^ (-3 : ℝ)) (Set.Ioi r') :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num) hr'0).const_mul A
      have hle : ∫ t in Set.Ioc r' N, f t ≤ ∫ t in Set.Ioc r' N, A * t ^ (-3 : ℝ) := by
        refine setIntegral_mono_on (hfint.mono_set (Set.Ioc_subset_Ioc_left hr'0.le))
          (hint3.mono_set Set.Ioc_subset_Ioi_self) measurableSet_Ioc fun t ht => ?_
        have ht1 : 1 ≤ t := hr'1.trans ht.1.le
        have ht0 : 0 < t := lt_of_lt_of_le one_pos ht1
        have h5 := ((h6' t ht1).2 y).2
        have h6'' : Klat χ t 0 - Klat χ t y ≤ max C6 0 * (‖toE y‖ ^ 2 / t ^ 2) := by
          refine h5.trans ?_
          have hm0 : 0 ≤ min 1 (‖toE y‖ ^ 2 / t ^ 2) := le_min zero_le_one (by positivity)
          exact mul_le_mul (le_max_left _ _) (min_le_right _ _) hm0 (le_max_right _ _)
        have h7 := div_le_div_of_nonneg_right h6'' ht0.le
        have h8' : max C6 0 * (‖toE y‖ ^ 2 / t ^ 2) / t = A * t ^ (-3 : ℝ) := by
          rw [Real.rpow_neg ht0.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
            hA]
          field_simp
        rw [h8', sub_div] at h7
        exact h7
      have hmon : ∫ t in Set.Ioc r' N, A * t ^ (-3 : ℝ) ≤ ∫ t in Set.Ioi r', A * t ^ (-3 : ℝ) := by
        refine setIntegral_mono_set hint3 ?_ Set.Ioc_subset_Ioi_self.eventuallyLE
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact mul_nonneg hA0 (Real.rpow_nonneg (hr'0.trans ht).le _)
      have hval : ∫ t in Set.Ioi r', A * t ^ (-3 : ℝ) = A / (2 * r' ^ 2) := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hr'0]
        rw [show (-3 : ℝ) + 1 = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr'0.le,
          Real.rpow_natCast]
        push_cast
        field_simp
      have hfin : A / (2 * r' ^ 2) ≤ max C6 0 * R ^ 2 / 2 := by
        have h5 : ‖toE y‖ ≤ R * r' := by
          have : ‖toE y‖ = R * r := by rw [hr]; field_simp
          rw [this]; exact mul_le_mul_of_nonneg_left hrr' hR0.le
        have h6'' : ‖toE y‖ ^ 2 ≤ (R * r') ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h5 2
        rw [div_le_iff₀ (by positivity)]
        calc A ≤ max C6 0 * (R * r') ^ 2 := mul_le_mul_of_nonneg_left h6'' (le_max_right _ _)
          _ = max C6 0 * R ^ 2 / 2 * (2 * r' ^ 2) := by ring
      linarith
    rw [hE]; linarith
  -- the field
  have hGP : IsGaussianProcess (fun p : ℝ × Z4 => h p.1 p.2) P := hin.gaussian.comp_right Sum.inl
  have hL2 : ∀ s x, MemLp (h s x) 2 P := fun s x => (hGP.hasGaussianLaw_eval (s, x)).memLp_two
  have hcovh : ∀ s ∈ Set.Icc 0 n, ∀ s' ∈ Set.Icc 0 n, ∀ x z,
      covariance (h s x) (h s' z) P = G (min s s') (x - z) := by
    intro s hs s' hs' x z
    rw [covariance_eq_sub (hL2 s x) (hL2 s' z), hin.centred_h, zero_mul, sub_zero]
    exact hin.cov_h s hs s' hs' x z
  have hlin : ∀ (J : Type) (c1 c2 : J → ℝ) (p1 p2 : J → ℝ × Z4),
      IsGaussianProcess (fun j ω => c1 j * h (p1 j).1 (p1 j).2 ω
        + c2 j * h (p2 j).1 (p2 j).2 ω) P := by
    intro J c1 c2 p1 p2
    classical
    refine hGP.of_isGaussianProcess fun j => ?_
    refine ⟨{p1 j, p2 j},
      c1 j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ({p1 j, p2 j} : Finset _) => ℝ)
          ⟨p1 j, by simp⟩
        + c2 j • ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : ({p1 j, p2 j} : Finset _) => ℝ) ⟨p2 j, by simp⟩, fun ω => ?_⟩
    simp [Finset.restrict]
  set kk : ℝ≥0 := ⟨k, hk0⟩ with hkk
  set ll : ℝ≥0 := ⟨l, hl0.le⟩ with hll
  have hkkr : (kk : ℝ) = k := rfl
  have hllr : (ll : ℝ) = l := rfl
  have hll0 : 0 < ll := NNReal.coe_lt_coe.1 hl0
  -- times before `k` and after `k`
  set sp : ℝ≥0 → ℝ := fun u => ((min u kk : ℝ≥0) : ℝ) with hsp
  set sf : ℝ≥0 → ℝ := fun u => k + ((min u ll : ℝ≥0) : ℝ) with hsf
  have hsp0 : ∀ u, 0 ≤ sp u := fun u => NNReal.coe_nonneg _
  have hspk : ∀ u, sp u ≤ k := fun u => by
    have : min u kk ≤ kk := min_le_right _ _
    exact NNReal.coe_le_coe.2 this
  have hspI : ∀ u, sp u ∈ Set.Icc 0 n := fun u => ⟨hsp0 u, (hspk u).trans hkn⟩
  have hsfk : ∀ u, k ≤ sf u := fun u => le_add_of_nonneg_right (NNReal.coe_nonneg _)
  have hsfn : ∀ u, sf u ≤ n := fun u => by
    have h1 : min u ll ≤ ll := min_le_right _ _
    have h2 : ((min u ll : ℝ≥0) : ℝ) ≤ l := NNReal.coe_le_coe.2 h1
    simp only [hsf]; linarith
  have hsfI : ∀ u, sf u ∈ Set.Icc 0 n := fun u => ⟨hk0.trans (hsfk u), hsfn u⟩
  have hkI : k ∈ Set.Icc 0 n := ⟨hk0, hkn⟩
  have hsp_of : ∀ u ≤ kk, sp u = u := fun u hu => by simp only [hsp, min_eq_left hu]
  have hsf_of : ∀ u ≤ ll, sf u = k + u := fun u hu => by simp only [hsf, min_eq_left hu]
  have hsp_mono : ∀ u v, u ≤ v → v ≤ kk → min (sp u) (sp v) = u := fun u v huv hv => by
    rw [hsp_of u (huv.trans hv), hsp_of v hv, min_eq_left (NNReal.coe_le_coe.2 huv)]
  set Xp : ℝ≥0 × Bool → Ω → ℝ := fun p ω => h (sp p.1) (if p.2 then y else 0) ω with hXp
  set Fu : Z4 → ℝ≥0 → Ω → ℝ := fun z u ω => h (sf u) z ω - h k z ω with hFu
  have hXpm : ∀ p, Measurable (Xp p) := fun p => hin.measurable_h _ _
  have hFum : ∀ z u, Measurable (Fu z u) := fun z u =>
    (hin.measurable_h _ _).sub (hin.measurable_h _ _)
  have hjoint : IsGaussianProcess (Sum.elim Xp (Sum.elim (Fu 0) (Fu y))) P := by
    have h1 := hlin ((ℝ≥0 × Bool) ⊕ (ℝ≥0 ⊕ ℝ≥0))
      (fun _ => 1) (Sum.elim (fun _ => 0) (fun _ => -1))
      (Sum.elim (fun p => (sp p.1, if p.2 then y else 0))
        (Sum.elim (fun u => (sf u, 0)) (fun u => (sf u, y))))
      (Sum.elim (fun _ => (0, 0)) (Sum.elim (fun _ => (k, 0)) (fun _ => (k, y))))
    have e : Sum.elim Xp (Sum.elim (Fu 0) (Fu y)) = fun j ω =>
        (1 : ℝ) * h ((Sum.elim (fun p : ℝ≥0 × Bool => (sp p.1, if p.2 then y else 0))
          (Sum.elim (fun u => (sf u, 0)) (fun u => (sf u, y)))) j).1
          ((Sum.elim (fun p : ℝ≥0 × Bool => (sp p.1, if p.2 then y else 0))
          (Sum.elim (fun u => (sf u, 0)) (fun u => (sf u, y)))) j).2 ω
        + (Sum.elim (fun _ : ℝ≥0 × Bool => (0 : ℝ)) (fun _ : ℝ≥0 ⊕ ℝ≥0 => -1)) j
          * h ((Sum.elim (fun _ : ℝ≥0 × Bool => ((0 : ℝ), (0 : Z4)))
            (Sum.elim (fun _ : ℝ≥0 => (k, 0)) (fun _ : ℝ≥0 => (k, y)))) j).1
            ((Sum.elim (fun _ : ℝ≥0 × Bool => ((0 : ℝ), (0 : Z4)))
            (Sum.elim (fun _ : ℝ≥0 => (k, 0)) (fun _ : ℝ≥0 => (k, y)))) j).2 ω := by
      funext j ω
      rcases j with p | u | u
      · simp [hXp]
      · simp [hFu, sub_eq_add_neg]
      · simp [hFu, sub_eq_add_neg]
    rw [e]
    exact h1
  have hfut : IsGaussianProcess (Sum.elim (Fu 0) (Fu y)) P := by
    have := hjoint.comp_right Sum.inr
    exact this
  -- covariances
  have hFF : ∀ x z u v, covariance (Fu x u) (Fu z v) P
      = G (min (sf u) (sf v)) (x - z) - G k (x - z) := by
    intro x z u v
    have e : ∀ x u, Fu x u = h (sf u) x - h k x := fun x u => rfl
    rw [e, e, covariance_sub_left (hL2 _ _) (hL2 _ _) ((hL2 _ _).sub (hL2 _ _)),
      covariance_sub_right (hL2 _ _) (hL2 _ _) (hL2 _ _),
      covariance_sub_right (hL2 _ _) (hL2 _ _) (hL2 _ _),
      hcovh _ (hsfI u) _ (hsfI v), hcovh _ (hsfI u) _ hkI, hcovh _ hkI _ (hsfI v),
      hcovh _ hkI _ hkI, min_eq_right (hsfk u), min_eq_left (hsfk v), min_self]
    ring
  have hPF : ∀ p z u, covariance (Xp p) (Fu z u) P = 0 := by
    intro p z u
    have e : Fu z u = h (sf u) z - h k z := rfl
    have e' : Xp p = h (sp p.1) (if p.2 then y else 0) := rfl
    rw [e, e', covariance_sub_right (hL2 _ _) (hL2 _ _) (hL2 _ _),
      hcovh _ (hspI _) _ (hsfI u), hcovh _ (hspI _) _ hkI,
      min_eq_left ((hspk _).trans (hsfk u)), min_eq_left (hspk _), sub_self]
  have h0y : ∀ u v, covariance (Fu 0 u) (Fu y v) P = 0 := by
    intro u v
    rw [hFF, zero_sub, hGneg, hGneg,
      hGy _ (le_min (hsfk u) (hsfk v)) ((min_le_left _ _).trans (hsfn u)), sub_self]
  have hsame : ∀ z s s', s ≤ s' → s' ≤ ll → covariance (Fu z s) (Fu z s') P = s := by
    intro z s s' hss hs'
    have h1 : min (sf s) (sf s') = k + s := by
      rw [hsf_of s (hss.trans hs'), hsf_of s' hs']
      have : (s : ℝ) ≤ s' := NNReal.coe_le_coe.2 hss
      exact min_eq_left (by linarith)
    have h2 : k + s ≤ n := by
      rw [← hsf_of s (hss.trans hs')]; exact hsfn s
    rw [hFF, sub_self, h1, hG0 _ (by positivity) h2, hG0 _ hk0 hkn]
    ring
  have hFc : ∀ z u, ∫ ω, Fu z u ω ∂P = 0 := by
    intro z u
    simp only [hFu]
    rw [integral_sub ((hL2 _ _).integrable one_le_two) ((hL2 _ _).integrable one_le_two),
      hin.centred_h, hin.centred_h, sub_zero]
  have hFcont : ∀ z ω, Continuous fun u => Fu z u ω := by
    intro z ω
    simp only [hFu, hsf]
    exact ((hin.continuous z ω).comp (by fun_prop)).sub continuous_const
  -- the event
  set Xv : Ω → (ℝ≥0 × Bool → ℝ) := fun ω p => Xp p ω with hXv
  set Fv : Z4 → Ω → (ℝ≥0 → ℝ) := fun z ω u => Fu z u ω with hFv
  have hXvm : Measurable Xv := Measurable.of_eval hXpm
  have hFvm : ∀ z, Measurable (Fv z) := fun z => Measurable.of_eval (hFum z)
  set Sp : Set (ℝ≥0 × Bool → ℝ) :=
    {x | ∀ q ∈ times kk, x (q, false) - a * q ≤ b ∧ x (q, true) - a * q ≤ b} with hSp
  set gap : Bool → (ℝ≥0 × Bool → ℝ) → ℝ := fun j x => b + a * k - x (kk, j) with hgap
  set Gd : ℝ → Set (ℝ≥0 → ℝ) :=
    fun d => {w | (∀ q ∈ times ll, w q - a * q ≤ d) ∧ d + a * l - w ll ∈ Set.Icc 0 B} with hGd
  set T : Set ((ℝ≥0 × Bool → ℝ) × ((ℝ≥0 → ℝ) × (ℝ≥0 → ℝ))) :=
    {z | z.1 ∈ Sp ∧ z.2.1 ∈ Gd (gap false z.1) ∧ z.2.2 ∈ Gd (gap true z.1)} with hT
  have hSpm : MeasurableSet Sp := by
    have : Sp = ⋂ q ∈ times kk, ({x | x (q, false) - a * q ≤ b} ∩ {x | x (q, true) - a * q ≤ b}) :=
        by
      ext x; simp [hSp]
    rw [this]
    exact .biInter (times_countable _) fun q _ =>
      (measurableSet_le (by fun_prop) measurable_const).inter
        (measurableSet_le (by fun_prop) measurable_const)
  have hGdm : ∀ d, MeasurableSet (Gd d) := by
    intro d
    have : Gd d = (⋂ q ∈ times ll, {w | w q - a * q ≤ d})
        ∩ (fun w : ℝ≥0 → ℝ => d + a * l - w ll) ⁻¹' Set.Icc 0 B := by
      ext w; simp [hGd]
    rw [this]
    exact (MeasurableSet.biInter (times_countable _) fun q _ =>
        measurableSet_le (by fun_prop) measurable_const).inter
      (measurableSet_Icc.preimage (by fun_prop))
  have hTm : MeasurableSet T := by
    have : T = Prod.fst ⁻¹' Sp
        ∩ ((⋂ q ∈ times ll, {z | z.2.1 q - a * q ≤ gap false z.1})
          ∩ (fun z : (ℝ≥0 × Bool → ℝ) × ((ℝ≥0 → ℝ) × (ℝ≥0 → ℝ)) =>
              gap false z.1 + a * l - z.2.1 ll) ⁻¹' Set.Icc 0 B)
        ∩ ((⋂ q ∈ times ll, {z | z.2.2 q - a * q ≤ gap true z.1})
          ∩ (fun z : (ℝ≥0 × Bool → ℝ) × ((ℝ≥0 → ℝ) × (ℝ≥0 → ℝ)) =>
              gap true z.1 + a * l - z.2.2 ll) ⁻¹' Set.Icc 0 B) := by
      ext z
      simp only [hT, hGd, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter,
        and_assoc]
    rw [this]
    refine ((measurable_fst hSpm).inter ?_).inter ?_
    · refine (MeasurableSet.biInter (times_countable _) fun q _ => ?_).inter
        (measurableSet_Icc.preimage ?_)
      · simp only [hgap]; exact measurableSet_le (by fun_prop) (by fun_prop)
      · simp only [hgap]; fun_prop
    · refine (MeasurableSet.biInter (times_countable _) fun q _ => ?_).inter
        (measurableSet_Icc.preimage ?_)
      · simp only [hgap]; exact measurableSet_le (by fun_prop) (by fun_prop)
      · simp only [hgap]; fun_prop
  have hsub : {ω | Ev n b L h ω 0 ∧ Ev n b L h ω y}
      ⊆ (fun ω => (Xv ω, (Fv 0 ω, Fv y ω))) ⁻¹' T := by
    intro ω ⟨h00, hyy⟩
    have hXkk : ∀ j : Bool, Xv ω (kk, j) = h k (if j then y else 0) ω := by
      intro j
      simp only [hXv, hXp, hsp_of kk le_rfl, hkkr]
    have hfuture : ∀ z, Ev n b L h ω z →
        Fv z ω ∈ Gd (b + a * k - h k z ω) := by
      intro z hz
      refine ⟨fun q hq => ?_, ?_⟩
      · have hq' : q ≤ ll := hq.1
        have h1 := hz.1 (sf q) (hsfI q)
        rw [← haa] at h1
        simp only [hFv, hFu]
        rw [hsf_of q hq'] at h1 ⊢
        linarith
      · have h1 : sf ll = n := by
          rw [hsf_of ll le_rfl, hllr, hk]; ring
        have h2 := hz.1 n ⟨hn0.le, le_rfl⟩
        rw [← haa] at h2
        have h4 := hz.2
        have e : b + a * k - h k z ω + a * l - Fv z ω ll = b + a * n - h n z ω := by
          have : a * n = a * k + a * l := by rw [hk]; ring
          simp only [hFv, hFu, h1]; linarith
        rw [e]
        refine ⟨by linarith, by rw [hB]; linarith⟩
    refine ⟨fun q hq => ?_, ?_, ?_⟩
    · have hq' : q ≤ kk := hq.1
      have hqI : (q : ℝ) ∈ Set.Icc 0 n :=
        ⟨q.coe_nonneg, (NNReal.coe_le_coe.2 hq').trans hkn⟩
      have h1 := h00.1 q hqI
      have h2 := hyy.1 q hqI
      rw [← haa] at h1 h2
      simp only [hXv, hXp, hsp_of q hq']
      exact ⟨h1, h2⟩
    · have := hfuture 0 h00
      simpa only [hgap, hXkk false, Bool.false_eq_true, ite_false] using this
    · have := hfuture y hyy
      simpa only [hgap, hXkk true, ite_true] using this
  -- independence
  have hind1 : IndepFun Xv (fun ω => (Fv 0 ω, Fv y ω)) P := by
    have h1 := IsGaussianProcess.indepFun_of_covariance_eq_zero (X := Xp)
      (Y := Sum.elim (Fu 0) (Fu y)) hjoint (fun p => (hXpm p).aemeasurable)
      (fun j => by rcases j with u | u <;> exact (hFum _ _).aemeasurable)
      (fun p j => by rcases j with u | u <;> exact hPF _ _ _)
    exact h1.comp (φ := id)
      (ψ := fun w : ℝ≥0 ⊕ ℝ≥0 → ℝ => (fun u => w (Sum.inl u), fun u => w (Sum.inr u)))
      measurable_id (by fun_prop)
  have hind2 : IndepFun (Fv 0) (Fv y) P :=
    IsGaussianProcess.indepFun_of_covariance_eq_zero (X := Fu 0) (Y := Fu y) hfut
      (fun p => (hFum _ _).aemeasurable) (fun p => (hFum _ _).aemeasurable) h0y
  have hlaw : P.map (fun ω => (Xv ω, (Fv 0 ω, Fv y ω)))
      = (P.map Xv).prod ((P.map (Fv 0)).prod (P.map (Fv y))) := by
    have h1 := (indepFun_iff_map_prod_eq_prod_map_map hXvm.aemeasurable
      ((hFvm 0).prodMk (hFvm y)).aemeasurable).1 hind1
    have h2 := (indepFun_iff_map_prod_eq_prod_map_map (hFvm 0).aemeasurable
      (hFvm y).aemeasurable).1 hind2
    rw [h1, h2]
  -- the two futures
  set bnd : ℝ → ℝ := fun d => C1 * Real.exp (-a ^ 2 * l / 2 - a * d) * (1 + d)
    * (1 + l) ^ (-(3 : ℝ) / 2) with hbnd
  have hfb : ∀ z d, 0 ≤ d → (P.map (Fv z)) (Gd d) ≤ ENNReal.ofReal (bnd d) := by
    intro z d hd
    rw [Measure.map_apply (hFvm z) (hGdm d)]
    exact cont_bound h3 h9 (Fu z) ll hll0 (hFum z) (hFcont z)
      (by
        rcases eq_or_ne z 0 with rfl | hz
        · exact hfut.comp_right Sum.inl
        · have : IsGaussianProcess (Fu z) P := by
            have h1 := hlin ℝ≥0 (fun _ => 1) (fun _ => -1) (fun u => (sf u, z)) (fun _ => (k, z))
            have e : Fu z = fun u ω => (1 : ℝ) * h (sf u) z ω + (-1) * h k z ω := by
              funext u ω; simp [hFu, sub_eq_add_neg]
            rw [e]; exact h1
          exact this)
      (hFc z) (hsame z) a B d ha0 ha2 hB0 hd
  have hstep1 : P {ω | Ev n b L h ω 0 ∧ Ev n b L h ω y} ≤
      ∫⁻ ω, Sp.indicator (fun x => ENNReal.ofReal (bnd (gap false x))
        * ENNReal.ofReal (bnd (gap true x))) (Xv ω) ∂P := by
    have hZm : Measurable (fun ω => (Xv ω, (Fv 0 ω, Fv y ω))) :=
      hXvm.prodMk ((hFvm 0).prodMk (hFvm y))
    have hbm : Measurable (fun x => ENNReal.ofReal (bnd (gap false x))
        * ENNReal.ofReal (bnd (gap true x))) := by
      simp only [hbnd, hgap]; fun_prop
    refine (measure_mono hsub).trans ?_
    rw [← Measure.map_apply hZm hTm, hlaw, Measure.prod_apply hTm,
      ← lintegral_map (hbm.indicator hSpm) hXvm]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ Sp
    swap
    · have : Prod.mk x ⁻¹' T = ∅ := by
        ext w; simp [hT, hx]
      rw [this, measure_empty]; exact zero_le
    have hpre : Prod.mk x ⁻¹' T = Gd (gap false x) ×ˢ Gd (gap true x) := by
      ext w; simp [hT, hx]
    rw [hpre, Measure.prod_prod, Set.indicator_of_mem hx]
    have h1 := (hx kk (self_mem_times kk))
    rw [hkkr] at h1
    refine mul_le_mul' (hfb 0 _ ?_) (hfb y _ ?_)
    · simp only [hgap]; linarith [h1.1]
    · simp only [hgap]; linarith [h1.2]
  -- the past and the tilts
  set Y : Option ℝ≥0 → Ω → ℝ := fun i ω => i.elim (h k y ω - h k 0 ω) (fun q => h (sp q) 0 ω)
    with hY
  have hYm : ∀ i, Measurable (Y i) := by
    rintro (_ | q)
    · exact (hin.measurable_h _ _).sub (hin.measurable_h _ _)
    · exact hin.measurable_h _ _
  have hYg : IsGaussianProcess Y P := by
    have h1 := hlin (Option ℝ≥0) (fun _ => 1) (fun i => i.elim (-1) (fun _ => 0))
      (fun i => i.elim (k, y) (fun q => (sp q, 0))) (fun i => i.elim (k, 0) (fun _ => (0, 0)))
    have e : Y = fun i ω => (1 : ℝ) * h (i.elim (k, y) (fun q => (sp q, 0))).1
          (i.elim (k, y) (fun q => (sp q, 0))).2 ω
        + (i.elim (-1) (fun _ => 0) : ℝ) * h (i.elim (k, 0) (fun _ : ℝ≥0 => ((0 : ℝ), (0 : Z4)))).1
          (i.elim (k, 0) (fun _ : ℝ≥0 => ((0 : ℝ), (0 : Z4)))).2 ω := by
      funext i ω
      rcases i with _ | q
      · show h k y ω - h k 0 ω = (1 : ℝ) * h k y ω + (-1) * h k 0 ω
        ring
      · show h (sp q) 0 ω = (1 : ℝ) * h (sp q) 0 ω + 0 * h 0 0 ω
        ring
    rw [e]
    exact h1
  have hYc : ∀ i, ∫ ω, Y i ω ∂P = 0 := by
    rintro (_ | q)
    · simp only [hY, Option.elim_none]
      rw [integral_sub ((hL2 _ _).integrable one_le_two) ((hL2 _ _).integrable one_le_two),
        hin.centred_h, hin.centred_h, sub_zero]
    · exact hin.centred_h _ _
  have eN : Y none = h k y - h k 0 := rfl
  have eS : ∀ q, Y (some q) = h (sp q) 0 := fun q => rfl
  have hspkk : sp kk = k := by rw [hsp_of kk le_rfl, hkkr]
  -- covariances with the value at time `k`
  have cov1 : ∀ i, covariance (Y i) (Y (some kk)) P
      = i.elim (G k y - k) (fun q => sp q) := by
    rintro (_ | q)
    · rw [eN, eS, hspkk, covariance_sub_left (hL2 _ _) (hL2 _ _) (hL2 _ _),
        hcovh _ hkI _ hkI, hcovh _ hkI _ hkI, min_self, sub_zero, sub_zero, hG0 k hk0 hkn]
      rfl
    · rw [eS, eS, hspkk, hcovh _ (hspI q) _ hkI, min_eq_left (hspk q), sub_zero,
        hG0 _ (hsp0 q) (hspI q).2]
      rfl
  have cov2 : ∀ i, covariance (Y i) (Y none) P
      = i.elim (2 * (k - G k y)) (fun q => -(sp q - G (sp q) y)) := by
    rintro (_ | q)
    · rw [eN, covariance_sub_left (hL2 _ _) (hL2 _ _) ((hL2 _ _).sub (hL2 _ _)),
        covariance_sub_right (hL2 _ _) (hL2 _ _) (hL2 _ _),
        covariance_sub_right (hL2 _ _) (hL2 _ _) (hL2 _ _),
        hcovh _ hkI _ hkI, hcovh _ hkI _ hkI, hcovh _ hkI _ hkI, hcovh _ hkI _ hkI]
      simp only [min_self, sub_self, sub_zero, zero_sub, hGneg, hG0 k hk0 hkn, Option.elim_none]
      ring
    · rw [eS, eN, covariance_sub_right (hL2 _ _) (hL2 _ _) (hL2 _ _),
        hcovh _ (hspI q) _ hkI, hcovh _ (hspI q) _ hkI, min_eq_left (hspk q), zero_sub, sub_zero,
        hGneg, hG0 _ (hsp0 q) (hspI q).2]
      simp only [Option.elim_some]
      ring
  have hek := he k hk0 le_rfl
  set e : ℝ := k - G k y with hee
  set A : Set (Option ℝ≥0 → ℝ) := {w | (∀ q ∈ times kk, w (some q) - a * q ≤ b)
    ∧ 0 ≤ b + a * k - w (some kk) - w none} with hA
  set φ : (Option ℝ≥0 → ℝ) → ℝ≥0∞ := fun w => ENNReal.ofReal
    ((1 + (b + a * k - w (some kk))) * (1 + (b + a * k - w (some kk) - w none))
      * Real.exp (-a * (b + a * k - w (some kk)) - a * (b + a * k - w (some kk) - w none))) with hφ
  have hAm : MeasurableSet A := by
    have : A = (⋂ q ∈ times kk, {w | w (some q) - a * q ≤ b})
        ∩ {w | 0 ≤ b + a * k - w (some kk) - w none} := by
      ext w; simp [hA]
    rw [this]
    exact (MeasurableSet.biInter (times_countable _) fun q _ =>
        measurableSet_le (by fun_prop) measurable_const).inter
      (measurableSet_le measurable_const (by fun_prop))
  have hφm : Measurable φ := by rw [hφ]; fun_prop
  set Kf : ℝ := C1 ^ 2 * Real.exp (-a ^ 2 * l) * (1 + l) ^ (-(3 : ℝ)) with hKf
  have hrpl : (1 + l) ^ (-(3 : ℝ) / 2) * (1 + l) ^ (-(3 : ℝ) / 2) = (1 + l) ^ (-(3 : ℝ)) := by
    rw [← Real.rpow_add (by linarith : (0 : ℝ) < 1 + l)]; congr 1; ring
  have hKf0 : 0 ≤ Kf :=
    mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _)
  have hstep2 : ∫⁻ ω, Sp.indicator (fun x => ENNReal.ofReal (bnd (gap false x))
        * ENNReal.ofReal (bnd (gap true x))) (Xv ω) ∂P
      ≤ ENNReal.ofReal Kf * ∫⁻ ω, A.indicator φ (fun i => Y i ω) ∂P := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun ω => ?_
    by_cases hx : Xv ω ∈ Sp
    swap
    · rw [Set.indicator_of_notMem hx]; exact zero_le
    rw [Set.indicator_of_mem hx]
    have h1 := hx kk (self_mem_times kk)
    rw [hkkr] at h1
    have eg0 : gap false (Xv ω) = b + a * k - Y (some kk) ω := rfl
    have eg1 : gap true (Xv ω) = b + a * k - Y (some kk) ω - Y none ω := by
      have h2 : Xv ω (kk, true) = h k y ω := by
        simp only [hXv, hXp, hspkk, ite_true]
      simp only [hgap, h2, eS, eN, hspkk, Pi.sub_apply]
      ring
    have hg0 : 0 ≤ gap false (Xv ω) := by simp only [hgap]; linarith [h1.1]
    have hg1 : 0 ≤ gap true (Xv ω) := by simp only [hgap]; linarith [h1.2]
    have hmem : (fun i => Y i ω) ∈ A := by
      refine ⟨fun q hq => (hx q hq).1, ?_⟩
      show 0 ≤ b + a * k - Y (some kk) ω - Y none ω
      rw [← eg1]; exact hg1
    rw [Set.indicator_of_mem hmem]
    have hbnd0 : ∀ d, 0 ≤ d → 0 ≤ bnd d := fun d hd =>
      mul_nonneg (mul_nonneg (mul_nonneg hC10 (Real.exp_pos _).le) (by linarith))
        (Real.rpow_nonneg (by linarith) _)
    rw [← ENNReal.ofReal_mul (hbnd0 _ hg0)]
    simp only [hφ]
    rw [← ENNReal.ofReal_mul hKf0]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [← eg1, ← eg0]
    set d0 := gap false (Xv ω)
    set d1 := gap true (Xv ω)
    have hexp : Real.exp (-a ^ 2 * l / 2 - a * d0) * Real.exp (-a ^ 2 * l / 2 - a * d1)
        = Real.exp (-a ^ 2 * l) * Real.exp (-a * d0 - a * d1) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    simp only [hbnd, hKf]
    rw [← hrpl]
    linear_combination (C1 ^ 2 * (1 + d0) * (1 + d1)
      * ((1 + l) ^ (-(3 : ℝ) / 2)) ^ 2) * hexp
  set Hs : ℝ → Set (Option ℝ≥0 → ℝ) := fun c => {w | ∀ q ∈ times kk, w (some q) ≤ c} with hHs
  set Hf : ℝ → (Option ℝ≥0 → ℝ) → ℝ≥0∞ := fun c w => ENNReal.ofReal
    ((1 + (c - w (some kk))) ^ 2 * Real.exp (-a * (c - w (some kk)))) with hHf
  have hHsm : ∀ c, MeasurableSet (Hs c) := by
    intro c
    have : Hs c = ⋂ q ∈ times kk, {w | w (some q) ≤ c} := by
      ext w; simp [hHs]
    rw [this]
    exact .biInter (times_countable _) fun q _ =>
      measurableSet_le (by fun_prop) measurable_const
  have hHfm : ∀ c, Measurable (Hf c) := fun c => by simp only [hHf]; fun_prop
  set H : (Option ℝ≥0 → ℝ) → ℝ≥0∞ := (Hs b).indicator (Hf b) with hH
  have hHm : Measurable H := (hHfm b).indicator (hHsm b)
  have hstep3 : ∫⁻ ω, A.indicator φ (fun i => Y i ω) ∂P
      ≤ ENNReal.ofReal ((1 + 2 * E) * Real.exp (-a ^ 2 * k / 2)) *
        ∫⁻ ω, (H (fun i => Y i ω) * ENNReal.ofReal (Real.exp (3 * Y none ω))
          + H (fun i => Y i ω) * ENNReal.ofReal (Real.exp (-3 * Y none ω))) ∂P := by
    rw [tilt h8 Y hYg hYm hYc (some kk) a (A.indicator φ) (hφm.indicator hAm) _ cov1,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun ω => ?_
    set w' : Option ℝ≥0 → ℝ := fun i => Y i ω + a * i.elim (G k y - k) (fun q => sp q) with hw'
    by_cases hw : w' ∈ A
    swap
    · rw [Set.indicator_of_notMem hw, zero_mul]; exact zero_le
    rw [Set.indicator_of_mem hw]
    simp only [Option.elim_some, hspkk]
    have w1 : w' (some kk) = Y (some kk) ω + a * k := by
      simp only [hw', Option.elim_some, hspkk]
    have w2 : w' none = Y none ω - a * e := by
      simp only [hw', Option.elim_none, hee]; ring
    have hmemH : (fun i => Y i ω) ∈ Hs b := by
      intro q hq
      have h1 := hw.1 q hq
      have h2 : w' (some q) = Y (some q) ω + a * q := by
        simp only [hw', Option.elim_some, hsp_of q hq.1]
      rw [h2] at h1
      show Y (some q) ω ≤ b
      linarith
    rw [hH, Set.indicator_of_mem hmemH]
    have hDnn : 0 ≤ b - Y (some kk) ω := sub_nonneg.2 (hmemH kk (self_mem_times kk))
    set D : ℝ := b - Y (some kk) ω with hD
    set Z : ℝ := Y none ω with hZ
    have d0eq : b + a * k - w' (some kk) = D := by rw [w1, hD]; ring
    have d1eq : b + a * k - w' (some kk) - w' none = D - Z + a * e := by
      rw [d0eq, w2]; ring
    have hd1 : 0 ≤ D - Z + a * e := by rw [← d1eq]; exact hw.2
    have hHfv : Hf b (fun i => Y i ω) = ENNReal.ofReal ((1 + D) ^ 2 * Real.exp (-a * D)) := rfl
    simp only [hφ]
    rw [d1eq, d0eq, hHfv]
    have h1D : 0 ≤ (1 + D) ^ 2 * Real.exp (-a * D) :=
      mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
    have hc0 : 0 ≤ (1 + 2 * E) * Real.exp (-a ^ 2 * k / 2) :=
      mul_nonneg (by linarith) (Real.exp_pos _).le
    rw [← ENNReal.ofReal_mul h1D, ← ENNReal.ofReal_mul h1D,
      ← ENNReal.ofReal_add (mul_nonneg h1D (Real.exp_pos _).le)
        (mul_nonneg h1D (Real.exp_pos _).le),
      ← ENNReal.ofReal_mul hc0, ← ENNReal.ofReal_mul' (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hexp : Real.exp (-a * D - a * (D - Z + a * e))
          * Real.exp (-a * Y (some kk) ω - a ^ 2 * k / 2)
        = Real.exp (-a ^ 2 * k / 2) * Real.exp (-a * b - a ^ 2 * e)
          * (Real.exp (-a * D) * Real.exp (a * Z)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      have : Y (some kk) ω = b - D := by rw [hD]; ring
      rw [this]; ring
    have hsmall : Real.exp (-a * b - a ^ 2 * e) ≤ 1 := by
      refine Real.exp_le_one_iff.2 ?_
      have h1 : 0 ≤ a * b := mul_nonneg ha0 hb.le
      have h2 : 0 ≤ a ^ 2 * e := mul_nonneg (sq_nonneg _) hek.1
      linarith
    have hpoly := poly_le ha0 ha2 hek.1 hek.2 hDnn Z
    have hZexp := exp_abs_le ha0 ha2 Z
    have hmain : (1 + D) * (1 + (D - Z + a * e))
          * (Real.exp (-a * D - a * (D - Z + a * e))
            * Real.exp (-a * Y (some kk) ω - a ^ 2 * k / 2))
        ≤ (1 + 2 * E) * Real.exp (-a ^ 2 * k / 2) *
          ((1 + D) ^ 2 * Real.exp (-a * D) * Real.exp (3 * Z)
            + (1 + D) ^ 2 * Real.exp (-a * D) * Real.exp (-3 * Z)) := by
      rw [hexp]
      have hP0 : 0 ≤ (1 + D) * (1 + (D - Z + a * e)) := mul_nonneg (by linarith) (by linarith)
      calc (1 + D) * (1 + (D - Z + a * e)) * (Real.exp (-a ^ 2 * k / 2)
              * Real.exp (-a * b - a ^ 2 * e) * (Real.exp (-a * D) * Real.exp (a * Z)))
          ≤ ((1 + 2 * E) * (1 + D) ^ 2 * Real.exp |Z|) * (Real.exp (-a ^ 2 * k / 2) * 1
              * (Real.exp (-a * D) * Real.exp (a * Z))) := by
            refine mul_le_mul hpoly ?_ (by positivity)
              (mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (Real.exp_pos _).le)
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hsmall (Real.exp_pos _).le) (by positivity)
        _ = (1 + 2 * E) * Real.exp (-a ^ 2 * k / 2) * ((1 + D) ^ 2 * Real.exp (-a * D))
              * (Real.exp |Z| * Real.exp (a * Z)) := by ring
        _ ≤ (1 + 2 * E) * Real.exp (-a ^ 2 * k / 2) * ((1 + D) ^ 2 * Real.exp (-a * D))
              * (Real.exp (3 * Z) + Real.exp (-3 * Z)) :=
            mul_le_mul_of_nonneg_left hZexp (mul_nonneg hc0 h1D)
        _ = _ := by ring
    calc _ = (1 + D) * (1 + (D - Z + a * e))
          * (Real.exp (-a * D - a * (D - Z + a * e))
            * Real.exp (-a * Y (some kk) ω - a ^ 2 * k / 2)) := by ring
      _ ≤ _ := hmain
  have hstep4 : ∀ s : ℝ, |s| = 3 →
      ∫⁻ ω, H (fun i => Y i ω) * ENNReal.ofReal (Real.exp (s * Y none ω)) ∂P
        ≤ ENNReal.ofReal (Real.exp (21 * E) * ((162 * cc + 12) * (1 + k) ^ (-(3 : ℝ) / 2))) := by
    intro s hs
    have hs2 : s ^ 2 = 9 := by rw [← sq_abs, hs]; norm_num
    have hFm : Measurable fun w : Option ℝ≥0 → ℝ => H w * ENNReal.ofReal (Real.exp (s * w none)) :=
      hHm.mul (ENNReal.measurable_ofReal.comp (by fun_prop))
    rw [tilt h8 Y hYg hYm hYc none s _ hFm _ cov2]
    have hpt : ∀ ω, H (fun i => Y i ω + s * i.elim (2 * e) (fun q => -(sp q - G (sp q) y)))
          * ENNReal.ofReal (Real.exp (s * (Y none ω
            + s * (none : Option ℝ≥0).elim (2 * e) (fun q => -(sp q - G (sp q) y)))))
          * ENNReal.ofReal (Real.exp (-s * Y none ω
            - s ^ 2 * (none : Option ℝ≥0).elim (2 * e) (fun q => -(sp q - G (sp q) y)) / 2))
        ≤ ENNReal.ofReal (Real.exp (21 * E)) * (Hs cc).indicator (Hf cc) (fun i => Y i ω) := by
      intro ω
      simp only [Option.elim_none]
      set w' : Option ℝ≥0 → ℝ :=
        fun i => Y i ω + s * i.elim (2 * e) (fun q => -(sp q - G (sp q) y)) with hw'
      by_cases hw : w' ∈ Hs b
      swap
      · rw [hH, Set.indicator_of_notMem hw, zero_mul, zero_mul]; exact zero_le
      have hsmall : ∀ q, |s * (sp q - G (sp q) y)| ≤ 3 * E := by
        intro q
        have h1 := he (sp q) (hsp0 q) (hspk q)
        rw [abs_mul, hs, abs_of_nonneg h1.1]
        exact mul_le_mul_of_nonneg_left h1.2 (by norm_num)
      have hw1 : ∀ q, w' (some q) = Y (some q) ω - s * (sp q - G (sp q) y) := by
        intro q; simp only [hw', Option.elim_some]; ring
      have hmemc : (fun i => Y i ω) ∈ Hs cc := by
        intro q hq
        have h1 := hw q hq
        rw [hw1] at h1
        have h2 := (le_abs_self _).trans (hsmall q)
        show Y (some q) ω ≤ cc
        rw [hcc]; linarith
      rw [hH, Set.indicator_of_mem hw, Set.indicator_of_mem hmemc, mul_assoc,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      have hex : s * (Y none ω + s * (2 * e)) + (-s * Y none ω - s ^ 2 * (2 * e) / 2) = 9 * e := by
        rw [← hs2]; ring
      rw [hex]
      set D' : ℝ := b - w' (some kk) with hD'
      set D'' : ℝ := cc - Y (some kk) ω with hD''
      have hD'0 : 0 ≤ D' := sub_nonneg.2 (hw kk (self_mem_times kk))
      have hdiff : D'' - D' = 3 * E - s * (k - G k y) := by
        rw [hD'', hD', hw1, hspkk, hcc]; ring
      have hsk : |s * (k - G k y)| ≤ 3 * E := by
        have := hsmall kk
        rwa [hspkk] at this
      have h1 := (le_abs_self _).trans hsk
      have h2 := (neg_le_abs _).trans hsk
      have hle : D' ≤ D'' := by linarith
      have hgap6 : D'' - D' ≤ 6 * E := by linarith
      have hHfv : Hf b w' = ENNReal.ofReal ((1 + D') ^ 2 * Real.exp (-a * D')) := rfl
      have hHfv' : Hf cc (fun i => Y i ω) =
          ENNReal.ofReal ((1 + D'') ^ 2 * Real.exp (-a * D'')) := rfl
      rw [hHfv, hHfv', ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le),
        ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal ?_
      have h3' : (1 + D') ^ 2 ≤ (1 + D'') ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      have h4 : Real.exp (-a * D') * Real.exp (9 * e) ≤ Real.exp (21 * E) * Real.exp (-a * D'') :=
          by
        rw [← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have h5 : a * (D'' - D') ≤ 2 * (6 * E) :=
          mul_le_mul ha2 hgap6 (by linarith) zero_le_two
        have h6 : e ≤ E := hek.2
        linarith only [h5, h6]
      calc (1 + D') ^ 2 * Real.exp (-a * D') * Real.exp (9 * e)
          = (1 + D') ^ 2 * (Real.exp (-a * D') * Real.exp (9 * e)) := by ring
        _ ≤ (1 + D'') ^ 2 * (Real.exp (21 * E) * Real.exp (-a * D'')) :=
            mul_le_mul h3' h4 (by positivity) (sq_nonneg _)
        _ = Real.exp (21 * E) * ((1 + D'') ^ 2 * Real.exp (-a * D'')) := by ring
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine mul_le_mul_right ?_ _
    set W : ℝ≥0 → Ω → ℝ := fun q => h (sp q) 0 with hW
    have hWm : ∀ q, Measurable (W q) := fun q => hin.measurable_h _ _
    have hWcont : ∀ ω, Continuous fun q => W q ω := by
      intro ω
      simp only [hW, hsp]
      exact (hin.continuous 0 ω).comp (by fun_prop)
    have hWg : IsGaussianProcess W P := hYg.comp_right some
    have hWc : ∀ q, ∫ ω, W q ω ∂P = 0 := fun q => hin.centred_h _ _
    have hWcov : ∀ u v, u ≤ v → v ≤ kk → covariance (W u) (W v) P = u := by
      intro u v huv hv
      simp only [hW]
      rw [hcovh _ (hspI u) _ (hspI v), hsp_mono u v huv hv, sub_zero,
        hG0 _ u.coe_nonneg ((NNReal.coe_le_coe.2 (huv.trans hv)).trans hkn)]
    have hpast := past_bound h3 h9 W kk hWm hWcont hWg hWc hWcov a cc ha32 hcc0
    rw [hkkr] at hpast
    refine le_trans ?_ hpast
    have hS : MeasurableSet {ω | ∀ q ∈ times kk, W q ω ≤ cc} :=
      (hHsm cc).preimage (Measurable.of_eval hYm)
    rw [← lintegral_indicator hS]
    exact le_of_eq rfl
  -- conclusion
  have hIpast0 : 0 ≤ Real.exp (21 * E) * ((162 * cc + 12) * (1 + k) ^ (-(3 : ℝ) / 2)) :=
    mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _))
  have hstep5 : ∫⁻ ω, A.indicator φ (fun i => Y i ω) ∂P ≤
      ENNReal.ofReal ((1 + 2 * E) * Real.exp (-a ^ 2 * k / 2) *
        (2 * (Real.exp (21 * E) * ((162 * cc + 12) * (1 + k) ^ (-(3 : ℝ) / 2))))) := by
    have hc0 : 0 ≤ (1 + 2 * E) * Real.exp (-a ^ 2 * k / 2) :=
      mul_nonneg (by linarith) (Real.exp_pos _).le
    rw [ENNReal.ofReal_mul hc0]
    refine hstep3.trans (mul_le_mul_right ?_ _)
    have hYv : Measurable fun ω i => Y i ω := Measurable.of_eval hYm
    rw [lintegral_add_left (f := fun ω => H (fun i => Y i ω)
          * ENNReal.ofReal (Real.exp (3 * Y none ω)))
        ((hHm.comp hYv).mul (ENNReal.measurable_ofReal.comp ((hYm none).const_mul 3).exp)),
      two_mul, ENNReal.ofReal_add hIpast0 hIpast0]
    exact add_le_add (hstep4 3 (by norm_num)) (hstep4 (-3) (by norm_num))
  have hfinal : P {ω | Ev n b L h ω 0 ∧ Ev n b L h ω y} ≤
      ENNReal.ofReal (Kf * ((1 + 2 * E) * Real.exp (-a ^ 2 * k / 2) *
        (2 * (Real.exp (21 * E) * ((162 * cc + 12) * (1 + k) ^ (-(3 : ℝ) / 2)))))) := by
    rw [ENNReal.ofReal_mul hKf0]
    exact hstep1.trans (hstep2.trans (mul_le_mul_right hstep5 _))
  have h2k : 2 * n - (n - l) = 2 * l + k := by rw [hk]; ring
  refine ENNReal.toReal_le_of_le_ofReal ?_ (hfinal.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)))
  · have h1 : 0 ≤ (1 + (n - l)) ^ (-(3 : ℝ) / 2) := Real.rpow_nonneg (by linarith) _
    have h2 : 0 ≤ (1 + l) ^ (-(3 : ℝ)) := Real.rpow_nonneg (by linarith) _
    have h3' : 0 ≤ 162 * cc + 12 := by linarith
    have h4 : 0 ≤ 1 + 2 * E := by linarith
    positivity
  · have hexp : Real.exp (-a ^ 2 * (2 * n - (n - l)) / 2)
        = Real.exp (-a ^ 2 * l) * Real.exp (-a ^ 2 * k / 2) := by
      rw [← Real.exp_add, h2k]; congr 1; ring
    rw [hexp]
    simp only [hKf]
    ring

end D4
