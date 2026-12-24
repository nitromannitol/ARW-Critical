-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
`E09_represent` (l.1166-1176).  The parts below do not depend on the way the
subsequence is found.
-/
import D4.Pieces.Evolution
import D4.Pieces.Heat
import D4.Pieces.Scales
import D4.Proofs.Shared.E09_tools
import D4.Proofs.Shared.E09_transfer

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap CompactlySupported

namespace D4

/-- The limit of the block densities is non-negative. -/
private lemma E09_represent_Jlim_nonneg {χ : ℝ → ℝ} {J : ℕ → ℝ → ℝ} {Jlim : ℝ → ℝ}
    (hJ : IsCoeff χ J Jlim) (z : ℝ) : 0 ≤ Jlim z := by
  have h := (hJ.lim_uniform |z|).tendsto_at
    (show z ∈ Set.Icc (-|z|) |z| from ⟨neg_abs_le z, le_abs_self z⟩)
  exact ge_of_tendsto' h fun k => hJ.nonneg _ (Nat.one_le_two_pow) z

/-- The source of (eq:cutpde) is allowed in lemma `lem:heat`. -/
private lemma E09_represent_isSource {χ : ℝ → ℝ} {J : ℕ → ℝ → ℝ} {Jlim : ℝ → ℝ}
    (hJ : IsCoeff χ J Jlim) (b A Cf : ℝ) (f : E4 → ℝ) (hf : Continuous f)
    (hfb : ∀ y, |f y| ≤ Cf) : IsSource (cutSource Jlim b A f) := by
  have hmono : ∀ y : E4, ∀ v w : ℝ, v ≤ w → cutSource Jlim b A f y w ≤ cutSource Jlim b A f y v :=
      by
    intro y v w h
    unfold cutSource
    exact mul_le_mul (Real.exp_le_exp.2 (by linarith)) (hJ.lim_monotone (by linarith))
      (E09_represent_Jlim_nonneg hJ _) (Real.exp_nonneg _)
  have hc : Continuous fun p : E4 × ℝ => cutSource Jlim b A f p.1 p.2 := by
    have := hJ.lim_continuous
    unfold cutSource
    fun_prop
  refine ⟨hc.measurable, fun y => (hc.comp (Continuous.prodMk_right y)).continuousOn,
    fun y v _ w _ h => hmono y v w h,
    fun y v _ => mul_nonneg (Real.exp_nonneg _) (E09_represent_Jlim_nonneg hJ _),
    cutSource Jlim b A (fun _ => Cf) 0 0, 0, fun y v hv => ?_⟩
  rw [pow_zero, mul_one]
  refine (hmono y 0 v hv).trans ?_
  unfold cutSource
  have h1 := (le_abs_self (f y)).trans (hfb y)
  exact mul_le_mul (Real.exp_le_exp.2 (by linarith)) (hJ.lim_monotone (by linarith))
    (E09_represent_Jlim_nonneg hJ _) (Real.exp_nonneg _)

private lemma E09_represent_measurable_kernel (x : E4) (t : ℝ) :
    Measurable fun q : ℝ × E4 => ENNReal.ofReal (heatKernelBM 4 (t - q.1) x q.2) := by
  unfold heatKernelBM
  fun_prop

/-- A source measure below `dt μ` which has the density `g (heat γ)` has the density
`g v`, where `v` is the solution of lemma `lem:heat`. -/
private lemma E09_represent_identify (h01 : H01_finitePoints) (h08 : H08_uniqueUpTo)
    (μ : Measure E4) (hμ : GoodMeasure μ) (g : E4 → ℝ → ℝ) (hg : IsSource g) (T : ℝ)
    (hT : 0 < T) (v : ℝ → E4 → ℝ≥0∞) (hv : Solves μ g v) (γ : Measure (ℝ × E4))
    [IsLocallyFiniteMeasure γ] (c : ℝ≥0∞) (hc : c ≠ ∞)
    (hdom : γ.restrict (Set.Icc 0 T ×ˢ Set.univ) ≤
      c • (timeSpace μ).restrict (Set.Icc 0 T ×ˢ Set.univ))
    (hid : γ.restrict (Set.Icc 0 T ×ˢ Set.univ) =
      ((timeSpace μ).restrict (Set.Icc 0 T ×ˢ Set.univ)).withDensity fun q =>
        ENNReal.ofReal (g q.2 (heatOf γ q.1 q.2).toReal)) :
    γ.restrict (Set.Icc 0 T ×ˢ Set.univ) =
      ((timeSpace μ).restrict (Set.Icc 0 T ×ˢ Set.univ)).withDensity fun q =>
        ENNReal.ofReal (g q.2 (v q.1 q.2).toReal) := by
  have : IsLocallyFiniteMeasure μ := hμ.1
  set S : Set (ℝ × E4) := Set.Icc 0 T ×ˢ Set.univ with hS
  have hρ : (timeSpace μ).restrict S = (volume.restrict (Set.Icc 0 T)).prod μ := by
    unfold timeSpace
    rw [hS, ← Measure.prod_restrict, Measure.restrict_univ,
      Measure.restrict_restrict measurableSet_Icc,
      Set.inter_eq_left.2 (Set.Icc_subset_Ici_self)]
  -- the parts of the time interval before `t`
  have hsub : ∀ t ≤ T, {q : ℝ × E4 | 0 ≤ q.1 ∧ q.1 < t} = Set.Ico 0 t ×ˢ Set.univ ∧
      (volume.restrict (Set.Icc 0 T)).restrict (Set.Ico 0 t) = volume.restrict (Set.Ioo 0 t) := by
    intro t ht
    refine ⟨by ext q; simp, ?_⟩
    rw [Measure.restrict_restrict measurableSet_Ico,
      Set.inter_eq_left.2 ((Set.Ico_subset_Icc_self).trans (Set.Icc_subset_Icc_right ht))]
    exact Measure.restrict_congr_set Ioo_ae_eq_Ico.symm
  have hheat : ∀ t ≤ T, ∀ x, heatOf γ t x =
      ∫⁻ q in {q : ℝ × E4 | 0 ≤ q.1 ∧ q.1 < t},
        ENNReal.ofReal (heatKernelBM 4 (t - q.1) x q.2) ∂(γ.restrict S) := by
    intro t ht x
    have hs : {q : ℝ × E4 | 0 ≤ q.1 ∧ q.1 < t} ⊆ S :=
      fun q hq => ⟨⟨hq.1, hq.2.le.trans ht⟩, Set.mem_univ _⟩
    unfold heatOf
    rw [Measure.restrict_restrict_of_subset hs]
  have hmeas : Measurable (Function.uncurry fun t x => heatOf γ t x) := by
    have hk : Measurable fun p : (ℝ × E4) × (ℝ × E4) =>
        {p : (ℝ × E4) × (ℝ × E4) | 0 ≤ p.2.1 ∧ p.2.1 < p.1.1}.indicator
          (fun p => ENNReal.ofReal (heatKernelBM 4 (p.1.1 - p.2.1) p.1.2 p.2.2)) p := by
      refine Measurable.indicator ?_ ?_
      · unfold heatKernelBM
        fun_prop
      · exact (measurableSet_le measurable_const (measurable_fst.comp measurable_snd)).inter
          (measurableSet_lt (measurable_fst.comp measurable_snd)
            (measurable_fst.comp measurable_fst))
    have e : (Function.uncurry fun t x => heatOf γ t x) = fun p : ℝ × E4 => ∫⁻ q,
        {p : (ℝ × E4) × (ℝ × E4) | 0 ≤ p.2.1 ∧ p.2.1 < p.1.1}.indicator
          (fun p => ENNReal.ofReal (heatKernelBM 4 (p.1.1 - p.2.1) p.1.2 p.2.2)) (p, q) ∂γ := by
      funext p
      dsimp only [Function.uncurry]
      unfold heatOf
      rw [← lintegral_indicator]
      · rfl
      · exact (measurableSet_le measurable_const measurable_fst).inter
          (measurableSet_lt measurable_fst measurable_const)
    rw [e]
    exact hk.lintegral_prod_right'
  -- the heat potential of `γ` is finite almost everywhere
  have hfin : ∀ᵐ q ∂(timeSpace μ).restrict S, heatOf γ q.1 q.2 ≠ ∞ := by
    have hx : ∀ᵐ x ∂μ, ∀ t ≤ T, heatOf γ t x ≠ ∞ := by
      filter_upwards [(h01 μ hμ).2] with x hx t ht
      have h0 := hx T hT 0
      simp only [pow_zero, mul_one] at h0
      have hKm : Measurable fun q : ℝ × E4 => ENNReal.ofReal (heatKernelBM 4 (t - q.1) x q.2) :=
        E09_represent_measurable_kernel x t
      have hle : heatOf γ t x ≤ c * ∫⁻ r in Set.Ioo 0 T, ∫⁻ y,
          ENNReal.ofReal (heatKernelBM 4 r x y) ∂μ := by
        have hrefl : ∫⁻ r in Set.Ioo 0 t, ∫⁻ y, ENNReal.ofReal (heatKernelBM 4 (t - r) x y) ∂μ
            = ∫⁻ r in Set.Ioo 0 t, ∫⁻ y, ENNReal.ofReal (heatKernelBM 4 r x y) ∂μ := by
          set F : ℝ → ℝ≥0∞ := fun r => ∫⁻ y, ENNReal.ofReal (heatKernelBM 4 r x y) ∂μ
          have h1 := (Measure.measurePreserving_sub_left (volume : Measure ℝ)
              t).setLIntegral_comp_preimage_emb
            (MeasurableEquiv.subLeft t).measurableEmbedding F (Set.Ioo 0 t)
          rw [Set.preimage_const_sub_Ioo, sub_zero, sub_self] at h1
          exact h1
        calc heatOf γ t x
            ≤ ∫⁻ q in {q : ℝ × E4 | 0 ≤ q.1 ∧ q.1 < t},
              ENNReal.ofReal (heatKernelBM 4 (t - q.1) x q.2) ∂(c • (timeSpace μ).restrict S) := by
              rw [hheat t ht x]
              exact lintegral_mono' (Measure.restrict_mono subset_rfl hdom) le_rfl
          _ = c * ∫⁻ r in Set.Ioo 0 t, ∫⁻ y,
              ENNReal.ofReal (heatKernelBM 4 (t - r) x y) ∂μ := by
              rw [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul, hρ,
                (hsub t ht).1, ← Measure.prod_restrict, Measure.restrict_univ, (hsub t ht).2,
                lintegral_prod _ hKm.aemeasurable]
          _ ≤ c * ∫⁻ r in Set.Ioo 0 T, ∫⁻ y, ENNReal.ofReal (heatKernelBM 4 r x y) ∂μ := by
              rw [hrefl]
              exact mul_le_mul_right (lintegral_mono_set (Set.Ioo_subset_Ioo_right ht)) c
      exact (hle.trans_lt (ENNReal.mul_lt_top hc.lt_top h0)).ne
    rw [hρ]
    have hmem : ∀ᵐ q ∂(volume.restrict (Set.Icc 0 T)).prod μ, q.1 ∈ Set.Icc 0 T :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
    filter_upwards [hmem, Measure.quasiMeasurePreserving_snd.ae hx] with q hq hq'
    exact hq' q.1 hq.2
  have hup : SolvesUpTo T μ g (fun t x => heatOf γ t x) := by
    refine ⟨hmeas, fun t ht x => ?_⟩
    have hsrc : Measurable fun q : ℝ × E4 => ENNReal.ofReal (g q.2 (heatOf γ q.1 q.2).toReal) :=
      (hg.measurable.comp (measurable_snd.prodMk hmeas.ennreal_toReal)).ennreal_ofReal
    have hK := E09_represent_measurable_kernel x t
    have hae : ∀ᵐ q ∂(timeSpace μ).restrict S,
        ENNReal.ofReal (g q.2 (heatOf γ q.1 q.2).toReal) *
            ENNReal.ofReal (heatKernelBM 4 (t - q.1) x q.2) =
          ENNReal.ofReal (heatKernelBM 4 (t - q.1) x q.2) *
            srcVal g q.2 (heatOf γ q.1 q.2) := by
      filter_upwards [hfin] with q hq
      rw [srcVal, ite_eq_right hq, mul_comm]
    have hsv : Measurable fun q : ℝ × E4 => srcVal g q.2 (heatOf γ q.1 q.2) := by
      unfold srcVal
      exact Measurable.ite (hmeas (measurableSet_singleton ∞)) measurable_const hsrc
    have hm : MeasurableSet {q : ℝ × E4 | 0 ≤ q.1 ∧ q.1 < t} :=
      (measurableSet_le measurable_const measurable_fst).inter
        (measurableSet_lt measurable_fst measurable_const)
    change heatOf γ t x = _
    rw [hheat t ht x, hid, restrict_withDensity hm,
      lintegral_withDensity_eq_lintegral_mul _ hsrc hK]
    simp only [Pi.mul_apply]
    rw [lintegral_congr_ae (ae_restrict_of_ae hae), hρ, (hsub t ht).1, ← Measure.prod_restrict,
      Measure.restrict_univ, (hsub t ht).2, lintegral_prod _ (hK.fun_mul hsv).aemeasurable]
  have heq := h08 μ hμ g hg T v (fun t x => heatOf γ t x) hv hup
  refine hid.trans (withDensity_congr_ae ?_)
  have hmem : ∀ᵐ q ∂(timeSpace μ).restrict S, q ∈ S :=
    ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)
  filter_upwards [hmem] with q hq
  rw [heq q.1 hq.1.2 q.2]

/-! ### The input fields as points of spaces of continuous functions -/

local instance E09_represent_ms1 : MeasurableSpace C(ℝ≥0 × E4, ℝ) := borel _
local instance E09_represent_bs1 : BorelSpace C(ℝ≥0 × E4, ℝ) := ⟨rfl⟩
local instance E09_represent_ms2 : MeasurableSpace C(E4, ℝ) := borel _
local instance E09_represent_bs2 : BorelSpace C(E4, ℝ) := ⟨rfl⟩
local instance E09_represent_ms3 : MeasurableSpace C(ℝ, ℝ) := borel _
local instance E09_represent_bs3 : BorelSpace C(ℝ, ℝ) := ⟨rfl⟩

/-- Continuous functions on `ℝ⁴` which vanish at the origin. -/
private abbrev E09_represent_Pin : Type := {G : C(E4, ℝ) | G 0 = 0}

/-- The values of the two fields and of the recentering. -/
private abbrev E09_represent_B : Type :=
  C(ℝ≥0 × E4, ℝ) × E09_represent_Pin × C(E4, ℝ)

private lemma E09_represent_pin_polish : PolishSpace E09_represent_Pin :=
  (isClosed_eq (ContinuousEvalConst.continuous_eval_const (0 : E4))
    continuous_const).polishSpace

local instance E09_represent_pp : PolishSpace E09_represent_Pin := E09_represent_pin_polish

/-- The assumptions on the two fields only see their law. -/
private lemma E09_represent_input {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {χ : ℝ → ℝ} {X : ℝ≥0 → E4 → Ω → ℝ} {F : E4 → Ω → ℝ}
    (hI : IsInput χ P X F) (V : Ω → E09_represent_B) (hV : Measurable V)
    (hVX : ∀ ω l x, (V ω).1 (l, x) = X l x ω) (hVF : ∀ ω x, (V ω).2.1.1 x = F x ω) :
    IsInput χ (P.map V) (fun l x β => β.1 (l, x)) (fun x β => β.2.1.1 x) := by
  have h1 : ∀ p : ℝ≥0 × E4, Measurable fun β : E09_represent_B => β.1 p := fun p =>
    (ContinuousEvalConst.continuous_eval_const p).measurable.comp measurable_fst
  have h2 : ∀ x : E4, Measurable fun β : E09_represent_B => β.2.1.1 x := fun x =>
    (ContinuousEvalConst.continuous_eval_const x).measurable.comp
      (measurable_subtype_coe.comp (measurable_fst.comp measurable_snd))
  have hi1 : ∀ (g : E09_represent_B → ℝ), Measurable g →
      ∫ β, g β ∂P.map V = ∫ ω, g (V ω) ∂P := fun g hg =>
    integral_map hV.aemeasurable hg.aestronglyMeasurable
  refine ⟨⟨fun l x => h1 (l, x), fun β => β.1.continuous, ⟨fun I => ?_⟩, fun l x => ?_,
    fun l x k y => ?_⟩, ⟨fun x => h2 x, fun β => β.2.1.1.continuous, ⟨fun I => ?_⟩,
    fun x => ?_, fun β => β.2.1.2, fun x y => ?_⟩, ?_⟩
  · have hg : Measurable fun β : E09_represent_B => I.restrict fun p : ℝ≥0 × E4 => β.1 (p.1, p.2) :=
      measurable_pi_iff.2 fun i => h1 _
    have he : (fun β : E09_represent_B => I.restrict fun p : ℝ≥0 × E4 => β.1 (p.1, p.2)) ∘ V
        = fun ω => I.restrict fun p : ℝ≥0 × E4 => X p.1 p.2 ω := by
      funext ω i
      exact hVX ω _ _
    refine ⟨hg.aemeasurable, ?_⟩
    rw [Measure.map_map hg hV, he]
    exact (hI.scale.gaussian.hasGaussianLaw I).isGaussian_map
  · rw [hi1 _ (h1 (l, x))]
    simp only [hVX]
    exact hI.scale.centred l x
  · rw [hi1 (fun β => β.1 (l, x) * β.1 (k, y)) ((h1 (l, x)).mul (h1 (k, y)))]
    simp only [hVX]
    exact hI.scale.covariance l x k y
  · have hg : Measurable fun β : E09_represent_B => I.restrict fun x : E4 => β.2.1.1 x :=
      measurable_pi_iff.2 fun i => h2 _
    have he : (fun β : E09_represent_B => I.restrict fun x : E4 => β.2.1.1 x) ∘ V
        = fun ω => I.restrict fun x : E4 => F x ω := by
      funext ω i
      exact hVF ω _
    refine ⟨hg.aemeasurable, ?_⟩
    rw [Measure.map_map hg hV, he]
    exact (hI.pinned.gaussian.hasGaussianLaw I).isGaussian_map
  · rw [hi1 _ (h2 x)]
    simp only [hVF]
    exact hI.pinned.centred x
  · rw [hi1 (fun β => β.2.1.1 x * β.2.1.1 y) ((h2 x).mul (h2 y))]
    simp only [hVF]
    exact hI.pinned.covariance x y
  · have ha : Measurable fun (β : E09_represent_B) (p : ℝ≥0 × E4) => β.1 (p.1, p.2) :=
      measurable_pi_iff.2 fun p => h1 _
    have hb : Measurable fun (β : E09_represent_B) (x : E4) => β.2.1.1 x :=
      measurable_pi_iff.2 fun x => h2 _
    have hea : (fun (β : E09_represent_B) (p : ℝ≥0 × E4) => β.1 (p.1, p.2)) ∘ V
        = fun ω p => X p.1 p.2 ω := by
      funext ω p
      exact hVX ω _ _
    have heb : (fun (β : E09_represent_B) (x : E4) => β.2.1.1 x) ∘ V = fun ω x => F x ω := by
      funext ω x
      exact hVF ω x
    rw [indepFun_iff_map_prod_eq_prod_map_map ha.aemeasurable hb.aemeasurable,
      Measure.map_map (ha.prodMk hb) hV, Measure.map_map ha hV, Measure.map_map hb hV]
    have := (indepFun_iff_map_prod_eq_prod_map_map (μ := P)
      (hea ▸ (ha.comp hV).aemeasurable) (heb ▸ (hb.comp hV).aemeasurable)).1 hI.indep
    rw [hea, heb, ← this]
    exact congrArg (fun g => P.map g) (funext fun ω => Prod.ext (congrFun hea ω) (congrFun heb ω))

/-! ### The limit measure as a function of the input -/

private noncomputable def E09_represent_clip (C t : ℝ) : ℝ := max (-C) (min t C)

private lemma E09_represent_clip_abs {C : ℝ} (hC : 0 ≤ C) (t : ℝ) :
    |E09_represent_clip C t| ≤ C := by
  unfold E09_represent_clip
  exact abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

private lemma E09_represent_clip_eq {C t : ℝ} (h : |t| ≤ C) : E09_represent_clip C t = t := by
  unfold E09_represent_clip
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [min_eq_left h2, max_eq_right h1]

private lemma E09_represent_clip_continuous (C : ℝ) : Continuous (E09_represent_clip C) := by
  unfold E09_represent_clip
  fun_prop

private lemma E09_represent_clip_uniform (C : ℝ) : UniformContinuous (E09_represent_clip C) :=
  ((LipschitzWith.id.min_const C).const_max (-C)).uniformContinuous

-- One long proof: the default number of heartbeats is not enough for it.
set_option maxHeartbeats 1000000 in
private lemma E09_represent_limit (h07 : H07_measurable) (h03 : M03_limit) (h04 : M04_properties)
    {χ : 𝓢(ℝ, ℝ)} (hχ : Admissible χ) {J : ℕ → ℝ → ℝ} {Jlim : ℝ → ℝ} (hJ : IsCoeff χ J Jlim)
    (b : ℕ) (hb : 1 ≤ b) (A T : ℝ) {Cf : ℝ} (hCf : 0 ≤ Cf)
    (ν : Measure E09_represent_B) [IsProbabilityMeasure ν]
    (hin : IsInput χ ν (fun l x β => β.1 (l, x)) (fun x β => β.2.1.1 x)) :
    ∃ (Dh : E09_represent_B → Measure E4) (v : E09_represent_B → ℝ → E4 → ℝ≥0∞)
      (G : E09_represent_B → Measure (ℝ × E4)),
      (∀ β, IsLocallyFiniteMeasure (Dh β)) ∧
      (∀ᵐ β ∂ν, ∀ f : E4 → ℝ, Continuous f → HasCompactSupport f →
        Tendsto (fun k => ∫ x, f x ∂approxMeasure
          (fun l x (β : E09_represent_B) => β.1 (l, x)) b k β) atTop (𝓝 (∫ x, f x ∂Dh β))) ∧
      (∀ᵐ β ∂ν, GoodMeasure (Dh β) ∧ Solves (Dh β)
        (cutSource Jlim b A (fun y => E09_represent_clip Cf (β.2.2 y))) (v β)) ∧
      Measurable G ∧ (∀ β, IsLocallyFiniteMeasure (G β)) ∧
      (∀ β, G β = ((timeSpace (Dh β)).restrict (Set.Icc 0 T ×ˢ Set.univ)).withDensity fun q =>
        ENNReal.ofReal (cutSource Jlim b A (fun y => E09_represent_clip Cf (β.2.2 y)) q.2
          (v β q.1 q.2).toReal)) := by
  classical
  set Xb : ℝ≥0 → E4 → E09_represent_B → ℝ := fun l x β => β.1 (l, x) with hXb
  set Fb : E4 → E09_represent_B → ℝ := fun x β => β.2.1.1 x with hFb
  have hex : ∀ b' : ℕ, ∃ D : E09_represent_B → Measure E4, 1 ≤ b' → IsBarrierMeasure ν Xb b' D := by
    intro b'
    by_cases h : 1 ≤ b'
    · obtain ⟨D, hD⟩ := h03 χ hχ E09_represent_B ν Xb Fb hin b' h
      exact ⟨D, fun _ => hD⟩
    · exact ⟨fun _ => 0, fun h' => absurd h' h⟩
  choose Df hDf using hex
  have hgood := (h04 χ hχ E09_represent_B ν Xb Fb hin Df hDf).1 b hb
  have hD := hDf b hb
  set Dh : E09_represent_B → Measure E4 := fun β =>
    if ∀ n : ℕ, Df b β (Metric.ball 0 n) < ∞ then Df b β else 0 with hDh
  have hfin : ∀ β, IsLocallyFiniteMeasure (Dh β) := by
    intro β
    by_cases h : ∀ n : ℕ, Df b β (Metric.ball 0 n) < ∞
    · have e : Dh β = Df b β := ite_eq_left h
      rw [e]
      refine ⟨fun x => ?_⟩
      obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
      exact ⟨Metric.ball 0 n, Metric.isOpen_ball.mem_nhds (by simpa using hn), h n⟩
    · have e : Dh β = 0 := ite_eq_right h
      rw [e]
      infer_instance
  have heq : ∀ᵐ β ∂ν, Dh β = Df b β := by
    filter_upwards [hD.locallyFinite] with β hβ
    exact ite_eq_left fun n => measure_ball_lt_top
  have hDhm : Measurable Dh := by
    refine Measurable.ite ?_ hD.measurable measurable_const
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun n => measurableSet_lt
      ((Measure.measurable_coe Metric.isOpen_ball.measurableSet).comp hD.measurable)
      measurable_const
  set g : E09_represent_B → E4 → ℝ → ℝ := fun β =>
    cutSource Jlim b A (fun y => E09_represent_clip Cf (β.2.2 y)) with hg
  have hsrc : ∀ β, IsSource (g β) := fun β =>
    E09_represent_isSource hJ b A Cf _
      ((E09_represent_clip_continuous Cf).comp β.2.2.continuous)
      (fun y => E09_represent_clip_abs hCf _)
  have hev : Measurable fun q : E09_represent_B × E4 × ℝ => q.1.2.2 q.2.1 :=
    (Continuous.eval (continuous_snd.comp (continuous_snd.comp continuous_fst))
      (continuous_fst.comp continuous_snd)).measurable
  have hgm : Measurable fun q : E09_represent_B × E4 × ℝ => g q.1 q.2.1 q.2.2 := by
    have h1 : Measurable fun q : E09_represent_B × E4 × ℝ =>
        A + E09_represent_clip Cf (q.1.2.2 q.2.1) - q.2.2 :=
      (measurable_const.add ((E09_represent_clip_continuous Cf).measurable.comp hev)).sub
        (measurable_snd.comp measurable_snd)
    exact (Real.measurable_exp.comp (h1.const_mul 2)).mul
      (hJ.lim_continuous.measurable.comp (h1.const_add (b : ℝ)))
  obtain ⟨v, hvm, hv⟩ := h07 E09_represent_B ν Dh g hDhm hgm (by
    filter_upwards [hgood, heq] with β h1 h2
    exact ⟨h2 ▸ h1, hsrc β⟩)
  set w : E09_represent_B → ℝ × E4 → ℝ≥0∞ := fun β q =>
    ENNReal.ofReal (g β q.2 (v β q.1 q.2).toReal) with hw
  have hwm : Measurable fun p : E09_represent_B × ℝ × E4 => w p.1 p.2 :=
    ENNReal.measurable_ofReal.comp (hgm.comp (measurable_fst.prodMk
      ((measurable_snd.comp measurable_snd).prodMk hvm.ennreal_toReal)))
  set G : E09_represent_B → Measure (ℝ × E4) := fun β =>
    ((timeSpace (Dh β)).restrict (Set.Icc 0 T ×ˢ Set.univ)).withDensity (w β) with hG
  have hres : ∀ β, (timeSpace (Dh β)).restrict (Set.Icc 0 T ×ˢ Set.univ)
      = (volume.restrict (Set.Icc 0 T)).prod (Dh β) := by
    intro β
    have := hfin β
    unfold timeSpace
    rw [← Measure.prod_restrict, Measure.restrict_univ,
      Measure.restrict_restrict measurableSet_Icc,
      Set.inter_eq_left.2 Set.Icc_subset_Ici_self]
  refine ⟨Dh, v, G, hfin, ?_, ?_, ?_, ?_, fun β => rfl⟩
  · filter_upwards [hD.vague, heq] with β h1 h2 f hf hfs
    rw [h2]
    exact h1 f hf hfs
  · filter_upwards [hgood, heq, hv] with β h1 h2 h3
    exact ⟨h2 ▸ h1, h3⟩
  · have e : G = fun β => ((volume.restrict (Set.Icc 0 T)).prod (Dh β)).withDensity (w β) := by
      funext β
      rw [hG]
      exact congrArg (fun m : Measure (ℝ × E4) => m.withDensity (w β)) (hres β)
    rw [e]
    exact E09_represent_measurable_density T Dh hDhm hfin w hwm
  · intro β
    have := hfin β
    set c : ℝ≥0∞ := ENNReal.ofReal (cutSource Jlim b A (fun _ => Cf) 0 0) with hc
    have hle : ∀ q, w β q ≤ c := by
      intro q
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : A + E09_represent_clip Cf (β.2.2 q.2) - (v β q.1 q.2).toReal ≤ A + Cf - 0 := by
        have := (abs_le.1 (E09_represent_clip_abs hCf (β.2.2 q.2))).2
        have := (ENNReal.toReal_nonneg : 0 ≤ (v β q.1 q.2).toReal)
        linarith
      show Real.exp _ * Jlim _ ≤ Real.exp _ * Jlim _
      exact mul_le_mul (Real.exp_le_exp.2 (by linarith)) (hJ.lim_monotone (by linarith))
        (E09_represent_Jlim_nonneg hJ _) (Real.exp_nonneg _)
    have hGc : G β ≤ c • (volume.restrict (Set.Icc 0 T)).prod (Dh β) := by
      rw [hG]
      simp only []
      rw [hres β, ← withDensity_const]
      exact withDensity_mono (ae_of_all _ hle)
    refine ⟨fun x => ?_⟩
    obtain ⟨s, hs, hms⟩ := ((volume.restrict (Set.Icc 0 T)).prod (Dh β)).finiteAt_nhds x
    refine ⟨s, hs, lt_of_le_of_lt (hGc s) ?_⟩
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (by rw [hc]; exact ENNReal.ofReal_lt_top) hms

/-- A barrier measure is the function of the input given by `Dh`. -/
private lemma E09_represent_same {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → E4 → Ω → ℝ) (b : ℕ) (D : Ω → Measure E4) (hD : IsBarrierMeasure P X b D)
    (ν : Measure E09_represent_B) (Dh : E09_represent_B → Measure E4)
    (hfin : ∀ β, IsLocallyFiniteMeasure (Dh β))
    (hDh : ∀ᵐ β ∂ν, ∀ f : E4 → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun k => ∫ x, f x ∂approxMeasure
        (fun l x (β : E09_represent_B) => β.1 (l, x)) b k β) atTop (𝓝 (∫ x, f x ∂Dh β)))
    (W : Ω → E09_represent_B) (hW : Measurable W) (hlaw : P.map W = ν)
    (hWX : ∀ ω l x, (W ω).1 (l, x) = X l x ω) : ∀ᵐ ω ∂P, D ω = Dh (W ω) := by
  rw [← hlaw] at hDh
  filter_upwards [hD.locallyFinite, hD.vague, ae_of_ae_map hW.aemeasurable hDh] with ω h1 h2 h3
  have := hfin (W ω)
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f => ?_
  have e : ∀ k, approxMeasure (fun l x (β : E09_represent_B) => β.1 (l, x)) b k (W ω)
      = approxMeasure X b k ω := fun k => by
    unfold approxMeasure
    simp only [hWX]
  exact tendsto_nhds_unique (h2 f f.continuous f.hasCompactSupport)
    ((h3 f f.continuous f.hasCompactSupport).congr fun k => by rw [e k])

/-! ### The lattice data as points of a Polish space -/

private abbrev E09_represent_A : Type :=
  (Z4 → C(ℝ, ℝ)) × (Z4 → ℝ) × (Z4 → ℝ) × E09_represent_B

private lemma E09_represent_A_borel : BorelSpace E09_represent_A := by
  have h1 : BorelSpace (Z4 → C(ℝ, ℝ)) := inferInstance
  have h2 : BorelSpace E09_represent_Pin := inferInstance
  have h3 : BorelSpace (E09_represent_Pin × C(E4, ℝ)) := inferInstance
  have h4 : BorelSpace E09_represent_B := inferInstance
  have h5 : BorelSpace ((Z4 → ℝ) × E09_represent_B) := inferInstance
  have h6 : BorelSpace ((Z4 → ℝ) × (Z4 → ℝ) × E09_represent_B) := inferInstance
  exact (inferInstance : BorelSpace E09_represent_A)

local instance E09_represent_bsA : BorelSpace E09_represent_A := E09_represent_A_borel

private lemma E09_represent_B_polish : PolishSpace E09_represent_B := by
  have h1 : PolishSpace C(ℝ≥0 × E4, ℝ) := inferInstance
  have h2 : PolishSpace C(E4, ℝ) := inferInstance
  have h3 : PolishSpace (E09_represent_Pin × C(E4, ℝ)) := inferInstance
  exact (inferInstance : PolishSpace E09_represent_B)

local instance E09_represent_ppB : PolishSpace E09_represent_B := E09_represent_B_polish

private lemma E09_represent_A_polish : PolishSpace E09_represent_A := by
  have h1 : PolishSpace (Z4 → C(ℝ, ℝ)) := inferInstance
  have h2 : PolishSpace (Z4 → ℝ) := inferInstance
  have h3 : PolishSpace ((Z4 → ℝ) × E09_represent_B) := inferInstance
  have h4 : SecondCountableTopology ((Z4 → ℝ) × (Z4 → ℝ) × E09_represent_B) := inferInstance
  have h5 : TopologicalSpace.IsCompletelyMetrizableSpace
      ((Z4 → ℝ) × (Z4 → ℝ) × E09_represent_B) := inferInstance
  have h6 : PolishSpace ((Z4 → ℝ) × (Z4 → ℝ) × E09_represent_B) := { }
  have h7 : SecondCountableTopology E09_represent_A := inferInstance
  have h8 : TopologicalSpace.IsCompletelyMetrizableSpace E09_represent_A := inferInstance
  exact { }

local instance E09_represent_ppA : PolishSpace E09_represent_A := E09_represent_A_polish

/-- The pay-off read from a point of the Polish space. -/
private noncomputable def E09_represent_payA (n b A Cf : ℝ) (a : E09_represent_A) (x : Z4) : ℝ :=
  payoff n b (A + E09_represent_clip Cf (a.2.2.1 x))
    (fun s y (a : E09_represent_A) => a.1 y s) a x

private lemma E09_represent_payA_measurable (n b A Cf : ℝ) (x : Z4) :
    Measurable fun a : E09_represent_A => E09_represent_payA n b A Cf a x := by
  classical
  have hev : ∀ s : ℝ, Continuous fun a : E09_represent_A => a.1 x s := fun s =>
    (ContinuousEvalConst.continuous_eval_const s).comp ((continuous_apply x).comp continuous_fst)
  have hset : MeasurableSet
      {a : E09_represent_A | Below n b (fun s y (a : E09_represent_A) => a.1 y s) a x} := by
    have : {a : E09_represent_A | Below n b (fun s y (a : E09_represent_A) => a.1 y s) a x}
        = ⋂ s ∈ Set.Icc 0 n, {a : E09_represent_A | a.1 x s - slope n * s ≤ b} := by
      ext a
      simp [Below]
    rw [this]
    exact (isClosed_biInter fun s _ =>
      isClosed_le ((hev s).sub continuous_const) continuous_const).measurableSet
  unfold E09_represent_payA payoff
  refine Measurable.ite hset ?_ measurable_const
  refine Measurable.max (((hev n).measurable.sub_const _).add ?_) measurable_const
  exact measurable_const.add ((E09_represent_clip_continuous Cf).measurable.comp
    ((measurable_pi_apply x).comp (measurable_fst.comp (measurable_snd.comp measurable_snd))))

private lemma E09_represent_pay {Ω : Type} {n : ℝ} (hn : 0 ≤ n) (b d : ℝ) (h : ℝ → Z4 → Ω → ℝ)
    (ω : Ω) (x : Z4) :
    0 ≤ payoff n b d h ω x ∧ payoff n b d h ω x ≤ max (b + slope n * n - mlat n + d) 0 := by
  unfold payoff
  split_ifs with hB
  · refine ⟨le_max_right _ _, max_le_max ?_ le_rfl⟩
    have := hB n ⟨hn, le_rfl⟩
    linarith
  · exact ⟨le_rfl, le_max_right _ _⟩

private lemma E09_represent_pay_mono {Ω : Type} (n b : ℝ) {d d' : ℝ} (hd : d ≤ d')
    (h : ℝ → Z4 → Ω → ℝ) (ω : Ω) (x : Z4) : payoff n b d h ω x ≤ payoff n b d' h ω x := by
  unfold payoff
  split_ifs
  · exact max_le_max (by linarith) le_rfl
  · exact le_rfl

/-! ### The pairings -/

private lemma E09_represent_sites {N : ℝ} (hN : 0 < N) (ψ : ℝ × E4 → ℝ) (hψ : HasCompactSupport ψ) :
    ∃ s : Finset Z4, ∀ t : ℝ, ∀ x ∉ s, ψ (t, N⁻¹ • toE x) = 0 := by
  set K : Set E4 := Prod.snd '' tsupport ψ with hKdef
  have hK : IsCompact K := hψ.isCompact.image continuous_snd
  have hfin : {x : Z4 | N⁻¹ • toE x ∈ K}.Finite := by
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    refine Set.Finite.subset (Set.Finite.pi (t := fun _ : Fin 4 => Set.Icc (-⌈N * R⌉) ⌈N * R⌉)
      (fun _ => Set.finite_Icc _ _)) ?_
    intro x hx i _
    have h1 : ‖N⁻¹ • toE x‖ ≤ R := by simpa using hR hx
    have h2 : ‖(N⁻¹ • toE x) i‖ ≤ ‖N⁻¹ • toE x‖ := PiLp.norm_apply_le _ i
    have h3 : (N⁻¹ • toE x) i = N⁻¹ * (x i : ℝ) := by simp [toE]
    rw [h3, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hN)] at h2
    have h4 : |(x i : ℝ)| ≤ N * R := by
      have := h2.trans h1
      rwa [inv_mul_le_iff₀ hN] at this
    have h5 : |(x i : ℝ)| ≤ (⌈N * R⌉ : ℝ) := h4.trans (Int.le_ceil _)
    have h6 : |x i| ≤ ⌈N * R⌉ := by exact_mod_cast h5
    exact Set.mem_Icc.2 (abs_le.1 h6)
  refine ⟨hfin.toFinset, fun t x hx => ?_⟩
  rw [Set.Finite.mem_toFinset] at hx
  by_contra h
  exact hx ⟨(t, N⁻¹ • toE x), subset_tsupport _ h, rfl⟩

private lemma E09_represent_summable {N : ℝ} (hN : 0 < N) (r : Z4 → ℝ) (ψ : ℝ × E4 → ℝ)
    (hψ : HasCompactSupport ψ) (t : ℝ) : Summable fun x : Z4 => r x * ψ (t, N⁻¹ • toE x) := by
  obtain ⟨s, hs⟩ := E09_represent_sites hN ψ hψ
  refine summable_of_ne_finset_zero (s := s) fun x hx => ?_
  rw [hs t x hx, mul_zero]

/-- The pairing with the lattice sources, as a linear functional of the test. -/
private noncomputable def E09_represent_pairing {N : ℝ} (hN : 0 < N) (J : ℕ) (r : ℕ → Z4 → ℝ) :
    C_c(ℝ × E4, ℝ) →ₗ[ℝ] ℝ where
  toFun f := gammaPair N J r f
  map_add' f g := by
    unfold gammaPair
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← (E09_represent_summable hN (r j) f f.hasCompactSupport _).tsum_add
      (E09_represent_summable hN (r j) g g.hasCompactSupport _)]
    refine tsum_congr fun x => ?_
    simp [mul_add]
  map_smul' c f := by
    rw [RingHom.id_apply, smul_eq_mul]
    unfold gammaPair
    rw [mul_left_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← tsum_mul_left]
    refine tsum_congr fun x => ?_
    simp [mul_left_comm]

private lemma E09_represent_gammaPair_nonneg (N : ℝ) (J : ℕ) (r : ℕ → Z4 → ℝ) (hr : ∀ j x,
    0 ≤ r j x)
    (f : ℝ × E4 → ℝ) (hf : ∀ y, 0 ≤ f y) : 0 ≤ gammaPair N J r f := by
  unfold gammaPair
  refine mul_nonneg (inv_nonneg.2 (by positivity))
    (Finset.sum_nonneg fun j _ => tsum_nonneg fun x => mul_nonneg (hr _ _) (hf _))

private lemma E09_represent_pairing_measurable {Ω : Type*} [MeasurableSpace Ω] (h11 : E01_duhamel)
    {N : ℝ} (hN : 0 < N) (J : ℕ) (H : Ω → Z4 → ℝ) (hHm : ∀ x, Measurable fun ω => H ω x)
    (hH : ∀ ω x, 0 ≤ H ω x) (C : Ω → ℝ) (hC : ∀ ω x, H ω x ≤ C ω) (ψ : ℝ × E4 → ℝ)
    (hψ : HasCompactSupport ψ) : Measurable fun ω => gammaPair N J (rho (H ω)) ψ := by
  obtain ⟨s, hs⟩ := E09_represent_sites hN ψ hψ
  have e : ∀ ω, gammaPair N J (rho (H ω)) ψ = (N ^ 4)⁻¹ * ∑ j ∈ Finset.range (J + 1),
      ∑ x ∈ s, rho (H ω) j x * ψ ((j : ℝ) / N ^ 2, N⁻¹ • toE x) := by
    intro ω
    unfold gammaPair
    congr 1
    refine Finset.sum_congr rfl fun j _ => tsum_eq_sum fun x hx => ?_
    rw [hs _ x hx, mul_zero]
  simp only [e]
  refine Measurable.const_mul (Finset.measurable_sum _ fun j _ => Finset.measurable_sum _
    fun x _ => ?_) _
  exact (E09_represent_measurable_rho h11 H hHm hH C hC j x).mul_const _

/-- Integration against a measure, as a linear functional. -/
private noncomputable def E09_represent_int {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasureOnCompacts μ] :
    C_c(Y, ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∫ y, f y ∂μ
  map_add' f g := integral_add (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)
    (g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport)
  map_smul' c f := by
    rw [RingHom.id_apply]
    exact integral_smul c _

private lemma E09_represent_cell {N : ℝ} (hN : N ≠ 0) (x : Z4) : cell N (N⁻¹ • toE x) = x := by
  funext i
  have : N * (N⁻¹ • toE x) i = (x i : ℝ) := by simp [toE, mul_inv_cancel_left₀ hN]
  unfold cell
  rw [this, Int.floor_intCast]

/-- The data of prop:evolution along a subsequence. -/
private lemma E09_represent_sub {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {χ : ℝ → ℝ}
    {Nk : ℕ → ℝ} {h : ℕ → ℝ → Z4 → Ω → ℝ} {Fl : ℕ → Z4 → Ω → ℝ} {X : ℝ≥0 → E4 → Ω → ℝ}
    {F : E4 → Ω → ℝ} {Xlim : (E4 → ℝ) → Ω → ℝ} {b : ℕ} {D : Ω → Measure E4} {Cf : ℝ}
    {fN : ℕ → Ω → Z4 → ℝ} {f : Ω → E4 → ℝ} (hE : EvData χ Nk P h Fl X F Xlim b D Cf fN f)
    (τ : ℕ → ℕ) (hτ : StrictMono τ) :
    EvData χ (fun k => Nk (τ k)) P (fun k => h (τ k)) (fun k => Fl (τ k)) X F Xlim b D Cf
      (fun k => fN (τ k)) f where
  coupling :=
    { large := hE.coupling.large.comp hτ.tendsto_atTop
      one_le := fun k => hE.coupling.one_le (τ k)
      lattice := fun k => hE.coupling.lattice (τ k)
      input := hE.coupling.input
      scaleLimit := hE.coupling.scaleLimit
      coarse := by
        filter_upwards [hE.coupling.coarse] with ω hω S R
        exact fun u hu => hτ.tendsto_atTop.eventually (hω S R u hu)
      pinned := by
        filter_upwards [hE.coupling.pinned] with ω hω R
        exact fun u hu => hτ.tendsto_atTop.eventually (hω R u hu)
      fine := fun φ hφ => (hE.coupling.fine φ hφ).comp hτ.tendsto_atTop }
  one_le_b := hE.one_le_b
  barrier := hE.barrier
  good := hE.good
  measurable_fN := fun k => hE.measurable_fN (τ k)
  measurable_f := hE.measurable_f
  continuous_f := hE.continuous_f
  bound_fN := fun k => hE.bound_fN (τ k)
  bound_f := hE.bound_f
  tendsto_f := by
    filter_upwards [hE.tendsto_f] with ω hω K hK ε hε
    exact hτ.tendsto_atTop.eventually (hω K hK ε hε)

/-! ### Convergence in probability of one pairing to its value on the input -/

private lemma E09_represent_core (h03d : E03_domination) (h10 : E10_identify)
    (h08 : H08_uniqueUpTo) (h01 : H01_finitePoints) (h02 : E02_oneSite) (h11 : E01_duhamel)
    (hS08 : S08_variance) (h03 : M03_limit) (h04 : M04_properties)
    {χ : 𝓢(ℝ, ℝ)} (hχ : Admissible χ) {J : ℕ → ℝ → ℝ} {Jlim : ℝ → ℝ} (hJ : IsCoeff χ J Jlim)
    (hCL : ChargeLimit χ J) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Nk : ℕ → ℝ} {h : ℕ → ℝ → Z4 → Ω → ℝ} {Fl : ℕ → Z4 → Ω → ℝ} {X : ℝ≥0 → E4 → Ω → ℝ}
    {F : E4 → Ω → ℝ} {Xlim : (E4 → ℝ) → Ω → ℝ} {b : ℕ} {D : Ω → Measure E4} {Cf : ℝ}
    {fN : ℕ → Ω → Z4 → ℝ} {f : Ω → E4 → ℝ} (hE : EvData χ Nk P h Fl X F Xlim b D Cf fN f)
    {A T : ℝ} (hA : 0 ≤ A) (hT : 0 < T) (hCf : 0 ≤ Cf)
    (V : Ω → E09_represent_B) (hV : Measurable V) (hVX : ∀ ω l x, (V ω).1 (l, x) = X l x ω)
    (hVF : ∀ ω x, (V ω).2.1.1 x = F x ω) (hVf : ∀ ω y, (V ω).2.2 y = f ω y)
    (Dh : E09_represent_B → Measure E4) (v : E09_represent_B → ℝ → E4 → ℝ≥0∞)
    (G : E09_represent_B → Measure (ℝ × E4)) (hDhfin : ∀ β, IsLocallyFiniteMeasure (Dh β))
    (hDhv : ∀ᵐ β ∂P.map V, ∀ f : E4 → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun k => ∫ x, f x ∂approxMeasure
        (fun l x (β : E09_represent_B) => β.1 (l, x)) b k β) atTop (𝓝 (∫ x, f x ∂Dh β)))
    (hgood : ∀ᵐ β ∂P.map V, GoodMeasure (Dh β) ∧ Solves (Dh β)
      (cutSource Jlim b A (fun y => E09_represent_clip Cf (β.2.2 y))) (v β))
    (hGm : Measurable G) (hGfin : ∀ β, IsLocallyFiniteMeasure (G β))
    (hGeq : ∀ β, G β = ((timeSpace (Dh β)).restrict (Set.Icc 0 T ×ˢ Set.univ)).withDensity fun q =>
      ENNReal.ofReal (cutSource Jlim b A (fun y => E09_represent_clip Cf (β.2.2 y)) q.2
        (v β q.1 q.2).toReal))
    (E : ℕ → C_c(ℝ × E4, ℝ))
    (hEdet : ∀ μ₁ μ₂ : Measure (ℝ × E4), IsLocallyFiniteMeasure μ₁ → IsLocallyFiniteMeasure μ₂ →
      (∀ m, ∫ q, E m q ∂μ₁ = ∫ q, E m q ∂μ₂) → μ₁ = μ₂) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ m, Tendsto (fun k => ∫ ω, min
      |gammaPair (Nk (σ k)) ⌊T * Nk (σ k) ^ 2⌋₊ (rho (evPay χ Nk h b A fN (σ k) ω)) (E m)
        - ∫ q, E m q ∂G (V ω)| 1 ∂P) atTop (𝓝 0) := by
  classical
  obtain ⟨-, hVmono, hV0, hVtop, -⟩ := hS08 χ hχ
  have hN : ∀ k, 0 < Nk k := fun k => lt_of_lt_of_le one_pos (hE.coupling.one_le k)
  have hVsc : ∀ k, 0 ≤ Vsc χ (Nk k) := fun k => by
    have := hVmono.monotoneOn Set.self_mem_Ici (show Nk k ∈ Set.Ici (0 : ℝ) from (hN k).le)
      (hN k).le
    rwa [hV0] at this
  -- the data as points of a Polish space
  have hc1 : ∀ ω, Continuous fun s : ℝ => (V ω).1 (s.toNNReal, 0) := fun ω =>
    (V ω).1.continuous.comp (continuous_real_toNNReal.prodMk continuous_const)
  set U : ℕ → Ω → E09_represent_A := fun k ω =>
    (fun x => ⟨fun s => h k s x ω, (hE.coupling.lattice k).continuous x ω⟩,
      fun x => Fl k x ω, fN k ω, V ω) with hU
  set Ulim : Ω → E09_represent_A := fun ω =>
    (fun _ => ⟨fun s => (V ω).1 (s.toNNReal, 0), hc1 ω⟩, fun _ => 0, fun _ => f ω 0, V ω)
    with hUlim
  have hUm : ∀ k, Measurable (U k) := fun k =>
    (measurable_pi_iff.2 fun x => E09_represent_measurable_C _ fun s =>
      (hE.coupling.lattice k).measurable_h s x).prodMk
    ((measurable_pi_iff.2 fun x => (hE.coupling.lattice k).measurable_F x).prodMk
    ((measurable_pi_iff.2 fun x => hE.measurable_fN k x).prodMk hV))
  have hUlimm : Measurable Ulim :=
    (measurable_pi_iff.2 fun _ => E09_represent_measurable_C _ fun s =>
      (ContinuousEvalConst.continuous_eval_const (s.toNNReal, (0 : E4))).measurable.comp
        (measurable_fst.comp hV)).prodMk
    (measurable_const.prodMk
    ((measurable_pi_iff.2 fun _ => hE.measurable_f.comp
      (measurable_id.prodMk measurable_const)).prodMk hV))
  have hUconv : ∀ᵐ ω ∂P, Tendsto (fun k => U k ω) atTop (𝓝 (Ulim ω)) := by
    filter_upwards [hE.coupling.coarse, hE.coupling.pinned, hE.tendsto_f] with ω hco hpin htf
    have hy : ∀ x : Z4, Tendsto (fun k => (Nk k)⁻¹ • toE x) atTop (𝓝 (0 : E4)) := fun x => by
      have := hE.coupling.large.inv_tendsto_atTop.smul_const (toE x)
      simpa using this
    have hy1 : ∀ x : Z4, ∀ᶠ k in atTop, (Nk k)⁻¹ • toE x ∈ Metric.closedBall (0 : E4) 1 :=
      fun x => (hy x).eventually (Metric.closedBall_mem_nhds _ one_pos)
    refine Tendsto.prodMk_nhds (tendsto_pi_nhds.2 fun x => ?_)
      (Tendsto.prodMk_nhds (tendsto_pi_nhds.2 fun x => ?_)
      (Tendsto.prodMk_nhds (tendsto_pi_nhds.2 fun x => ?_) tendsto_const_nhds))
    · refine ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.2 fun K hK => ?_
      obtain ⟨S, hS⟩ := hK.isBounded.subset_closedBall 0
      set S' : ℝ := max S 0 with hS'
      have hS'0 : 0 ≤ S' := le_max_right _ _
      refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
      set g : ℝ × E4 → ℝ := fun p => (V ω).1 (p.1.toNNReal, p.2) with hg
      have hgc : Continuous g := (V ω).1.continuous.comp
        ((continuous_real_toNNReal.comp continuous_fst).prodMk continuous_snd)
      have huc := (isCompact_Icc.prod (isCompact_closedBall (0 : E4)
          1)).uniformContinuousOn_of_continuous
        (s := Set.Icc (0 : ℝ) S' ×ˢ Metric.closedBall (0 : E4) 1) hgc.continuousOn
      obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / 2) (half_pos hε)
      have h1 := Metric.tendstoUniformlyOn_iff.1 (hco S' 1) (ε / 2) (half_pos hε)
      have h2 : ∀ᶠ k in atTop, dist ((Nk k)⁻¹ • toE x) (0 : E4) < δ :=
        (hy x).eventually (Metric.ball_mem_nhds _ hδ)
      have h3 : ∀ᶠ k in atTop, S' ≤ Vsc χ (Nk k) :=
        (hVtop.comp hE.coupling.large).eventually_ge_atTop S'
      filter_upwards [h1, h2, h3, hy1 x] with k k1 k2 k3 k4 s hs
      have hsS : s ≤ S' := by
        have := hS hs
        rw [Metric.mem_closedBall, Real.dist_0_eq_abs] at this
        exact (le_abs_self s).trans (this.trans (le_max_left _ _))
      set t : ℝ := max 0 (min s (Vsc χ (Nk k))) with ht
      have htm : t = max 0 s := by rw [ht, min_eq_left (hsS.trans k3)]
      have htI : t ∈ Set.Icc (0 : ℝ) S' := ⟨le_max_left _ _, by rw [htm]; exact max_le hS'0 hsS⟩
      have htn : t.toNNReal = s.toNNReal := by
        rw [htm]
        rcases le_total 0 s with h0 | h0
        · rw [max_eq_right h0]
        · rw [max_eq_left h0, Real.toNNReal_zero, Real.toNNReal_of_nonpos h0]
      have e1 : h k s x ω = h k t x ω := (hE.coupling.lattice k).clamp s x ω
      have a1 : dist (g (t, 0)) (g (t, (Nk k)⁻¹ • toE x)) < ε / 2 := by
        refine hδ' (t, 0) ⟨htI, Metric.mem_closedBall_self zero_le_one⟩
          (t, (Nk k)⁻¹ • toE x) ⟨htI, k4⟩ ?_
        rw [Prod.dist_eq, dist_self, dist_comm]
        exact max_lt hδ k2
      have a2 := k1 (t, (Nk k)⁻¹ • toE x) ⟨htI, k4⟩
      rw [E09_represent_cell (hN k).ne'] at a2
      have a2' : dist (g (t, (Nk k)⁻¹ • toE x)) (h k t x ω) < ε / 2 := by
        simp only [hg]
        rw [hVX]
        exact a2
      have a3 : g (t, 0) = (V ω).1 (s.toNNReal, 0) := by simp only [hg, htn]
      show dist ((V ω).1 (s.toNNReal, 0)) (h k s x ω) < ε
      rw [e1, ← a3]
      calc dist (g (t, 0)) (h k t x ω)
          ≤ dist (g (t, 0)) (g (t, (Nk k)⁻¹ • toE x))
            + dist (g (t, (Nk k)⁻¹ • toE x)) (h k t x ω) := dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add a1 a2'
        _ = ε := add_halves ε
    · have hFc : Continuous fun z => F z ω := by
        have : (fun z => F z ω) = fun z => (V ω).2.1.1 z := funext fun z => (hVF ω z).symm
        rw [this]
        exact (V ω).2.1.1.continuous
      have hF0 : F 0 ω = 0 := by
        rw [← hVF]
        exact (V ω).2.1.2
      have := (hpin 1).tendsto_comp (g := fun k => (Nk k)⁻¹ • toE x) (x := 0)
        hFc.continuousWithinAt (tendsto_nhdsWithin_iff.2 ⟨hy x, hy1 x⟩)
      rw [hF0] at this
      refine this.congr fun k => ?_
      rw [E09_represent_cell (hN k).ne']
    · refine Metric.tendsto_nhds.2 fun ε hε => ?_
      have h1 := htf _ (isCompact_closedBall (0 : E4) 1) (ε / 2) (half_pos hε)
      have h2 : ∀ᶠ k in atTop, dist (f ω ((Nk k)⁻¹ • toE x)) (f ω 0) < ε / 2 :=
        (((hE.continuous_f ω).tendsto 0).comp (hy x)).eventually (Metric.ball_mem_nhds _ (half_pos
            hε))
      filter_upwards [h1, h2, hy1 x] with k k1 k2 k3
      calc dist (fN k ω x) (f ω 0)
          ≤ dist (fN k ω x) (f ω ((Nk k)⁻¹ • toE x)) + dist (f ω ((Nk k)⁻¹ • toE x)) (f ω 0) :=
            dist_triangle _ _ _
        _ < ε := by
          have := k1 x k3
          rw [← Real.dist_eq] at this
          linarith
  -- the pairings
  set p : ℕ → ℕ → E09_represent_A → ℝ := fun k m a =>
    gammaPair (Nk k) ⌊T * Nk k ^ 2⌋₊
      (rho fun x => E09_represent_payA (Vsc χ (Nk k)) b A Cf a x) (E m) with hp
  have hpm : ∀ k m, Measurable (p k m) := fun k m =>
    E09_represent_pairing_measurable h11 (hN k) _
      (fun a x => E09_represent_payA (Vsc χ (Nk k)) b A Cf a x)
      (fun x => E09_represent_payA_measurable _ _ _ _ x)
      (fun a x => (E09_represent_pay (hVsc k) _ _ _ a x).1)
      (fun _ => max (b + slope (Vsc χ (Nk k)) * Vsc χ (Nk k) - mlat (Vsc χ (Nk k)) + (A + Cf)) 0)
      (fun a x => (E09_represent_pay (hVsc k) _ _ _ a x).2.trans (max_le_max (by
        have := (abs_le.1 (E09_represent_clip_abs hCf (a.2.2.1 x))).2
        linarith) le_rfl)) _ (E m).hasCompactSupport
  set Z : ℕ → Ω → ℕ → ℝ := fun k ω m => Real.arctan (p k m (U k ω)) with hZ
  have hZm : ∀ k, Measurable (Z k) := fun k => measurable_pi_iff.2 fun m =>
    Real.measurable_arctan.comp ((hpm k m).comp (hUm k))
  have harc : ∀ t : ℝ, |Real.arctan t| ≤ 2 := fun t => by
    have h1 := Real.neg_pi_div_two_lt_arctan t
    have h2 := Real.arctan_lt_pi_div_two t
    have h3 := Real.pi_le_four
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hZi : ∀ k m, Integrable (fun ω => Z k ω m) P := fun k m =>
    Integrable.of_bound ((measurable_pi_apply m).comp (hZm k)).aestronglyMeasurable 2
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs]
        exact harc _)
  have hZb : ∀ k m, ∫ ω, |Z k ω m| ∂P ≤ 2 := fun k m => by
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (integrable_const (2 : ℝ))
      (ae_of_all _ fun ω => harc _)).trans ?_
    simp
  obtain ⟨σ, hσ, Ω', mΩ', P', hP', Y, Y0, hY, hY0, hid, hidV, hconv⟩ :=
    E09_represent_skorokhod P U Ulim hUm hUlimm hUconv Z hZm (fun _ => 2) hZi hZb
  -- the copies
  set a : ℕ → Ω' → E09_represent_A := fun k ω => (Y k ω).1 with ha
  set W : ℕ → Ω' → E09_represent_B := fun k ω => (Y k ω).1.2.2.2 with hW
  set W' : Ω' → E09_represent_B := fun ω => (Y0 ω).1.2.2.2 with hW'
  have ham : ∀ k, Measurable (a k) := fun k => measurable_fst.comp (hY k)
  have hWm : ∀ k, Measurable (W k) := fun k =>
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (ham k)))
  have hW'm : Measurable W' :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_fst.comp hY0)))
  have hproj : Measurable fun u : E09_represent_A => u.2.2.2 :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  have hidW : ∀ k, IdentDistrib V (W k) P P' := fun k => (hid k).comp (hproj.comp measurable_fst)
  have hidW' : IdentDistrib V W' P P' := hidV.comp hproj
  have hev1 : ∀ p : ℝ≥0 × E4, Measurable fun β : E09_represent_B => β.1 p := fun p =>
    (ContinuousEvalConst.continuous_eval_const p).measurable.comp measurable_fst
  have hev2 : ∀ x : E4, Measurable fun β : E09_represent_B => β.2.1.1 x := fun x =>
    (ContinuousEvalConst.continuous_eval_const x).measurable.comp
      (measurable_subtype_coe.comp (measurable_fst.comp measurable_snd))
  have hev3 : Measurable fun q : E09_represent_B × E4 => q.1.2.2 q.2 :=
    (Continuous.eval (continuous_snd.comp (continuous_snd.comp continuous_fst))
      continuous_snd).measurable
  have hev4 : ∀ x : Z4, ∀ s : ℝ, Measurable fun u : E09_represent_A => u.1 x s := fun x s =>
    ((ContinuousEvalConst.continuous_eval_const s).comp
      ((continuous_apply x).comp continuous_fst)).measurable
  have hev5 : ∀ x : Z4, Measurable fun u : E09_represent_A => u.2.1 x := fun x =>
    (measurable_pi_apply x).comp (measurable_fst.comp measurable_snd)
  have hev6 : ∀ x : Z4, Measurable fun u : E09_represent_A => u.2.2.1 x := fun x =>
    (measurable_pi_apply x).comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
  set hc : ℕ → ℝ → Z4 → Ω' → ℝ := fun k s x ω =>
    (a k ω).1 x (max 0 (min s (Vsc χ (Nk (σ k))))) with hhc
  set Flc : ℕ → Z4 → Ω' → ℝ := fun k x ω => (a k ω).2.1 x - (a k ω).2.1 0 with hFlc
  set fNc : ℕ → Ω' → Z4 → ℝ := fun k ω x => E09_represent_clip Cf ((a k ω).2.2.1 x) with hfNc
  set Xc : ℕ → ℝ≥0 → E4 → Ω' → ℝ := fun k l x ω => (W k ω).1 (l, x) with hXc
  set Fc : ℕ → E4 → Ω' → ℝ := fun k x ω => (W k ω).2.1.1 x with hFc
  set fc : ℕ → Ω' → E4 → ℝ := fun k ω y => E09_represent_clip Cf ((W k ω).2.2 y) with hfc
  set X' : ℝ≥0 → E4 → Ω' → ℝ := fun l x ω => (W' ω).1 (l, x) with hX'
  set F' : E4 → Ω' → ℝ := fun x ω => (W' ω).2.1.1 x with hF'
  set f' : Ω' → E4 → ℝ := fun ω y => E09_represent_clip Cf ((W' ω).2.2 y) with hf'
  set Φ : ℕ → E09_represent_A × (ℕ → ℝ) → (ℝ × Z4 → ℝ) × (Z4 → ℝ) × (Z4 → ℝ) ×
      (ℝ≥0 × E4 → ℝ) × (E4 → ℝ) × (E4 → ℝ) := fun k z =>
    (fun q => z.1.1 q.2 (max 0 (min q.1 (Vsc χ (Nk (σ k))))),
      fun x => z.1.2.1 x - z.1.2.1 0,
      fun x => E09_represent_clip Cf (z.1.2.2.1 x),
      fun q => z.1.2.2.2.1 (q.1, q.2),
      fun x => z.1.2.2.2.2.1.1 x,
      fun y => E09_represent_clip Cf (z.1.2.2.2.2.2 y)) with hΦ
  have hΦm : ∀ k, Measurable (Φ k) := fun k => by
    have hcl := (E09_represent_clip_continuous Cf).measurable
    refine Measurable.prodMk (measurable_pi_iff.2 fun q => (hev4 _ _).comp measurable_fst)
      (Measurable.prodMk (measurable_pi_iff.2 fun x =>
        ((hev5 x).comp measurable_fst).sub ((hev5 0).comp measurable_fst))
      (Measurable.prodMk (measurable_pi_iff.2 fun x => hcl.comp ((hev6 x).comp measurable_fst))
      (Measurable.prodMk (measurable_pi_iff.2 fun q =>
        (hev1 _).comp (hproj.comp measurable_fst))
      (Measurable.prodMk (measurable_pi_iff.2 fun x => (hev2 x).comp (hproj.comp measurable_fst))
      (measurable_pi_iff.2 fun y => hcl.comp
        (hev3.comp ((hproj.comp measurable_fst).prodMk measurable_const)))))))
  have law : ∀ k, IdentDistrib
      (fun ω => ((fun q : ℝ × Z4 => h (σ k) q.1 q.2 ω), (fun x => Fl (σ k) x ω), fN (σ k) ω,
        (fun q : ℝ≥0 × E4 => X q.1 q.2 ω), (fun x => F x ω), f ω))
      (fun ω => ((fun q : ℝ × Z4 => hc k q.1 q.2 ω), (fun x => Flc k x ω), fNc k ω,
        (fun q : ℝ≥0 × E4 => Xc k q.1 q.2 ω), (fun x => Fc k x ω), fc k ω)) P P' := by
    intro k
    have e : (fun ω => Φ k (U (σ k) ω, Z (σ k) ω))
        = fun ω => ((fun q : ℝ × Z4 => h (σ k) q.1 q.2 ω), (fun x => Fl (σ k) x ω), fN (σ k) ω,
          (fun q : ℝ≥0 × E4 => X q.1 q.2 ω), (fun x => F x ω), f ω) := by
      funext ω
      refine Prod.ext (funext fun q => ?_) (Prod.ext (funext fun x => ?_)
        (Prod.ext (funext fun x => ?_) (Prod.ext (funext fun q => ?_)
        (Prod.ext (funext fun x => ?_) (funext fun y => ?_)))))
      · exact ((hE.coupling.lattice (σ k)).clamp q.1 q.2 ω).symm
      · show Fl (σ k) x ω - Fl (σ k) 0 ω = Fl (σ k) x ω
        rw [(hE.coupling.lattice (σ k)).F_zero, sub_zero]
      · exact E09_represent_clip_eq (hE.bound_fN _ _ _)
      · exact hVX ω q.1 q.2
      · exact hVF ω x
      · show E09_represent_clip Cf ((V ω).2.2 y) = f ω y
        rw [hVf]
        exact E09_represent_clip_eq (hE.bound_f _ _)
    have := (hid k).comp (hΦm k)
    exact e ▸ this
  have lawlim : IdentDistrib
      (fun ω => ((fun q : ℝ≥0 × E4 => X q.1 q.2 ω), (fun x => F x ω), f ω))
      (fun ω => ((fun q : ℝ≥0 × E4 => X' q.1 q.2 ω), (fun x => F' x ω), f' ω)) P P' := by
    set Ψ : E09_represent_B → (ℝ≥0 × E4 → ℝ) × (E4 → ℝ) × (E4 → ℝ) := fun β =>
      (fun q => β.1 (q.1, q.2), fun x => β.2.1.1 x, fun y =>
          E09_represent_clip Cf (β.2.2 y)) with hΨ
    have hΨm : Measurable Ψ :=
      Measurable.prodMk (measurable_pi_iff.2 fun q => hev1 _)
        (Measurable.prodMk (measurable_pi_iff.2 fun x => hev2 x)
          (measurable_pi_iff.2 fun y => (E09_represent_clip_continuous Cf).measurable.comp
            (hev3.comp (measurable_id.prodMk measurable_const))))
    have e : (fun ω => Ψ (V ω))
        = fun ω => ((fun q : ℝ≥0 × E4 => X q.1 q.2 ω), (fun x => F x ω), f ω) := by
      funext ω
      refine Prod.ext (funext fun q => hVX ω _ _) (Prod.ext (funext fun x => hVF ω x)
        (funext fun y => ?_))
      show E09_represent_clip Cf ((V ω).2.2 y) = f ω y
      rw [hVf]
      exact E09_represent_clip_eq (hE.bound_f _ _)
    have := hidW'.comp hΨm
    exact e ▸ this
  have chc : ∀ k x ω, Continuous fun s => hc k s x ω := fun k x ω =>
    ((a k ω).1 x).continuous.comp (continuous_const.max (continuous_id.min continuous_const))
  have clamp : ∀ k s x ω, hc k s x ω = hc k (max 0 (min s (Vsc χ (Nk (σ k))))) x ω := by
    intro k s x ω
    have h0 := hVsc (σ k)
    simp only [hhc]
    congr 1
    rw [min_eq_left (max_le h0 (min_le_right _ _)), ← max_assoc, max_self]
  have conv : ∀ᵐ ω ∂P',
      (∀ (S : ℝ≥0) (R : ℝ), TendstoUniformlyOn (fun k (q : ℝ≥0 × E4) => Xc k q.1 q.2 ω)
        (fun q => X' q.1 q.2 ω) atTop (Set.Icc 0 S ×ˢ Metric.closedBall 0 R)) ∧
      (∀ R : ℝ, TendstoUniformlyOn (fun k x => Fc k x ω) (fun x => F' x ω) atTop
        (Metric.closedBall 0 R)) ∧
      (∀ R : ℝ, TendstoUniformlyOn (fun k y => fc k ω y) (f' ω) atTop (Metric.closedBall 0 R)) := by
    filter_upwards [hconv] with ω hω
    have hWc : Tendsto (fun k => W k ω) atTop (𝓝 (W' ω)) :=
      ((continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))).tendsto
        (Y0 ω)).comp hω
    have h1 := (continuous_fst.tendsto (W' ω)).comp hWc
    have h2 := ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).tendsto
      (W' ω)).comp hWc
    have h3 := ((continuous_snd.comp continuous_snd).tendsto (W' ω)).comp hWc
    refine ⟨fun S R => ?_, fun R => ?_, fun R => ?_⟩
    · exact ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1 h1 _
        (isCompact_Icc.prod (isCompact_closedBall _ _))
    · exact ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1 h2 _
        (isCompact_closedBall _ _)
    · exact (E09_represent_clip_uniform Cf).comp_tendstoUniformlyOn
        (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1 h3 _
          (isCompact_closedBall _ _))
  obtain ⟨τ₁, hτ₁, Xlim', D', hE'⟩ := E09_represent_transfer h03 h04 χ hχ Ω P
    (fun k => Nk (σ k)) (fun k => h (σ k)) (fun k => Fl (σ k)) X F Xlim b D Cf
    (fun k => fN (σ k)) f (E09_represent_sub hE σ hσ) Ω' P' hc Flc fNc Xc Fc fc X' F' f'
    (fun k s x => (hev4 x _).comp (ham k))
    (fun k x => ((hev5 x).comp (ham k)).sub ((hev5 0).comp (ham k)))
    (fun k x => (E09_represent_clip_continuous Cf).measurable.comp ((hev6 x).comp (ham k)))
    (fun k l x => (hev1 _).comp (hWm k)) (fun k x => (hev2 x).comp (hWm k))
    (fun k => (E09_represent_clip_continuous Cf).measurable.comp
      (hev3.comp (((hWm k).comp measurable_fst).prodMk measurable_snd)))
    (fun l x => (hev1 _).comp hW'm) (fun x => (hev2 x).comp hW'm)
    ((E09_represent_clip_continuous Cf).measurable.comp
      (hev3.comp ((hW'm.comp measurable_fst).prodMk measurable_snd)))
    chc clamp (fun k ω => sub_self _) (fun k ω => (W k ω).1.continuous)
    (fun k ω => (W k ω).2.1.1.continuous)
    (fun k ω => (E09_represent_clip_continuous Cf).comp (W k ω).2.2.continuous)
    (fun ω => (W' ω).1.continuous) (fun ω => (W' ω).2.1.1.continuous)
    (fun ω => (E09_represent_clip_continuous Cf).comp (W' ω).2.2.continuous)
    (fun ω => (W' ω).2.1.2) (fun k ω x => E09_represent_clip_abs hCf _)
    (fun ω y => E09_represent_clip_abs hCf _) law lawlim conv
  -- the barrier measure and the tightness of the largest pay-off
  set Htop : ℕ → Ω' → Z4 → ℝ := fun k ω =>
    payoff (Vsc χ (Nk (σ (τ₁ k)))) b (A + Cf) (hc (τ₁ k)) ω with hHtop
  set cc : ℝ := greenM 0 0 * Real.exp (2 * (A + Cf)) * J 1 (b + (A + Cf)) with hcc
  have hcc0 : 0 ≤ cc := by
    have h1 : 0 ≤ greenM 0 0 := tsum_nonneg fun k => Sandpile.heatKernel_nonneg _ _ _
    exact mul_nonneg (mul_nonneg h1 (Real.exp_nonneg _)) (hJ.nonneg 1 le_rfl _)
  have hD'eq : ∀ᵐ ω ∂P', D' ω = Dh (W' ω) :=
    E09_represent_same P' X' b D' hE'.barrier (P.map V) Dh hDhfin hDhv W' hW'm
      hidW'.map_eq.symm (fun ω l x => rfl)
  obtain ⟨e, he⟩ := E09_represent_dense_to (Y := E4)
  have h02' := fun j => h02 χ hχ J Jlim hJ hCL Ω' P' _ _ _ X' F' Xlim' hE'.coupling b hE'.one_le_b
    D' hE'.barrier (A + Cf) (e j) (e j).continuous (e j).hasCompactSupport
  obtain ⟨τ₂, hτ₂, hae2⟩ := E09_represent_ae_subseq P'
    (fun j k ω => omegaPair (Nk (σ (τ₁ k))) (Htop k ω) (e j) - cc * ∫ x, e j x ∂D' ω)
    (fun j k => ((h02' j).1 k).sub (h02' j).2.1)
    (fun j => by
      have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (h02' j).2.2
      refine h1.congr fun k => ?_
      have hi := ((h02' j).1 k).sub (h02' j).2.1
      exact (congrArg ENNReal.toReal (eLpNorm_one_eq_lintegral_enorm hi.aestronglyMeasurable)).trans
        (integral_norm_eq_lintegral_enorm hi.aestronglyMeasurable).symm)
  -- the identification on the further subsequence
  have hsub := E09_represent_sub hE' τ₂ hτ₂
  set κ : ℕ → ℕ := fun k => τ₁ (τ₂ k) with hκ
  set q : ℕ → Ω' → ℕ → Z4 → ℝ := fun k ω =>
    rho (evPay χ (fun n => Nk (σ (τ₁ (τ₂ n)))) (fun n => hc (τ₁ (τ₂ n))) b A
      (fun n => fNc (τ₁ (τ₂ n))) k ω) with hq
  have hpay : ∀ i ω x, payoff (Vsc χ (Nk (σ i))) b (A + fNc i ω x) (hc i) ω x
      = E09_represent_payA (Vsc χ (Nk (σ i))) b A Cf (a i ω) x := by
    intro i ω x
    have h0 := hVsc (σ i)
    have e1 : ∀ s ∈ Set.Icc 0 (Vsc χ (Nk (σ i))), hc i s x ω = (a i ω).1 x s := by
      intro s hs
      simp only [hhc]
      rw [min_eq_left hs.2, max_eq_right hs.1]
    have e2 : Below (Vsc χ (Nk (σ i))) b (hc i) ω x
        ↔ Below (Vsc χ (Nk (σ i))) b (fun s y (u : E09_represent_A) => u.1 y s) (a i ω) x :=
      forall₂_congr fun s hs => by rw [e1 s hs]
    unfold E09_represent_payA payoff
    rw [e1 _ ⟨h0, le_rfl⟩]
    simp only [e2, hfNc]
  have hqp : ∀ k m ω, gammaPair (Nk (σ (κ k))) ⌊T * Nk (σ (κ k)) ^ 2⌋₊ (q k ω) (E m)
      = p (σ (κ k)) m (a (κ k) ω) := by
    intro k m ω
    have : (evPay χ (fun n => Nk (σ (τ₁ (τ₂ n)))) (fun n => hc (τ₁ (τ₂ n))) b A
        (fun n => fNc (τ₁ (τ₂ n))) k ω)
        = fun x => E09_represent_payA (Vsc χ (Nk (σ (κ k)))) b A Cf (a (κ k) ω) x :=
      funext fun x => hpay (κ k) ω x
    simp only [hq, hp, this]
  have hZae : ∀ᵐ ω ∂P', ∀ i m, (Y i ω).2 m = Real.arctan (p (σ i) m (a i ω)) := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun m => ?_
    have hset : MeasurableSet {z : E09_represent_A × (ℕ
        → ℝ) | z.2 m = Real.arctan (p (σ i) m z.1)} :=
      measurableSet_eq_fun ((measurable_pi_apply m).comp measurable_snd)
        (Real.measurable_arctan.comp ((hpm (σ i) m).comp measurable_fst))
    exact (hid i).ae_snd (p := fun z => z.2 m = Real.arctan (p (σ i) m z.1)) hset
      (ae_of_all _ fun _ => rfl)
  have hq0 : ∀ k ω j x, 0 ≤ q k ω j x ∧ q k ω j x ≤ Htop (τ₂ k) ω x := by
    intro k ω j x
    have h0 := hVsc (σ (κ k))
    have hf := abs_le.1 (E09_represent_clip_abs hCf ((a (κ k) ω).2.2.1 x))
    have hH : ∀ y, 0 ≤ evPay χ (fun n => Nk (σ (τ₁ (τ₂ n)))) (fun n => hc (τ₁ (τ₂ n))) b A
        (fun n => fNc (τ₁ (τ₂ n))) k ω y := fun y => (E09_represent_pay h0 _ _ _ ω y).1
    have := E09_represent_rho_bounds h11 _ hH
      (max (b + slope (Vsc χ (Nk (σ (κ k)))) * Vsc χ (Nk (σ (κ k))) - mlat (Vsc χ (Nk (σ (κ k))))
        + (A + Cf)) 0)
      (fun y => (E09_represent_pay h0 _ _ _ ω y).2.trans (max_le_max (by
        have := (abs_le.1 (E09_represent_clip_abs hCf ((a (κ k) ω).2.2.1 y))).2
        show _ + (A + fNc (κ k) ω y) ≤ _
        simp only [hfNc]
        linarith) le_rfl)) j x
    refine ⟨this.1, this.2.trans (E09_represent_pay_mono _ _ ?_ _ _ _)⟩
    show A + fNc (κ k) ω x ≤ A + Cf
    simp only [hfNc]
    linarith [hf.2]
  have hpt : ∀ᵐ ω ∂P', ∃ γ : Measure (ℝ × E4), IsLocallyFiniteMeasure γ ∧
      γ ≤ ENNReal.ofReal cc • (timeSpace (D' ω)).restrict (Set.Icc 0 T ×ˢ Set.univ) ∧
      (∀ ψ : ℝ × E4 → ℝ, Continuous ψ → HasCompactSupport ψ →
        Tendsto (fun k => gammaPair (Nk (σ (κ k))) ⌊T * Nk (σ (κ k)) ^ 2⌋₊ (q k ω) ψ) atTop
          (𝓝 (∫ z, ψ z ∂γ))) ∧
      ∀ m, (Y0 ω).2 m = Real.arctan (∫ z, E m z ∂γ) := by
    filter_upwards [hae2, hconv, hZae, hE'.barrier.locallyFinite] with ω h2 hω hz hlf
    have hN' : ∀ k, 0 < Nk (σ (κ k)) := fun k => hN _
    have hlarge : Tendsto (fun k => Nk (σ (κ k))) atTop atTop :=
      hsub.coupling.large
    set μ : Measure E4 := ENNReal.ofReal cc • D' ω with hμ
    have hμfin : IsLocallyFiniteMeasure μ := by
      refine ⟨fun x => ?_⟩
      obtain ⟨s, hs, hms⟩ := (D' ω).finiteAt_nhds x
      refine ⟨s, hs, ?_⟩
      rw [hμ, Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hms
    have hint : ∀ φ : E4 → ℝ, ∫ x, φ x ∂μ = cc * ∫ x, φ x ∂D' ω := fun φ => by
      rw [hμ, integral_smul_measure, ENNReal.toReal_ofReal hcc0, smul_eq_mul]
    -- the largest pay-off converges on every test
    have htop : ∀ φ : E4 → ℝ, Continuous φ → HasCompactSupport φ →
        Tendsto (fun k => omegaPair (Nk (σ (κ k))) (Htop (τ₂ k) ω) φ) atTop (𝓝 (∫ x, φ x ∂μ)) := by
      intro φ hφ hφs
      have hN2 : ∀ k, 0 ≤ (Nk (σ (κ k)) ^ 2)⁻¹ := fun k => by positivity
      have hsum : ∀ k (g : C_c(E4, ℝ)),
          Summable fun x => Htop (τ₂ k) ω x * g ((Nk (σ (κ k)))⁻¹ • toE x) := by
        intro k g
        obtain ⟨s, hs⟩ := E09_represent_sites (hN' k) (fun z : ℝ × E4 => g z.2 * max (1 - |z.1|) 0)
          (by
            refine HasCompactSupport.intro
              ((isCompact_closedBall (0 : ℝ) 1).prod g.hasCompactSupport) fun z hz => ?_
            rw [Set.mem_prod, not_and_or] at hz
            rcases hz with hz | hz
            · rw [Metric.mem_closedBall, Real.dist_0_eq_abs, not_le] at hz
              rw [max_eq_right (by linarith), mul_zero]
            · rw [image_eq_zero_of_notMem_tsupport hz, zero_mul])
        refine summable_of_ne_finset_zero (s := s) fun x hx => ?_
        have := hs 0 x hx
        simp at this
        rw [this, mul_zero]
      let Λ : ℕ → C_c(E4, ℝ) →ₗ[ℝ] ℝ := fun k =>
        { toFun := fun g => omegaPair (Nk (σ (κ k))) (Htop (τ₂ k) ω) g
          map_add' := fun g g' => by
            unfold omegaPair
            rw [← mul_add, ← (hsum k g).tsum_add (hsum k g')]
            congr 1
            refine tsum_congr fun x => ?_
            simp [mul_add]
          map_smul' := fun c g => by
            rw [RingHom.id_apply, smul_eq_mul]
            unfold omegaPair
            rw [mul_left_comm, ← tsum_mul_left (a := c)]
            congr 1
            refine tsum_congr fun x => ?_
            simp [mul_left_comm] }
      have hcpt := he Λ (E09_represent_int μ)
        (fun k g hg => mul_nonneg (hN2 k) (tsum_nonneg fun x =>
          mul_nonneg (E09_represent_pay (hVsc _) _ _ _ ω x).1 (hg _)))
        (fun g hg => integral_nonneg hg)
        (fun j => by
          show Tendsto (fun k => omegaPair (Nk (σ (κ k))) (Htop (τ₂ k) ω) (e j)) atTop
            (𝓝 (∫ x, e j x ∂μ))
          rw [hint]
          have := (h2 j).add_const (cc * ∫ x, e j x ∂D' ω)
          rw [zero_add] at this
          exact this.congr fun k => sub_add_cancel _ _)
        ⟨⟨φ, hφ⟩, hφs⟩
      exact hcpt
    have h3 := fun (ρ : ℕ → ℕ) (hρ : StrictMono ρ) =>
      (h03d (fun k => Nk (σ (κ (ρ k)))) (hlarge.comp hρ.tendsto_atTop)
        (fun k => hE.coupling.one_le _) μ hμfin (fun k => Htop (τ₂ (ρ k)) ω)
        (fun k x => (E09_represent_pay (hVsc _) _ _ _ ω x).1)
        (fun φ hφ hφs => (htop φ hφ hφs).comp hρ.tendsto_atTop)
        (fun k => q (ρ k) ω) (fun k j x => hq0 (ρ k) ω j x) T hT)
    have hdom : ∀ γ : Measure (ℝ × E4), γ.restrict (Set.Icc 0 T ×ˢ Set.univ)
          ≤ (timeSpace μ).restrict (Set.Icc 0 T ×ˢ Set.univ) →
        γ.restrict (Set.Icc 0 T ×ˢ Set.univ)
          ≤ ENNReal.ofReal cc • (timeSpace (D' ω)).restrict (Set.Icc 0 T ×ˢ Set.univ) := by
      intro γ hγ
      have e1 : timeSpace μ = ENNReal.ofReal cc • timeSpace (D' ω) := by
        unfold timeSpace
        rw [hμ, Measure.prod_smul_right]
      rwa [e1, Measure.restrict_smul] at hγ
    -- one limit
    obtain ⟨ρ0, hρ0, γ0, hγ0, hT0⟩ := (h3 id strictMono_id).1
    have hdom0 := (h3 id strictMono_id).2 ρ0 hρ0 γ0 hγ0 hT0
    set γ : Measure (ℝ × E4) := γ0.restrict (Set.Icc 0 T ×ˢ Set.univ) with hγ
    have hγfin : IsLocallyFiniteMeasure γ := Measure.isLocallyFiniteMeasure_of_le
        Measure.restrict_le_self
    -- the pairings with the tests `E m` converge along the whole sequence
    have hlim : ∀ m, Tendsto (fun k => p (σ (κ k)) m (a (κ k) ω)) atTop
          (𝓝 (Real.tan ((Y0 ω).2 m))) ∧
        (Y0 ω).2 m = Real.arctan (Real.tan ((Y0 ω).2 m)) := by
      intro m
      set s : ℕ → ℝ := fun k => p (σ (κ k)) m (a (κ k) ω) with hs
      have harct : Tendsto (fun k => Real.arctan (s k)) atTop (𝓝 ((Y0 ω).2 m)) := by
        have h4 : Tendsto (fun i => (Y i ω).2 m) atTop (𝓝 ((Y0 ω).2 m)) :=
          (((continuous_apply m).comp continuous_snd).tendsto (Y0 ω)).comp hω
        exact (h4.comp (hτ₁.comp hτ₂).tendsto_atTop).congr fun k => hz (κ k) m
      have hbdd : ∃ B : ℝ, ∀ᶠ k in atTop, |s k| ≤ B := by
        by_contra hcon
        push Not at hcon
        obtain ⟨ρ, hρ, hρb⟩ := Filter.extraction_forall_of_frequently
          (P := fun n k => (n : ℝ) < |s k|) fun n => hcon n
        obtain ⟨ρ', hρ', γ1, -, hT1⟩ := (h3 ρ hρ).1
        have h5 := (hT1 (E m) (E m).continuous (E m).hasCompactSupport).abs
        have h6 : Tendsto (fun k => |s (ρ (ρ' k))|) atTop atTop := by
          refine tendsto_atTop_mono (fun k => ?_) (tendsto_natCast_atTop_atTop (R := ℝ))
          exact (Nat.cast_le.2 (hρ'.id_le k)).trans (hρb _).le
        refine not_tendsto_atTop_of_tendsto_nhds (h5.congr fun k => ?_) h6
        exact congrArg abs (hqp (ρ (ρ' k)) m ω)
      obtain ⟨B, hB⟩ := hbdd
      have hlimB : |(Y0 ω).2 m| ≤ Real.arctan B := by
        refine le_of_tendsto harct.abs (hB.mono fun k hk => ?_)
        obtain ⟨u, v'⟩ := abs_le.1 hk
        refine abs_le.2 ⟨?_, Real.arctan_strictMono.monotone v'⟩
        rw [← Real.arctan_neg]
        exact Real.arctan_strictMono.monotone u
      have hlt : |(Y0 ω).2 m| < Real.pi / 2 := hlimB.trans_lt (Real.arctan_lt_pi_div_two _)
      obtain ⟨hl1, hl2⟩ := abs_lt.1 hlt
      refine ⟨?_, (Real.arctan_tan hl1 hl2).symm⟩
      have hcos : Real.cos ((Y0 ω).2 m) ≠ 0 :=
        (Real.cos_pos_of_mem_Ioo ⟨hl1, hl2⟩).ne'
      exact ((Real.continuousAt_tan.2 hcos).tendsto.comp harct).congr fun k => Real.tan_arctan _
    have hval : ∀ (ρ : ℕ → ℕ), StrictMono ρ → ∀ γ1 : Measure (ℝ × E4),
        SourceTendsto (fun k => Nk (σ (κ (ρ k)))) T (fun k => q (ρ k) ω) γ1 →
        ∀ m, ∫ z, E m z ∂γ1.restrict (Set.Icc 0 T ×ˢ Set.univ) = Real.tan ((Y0 ω).2 m) := by
      intro ρ hρ γ1 hT1 m
      refine tendsto_nhds_unique (hT1 (E m) (E m).continuous (E m).hasCompactSupport) ?_
      exact ((hlim m).1.comp hρ.tendsto_atTop).congr fun k => (hqp (ρ k) m ω).symm
    have hγval : ∀ m, ∫ z, E m z ∂γ = Real.tan ((Y0 ω).2 m) := hval ρ0 hρ0 γ0 hT0
    refine ⟨γ, hγfin, hdom γ0 hdom0, fun ψ hψ hψs => ?_, fun m => ?_⟩
    · refine tendsto_of_subseq_tendsto fun ns hns => ?_
      obtain ⟨φ, hφ, hφm⟩ := strictMono_subseq_of_tendsto_atTop hns
      obtain ⟨ρ', hρ', γ1, hγ1, hT1⟩ := (h3 (fun n => ns (φ n)) hφm).1
      refine ⟨fun n => φ (ρ' n), ?_⟩
      have hT2 : SourceTendsto (fun k => Nk (σ (κ (ns (φ (ρ' k)))))) T
          (fun k => q (ns (φ (ρ' k))) ω) γ1 := hT1
      have e1 : γ1.restrict (Set.Icc 0 T ×ˢ Set.univ) = γ := by
        have : IsLocallyFiniteMeasure (γ1.restrict (Set.Icc 0 T ×ˢ Set.univ)) :=
          Measure.isLocallyFiniteMeasure_of_le Measure.restrict_le_self
        refine hEdet _ _ this hγfin fun m => ?_
        rw [hval _ (hφm.comp hρ') γ1 hT2 m, hγval m]
      rw [← e1]
      exact hT2 ψ hψ hψs
    · rw [hγval]
      exact (hlim m).2
  -- a measurable choice of the limit
  obtain ⟨Ng, hNg, hNm, hN0⟩ : ∃ N : Set Ω', (∀ ω ∈ N, ∃ γ : Measure (ℝ × E4),
      IsLocallyFiniteMeasure γ ∧
      γ ≤ ENNReal.ofReal cc • (timeSpace (D' ω)).restrict (Set.Icc 0 T ×ˢ Set.univ) ∧
      (∀ ψ : ℝ × E4 → ℝ, Continuous ψ → HasCompactSupport ψ →
        Tendsto (fun k => gammaPair (Nk (σ (κ k))) ⌊T * Nk (σ (κ k)) ^ 2⌋₊ (q k ω) ψ) atTop
          (𝓝 (∫ z, ψ z ∂γ))) ∧
      ∀ m, (Y0 ω).2 m = Real.arctan (∫ z, E m z ∂γ)) ∧ MeasurableSet N ∧ ∀ᵐ ω ∂P', ω ∈ N := by
    obtain ⟨t, hsub1, htm, ht0⟩ := exists_measurable_superset_of_null (ae_iff.1 hpt)
    refine ⟨tᶜ, fun ω hω => ?_, htm.compl, compl_mem_ae_iff.2 ht0⟩
    by_contra hcon
    exact hω (hsub1 hcon)
  have hchoice : ∀ ω, ∃ γ : Measure (ℝ × E4), IsLocallyFiniteMeasure γ ∧ (ω ∈ Ng →
      γ ≤ ENNReal.ofReal cc • (timeSpace (D' ω)).restrict (Set.Icc 0 T ×ˢ Set.univ) ∧
      (∀ ψ : ℝ × E4 → ℝ, Continuous ψ → HasCompactSupport ψ →
        Tendsto (fun k => gammaPair (Nk (σ (κ k))) ⌊T * Nk (σ (κ k)) ^ 2⌋₊ (q k ω) ψ) atTop
          (𝓝 (∫ z, ψ z ∂γ))) ∧
      ∀ m, (Y0 ω).2 m = Real.arctan (∫ z, E m z ∂γ)) ∧ (ω ∉ Ng → γ = 0) := by
    intro ω
    by_cases hω : ω ∈ Ng
    · obtain ⟨γ, h1, h2⟩ := hNg ω hω
      exact ⟨γ, h1, fun _ => h2, fun h => absurd hω h⟩
    · exact ⟨0, inferInstance, fun h => absurd h hω, fun _ => rfl⟩
  choose γ' hγfin hγin hγout using hchoice
  have hqm : ∀ k (ψ : ℝ × E4 → ℝ), HasCompactSupport ψ → Measurable fun ω =>
      gammaPair (Nk (σ (κ k))) ⌊T * Nk (σ (κ k)) ^ 2⌋₊ (q k ω) ψ := by
    intro k ψ hψs
    have e1 : ∀ ω, q k ω
        = rho (fun x => E09_represent_payA (Vsc χ (Nk (σ (κ k)))) b A Cf (a (κ k) ω) x) := by
      intro ω
      have : (evPay χ (fun n => Nk (σ (τ₁ (τ₂ n)))) (fun n => hc (τ₁ (τ₂ n))) b A
          (fun n => fNc (τ₁ (τ₂ n))) k ω)
          = fun x => E09_represent_payA (Vsc χ (Nk (σ (κ k)))) b A Cf (a (κ k) ω) x :=
        funext fun x => hpay (κ k) ω x
      simp only [hq, this]
    simp only [e1]
    exact (E09_represent_pairing_measurable h11 (hN _) _
      (fun u x => E09_represent_payA (Vsc χ (Nk (σ (κ k)))) b A Cf u x)
      (fun x => E09_represent_payA_measurable _ _ _ _ x)
      (fun u x => (E09_represent_pay (hVsc _) _ _ _ u x).1)
      (fun _ => max (b + slope (Vsc χ (Nk (σ (κ k)))) * Vsc χ (Nk (σ (κ k)))
        - mlat (Vsc χ (Nk (σ (κ k)))) + (A + Cf)) 0)
      (fun u x => (E09_represent_pay (hVsc _) _ _ _ u x).2.trans (max_le_max (by
        have := (abs_le.1 (E09_represent_clip_abs hCf (u.2.2.1 x))).2
        linarith) le_rfl)) ψ hψs).comp (ham (κ k))
  have hγ'm : Measurable γ' := by
    refine E09_represent_measurable_measure γ' fun g hg hgs => ?_
    refine measurable_of_tendsto_metrizable
      (f := fun k ω => Ng.indicator (fun ω =>
        gammaPair (Nk (σ (κ k))) ⌊T * Nk (σ (κ k)) ^ 2⌋₊ (q k ω) g) ω)
      (fun k => (hqm k g hgs).indicator hNm) (tendsto_pi_nhds.2 fun ω => ?_)
    by_cases hω : ω ∈ Ng
    · simp only [Set.indicator_of_mem hω]
      exact (hγin ω hω).2.1 g hg hgs
    · simp only [Set.indicator_of_notMem hω, hγout ω hω, integral_zero_measure]
      exact tendsto_const_nhds
  have hres : ∀ ω, ω ∈ Ng → (γ' ω).restrict (Set.Icc 0 T ×ˢ Set.univ) = γ' ω := by
    intro ω hω
    have hS : MeasurableSet (Set.Icc (0 : ℝ) T ×ˢ (Set.univ : Set E4)) :=
      measurableSet_Icc.prod MeasurableSet.univ
    refine Measure.restrict_eq_self_of_ae_mem (ae_iff.2 ?_)
    refine le_antisymm (((hγin ω hω).1 (Set.Icc (0 : ℝ) T ×ˢ Set.univ)ᶜ).trans ?_) zero_le
    rw [Measure.smul_apply, Measure.restrict_apply hS.compl, Set.compl_inter_self,
      measure_empty, smul_zero]
  have hST : ∀ᵐ ω ∂P', IsLocallyFiniteMeasure (γ' ω) ∧
      SourceTendsto (fun k => Nk (σ (τ₁ (τ₂ k)))) T (fun k => q k ω) (γ' ω) := by
    filter_upwards [hN0] with ω hω
    refine ⟨hγfin ω, fun ψ hψ hψs => ?_⟩
    rw [hres ω hω]
    exact (hγin ω hω).2.1 ψ hψ hψs
  have h10' := h10 χ hχ J Jlim hJ hCL Ω' P' _ _ _ X' F' Xlim' b D' Cf _ f' hsub A T hA hT γ'
    hγ'm hST
  have hWgood : ∀ᵐ ω ∂P', GoodMeasure (Dh (W' ω)) ∧ Solves (Dh (W' ω))
      (cutSource Jlim b A (fun y => E09_represent_clip Cf ((W' ω).2.2 y))) (v (W' ω)) := by
    rw [hidW'.map_eq] at hgood
    exact ae_of_ae_map hW'm.aemeasurable hgood
  have hfinal : ∀ᵐ ω ∂P', ∀ m, (Y0 ω).2 m = Real.arctan (∫ z, E m z ∂G (W' ω)) := by
    filter_upwards [h10', hWgood, hD'eq, hN0] with ω k10 kg kD hω m
    have := hγfin ω
    have hsrc : IsSource (cutSource Jlim b A (f' ω)) :=
      E09_represent_isSource hJ b A Cf _
        ((E09_represent_clip_continuous Cf).comp (W' ω).2.2.continuous)
        (fun y => E09_represent_clip_abs hCf _)
    have hdom : (γ' ω).restrict (Set.Icc 0 T ×ˢ Set.univ) ≤
        ENNReal.ofReal cc • (timeSpace (D' ω)).restrict (Set.Icc 0 T ×ˢ Set.univ) := by
      rw [hres ω hω]
      exact (hγin ω hω).1
    rw [kD] at hdom k10
    have key := E09_represent_identify h01 h08 (Dh (W' ω)) kg.1 _ hsrc T hT (v (W' ω)) kg.2
      (γ' ω) (ENNReal.ofReal cc) ENNReal.ofReal_ne_top hdom k10
    rw [hres ω hω] at key
    have e1 : γ' ω = G (W' ω) := by rw [key, hGeq]
    rw [← e1]
    exact (hγin ω hω).2.2 m
  -- replace the limit input by the inputs of the copies
  set Γ : ℕ → E09_represent_B → ℝ := fun m β => ∫ z, E m z ∂G β with hΓ
  have hΓm : ∀ m, Measurable (Γ m) := fun m => by
    have e1 : ∀ β, Γ m β = (∫⁻ z, ENNReal.ofReal (E m z) ∂G β).toReal
        - (∫⁻ z, ENNReal.ofReal (-E m z) ∂G β).toReal := fun β => by
      have := hGfin β
      exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part
        ((E m).continuous.integrable_of_hasCompactSupport (E m).hasCompactSupport)
    have h1 : ∀ g : ℝ × E4 → ℝ≥0∞, Measurable g → Measurable fun β => ∫⁻ z, g z ∂G β :=
      fun g hg => (Measure.measurable_lintegral hg).comp hGm
    have e2 : Γ m = fun β => (∫⁻ z, ENNReal.ofReal (E m z) ∂G β).toReal
        - (∫⁻ z, ENNReal.ofReal (-E m z) ∂G β).toReal := funext e1
    rw [e2]
    exact (h1 _ (E m).continuous.measurable.ennreal_ofReal).ennreal_toReal.sub
      (h1 _ (E m).continuous.measurable.neg.ennreal_ofReal).ennreal_toReal
  have hΦc : ∀ m, Tendsto (fun k => ∫ ω, |Real.arctan (Γ m (W (κ k) ω))
      - Real.arctan (Γ m (W' ω))| ∂P') atTop (𝓝 0) := fun m => by
    refine E09_represent_law_conv P' (P.map V) (fun k => W (κ k)) W' (fun k => hWm _) hW'm
      (fun k => (hidW _).map_eq.symm) hidW'.map_eq.symm ?_ (fun β => Real.arctan (Γ m β))
      (Real.measurable_arctan.comp (hΓm m)) 2 (fun β => harc _)
    filter_upwards [hconv] with ω hω
    have hWc : Tendsto (fun k => W k ω) atTop (𝓝 (W' ω)) :=
      ((continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))).tendsto
        (Y0 ω)).comp hω
    exact hWc.comp (hτ₁.comp hτ₂).tendsto_atTop
  have hai : ∀ m k, Integrable (fun ω => Real.arctan (Γ m (W (κ k) ω))
      - Real.arctan (Γ m (W' ω))) P' := fun m k => by
    refine Integrable.sub ?_ ?_
    · exact Integrable.of_bound ((Real.measurable_arctan.comp ((hΓm m).comp
        (hWm _))).aestronglyMeasurable) 2 (ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs]
          exact harc _)
    · exact Integrable.of_bound ((Real.measurable_arctan.comp ((hΓm m).comp
        hW'm)).aestronglyMeasurable) 2 (ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs]
          exact harc _)
  obtain ⟨τ₃, hτ₃, hae3⟩ := E09_represent_ae_subseq P'
    (fun m k ω => Real.arctan (Γ m (W (κ k) ω)) - Real.arctan (Γ m (W' ω))) hai hΦc
  refine ⟨fun k => σ (κ (τ₃ k)), hσ.comp ((hτ₁.comp hτ₂).comp hτ₃), fun m => ?_⟩
  set φ : ℕ → E09_represent_A → ℝ := fun i u => min |p (σ i) m u - Γ m u.2.2.2| 1 with hφ
  have hφm : ∀ i, Measurable (φ i) := fun i =>
    (continuous_abs.measurable.comp ((hpm _ m).sub ((hΓm m).comp hproj))).min measurable_const
  have htr : ∀ i, ∫ ω, φ i (U (σ i) ω) ∂P = ∫ ω, φ i (a i ω) ∂P' := fun i =>
    ((hid i).comp ((hφm i).comp measurable_fst)).integral_eq
  have hlim' : Tendsto (fun k => ∫ ω, φ (κ (τ₃ k)) (a (κ (τ₃ k)) ω) ∂P') atTop (𝓝 0) := by
    have : Tendsto (fun k => ∫ ω, φ (κ (τ₃ k)) (a (κ (τ₃ k)) ω) ∂P') atTop
        (𝓝 (∫ _, (0 : ℝ) ∂P')) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
        (fun k => ((hφm _).comp (ham _)).aestronglyMeasurable) (integrable_const _)
        (fun k => ae_of_all _ fun ω => ?_) ?_
      · rw [Real.norm_eq_abs, abs_of_nonneg (le_min (abs_nonneg _) zero_le_one)]
        exact min_le_right _ _
      · filter_upwards [hae3, hZae, hconv, hfinal] with ω k3 kz hω kf
        set L : ℝ := Γ m (W' ω) with hL
        have harct : Tendsto (fun k => Real.arctan (p (σ (κ (τ₃ k))) m (a (κ (τ₃ k)) ω))) atTop
            (𝓝 (Real.arctan L)) := by
          have h4 : Tendsto (fun i => (Y i ω).2 m) atTop (𝓝 ((Y0 ω).2 m)) :=
            (((continuous_apply m).comp continuous_snd).tendsto (Y0 ω)).comp hω
          rw [kf m] at h4
          exact (h4.comp ((hτ₁.comp hτ₂).comp hτ₃).tendsto_atTop).congr fun k => kz _ m
        have harcΓ : Tendsto (fun k => Real.arctan (Γ m (W (κ (τ₃ k)) ω))) atTop
            (𝓝 (Real.arctan L)) := by
          have := (k3 m).add_const (Real.arctan L)
          rw [zero_add] at this
          exact this.congr fun k => sub_add_cancel _ _
        have hcos : Real.cos (Real.arctan L) ≠ 0 := (Real.cos_arctan_pos L).ne'
        have htan := (Real.continuousAt_tan.2 hcos).tendsto
        rw [Real.tan_arctan] at htan
        have t1 := (htan.comp harct).congr fun k => Real.tan_arctan _
        have t2 := (htan.comp harcΓ).congr fun k => Real.tan_arctan _
        have := ((t1.sub t2).abs).min (tendsto_const_nhds (x := (1 : ℝ)))
        rw [sub_self, abs_zero, min_eq_left (zero_le_one' ℝ)] at this
        exact this
    simpa using this
  refine hlim'.congr fun k => ?_
  rw [← htr]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  have e1 : evPay χ Nk h b A fN (σ (κ (τ₃ k))) ω
      = fun x => E09_represent_payA (Vsc χ (Nk (σ (κ (τ₃ k))))) b A Cf (U (σ (κ (τ₃ k))) ω) x := by
    funext x
    have e2 : E09_represent_clip Cf (fN (σ (κ (τ₃ k))) ω x) = fN (σ (κ (τ₃ k))) ω x :=
      E09_represent_clip_eq (hE.bound_fN _ _ _)
    show payoff _ _ (A + fN _ ω x) (h _) ω x
      = payoff _ _ (A + E09_represent_clip Cf (fN _ ω x))
          (fun s y (u : E09_represent_A) => u.1 y s) (U _ ω) x
    rw [e2]
    rfl
  show min |gammaPair _ _ (rho (fun x => E09_represent_payA _ b A Cf (U _ ω) x)) (E m) - Γ m (V ω)|
      1
    = min |gammaPair _ _ (rho (evPay χ Nk h b A fN _ ω)) (E m) - ∫ z, E m z ∂G (V ω)| 1
  rw [e1]

/-! ### The theorem -/

theorem E09_represent_holds (h1 : E03_domination) (h2 : E10_identify) (h3 : H07_measurable)
    (h4 : H08_uniqueUpTo) (h5 : H01_finitePoints) (h6 : E02_oneSite) (h7 : E01_duhamel)
    (h8 : S08_variance) (h9 : M03_limit) (h10 : M04_properties) : E09_represent := by
  intro χ hχ J Jlim hJ hCL Ω _ P _ Nk h Fl X F Xlim b D Cf fN f hE A T hA hT σ hσ
  have hEσ := E09_represent_sub hE σ hσ
  have hCf : 0 ≤ Cf := by
    obtain ⟨ω0⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
    exact (abs_nonneg _).trans (hE.bound_f ω0 0)
  -- the input as a random point
  have hX := hE.coupling.input.scale
  have hF := hE.coupling.input.pinned
  have cX : ∀ ω, Continuous fun p : ℝ≥0 × E4 => X p.1 p.2 ω := hX.continuous
  have cF : ∀ ω, Continuous fun x => F x ω := hF.continuous
  set V : Ω → E09_represent_B := fun ω =>
    (⟨fun p => X p.1 p.2 ω, cX ω⟩, ⟨⟨fun x => F x ω, cF ω⟩, hF.at_zero ω⟩,
      ⟨f ω, hE.continuous_f ω⟩) with hVdef
  have hV : Measurable V := by
    refine (E09_represent_measurable_C _ fun p => hX.measurable p.1 p.2).prodMk
      (Measurable.prodMk (Measurable.subtype_mk
        (E09_represent_measurable_C _ fun x => hF.measurable x))
        (E09_represent_measurable_C _ fun y => ?_))
    exact hE.measurable_f.comp (measurable_id.prodMk measurable_const)
  have : IsProbabilityMeasure (P.map V) := inferInstance
  have hin := E09_represent_input P hE.coupling.input V hV (fun _ _ _ => rfl) (fun _ _ => rfl)
  obtain ⟨Dh, v, G, hDhfin, hDhv, hgood, hGm, hGfin, hGeq⟩ :=
    E09_represent_limit h3 h9 h10 hχ hJ b hE.one_le_b A T hCf (P.map V) hin
  obtain ⟨E, hEd⟩ := E09_represent_dense_to (Y := ℝ × E4)
  have hEdet : ∀ μ₁ μ₂ : Measure (ℝ × E4), IsLocallyFiniteMeasure μ₁ → IsLocallyFiniteMeasure μ₂ →
      (∀ m, ∫ q, E m q ∂μ₁ = ∫ q, E m q ∂μ₂) → μ₁ = μ₂ := by
    intro μ₁ μ₂ _ _ heq
    refine Measure.ext_of_integral_eq_on_compactlySupported fun g => ?_
    have := hEd (fun _ => E09_represent_int μ₁) (E09_represent_int μ₂)
      (fun _ g hg => integral_nonneg hg) (fun g hg => integral_nonneg hg)
      (fun m => by
        show Tendsto (fun _ : ℕ => ∫ q, E m q ∂μ₁) atTop (𝓝 (∫ q, E m q ∂μ₂))
        rw [heq m]
        exact tendsto_const_nhds) g
    exact tendsto_nhds_unique tendsto_const_nhds this
  set Nσ : ℕ → ℝ := fun k => Nk (σ k) with hNσ
  set r : ℕ → Ω → ℕ → Z4 → ℝ := fun k ω =>
    rho (evPay χ Nσ (fun n => h (σ n)) b A (fun n => fN (σ n)) k ω) with hr
  set Ym : ℕ → ℕ → Ω → ℝ := fun m k ω =>
    min |gammaPair (Nσ k) ⌊T * Nσ k ^ 2⌋₊ (r k ω) (E m) - ∫ q, E m q ∂G (V ω)| 1 with hYm
  have hcore : ∀ (ρ : ℕ → ℕ), StrictMono ρ → ∃ s : ℕ → ℕ, StrictMono s ∧
      ∀ m, Tendsto (fun k => ∫ ω, Ym m (ρ (s k)) ω ∂P) atTop (𝓝 0) := by
    intro ρ hρ
    obtain ⟨s, hs, hlim⟩ := E09_represent_core h1 h2 h4 h5 h6 h7 h8 h9 h10 hχ hJ hCL
      (E09_represent_sub hEσ ρ hρ) hA hT hCf V hV (fun _ _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) Dh v G hDhfin hDhv hgood hGm hGfin hGeq E hEdet
    exact ⟨s, hs, fun m => hlim m⟩
  have hYlim : ∀ m, Tendsto (fun k => ∫ ω, Ym m k ω ∂P) atTop (𝓝 0) := by
    intro m
    refine tendsto_of_subseq_tendsto fun ns hns => ?_
    obtain ⟨φ, hφ, hφm⟩ := strictMono_subseq_of_tendsto_atTop hns
    obtain ⟨s, -, hlim⟩ := hcore (fun n => ns (φ n)) hφm
    exact ⟨fun n => φ (s n), hlim m⟩
  -- integrability of the errors
  have hpairm : ∀ k (ψ : ℝ × E4 → ℝ), HasCompactSupport ψ →
      Measurable fun ω => gammaPair (Nσ k) ⌊T * Nσ k ^ 2⌋₊ (r k ω) ψ := by
    intro k ψ hψ
    have hN : 0 < Nσ k := lt_of_lt_of_le one_pos (hEσ.coupling.one_le k)
    obtain ⟨-, hVmono, hV0, -, -⟩ := h8 χ hχ
    have hn : 0 ≤ Vsc χ (Nσ k) := by
      have := hVmono.monotoneOn Set.self_mem_Ici (show Nσ k ∈ Set.Ici (0 : ℝ) from hN.le) hN.le
      rwa [hV0] at this
    have hlat := hEσ.coupling.lattice k
    set U : Ω → E09_represent_A := fun ω =>
      (fun x => ⟨fun s => h (σ k) s x ω, hlat.continuous x ω⟩, fun x => Fl (σ k) x ω, fN (σ k) ω,
        V ω) with hU
    have hUm : Measurable U :=
      (measurable_pi_iff.2 fun x => E09_represent_measurable_C _ fun s =>
        hlat.measurable_h s x).prodMk
      ((measurable_pi_iff.2 fun x => hlat.measurable_F x).prodMk
      ((measurable_pi_iff.2 fun x => hEσ.measurable_fN k x).prodMk hV))
    have e1 : ∀ ω, evPay χ Nσ (fun n => h (σ n)) b A (fun n => fN (σ n)) k ω
        = fun x => E09_represent_payA (Vsc χ (Nσ k)) b A Cf (U ω) x := by
      intro ω
      funext x
      have e2 : E09_represent_clip Cf (fN (σ k) ω x) = fN (σ k) ω x :=
        E09_represent_clip_eq (hE.bound_fN _ _ _)
      show payoff _ _ (A + fN (σ k) ω x) (h (σ k)) ω x
        = payoff _ _ (A + E09_represent_clip Cf (fN (σ k) ω x))
            (fun s y (u : E09_represent_A) => u.1 y s) (U ω) x
      rw [e2]
      rfl
    simp only [hr, e1]
    exact (E09_represent_pairing_measurable h7 hN _
      (fun u x => E09_represent_payA (Vsc χ (Nσ k)) b A Cf u x)
      (fun x => E09_represent_payA_measurable _ _ _ _ x)
      (fun u x => (E09_represent_pay hn _ _ _ u x).1)
      (fun _ => max (b + slope (Vsc χ (Nσ k)) * Vsc χ (Nσ k) - mlat (Vsc χ (Nσ k)) + (A + Cf)) 0)
      (fun u x => (E09_represent_pay hn _ _ _ u x).2.trans (max_le_max (by
        have := (abs_le.1 (E09_represent_clip_abs hCf (u.2.2.1 x))).2
        linarith) le_rfl)) ψ hψ).comp hUm
  have hΓm : ∀ m, Measurable fun ω => ∫ q, E m q ∂G (V ω) := fun m => by
    have e1 : ∀ ω, ∫ q, E m q ∂G (V ω) = (∫⁻ z, ENNReal.ofReal (E m z) ∂G (V ω)).toReal
        - (∫⁻ z, ENNReal.ofReal (-E m z) ∂G (V ω)).toReal := fun ω => by
      have := hGfin (V ω)
      exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part
        ((E m).continuous.integrable_of_hasCompactSupport (E m).hasCompactSupport)
    have h1 : ∀ g : ℝ × E4 → ℝ≥0∞, Measurable g → Measurable fun ω => ∫⁻ z, g z ∂G (V ω) :=
      fun g hg => (Measure.measurable_lintegral hg).comp (hGm.comp hV)
    simp only [e1]
    exact (h1 _ (E m).continuous.measurable.ennreal_ofReal).ennreal_toReal.sub
      (h1 _ (E m).continuous.measurable.neg.ennreal_ofReal).ennreal_toReal
  have hYnn : ∀ m k ω, 0 ≤ Ym m k ω := fun m k ω => le_min (abs_nonneg _) zero_le_one
  have hYi : ∀ m k, Integrable (Ym m k) P := fun m k =>
    Integrable.of_bound ((continuous_abs.measurable.comp ((hpairm k _ (E m).hasCompactSupport).sub
      (hΓm m))).min measurable_const).aestronglyMeasurable 1 (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hYnn m k ω)]
        exact min_le_right _ _)
  obtain ⟨τ, hτ, hae⟩ := E09_represent_ae_subseq P Ym hYi (fun m => by
    refine (hYlim m).congr fun k => integral_congr_ae (ae_of_all _ fun ω => ?_)
    exact (abs_of_nonneg (hYnn m k ω)).symm)
  set γ : Ω → Measure (ℝ × E4) := fun ω => G (V ω) with hγ
  refine ⟨τ, hτ, Ω, inferInstance, P, inferInstance, fun k => h (σ (τ k)), fun k => Fl (σ (τ k)),
    X, F, Xlim, D, fun k => fN (σ (τ k)), f, γ, E09_represent_sub hEσ τ hτ, hGm.comp hV,
    fun k => ?_, ?_⟩
  · have haem : AEMeasurable (fun ω => ((fun p : ℝ × Z4 => h (σ (τ k)) p.1 p.2 ω), fN (σ (τ k)) ω,
        (fun p : ℝ≥0 × E4 => X p.1 p.2 ω), (fun x => F x ω), f ω)) P := by
      refine (Measurable.prodMk (measurable_pi_iff.2 fun p : ℝ × Z4 =>
          (hE.coupling.lattice _).measurable_h p.1 p.2)
        (Measurable.prodMk (measurable_pi_iff.2 fun x => hE.measurable_fN _ x)
        (Measurable.prodMk (measurable_pi_iff.2 fun p : ℝ≥0 × E4 => hX.measurable p.1 p.2)
        (Measurable.prodMk (measurable_pi_iff.2 fun x => hF.measurable x)
        (measurable_pi_iff.2 fun y => hE.measurable_f.comp
          (measurable_id.prodMk measurable_const)))))).aemeasurable
    exact IdentDistrib.refl haem
  · have hbar := E09_represent_same P X b D hE.barrier (P.map V) Dh hDhfin hDhv V hV rfl
      (fun _ _ _ => rfl)
    filter_upwards [hae] with ω hω
    have hG := hGfin (V ω)
    refine ⟨hG, fun ψ hψ hψs => ?_⟩
    have hres : (G (V ω)).restrict (Set.Icc 0 T ×ˢ Set.univ) = G (V ω) := by
      have hS : MeasurableSet (Set.Icc (0 : ℝ) T ×ˢ (Set.univ : Set E4)) :=
        measurableSet_Icc.prod MeasurableSet.univ
      rw [hGeq, restrict_withDensity hS, Measure.restrict_restrict hS, Set.inter_self]
    show Tendsto _ atTop (𝓝 (∫ q in Set.Icc 0 T ×ˢ Set.univ, ψ q ∂G (V ω)))
    rw [hres]
    have hN : ∀ k, 0 < Nσ (τ k) := fun k => lt_of_lt_of_le one_pos (hEσ.coupling.one_le _)
    have hnn : ∀ k j x, 0 ≤ r (τ k) ω j x := by
      intro k j x
      obtain ⟨-, hVmono, hV0, -, -⟩ := h8 χ hχ
      have hn : 0 ≤ Vsc χ (Nσ (τ k)) := by
        have := hVmono.monotoneOn Set.self_mem_Ici
          (show Nσ (τ k) ∈ Set.Ici (0 : ℝ) from (hN k).le) (hN k).le
        rwa [hV0] at this
      refine (E09_represent_rho_bounds h7 _ (fun y => (E09_represent_pay hn _ _ _ ω y).1)
        (max (b + slope (Vsc χ (Nσ (τ k))) * Vsc χ (Nσ (τ k)) - mlat (Vsc χ (Nσ (τ k)))
          + (A + Cf)) 0)
        (fun y => (E09_represent_pay hn _ _ _ ω y).2.trans (max_le_max ?_ le_rfl)) j x).1
      have := (abs_le.1 (hE.bound_fN (σ (τ k)) ω y)).2
      linarith
    have hcpt := hEd (fun k => E09_represent_pairing (hN k) ⌊T * Nσ (τ k) ^ 2⌋₊ (r (τ k) ω))
      (E09_represent_int (G (V ω)))
      (fun k g hg => E09_represent_gammaPair_nonneg _ _ _ (hnn k) g hg)
      (fun g hg => integral_nonneg hg)
      (fun m => by
        show Tendsto (fun k => gammaPair (Nσ (τ k)) ⌊T * Nσ (τ k) ^ 2⌋₊ (r (τ k) ω) (E m)) atTop
          (𝓝 (∫ q, E m q ∂G (V ω)))
        have h1 := hω m
        rw [Metric.tendsto_atTop] at h1 ⊢
        intro ε hε
        obtain ⟨n0, hn0⟩ := h1 (min ε 1) (lt_min hε one_pos)
        refine ⟨n0, fun n hn => ?_⟩
        have h2 := hn0 n hn
        rw [Real.dist_0_eq_abs, abs_of_nonneg (hYnn m _ ω)] at h2
        rw [Real.dist_eq]
        simp only [hYm] at h2
        rcases min_lt_iff.1 h2 with h3 | h3
        · exact h3.trans_le (min_le_left _ _)
        · exact absurd h3 (not_lt.2 (min_le_right _ _)))
      ⟨⟨ψ, hψ⟩, hψs⟩
    exact hcpt

end D4
