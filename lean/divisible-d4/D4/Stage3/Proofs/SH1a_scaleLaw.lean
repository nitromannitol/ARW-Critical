/- The scale limit tested on a test function is centred Gaussian, and its variance is the limit of
the integrals of `pairKappa`. -/
import D4.Stage3.Pieces
import D4.Stage2.All2
import D4.Stage2.Proofs.Q2_variance
import D4.Stage2.Proofs.NG01_latticeNoise

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-- The variance of the tested scale field at scale `l`. -/
private noncomputable def SH1a_scaleLaw_var (χ : ℝ → ℝ) (φ : E4 → ℝ) (l : ℝ) : ℝ :=
  ∫ p : E4 × E4, (∫ r in (0 : ℝ)..l, kappa χ (Real.exp r • (p.1 - p.2))) * (φ p.1 * φ p.2)

private lemma SH1a_scaleLaw_swap {χ : 𝓢(ℝ, ℝ)} (hχ : Admissible χ) {φ : E4 → ℝ}
    (hφ : IsTestFn Set.univ φ) {l : ℝ} (hl : 0 ≤ l) :
    SH1a_scaleLaw_var χ φ l = ∫ r in (0 : ℝ)..l, pairKappa χ φ (Real.exp r) := by
  have hκc := (S07_kappa_proved χ hχ).1
  have hφc : Continuous φ := hφ.1.continuous
  have hφi : Integrable φ := hφc.integrable_of_hasCompactSupport hφ.2.1
  have hgg : Integrable (fun p : E4 × E4 => φ p.1 * φ p.2) := hφi.mul_prod hφi
  set μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) l) with hμ
  have : IsFiniteMeasure μ := by rw [hμ]; infer_instance
  set G : E4 × E4 → ℝ → ℝ := fun p r =>
    kappa χ (Real.exp r • (p.1 - p.2)) * (φ p.1 * φ p.2) with hG
  set M : ℝ := |4 * nuStar ^ 2 / (moment χ 4 * (2 * Real.pi) ^ 4)| *
    ∫ ξ : E4, χ (‖ξ‖ / 2) with hM
  have hGi : Integrable (Function.uncurry G) ((volume : Measure (E4 × E4)).prod μ) := by
    have hdom : Integrable (fun q : (E4 × E4) × ℝ => M * |φ q.1.1 * φ q.1.2| * 1)
        ((volume : Measure (E4 × E4)).prod μ) :=
      Integrable.mul_prod (f := fun p : E4 × E4 => M * |φ p.1 * φ p.2|)
        (g := fun _ : ℝ => (1 : ℝ)) (hgg.abs.const_mul M) (integrable_const 1)
    have hGc : Continuous (Function.uncurry G) := by
      have a1 : Continuous fun q : (E4 × E4) × ℝ =>
          kappa χ (Real.exp q.2 • (q.1.1 - q.1.2)) :=
        hκc.comp ((Real.continuous_exp.comp continuous_snd).smul
          ((continuous_fst.comp continuous_fst).sub (continuous_snd.comp continuous_fst)))
      have a2 : Continuous fun q : (E4 × E4) × ℝ => φ q.1.1 * φ q.1.2 :=
        (hφc.comp (continuous_fst.comp continuous_fst)).mul
          (hφc.comp (continuous_snd.comp continuous_fst))
      exact a1.mul a2
    refine hdom.mono' hGc.aestronglyMeasurable (ae_of_all _ fun q => ?_)
    simp only [Function.uncurry, hG]
    rw [norm_mul, mul_one, Real.norm_eq_abs (φ q.1.1 * φ q.1.2), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (Q2_variance_kappa_bound hχ _) (abs_nonneg _)
  have e1 : ∀ p : E4 × E4, (∫ r in (0 : ℝ)..l, kappa χ (Real.exp r • (p.1 - p.2))) *
      (φ p.1 * φ p.2) = ∫ r, G p r ∂μ := by
    intro p
    simp only [hG]
    rw [intervalIntegral.integral_of_le hl, ← hμ, integral_mul_const]
  unfold SH1a_scaleLaw_var
  rw [integral_congr_ae (ae_of_all _ e1), integral_integral_swap hGi,
    intervalIntegral.integral_of_le hl]
  rfl

private lemma SH1a_scaleLaw_finite {χ : 𝓢(ℝ, ℝ)} (hχ : Admissible χ) {φ : E4 → ℝ}
    (hφ : IsTestFn Set.univ φ) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℝ≥0 → E4 → Ω → ℝ} (hX : IsScaleField χ P X) (l : ℝ≥0) :
    Measurable (fun ω => ∫ x, X l x ω * φ x) ∧
      P.map (fun ω => ∫ x, X l x ω * φ x) =
        gaussianReal 0 (SH1a_scaleLaw_var χ φ l).toNNReal ∧
      0 ≤ SH1a_scaleLaw_var χ φ l := by
  have hκc := (S07_kappa_proved χ hχ).1
  have hφc : Continuous φ := hφ.1.continuous
  have hφi : Integrable φ := hφc.integrable_of_hasCompactSupport hφ.2.1
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ x, φ x ≠ 0 → ‖x‖ ≤ R := by
    obtain ⟨R, hR⟩ := hφ.2.1.isCompact.isBounded.subset_closedBall (0 : E4)
    refine ⟨R, fun x hx => ?_⟩
    have := hR (subset_tsupport φ hx)
    rwa [Metric.mem_closedBall, dist_zero_right] at this
  set C : E4 → E4 → ℝ := fun x y =>
    ∫ r in (0 : ℝ)..(l : ℝ), kappa χ (Real.exp r • (x - y)) with hC
  have hCcov : ∀ x y, ∫ ω, X l x ω * X l y ω ∂P = C x y := by
    intro x y
    rw [hX.covariance, min_self]
  have hCc : Continuous fun p : E4 × E4 => C p.1 p.2 := by
    have h : Continuous (Function.uncurry fun (p : E4 × E4) (r : ℝ) =>
        kappa χ (Real.exp r • (p.1 - p.2))) :=
      hκc.comp ((Real.continuous_exp.comp continuous_snd).smul
        ((continuous_fst.comp continuous_fst).sub (continuous_snd.comp continuous_fst)))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h 0 (l : ℝ)
  have hXc : ∀ ω, Continuous fun x => X l x ω := fun ω =>
    (hX.continuous ω).comp (continuous_const.prodMk continuous_id)
  have hXg : IsGaussianProcess (fun x ω => X l x ω) P :=
    hX.gaussian.comp_right fun x => (l, x)
  set S : ℕ → Ω → ℝ := fun n ω => ∑ k ∈ Q2_variance_set R n,
    Q2_variance_coef φ n k * X l (Q2_variance_pt n k) ω with hS
  have hSm : ∀ n, Measurable (S n) := fun n =>
    Finset.measurable_sum _ fun k _ => (hX.measurable _ _).const_mul _
  have hSt : ∀ ω, Tendsto (fun n => S n ω) atTop (𝓝 (∫ x, X l x ω * φ x)) :=
    fun ω => Q2_variance_sum_tendsto hφi hR _ (hXc ω)
  have hZm : Measurable (fun ω => ∫ x, X l x ω * φ x) :=
    measurable_of_tendsto_metrizable hSm (tendsto_pi_nhds.2 hSt)
  set σ : ℕ → ℝ := fun n => ∑ k ∈ Q2_variance_set R n, ∑ j ∈ Q2_variance_set R n,
    Q2_variance_coef φ n k * Q2_variance_coef φ n j *
      C (Q2_variance_pt n k) (Q2_variance_pt n j) with hσ
  have g : ∀ n, P.map (S n) = gaussianReal 0 (σ n).toNNReal ∧ 0 ≤ σ n := fun n =>
    Q2_variance_gauss (fun x ω => X l x ω) hXg (fun x => hX.centred _ x) C hCcov _ _ _
  have hσt : Tendsto σ atTop (𝓝 (SH1a_scaleLaw_var χ φ l)) :=
    Q2_variance_sum_tendsto2 hφi hR C hCc
  have h0 : 0 ≤ SH1a_scaleLaw_var χ φ l := ge_of_tendsto' hσt fun n => (g n).2
  refine ⟨hZm, ?_, h0⟩
  refine LatticeProb.map_eq_gaussianReal_of_tendsto_ae hSm hZm (fun n => (g n).1)
    (ae_of_all _ hSt) ?_
  rw [Real.coe_toNNReal _ h0]
  exact hσt.congr fun n => (Real.coe_toNNReal _ (g n).2).symm

/-- Second moments pass to the limit in `L²`. -/
private lemma SH1a_scaleLaw_sq {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {a : Filter ι}
    {f : ι → Ω → ℝ} {g : Ω → ℝ} (hf : ∀ i, MemLp (f i) 2 P) (hg : MemLp g 2 P)
    (h : Tendsto (fun i => eLpNorm (fun ω => f i ω - g ω) 2 P) a (𝓝 0)) :
    Tendsto (fun i => ∫ ω, f i ω ^ 2 ∂P) a (𝓝 (∫ ω, g ω ^ 2 ∂P)) := by
  have e : ∀ (u : Ω → ℝ) (hu : MemLp u 2 P), ∫ ω, u ω ^ 2 ∂P = ‖hu.toLp u‖ ^ 2 := by
    intro u hu
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hu.coeFn_toLp] with ω hω
    rw [hω, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have hL : Tendsto (fun i => (hf i).toLp (f i)) a (𝓝 (hg.toLp g)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf g hg).2 h
  rw [e g hg]
  exact (hL.norm.pow 2).congr fun i => (e (f i) (hf i)).symm

/-- The tested scale field is in `L²` and its second moment is the variance. -/
private lemma SH1a_scaleLaw_moment {χ : 𝓢(ℝ, ℝ)} (hχ : Admissible χ) {φ : E4 → ℝ}
    (hφ : IsTestFn Set.univ φ) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℝ≥0 → E4 → Ω → ℝ} (hX : IsScaleField χ P X) (l : ℝ≥0) :
    MemLp (fun ω => ∫ x, X l x ω * φ x) 2 P ∧
      ∫ ω, (∫ x, X l x ω * φ x) ^ 2 ∂P = SH1a_scaleLaw_var χ φ l := by
  obtain ⟨hm, hlaw, h0⟩ := SH1a_scaleLaw_finite hχ hφ hX l
  set Z : Ω → ℝ := fun ω => ∫ x, X l x ω * φ x with hZ
  have h2 : MemLp Z 2 P := by
    have h : MemLp id 2 (P.map Z) := by
      rw [hlaw]; exact IsGaussian.memLp_two_id
    exact h.comp_of_map hm.aemeasurable
  have hmean : ∫ ω, Z ω ∂P = 0 := by
    have h := integral_map (μ := P) (f := fun x : ℝ => x) hm.aemeasurable
      aestronglyMeasurable_id
    rw [hlaw, integral_id_gaussianReal] at h
    exact h.symm
  refine ⟨h2, ?_⟩
  have h := variance_id_map (μ := P) hm.aemeasurable
  rw [hlaw, variance_id_gaussianReal, variance_of_integral_eq_zero hm.aemeasurable hmean,
    Real.coe_toNNReal _ h0] at h
  exact h.symm

/-- For any input the variances tend to the second moment of the limit. -/
private lemma SH1a_scaleLaw_lim {χ : 𝓢(ℝ, ℝ)} (hχ : Admissible χ) {φ : E4 → ℝ}
    (hφ : IsTestFn Set.univ φ) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℝ≥0 → E4 → Ω → ℝ} (hX : IsScaleField χ P X)
    {Xlim : (E4 → ℝ) → Ω → ℝ} (hXl : IsScaleLimit P X Xlim) :
    Tendsto (fun l : ℝ≥0 => SH1a_scaleLaw_var χ φ l) atTop (𝓝 (∫ ω, Xlim φ ω ^ 2 ∂P)) := by
  refine (SH1a_scaleLaw_sq (fun l => (SH1a_scaleLaw_moment hχ hφ hX l).1) (hXl φ hφ).1
    (hXl φ hφ).2).congr fun l => ?_
  exact (SH1a_scaleLaw_moment hχ hφ hX l).2

theorem SH1a_scaleLaw_holds : SH1a_scaleLaw := by
  intro χ hχ φ hφ
  obtain ⟨Ω0, _, P0, _, X0, F0, hin0⟩ := S10_input_proved χ hχ
  obtain ⟨Xlim0, hXl0⟩ := S11_scaleLimit_proved χ hχ Ω0 P0 X0 F0 hin0
  set V : ℝ := ∫ ω, Xlim0 φ ω ^ 2 ∂P0 with hV
  have hV0 : 0 ≤ V := integral_nonneg fun ω => sq_nonneg _
  have hlim : Tendsto (fun l : ℝ≥0 => SH1a_scaleLaw_var χ φ l) atTop (𝓝 V) :=
    SH1a_scaleLaw_lim hχ hφ hin0.scale hXl0
  refine ⟨V, hV0, ?_, ?_⟩
  · refine (hlim.comp tendsto_real_toNNReal_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with l hl
    rw [Function.comp_apply, Real.coe_toNNReal _ hl, SH1a_scaleLaw_swap hχ hφ hl]
  intro Ω _ P _ X F hin Xlim hXl
  have hnat : Tendsto (fun k : ℕ => (k : ℝ≥0)) atTop atTop := tendsto_natCast_atTop_atTop
  have hfin := fun k : ℕ => SH1a_scaleLaw_finite hχ hφ hin.scale (k : ℝ≥0)
  refine NG01_gaussian_limit (G := fun k ω => ∫ x, X (k : ℝ≥0) x ω * φ x)
    (fun k => (hfin k).1) (hXl φ hφ).1.aestronglyMeasurable ((hXl φ hφ).2.comp hnat)
    (σ := fun k => SH1a_scaleLaw_var χ φ (k : ℝ≥0)) hV0 (hlim.comp hnat) fun k t => ?_
  rw [(hfin k).2.1, charFun_gaussianReal, Real.coe_toNNReal _ (hfin k).2.2]
  congr 1
  push_cast
  ring

end D4
