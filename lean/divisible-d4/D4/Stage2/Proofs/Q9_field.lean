/-
Q9: the membrane field, on tests of the form `φ - (∫_U φ) w`, is an element of
`H^{-s}(U)` which is a measurable function on the space carrying the two fields
(l.319-336 and l.1930).  The part `1_U 𝒳` is the almost sure limit of `1_U X_k` in the
dual: the increment over `[k, k+1]` has range `R e^{-k}` and variance one, so its
Fourier transform has expected square at most `C e^{-4k}`, and the split of the
frequencies gives a summable bound for the `H^{-s}` norm.
-/
import D4.Stage2.Large
import D4.Stage2.Proofs.Shared.FreqSplit

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap FourierTransform RealInnerProductSpace

namespace D4

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-! ### The dual functional of a square integrable function -/

/-- The functional `v ↦ ∫_D g v` on `H_0^s(D)`. -/
private noncomputable def Q9_pair {s : ℝ} (hs : 0 ≤ s) (D : Set E4)
    (g : Lp ℝ 2 ((volume : Measure E4).restrict D)) : domainSobolevZero hs D →L[ℝ] ℝ :=
  ((ContinuousLinearMap.mul ℝ ℝ).lpPairing ((volume : Measure E4).restrict D) 2 2 g).comp
    ((domainL2 hs D).comp (domainSobolevZero hs D).subtypeL)

private lemma Q9_mem {D : Set E4} (hD : Bornology.IsBounded D) (hDm : MeasurableSet D)
    {f : E4 → ℝ} (hf : Continuous f) : MemLp f 2 ((volume : Measure E4).restrict D) := by
  obtain ⟨C, hC⟩ := hD.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
  have : IsFiniteMeasure ((volume : Measure E4).restrict D) :=
    ⟨by simpa using hD.measure_lt_top⟩
  exact MemLp.of_bound hf.aestronglyMeasurable C
    (ae_restrict_of_forall_mem hDm fun x hx => hC x (subset_closure hx))

private lemma Q9_pair_apply {s : ℝ} (hs : 0 ≤ s) {D : Set E4} {f : E4 → ℝ}
    (hf : MemLp f 2 ((volume : Measure E4).restrict D)) (v : domainSobolevZero hs D) :
    Q9_pair hs D (hf.toLp f) v = ∫ x in D, f x * (domainL2 hs D v.1 : E4 → ℝ) x := by
  unfold Q9_pair
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.lpPairing_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]
  rfl

private lemma Q9_pair_test {s : ℝ} (hs : 0 ≤ s) {D : Set E4} {f : E4 → ℝ}
    (hf : MemLp f 2 ((volume : Measure E4).restrict D)) (φ : testFnSubmodule D) :
    Q9_pair hs D (hf.toLp f) (domainTestMapZero hs D φ) = ∫ x, f x * φ.1 x := by
  rw [Q9_pair_apply hs hf]
  have h : ∫ x in D, f x * (domainL2 hs D (domainTestMapZero hs D φ).1 : E4 → ℝ) x
      = ∫ x in D, f x * φ.1 x := by
    refine integral_congr_ae ?_
    have h1 : (domainL2 hs D (domainTestMapZero hs D φ).1 : E4 → ℝ)
        =ᵐ[(volume : Measure E4).restrict D] φ.1 := domainL2_test_ae hs D φ
    filter_upwards [h1] with x hx
    rw [hx]
  rw [h]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
  rw [image_eq_zero_of_notMem_tsupport fun h => hx (φ.2.2.2 h), mul_zero]

/-! ### The dual norm against the Fourier norm -/

/-- `‖∫_D f ·‖²` on `H_0^s(D)` is at most the `H^{-s}` norm of `1_D f`. -/
private lemma Q9_pair_norm {s : ℝ} (hs : 0 ≤ s) {D : Set E4} (hDm : MeasurableSet D)
    {f : E4 → ℝ} (hf : MemLp f 2 ((volume : Measure E4).restrict D)) (G : E4 → ℂ)
    (hG : G = fun x => ((D.indicator f x : ℝ) : ℂ)) (hG2 : MemLp G 2 volume)
    (hG1 : Integrable G) :
    ‖Q9_pair hs D (hf.toLp f)‖ₑ ^ 2
      ≤ ∫⁻ ξ, ENNReal.ofReal ((1 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ (-s)) * ‖𝓕 G ξ‖ₑ ^ 2 := by
  set m : E4 → ℂ := fun ξ => (sobolevWeight (-s / 2) ξ : ℂ) with hm
  have hm1 : ∀ ξ, ‖m ξ‖ ≤ 1 := by
    intro ξ
    have h0 : (0 : ℝ) ≤ sobolevWeight (-s / 2) ξ := sobolevWeight_nonneg _ _
    simp only [hm, Complex.norm_real, Real.norm_of_nonneg h0]
    exact Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (sq_nonneg _))
      (by linarith)
  have hmc : Continuous m := Complex.continuous_ofReal.comp (continuous_sobolevWeight _)
  have hmtop : MemLp m ∞ volume :=
    memLp_top_of_bound hmc.aestronglyMeasurable 1 (Eventually.of_forall hm1)
  set F2 := hG2.toLp G with hF2
  have hFae : ((𝓕 F2 : Lp ℂ 2 (volume : Measure E4)) : E4 → ℂ) =ᵐ[volume] 𝓕 G :=
    fourier_toLp_ae_eq hG2 hG1
  set H : E4 → ℂ := fun ξ => m ξ * 𝓕 G ξ with hH
  have hHmem : MemLp H 2 volume := by
    have h1 : MemLp (𝓕 G) 2 volume := (Lp.memLp (𝓕 F2)).ae_eq hFae
    refine MemLp.of_le h1 (hmc.aestronglyMeasurable.mul h1.aestronglyMeasurable)
      (Eventually.of_forall fun ξ => ?_)
    simp only [hH, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hm1 ξ)
  set H2 := hHmem.toLp H with hH2
  -- the bound for one representative
  have key : ∀ u : realFourierSpace 4 hs,
      |∫ x in D, f x * (domainRestriction hs D u : E4 → ℝ) x| ≤ ‖H2‖ * ‖u‖ := by
    intro u
    set p : Lp ℂ 2 (volume : Measure E4) := physicalL2 4 hs u.1 with hp
    have e1 : ∫ x in D, f x * (domainRestriction hs D u : E4 → ℝ) x
        = (inner ℂ F2 p).re := by
      have hint : Integrable (fun x => inner ℂ (F2 x) (p x)) volume :=
        L2.integrable_inner F2 p
      rw [L2.inner_def, show (∫ x, inner ℂ (F2 x) (p x)).re
          = ∫ x, (inner ℂ (F2 x) (p x)).re from (integral_re hint).symm,
        ← integral_indicator hDm]
      refine integral_congr_ae ?_
      have h1 := (ae_restrict_iff' hDm).1 (domainRestriction_ae hs D u)
      filter_upwards [h1, hG2.coeFn_toLp] with x hx hx2
      rw [hF2, hx2, hG]
      beta_reduce
      by_cases hxD : x ∈ D
      · rw [Set.indicator_of_mem hxD, Set.indicator_of_mem hxD, hx hxD]
        simp [RCLike.inner_apply, hp, mul_comm]
      · rw [Set.indicator_of_notMem hxD, Set.indicator_of_notMem hxD]
        simp
    have e2 : inner ℂ F2 p = inner ℂ H2 (u.1 : Lp ℂ 2 (volume : Measure E4)) := by
      set w := hmtop.toLp m with hw
      set z := (ContinuousLinearMap.mul ℂ ℂ).holder 2 w (u.1 : Lp ℂ 2 (volume : Measure E4))
        with hz
      have hpz : p = (Lp.fourierTransformₗᵢ E4 ℂ).symm z := by
        rw [hp]
        rfl
      have h3 : inner ℂ F2 p = inner ℂ (𝓕 F2) z := by
        have h4 := (Lp.fourierTransformₗᵢ E4 ℂ).inner_map_map F2
          ((Lp.fourierTransformₗᵢ E4 ℂ).symm z)
        rw [LinearIsometryEquiv.apply_symm_apply] at h4
        rw [hpz, ← h4]
        rfl
      rw [h3, L2.inner_def, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := (2 : ℝ≥0∞)) w
        (u.1 : Lp ℂ 2 (volume : Measure E4)), hmtop.coeFn_toLp, hFae, hHmem.coeFn_toLp]
        with ξ h1 h2 h5 h6
      rw [hz, h1, hH2, h6, h5, hw, h2]
      simp only [hH, hm, RCLike.inner_apply, ContinuousLinearMap.mul_apply', map_mul,
        Complex.conj_ofReal]
      ring
    rw [e1, e2]
    exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
  have hop : ‖Q9_pair hs D (hf.toLp f)‖ ≤ ‖H2‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hpos : 0 < ε / (‖H2‖ + 1) := div_pos hε (by positivity)
    obtain ⟨u, hu, hun⟩ := Submodule.Quotient.norm_mk_lt (S := domainKernel hs D) v.1 hpos
    have e3 : Q9_pair hs D (hf.toLp f) v
        = ∫ x in D, f x * (domainRestriction hs D u : E4 → ℝ) x := by
      rw [Q9_pair_apply hs hf, ← hu]
      rfl
    have hv : ‖Submodule.Quotient.mk (p := domainKernel hs D) u‖ = ‖v‖ := by
      rw [hu]
      rfl
    have hun' : ‖u‖ ≤ ‖v‖ + ε / (‖H2‖ + 1) := by
      refine hun.le.trans (le_of_eq ?_)
      rfl
    rw [e3, Real.norm_eq_abs]
    refine (key u).trans ((mul_le_mul_of_nonneg_left hun' (norm_nonneg _)).trans ?_)
    rw [mul_add]
    refine add_le_add le_rfl ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg H2]
  have hfin : ‖H2‖ₑ ^ 2 = ∫⁻ ξ, ‖H ξ‖ₑ ^ 2 := by
    rw [hH2, Lp.enorm_def, eLpNorm_congr_ae hHmem.coeFn_toLp,
      eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,
      ENNReal.toReal_ofNat, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    · norm_num
    · exact hHmem.aestronglyMeasurable
  have h1 : ‖Q9_pair hs D (hf.toLp f)‖ₑ ≤ ‖H2‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hop
  refine (pow_le_pow_left' h1 2).trans (hfin.le.trans (le_of_eq (lintegral_congr fun ξ => ?_)))
  have h0 : (0 : ℝ) ≤ (1 + (2 * Real.pi * ‖ξ‖) ^ 2) := by positivity
  have hsq : (sobolevWeight (-s / 2) ξ) ^ 2 = (1 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ (-s) := by
    unfold sobolevWeight
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0]
    congr 1
    push_cast
    ring
  have hm2 : ‖m ξ‖ₑ ^ 2 = ENNReal.ofReal ((1 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ (-s)) := by
    rw [← hsq, ← ofReal_norm, hm]
    simp only [Complex.norm_real, Real.norm_of_nonneg (sobolevWeight_nonneg (-s / 2) ξ)]
    rw [ENNReal.ofReal_pow (sobolevWeight_nonneg (-s / 2) ξ)]
  rw [hH]
  simp only [enorm_mul, mul_pow, hm2]

/-! ### The increment of the scale field -/

private noncomputable def Q9_inc (X : ℝ≥0 → E4 → Ω → ℝ) (k : ℕ) (ω : Ω) (x : E4) : ℝ :=
  X ((k : ℝ≥0) + 1) x ω - X (k : ℝ≥0) x ω

private lemma Q9_inc_cov {χ : ℝ → ℝ} {X : ℝ≥0 → E4 → Ω → ℝ} [IsProbabilityMeasure P]
    (H : IsScaleField χ P X) (hk : Continuous (kappa χ)) (k : ℕ) (x y : E4) :
    ∫ ω, Q9_inc X k ω x * Q9_inc X k ω y ∂P
      = ∫ r in (k : ℝ)..((k : ℝ) + 1), kappa χ (Real.exp r • (x - y)) := by
  have hL : ∀ (l : ℝ≥0) (z : E4), MemLp (X l z) 2 P := fun l z =>
    (H.gaussian.hasGaussianLaw_eval (l, z)).memLp_two
  have hc : Continuous fun r : ℝ => kappa χ (Real.exp r • (x - y)) :=
    hk.comp (Real.continuous_exp.smul continuous_const)
  have hint : ∀ (l m : ℝ≥0), Integrable (fun ω => X l x ω * X m y ω) P := fun l m =>
    (hL l x).integrable_mul (hL m y)
  have e : (fun ω => Q9_inc X k ω x * Q9_inc X k ω y) = fun ω =>
      (X ((k : ℝ≥0) + 1) x ω * X ((k : ℝ≥0) + 1) y ω
        - X ((k : ℝ≥0) + 1) x ω * X (k : ℝ≥0) y ω)
      - (X (k : ℝ≥0) x ω * X ((k : ℝ≥0) + 1) y ω - X (k : ℝ≥0) x ω * X (k : ℝ≥0) y ω) := by
    funext ω
    unfold Q9_inc
    ring
  rw [e, integral_sub ((hint _ _).sub' (hint _ _)) ((hint _ _).sub' (hint _ _)),
    integral_sub (hint _ _) (hint _ _), integral_sub (hint _ _) (hint _ _),
    H.covariance, H.covariance, H.covariance, H.covariance]
  have h1 : (k : ℝ≥0) ≤ (k : ℝ≥0) + 1 := le_self_add
  rw [min_self, min_self, min_eq_right h1, min_eq_left h1]
  push_cast
  rw [sub_self, sub_zero,
    intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]

/-- The expected square of one Fourier-type integral of the increment. -/
private lemma Q9_weighted {χ : ℝ → ℝ} {X : ℝ≥0 → E4 → Ω → ℝ} [IsProbabilityMeasure P]
    (H : IsScaleField χ P X) (hk : Continuous (kappa χ)) (hk0 : kappa χ 0 = 1)
    {R Cb : ℝ} (_hR : 0 ≤ R) (hsupp : ∀ z : E4, R < ‖z‖ → kappa χ z = 0)
    (hCb : ∀ z, ‖kappa χ z‖ ≤ Cb) {D : Set E4} (hD : Bornology.IsBounded D)
    (k : ℕ) (a : E4 → ℝ) (ha : Measurable a) (ha1 : ∀ x, |a x| ≤ 1)
    (hg : Measurable (Function.uncurry (Q9_inc X k))) :
    ∫⁻ ω, ENNReal.ofReal ((∫ x in D, a x * Q9_inc X k ω x) ^ 2) ∂P
      ≤ ENNReal.ofReal Cb * volume (Metric.closedBall (0 : E4) (R * Real.exp (-k)))
          * volume D := by
  set μ : Measure E4 := (volume : Measure E4).restrict D with hμ
  have : IsFiniteMeasure μ := ⟨by simpa [hμ] using hD.measure_lt_top⟩
  set ρ := R * Real.exp (-k) with hρ
  have hCb0 : 0 ≤ Cb := (norm_nonneg _).trans (hCb 0)
  have hL : ∀ (l : ℝ≥0) (z : E4), MemLp (X l z) 2 P := fun l z =>
    (H.gaussian.hasGaussianLaw_eval (l, z)).memLp_two
  have hgL : ∀ x, MemLp (fun ω => Q9_inc X k ω x) 2 P := fun x => (hL _ x).sub (hL _ x)
  have hvar : ∀ x, ∫ ω, Q9_inc X k ω x * Q9_inc X k ω x ∂P = 1 := by
    intro x
    rw [Q9_inc_cov H hk]
    simp [hk0]
  -- integrability on the product
  have hsq : Integrable (fun q : Ω × E4 => Q9_inc X k q.1 q.2 ^ 2) (P.prod μ) := by
    have hm : AEStronglyMeasurable (fun q : Ω × E4 => Q9_inc X k q.1 q.2 ^ 2) (P.prod μ) :=
      (hg.pow_const 2).aestronglyMeasurable
    refine (integrable_prod_iff' hm).2 ⟨Eventually.of_forall fun x => (hgL x).integrable_sq, ?_⟩
    have e : (fun x => ∫ ω, ‖Q9_inc X k ω x ^ 2‖ ∂P) = fun _ => (1 : ℝ) := by
      funext x
      rw [← hvar x]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      beta_reduce
      rw [Real.norm_of_nonneg (sq_nonneg (Q9_inc X k ω x)), pow_two]
    rw [e]
    exact integrable_const _
  set Φ : Ω → E4 × E4 → ℝ := fun ω p =>
    (a p.1 * Q9_inc X k ω p.1) * (a p.2 * Q9_inc X k ω p.2) with hΦ
  have hm1 : Measurable (fun q : Ω × (E4 × E4) => Q9_inc X k q.1 q.2.1) :=
    hg.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hm2 : Measurable (fun q : Ω × (E4 × E4) => Q9_inc X k q.1 q.2.2) :=
    hg.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hΦm : Measurable (Function.uncurry Φ) :=
    ((ha.comp (measurable_fst.comp measurable_snd)).mul hm1).mul
      ((ha.comp (measurable_snd.comp measurable_snd)).mul hm2)
  have hdom : Integrable (fun q : Ω × (E4 × E4) =>
      Q9_inc X k q.1 q.2.1 ^ 2 + Q9_inc X k q.1 q.2.2 ^ 2) (P.prod (μ.prod μ)) := by
    have hsw := hsq.swap
    have hx : ∀ x, ∫ ω, Q9_inc X k ω x ^ 2 ∂P = 1 := fun x => by
      simp only [pow_two]
      exact hvar x
    have haux : ∀ π : E4 × E4 → E4, Measurable π →
        Integrable (fun q : Ω × (E4 × E4) => Q9_inc X k q.1 (π q.2) ^ 2)
          (P.prod (μ.prod μ)) := by
      intro π hπ
      have hm : AEStronglyMeasurable (fun q : Ω × (E4 × E4) => Q9_inc X k q.1 (π q.2) ^ 2)
          (P.prod (μ.prod μ)) :=
        ((hg.comp (measurable_fst.prodMk (hπ.comp measurable_snd))).pow_const
          2).aestronglyMeasurable
      refine (integrable_prod_iff' hm).2
        ⟨Eventually.of_forall fun p => (hgL (π p)).integrable_sq, ?_⟩
      have e : (fun p => ∫ ω, ‖Q9_inc X k ω (π p) ^ 2‖ ∂P) = fun _ => (1 : ℝ) := by
        funext p
        rw [← hx (π p)]
        refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
        exact Real.norm_of_nonneg (sq_nonneg _)
      rw [e]
      exact integrable_const _
    exact (haux Prod.fst measurable_fst).add (haux Prod.snd measurable_snd)
  have hΦi : Integrable (Function.uncurry Φ) (P.prod (μ.prod μ)) := by
    refine Integrable.mono' hdom hΦm.aestronglyMeasurable (Eventually.of_forall fun q => ?_)
    have h1 : |a q.2.1 * Q9_inc X k q.1 q.2.1| ≤ |Q9_inc X k q.1 q.2.1| := by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (ha1 _)
    have h2 : |a q.2.2 * Q9_inc X k q.1 q.2.2| ≤ |Q9_inc X k q.1 q.2.2| := by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (ha1 _)
    change |Φ q.1 q.2| ≤ _
    simp only [hΦ]
    rw [abs_mul]
    refine (mul_le_mul h1 h2 (abs_nonneg _) (abs_nonneg _)).trans ?_
    rw [← sq_abs (Q9_inc X k q.1 q.2.1), ← sq_abs (Q9_inc X k q.1 q.2.2)]
    nlinarith [sq_nonneg (|Q9_inc X k q.1 q.2.1| - |Q9_inc X k q.1 q.2.2|),
      abs_nonneg (Q9_inc X k q.1 q.2.1), abs_nonneg (Q9_inc X k q.1 q.2.2)]
  have hsqeq : ∀ ω, (∫ x in D, a x * Q9_inc X k ω x) ^ 2 = ∫ p, Φ ω p ∂μ.prod μ := by
    intro ω
    rw [pow_two]
    exact (integral_prod_mul (μ := μ) (ν := μ) (fun x => a x * Q9_inc X k ω x)
      (fun x => a x * Q9_inc X k ω x)).symm
  have hint : Integrable (fun ω => (∫ x in D, a x * Q9_inc X k ω x) ^ 2) P := by
    simp only [hsqeq]
    exact hΦi.integral_prod_left
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun ω => sq_nonneg _)]
  have hswap : ∫ ω, (∫ x in D, a x * Q9_inc X k ω x) ^ 2 ∂P
      = ∫ p, (∫ ω, Φ ω p ∂P) ∂μ.prod μ := by
    simp only [hsqeq]
    exact integral_integral_swap hΦi
  rw [hswap]
  -- the covariance bound
  set S : Set (E4 × E4) := {p | dist p.2 p.1 ≤ ρ} with hS
  have hSm : MeasurableSet S :=
    (isClosed_le (continuous_snd.dist continuous_fst) continuous_const).measurableSet
  have hb : ∀ p : E4 × E4, ∫ ω, Φ ω p ∂P ≤ S.indicator (fun _ => Cb) p := by
    intro p
    have e : ∫ ω, Φ ω p ∂P = (a p.1 * a p.2) *
        ∫ r in (k : ℝ)..((k : ℝ) + 1), kappa χ (Real.exp r • (p.1 - p.2)) := by
      rw [← Q9_inc_cov H hk, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp only [hΦ]
      ring
    rw [e]
    by_cases hp : p ∈ S
    · rw [Set.indicator_of_mem hp]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      have h1 : |a p.1 * a p.2| ≤ 1 := by
        rw [abs_mul]
        exact (mul_le_mul (ha1 _) (ha1 _) (abs_nonneg _) zero_le_one).trans (one_mul _).le
      have h2 : |∫ r in (k : ℝ)..((k : ℝ) + 1), kappa χ (Real.exp r • (p.1 - p.2))| ≤ Cb := by
        rw [← Real.norm_eq_abs]
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := Cb)
          fun r _ => hCb _).trans (le_of_eq ?_)
        rw [add_sub_cancel_left, abs_one, mul_one]
      exact (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans (one_mul _).le
    · rw [Set.indicator_of_notMem hp]
      have h0 : ∫ r in (k : ℝ)..((k : ℝ) + 1), kappa χ (Real.exp r • (p.1 - p.2)) = 0 := by
        refine intervalIntegral.integral_zero_ae (Eventually.of_forall fun r hr => ?_)
        rw [Set.uIoc_of_le (by linarith : (k : ℝ) ≤ (k : ℝ) + 1)] at hr
        refine hsupp _ ?_
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, ← dist_eq_norm, dist_comm]
        rw [hS, Set.mem_ofPred_eq, not_le] at hp
        have h3 : R = Real.exp k * ρ := by
          rw [hρ, mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        calc R = Real.exp k * ρ := h3
          _ < Real.exp k * dist p.2 p.1 := mul_lt_mul_of_pos_left hp (Real.exp_pos _)
          _ ≤ Real.exp r * dist p.2 p.1 :=
              mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hr.1.le) dist_nonneg
      rw [h0, mul_zero]
  have hmono : ∫ p, (∫ ω, Φ ω p ∂P) ∂μ.prod μ ≤ ∫ p, S.indicator (fun _ => Cb) p ∂μ.prod μ :=
    integral_mono hΦi.integral_prod_right ((integrable_const Cb).indicator hSm) hb
  refine (ENNReal.ofReal_le_ofReal hmono).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal ((integrable_const Cb).indicator hSm)
    (Eventually.of_forall fun p => Set.indicator_nonneg (fun _ _ => hCb0) p)]
  have e : (fun p => ENNReal.ofReal (S.indicator (fun _ => Cb) p))
      = S.indicator fun _ => ENNReal.ofReal Cb := by
    funext p
    by_cases hp : p ∈ S <;> simp [hp]
  rw [e, lintegral_indicator_const hSm, Measure.prod_apply hSm, mul_assoc]
  refine mul_le_mul' le_rfl ?_
  have hsec : ∀ x : E4, μ (Prod.mk x ⁻¹' S) ≤ volume (Metric.closedBall (0 : E4) ρ) := by
    intro x
    have e2 : Prod.mk x ⁻¹' S = Metric.closedBall x ρ := by
      ext y
      simp [hS, Metric.mem_closedBall]
    rw [e2, ← Measure.addHaar_closedBall_center volume x ρ]
    exact Measure.restrict_apply_le _ _
  refine (lintegral_mono hsec).trans (le_of_eq ?_)
  rw [lintegral_const]
  simp [hμ]

/-! ### The expected `H^{-s}` norm of one increment -/

/-- `1_D` times the increment, as a complex function. -/
private noncomputable def Q9_G (X : ℝ≥0 → E4 → Ω → ℝ) (D : Set E4) (k : ℕ) (ω : Ω) (x : E4) :
    ℂ :=
  ((D.indicator (Q9_inc X k ω) x : ℝ) : ℂ)

omit [MeasurableSpace Ω] in
private lemma Q9_G_int {X : ℝ≥0 → E4 → Ω → ℝ} {D : Set E4} (hD : Bornology.IsBounded D)
    (hDm : MeasurableSet D) (k : ℕ) (ω : Ω) (hc : Continuous (Q9_inc X k ω)) :
    MemLp (Q9_G X D k ω) 2 volume ∧ Integrable (Q9_G X D k ω) := by
  have : IsFiniteMeasure ((volume : Measure E4).restrict D) :=
    ⟨by simpa using hD.measure_lt_top⟩
  have h2 : MemLp (D.indicator (Q9_inc X k ω)) 2 volume :=
    (memLp_indicator_iff_restrict hDm).2 (Q9_mem hD hDm hc)
  have h1 : Integrable (D.indicator (Q9_inc X k ω)) volume :=
    (integrable_indicator_iff hDm).2 ((Q9_mem hD hDm hc).integrable one_le_two)
  exact ⟨h2.ofReal, h1.ofReal⟩

private lemma Q9_G_meas {X : ℝ≥0 → E4 → Ω → ℝ} {D : Set E4} (hDm : MeasurableSet D) (k : ℕ)
    (hg : Measurable (Function.uncurry (Q9_inc X k))) :
    Measurable (fun q : Ω × E4 => Q9_G X D k q.1 q.2) := by
  have h : (fun q : Ω × E4 => Q9_G X D k q.1 q.2) = fun q =>
      (((Prod.snd ⁻¹' D).indicator (Function.uncurry (Q9_inc X k)) q : ℝ) : ℂ) := by
    funext q
    unfold Q9_G
    by_cases hq : q.2 ∈ D
    · rw [Set.indicator_of_mem hq, Set.indicator_of_mem (show q ∈ Prod.snd ⁻¹' D from hq)]
      rfl
    · rw [Set.indicator_of_notMem hq,
        Set.indicator_of_notMem (show q ∉ Prod.snd ⁻¹' D from hq)]
  rw [h]
  exact Complex.measurable_ofReal.comp (hg.indicator (measurable_snd hDm))

private lemma Q9_F_meas {X : ℝ≥0 → E4 → Ω → ℝ} {D : Set E4} (hDm : MeasurableSet D) (k : ℕ)
    (hg : Measurable (Function.uncurry (Q9_inc X k))) :
    Measurable (fun q : Ω × E4 => 𝓕 (Q9_G X D k q.1) q.2) := by
  have h : StronglyMeasurable (fun r : (Ω × E4) × E4 =>
      (Real.fourierChar (-(inner ℝ r.2 r.1.2)) : Circle) • Q9_G X D k r.1.1 r.2) := by
    refine Measurable.stronglyMeasurable (Measurable.smul ?_ ?_)
    · exact measurable_subtype_coe.comp (Real.continuous_fourierChar.measurable.comp
        (Measurable.neg (Measurable.inner (𝕜 := ℝ)
        (f := fun r : (Ω × E4) × E4 => r.2) (g := fun r : (Ω × E4) × E4 => r.1.2)
        measurable_snd (measurable_snd.comp measurable_fst))))
    · exact (Q9_G_meas hDm k hg).comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have h2 := h.integral_prod_right' (ν := (volume : Measure E4))
  exact h2.measurable

/-- Pointwise bound for the expected Fourier transform of `1_D` times the increment. -/
private lemma Q9_fourier_moment {χ : ℝ → ℝ} {X : ℝ≥0 → E4 → Ω → ℝ} [IsProbabilityMeasure P]
    (H : IsScaleField χ P X) (hk : Continuous (kappa χ)) (hk0 : kappa χ 0 = 1)
    {R Cb : ℝ} (hR : 0 ≤ R) (hsupp : ∀ z : E4, R < ‖z‖ → kappa χ z = 0)
    (hCb : ∀ z, ‖kappa χ z‖ ≤ Cb) {D : Set E4} (hD : Bornology.IsBounded D)
    (hDm : MeasurableSet D) (k : ℕ) (hg : Measurable (Function.uncurry (Q9_inc X k)))
    (hc : ∀ ω, Continuous (Q9_inc X k ω)) (ξ : E4) :
    ∫⁻ ω, ‖𝓕 (Q9_G X D k ω) ξ‖ₑ ^ 2 ∂P
      ≤ 2 * (ENNReal.ofReal Cb * volume (Metric.closedBall (0 : E4) (R * Real.exp (-k)))
          * volume D) := by
  set e : E4 → ℂ := fun x => (Real.fourierChar (-(inner ℝ x ξ)) : ℂ) with he
  have hec : Continuous e :=
    continuous_subtype_val.comp (Real.continuous_fourierChar.comp
      (continuous_id.inner continuous_const).neg)
  have he1 : ∀ x, ‖e x‖ = 1 := fun x => Circle.norm_coe _
  set c : E4 → ℝ := fun x => (e x).re with hcdef
  set d : E4 → ℝ := fun x => (e x).im with hddef
  have hc1 : ∀ x, |c x| ≤ 1 := fun x => (Complex.abs_re_le_norm _).trans (he1 x).le
  have hd1 : ∀ x, |d x| ≤ 1 := fun x => (Complex.abs_im_le_norm _).trans (he1 x).le
  have hcm : Measurable c := (Complex.continuous_re.comp hec).measurable
  have hdm : Measurable d := (Complex.continuous_im.comp hec).measurable
  have hsplit : ∀ ω, ‖𝓕 (Q9_G X D k ω) ξ‖ₑ ^ 2
      = ENNReal.ofReal ((∫ x in D, c x * Q9_inc X k ω x) ^ 2)
        + ENNReal.ofReal ((∫ x in D, d x * Q9_inc X k ω x) ^ 2) := by
    intro ω
    have hF : 𝓕 (Q9_G X D k ω) ξ = ∫ x, e x * Q9_G X D k ω x := by
      rw [Real.fourier_eq]
      rfl
    have hint : Integrable (fun x => e x * Q9_G X D k ω x) volume :=
      (Q9_G_int hD hDm k ω (hc ω)).2.bdd_mul (c := 1) hec.aestronglyMeasurable
        (Eventually.of_forall fun x => (he1 x).le)
    have hre : (∫ x, e x * Q9_G X D k ω x).re = ∫ x in D, c x * Q9_inc X k ω x := by
      rw [show (∫ x, e x * Q9_G X D k ω x).re = ∫ x, (e x * Q9_G X D k ω x).re from
        (integral_re hint).symm, ← integral_indicator hDm]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ D <;> simp [Q9_G, hx, hcdef]
    have him : (∫ x, e x * Q9_G X D k ω x).im = ∫ x in D, d x * Q9_inc X k ω x := by
      rw [show (∫ x, e x * Q9_G X D k ω x).im = ∫ x, (e x * Q9_G X D k ω x).im from
        (integral_im hint).symm, ← integral_indicator hDm]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ D <;> simp [Q9_G, hx, hddef]
    rw [hF, ← hre, ← him, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply,
      pow_two, pow_two]
  have hmeas : Measurable fun ω => ENNReal.ofReal ((∫ x in D, c x * Q9_inc X k ω x) ^ 2) := by
    have h : StronglyMeasurable (fun q : Ω × E4 => c q.2 * Q9_inc X k q.1 q.2) :=
      ((hcm.comp measurable_snd).mul hg).stronglyMeasurable
    exact ENNReal.measurable_ofReal.comp
      ((h.integral_prod_right' (ν := (volume : Measure E4).restrict D)).measurable.pow_const 2)
  rw [lintegral_congr hsplit, lintegral_add_left hmeas, two_mul]
  exact add_le_add (Q9_weighted H hk hk0 hR hsupp hCb hD k c hcm hc1 hg)
    (Q9_weighted H hk hk0 hR hsupp hCb hD k d hdm hd1 hg)

/-- The expected square of the `L^2` norm of `1_D` times the increment. -/
private lemma Q9_l2_moment {χ : ℝ → ℝ} {X : ℝ≥0 → E4 → Ω → ℝ} [IsProbabilityMeasure P]
    (H : IsScaleField χ P X) (hk : Continuous (kappa χ)) (hk0 : kappa χ 0 = 1)
    {D : Set E4} (hDm : MeasurableSet D) (k : ℕ)
    (hg : Measurable (Function.uncurry (Q9_inc X k))) :
    ∫⁻ ω, (∫⁻ x, ‖Q9_G X D k ω x‖ₑ ^ 2) ∂P = volume D := by
  have hL : ∀ (l : ℝ≥0) (z : E4), MemLp (X l z) 2 P := fun l z =>
    (H.gaussian.hasGaussianLaw_eval (l, z)).memLp_two
  rw [lintegral_lintegral_swap
    ((Q9_G_meas hDm k hg).enorm.pow_const 2).aemeasurable]
  have h : ∀ x, ∫⁻ ω, ‖Q9_G X D k ω x‖ₑ ^ 2 ∂P = D.indicator (fun _ => 1) x := by
    intro x
    by_cases hx : x ∈ D
    · rw [Set.indicator_of_mem hx]
      have hgL : MemLp (fun ω => Q9_inc X k ω x) 2 P := (hL _ x).sub (hL _ x)
      have hvar : ∫ ω, Q9_inc X k ω x ^ 2 ∂P = 1 := by
        simp only [pow_two]
        rw [Q9_inc_cov H hk]
        simp [hk0]
      have e : (fun ω => ‖Q9_G X D k ω x‖ₑ ^ 2)
          = fun ω => ENNReal.ofReal (Q9_inc X k ω x ^ 2) := by
        funext ω
        unfold Q9_G
        rw [Set.indicator_of_mem hx, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
          Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [e, ← ofReal_integral_eq_lintegral_ofReal hgL.integrable_sq
        (Eventually.of_forall fun ω => sq_nonneg _), hvar, ENNReal.ofReal_one]
    · rw [Set.indicator_of_notMem hx]
      have e : (fun ω => ‖Q9_G X D k ω x‖ₑ ^ 2) = fun _ => 0 := by
        funext ω
        simp [Q9_G, hx]
      rw [e, lintegral_zero]
  rw [lintegral_congr h, lintegral_indicator_const hDm, one_mul]

/-- Functionals whose increments decay geometrically converge in the dual. -/
private lemma Q9_exists_lim {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (u : ℕ → G →L[ℝ] ℝ) {C q : ℝ} (hq : q < 1) (h : ∀ k, ‖u (k + 1) - u k‖ ≤ C * q ^ k) :
    ∃ L, Tendsto u atTop (𝓝 L) := by
  refine cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric q C hq fun k => ?_)
  rw [dist_comm, dist_eq_norm]
  exact h k

/-! ### The proof -/

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
theorem Q9_field_holds (h2 : S02_range) (h7 : S07_kappa) (_h13 : S13_pinnedGrowth) :
    Q9_field := by
  intro χ hχ Ω _ P _ X F hI Xlim hXlim ν _ s hs U hU w _
  let : MeasurableSpace (domainSobolevZero hs.le U →L[ℝ] ℝ) := borel _
  have : BorelSpace (domainSobolevZero hs.le U →L[ℝ] ℝ) := ⟨rfl⟩
  have hDb : Bornology.IsBounded U := hU.1.2.1
  have hDm : MeasurableSet U := hU.1.1.measurableSet
  have hDfin : volume U ≠ ∞ := hDb.measure_lt_top.ne
  obtain ⟨R, hR1, _, hsupp⟩ := h2 χ hχ
  have hR : 0 ≤ R := zero_le_one.trans hR1
  obtain ⟨hk, hk0, _⟩ := h7 χ hχ
  obtain ⟨Cb, hCb⟩ : ∃ Cb : ℝ, ∀ z, ‖kappa χ z‖ ≤ Cb := by
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E4) R).exists_bound_of_continuousOn
      hk.continuousOn
    refine ⟨max C 0, fun z => ?_⟩
    by_cases hz : ‖z‖ ≤ R
    · exact (hC z (by simpa using hz)).trans (le_max_left _ _)
    · rw [hsupp z (not_le.1 hz), norm_zero]
      exact le_max_right _ _
  have hXc : ∀ (l : ℝ≥0) ω, Continuous fun x => X l x ω := fun l ω =>
    (hI.scale.continuous ω).comp (Continuous.prodMk_right l)
  have hXm : ∀ l : ℝ≥0, Measurable (Function.uncurry fun (ω : Ω) x => X l x ω) := by
    intro l
    have h : Measurable (Function.uncurry fun (x : E4) (ω : Ω) => X l x ω) :=
      measurable_uncurry_of_continuous_of_measurable
        (u := fun (x : E4) (ω : Ω) => X l x ω) (fun ω => hXc l ω)
        (fun x => hI.scale.measurable l x)
    exact h.comp measurable_swap
  have hgm : ∀ k, Measurable (Function.uncurry (Q9_inc X k)) := fun k =>
    (hXm _).sub (hXm _)
  have hgc : ∀ k ω, Continuous (Q9_inc X k ω) := fun k ω => (hXc _ ω).sub (hXc _ ω)
  -- the approximations in the dual
  set Y : ℕ → Ω → domainSobolevZero hs.le U →L[ℝ] ℝ := fun k ω =>
    Q9_pair hs.le U ((Q9_mem hDb hDm (hXc (k : ℝ≥0) ω)).toLp _) with hY
  obtain ⟨φd, hφd⟩ := exists_dense_domain_tests hs.le U
  have hYm : ∀ k, Measurable (Y k) := by
    intro k
    refine measurable_strongDual_of_dense_evaluations
      (fun n => domainTestMapZero hs.le U (φd n)) hφd (Y k) fun n => ?_
    have e : (fun ω => Y k ω (domainTestMapZero hs.le U (φd n)))
        = fun ω => ∫ x, X (k : ℝ≥0) x ω * (φd n).1 x := by
      funext ω
      exact Q9_pair_test hs.le _ _
    rw [e]
    have h : StronglyMeasurable (fun q : Ω × E4 => X (k : ℝ≥0) q.2 q.1 * (φd n).1 q.2) :=
      ((hXm _).mul ((φd n).2.1.continuous.measurable.comp measurable_snd)).stronglyMeasurable
    exact (h.integral_prod_right' (ν := (volume : Measure E4))).measurable
  -- the increments
  have hdiff : ∀ k ω, Y (k + 1) ω - Y k ω
      = Q9_pair hs.le U ((Q9_mem hDb hDm (hgc k ω)).toLp _) := by
    intro k ω
    have h1 : (Q9_mem hDb hDm (hgc k ω)).toLp _
        = (Q9_mem hDb hDm (hXc ((k + 1 : ℕ) : ℝ≥0) ω)).toLp _
          - (Q9_mem hDb hDm (hXc (k : ℝ≥0) ω)).toLp _ := by
      rw [← MemLp.toLp_sub]
      refine MemLp.toLp_congr _ _ (Eventually.of_forall fun x => ?_)
      simp [Q9_inc]
    simp only [hY]
    unfold Q9_pair
    rw [h1, map_sub, ContinuousLinearMap.sub_comp]
  set B : ℕ → Ω → ℝ≥0∞ := fun k ω =>
    ∫⁻ ξ, ENNReal.ofReal ((1 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ (-s)) * ‖𝓕 (Q9_G X U k ω) ξ‖ₑ ^ 2
    with hB
  have hbound : ∀ k ω, ‖Y (k + 1) ω - Y k ω‖ₑ ^ 2 ≤ B k ω := by
    intro k ω
    rw [hdiff]
    exact Q9_pair_norm hs.le hDm _ (Q9_G X U k ω) rfl (Q9_G_int hDb hDm k ω (hgc k ω)).1
      (Q9_G_int hDb hDm k ω (hgc k ω)).2
  have hweight : Measurable fun q : Ω × E4 =>
      ENNReal.ofReal ((1 + (2 * Real.pi * ‖q.2‖) ^ 2) ^ (-s)) := by
    refine ENNReal.measurable_ofReal.comp (Measurable.pow_const ?_ (-s))
    exact (((measurable_snd.norm).const_mul (2 * Real.pi)).pow_const 2).const_add 1
  have hBm2 : ∀ k, Measurable fun q : Ω × E4 =>
      ENNReal.ofReal ((1 + (2 * Real.pi * ‖q.2‖) ^ 2) ^ (-s))
        * ‖𝓕 (Q9_G X U k q.1) q.2‖ₑ ^ 2 := fun k =>
    hweight.mul ((Q9_F_meas hDm k (hgm k)).enorm.pow_const 2)
  have hBm : ∀ k, Measurable (B k) := fun k => (hBm2 k).lintegral_prod_right'
  -- the expectation
  set r : ℝ := min s 1 with hr
  have hr0 : 0 < r := lt_min hs one_pos
  set v1 : ℝ≥0∞ := volume (Metric.ball (0 : E4) 1) with hv1
  have hv1fin : v1 ≠ ∞ := measure_ball_lt_top.ne
  set c0 : ℝ≥0∞ := 2 * (ENNReal.ofReal Cb * (ENNReal.ofReal (R ^ 4) * v1) * volume U) with hc0
  set K : ℝ≥0∞ := c0 * v1 + volume U with hK
  have hc0fin : c0 ≠ ∞ := by
    refine ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
      ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv1fin)) hDfin)
  have hKfin : K ≠ ∞ := ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hc0fin hv1fin, hDfin⟩
  have hEB : ∀ k : ℕ, ∫⁻ ω, B k ω ∂P ≤ K * ENNReal.ofReal (Real.exp (-(4 * r / 3) * k)) := by
    intro k
    set Gb : E4 → ℝ≥0∞ := fun ξ => ∫⁻ ω, ‖𝓕 (Q9_G X U k ω) ξ‖ₑ ^ 2 ∂P with hGb
    have hFm : Measurable fun q : Ω × E4 => ‖𝓕 (Q9_G X U k q.1) q.2‖ₑ ^ 2 :=
      (Q9_F_meas hDm k (hgm k)).enorm.pow_const 2
    have hGbm : Measurable Gb := hFm.lintegral_prod_left'
    have e1 : ∫⁻ ω, B k ω ∂P
        = ∫⁻ ξ, ENNReal.ofReal ((1 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ (-s)) * Gb ξ := by
      simp only [hB]
      rw [lintegral_lintegral_swap (hBm2 k).aemeasurable]
      refine lintegral_congr fun ξ => ?_
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    have hpt : ∀ ξ, Gb ξ ≤ c0 * ENNReal.ofReal (Real.exp (-(4 * k))) := by
      intro ξ
      refine (Q9_fourier_moment hI.scale hk hk0 hR hsupp hCb hDb hDm k (hgm k) (hgc k)
        ξ).trans (le_of_eq ?_)
      have hρ : 0 ≤ R * Real.exp (-k) := mul_nonneg hR (Real.exp_pos _).le
      have hpow : (R * Real.exp (-k)) ^ 4 = R ^ 4 * Real.exp (-(4 * k)) := by
        rw [mul_pow, ← Real.exp_nat_mul]
        congr 2
        push_cast
        ring
      rw [Measure.addHaar_closedBall volume (0 : E4) hρ, finrank_euclideanSpace_fin, hpow,
        ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ R ^ 4), hc0, ← hv1]
      ring
    have htot : ∫⁻ ξ, Gb ξ ≤ volume U := by
      simp only [hGb]
      rw [← lintegral_lintegral_swap hFm.aemeasurable]
      refine le_of_eq ((lintegral_congr fun ω => ?_).trans
        (Q9_l2_moment hI.scale hk hk0 hDm k (hgm k)))
      exact lintegral_fourier_sq (Q9_G_int hDb hDm k ω (hgc k ω)).1
        (Q9_G_int hDb hDm k ω (hgc k ω)).2
    set ρ : ℝ := Real.exp (2 * k / 3) with hρdef
    have hρ : 0 < ρ := Real.exp_pos _
    rw [e1]
    refine (lintegral_freq_split hGbm hpt htot hs hρ).trans ?_
    have hk0' : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h1 : Real.exp (-(4 * k)) * ρ ^ 4 ≤ Real.exp (-(4 * r / 3) * k) := by
      rw [hρdef, ← Real.exp_nat_mul, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have : r * k ≤ 1 * k := mul_le_mul_of_nonneg_right (min_le_right _ _) hk0'
      push_cast
      nlinarith
    have h3 : (ρ ^ 2) ^ (-s) ≤ Real.exp (-(4 * r / 3) * k) := by
      rw [hρdef, ← Real.exp_nat_mul, ← Real.exp_mul]
      refine Real.exp_le_exp.2 ?_
      have : r * k ≤ s * k := mul_le_mul_of_nonneg_right (min_le_left _ _) hk0'
      push_cast
      nlinarith
    rw [hK, add_mul]
    refine add_le_add ?_ ?_
    · calc c0 * ENNReal.ofReal (Real.exp (-(4 * k))) * (ENNReal.ofReal (ρ ^ 4) * v1)
          = c0 * v1 * ENNReal.ofReal (Real.exp (-(4 * k)) * ρ ^ 4) := by
            rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
            ring
        _ ≤ c0 * v1 * ENNReal.ofReal (Real.exp (-(4 * r / 3) * k)) :=
            mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal h1)
    · rw [mul_comm]
      exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal h3)
  -- almost sure convergence
  set S : Ω → ℝ≥0∞ := fun ω =>
    ∑' k : ℕ, ENNReal.ofReal (Real.exp (2 * r / 3 * k)) * B k ω with hS
  have hSm : Measurable S := Measurable.tsum fun k => (hBm k).const_mul _
  have hSint : ∫⁻ ω, S ω ∂P ≠ ∞ := by
    set q : ℝ := Real.exp (-(2 * r / 3)) with hq
    have hq1 : q < 1 := Real.exp_lt_one_iff.2 (by linarith)
    have hle : ∫⁻ ω, S ω ∂P ≤ ∑' k : ℕ, K * ENNReal.ofReal (q ^ k) := by
      rw [hS, lintegral_tsum fun k => ((hBm k).const_mul _).aemeasurable]
      refine ENNReal.tsum_le_tsum fun k => ?_
      rw [lintegral_const_mul _ (hBm k)]
      refine (mul_le_mul' le_rfl (hEB k)).trans (le_of_eq ?_)
      rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, hq,
        ← Real.exp_nat_mul]
      congr 3
      ring
    refine ne_top_of_le_ne_top ?_ hle
    rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun k => pow_nonneg
      (Real.exp_pos _).le k) (summable_geometric_of_lt_one (Real.exp_pos _).le hq1)]
    exact ENNReal.mul_ne_top hKfin ENNReal.ofReal_ne_top
  have hconv : ∀ ω, S ω < ∞ → ∃ L, Tendsto (fun k => Y k ω) atTop (𝓝 L) := by
    intro ω hω
    have hr1 : Real.exp (-(r / 3)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    refine Q9_exists_lim (fun k => Y k ω) (C := Real.sqrt (S ω).toReal) hr1 fun k => ?_
    have h1 : ENNReal.ofReal (Real.exp (2 * r / 3 * k)) * ‖Y (k + 1) ω - Y k ω‖ₑ ^ 2 ≤ S ω :=
      (mul_le_mul' le_rfl (hbound k ω)).trans (ENNReal.le_tsum
        (f := fun j : ℕ => ENNReal.ofReal (Real.exp (2 * r / 3 * j)) * B j ω) k)
    have h3 := ENNReal.toReal_mono hω.ne h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_pow,
      toReal_enorm] at h3
    have h4 : (Real.exp (r / 3 * k) * ‖Y (k + 1) ω - Y k ω‖) ^ 2 ≤ (S ω).toReal := by
      refine le_of_eq_of_le ?_ h3
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 2
      push_cast
      ring
    have h5 := Real.le_sqrt_of_sq_le h4
    rw [← Real.exp_nat_mul]
    have h6 : Real.exp (k * -(r / 3)) = (Real.exp (r / 3 * k))⁻¹ := by
      rw [← Real.exp_neg]
      congr 1
      ring
    rw [h6, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact h5
  set E : Set Ω := {ω | S ω < ∞} with hE
  have hEm : MeasurableSet E := measurableSet_lt hSm measurable_const
  set Yl : Ω → domainSobolevZero hs.le U →L[ℝ] ℝ := fun ω =>
    if ω ∈ E then limUnder atTop (fun k => Y k ω) else 0 with hYldef
  have hYl : ∀ᵐ ω ∂P, Tendsto (fun k => Y k ω) atTop (𝓝 (Yl ω)) := by
    filter_upwards [ae_lt_top hSm hSint] with ω hω
    have h := tendsto_nhds_limUnder (hconv ω hω)
    simp only [hYldef, ite_eq_left (show ω ∈ E from hω)]
    exact h
  have hYlm : ∀ v, Measurable fun ω => Yl ω v := by
    intro v
    have hk : ∀ k, Measurable fun ω => if ω ∈ E then Y k ω v else 0 := fun k =>
      Measurable.ite hEm ((ContinuousLinearMap.apply ℝ ℝ v).continuous.measurable.comp (hYm k))
        measurable_const
    refine measurable_of_tendsto_metrizable hk (tendsto_pi_nhds.2 fun ω => ?_)
    by_cases hω : ω ∈ E
    · simp only [hYldef, ite_eq_left hω]
      exact ((ContinuousLinearMap.apply ℝ ℝ v).continuous.tendsto _).comp
        (tendsto_nhds_limUnder (hconv ω hω))
    · simp only [hYldef, ite_eq_right hω, zero_apply]
      exact tendsto_const_nhds
  -- the pinned field and the mean
  have hFm : Measurable (Function.uncurry fun (ω : Ω) x => F x ω) := by
    have h : Measurable (Function.uncurry fun (x : E4) (ω : Ω) => F x ω) :=
      measurable_uncurry_of_continuous_of_measurable
        (u := fun (x : E4) (ω : Ω) => F x ω) (fun ω => hI.pinned.continuous ω)
        (fun x => hI.pinned.measurable x)
    exact h.comp measurable_swap
  set YF : Ω → domainSobolevZero hs.le U →L[ℝ] ℝ := fun ω =>
    Q9_pair hs.le U ((Q9_mem hDb hDm (hI.pinned.continuous ω)).toLp _) with hYF
  have h1U : MemLp (fun _ : E4 => (1 : ℝ)) 2 ((volume : Measure E4).restrict U) :=
    Q9_mem hDb hDm continuous_const
  set Λ : domainSobolevZero hs.le U →L[ℝ] ℝ := Q9_pair hs.le U (h1U.toLp _) with hΛ
  have hΛt : ∀ φ : testFnSubmodule U, Λ (domainTestMapZero hs.le U φ) = ∫ y in U, φ.1 y := by
    intro φ
    rw [hΛ, Q9_pair_test]
    simp only [one_mul]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      image_eq_zero_of_notMem_tsupport fun h => hx (φ.2.2.2 h)).symm
  set T : domainSobolevZero hs.le U →L[ℝ] domainSobolevZero hs.le U :=
    ContinuousLinearMap.id ℝ _ - Λ.smulRight (domainTestMapZero hs.le U w) with hT
  set Γ : Ω → domainSobolevZero hs.le U →L[ℝ] ℝ := fun ω =>
    (-(ν / nuStar)) • ((Yl ω + YF ω).comp T) with hΓ
  set ψ : testFnSubmodule U → testFnSubmodule U := fun φ => φ - (∫ y in U, φ.1 y) • w with hψ
  have hTt : ∀ φ : testFnSubmodule U,
      T (domainTestMapZero hs.le U φ) = domainTestMapZero hs.le U (ψ φ) := by
    intro φ
    simp only [hT, hψ, map_sub, map_smul, sub_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, hΛt]
  have hΓt : ∀ (φ : testFnSubmodule U) ω, Γ ω (domainTestMapZero hs.le U φ)
      = -(ν / nuStar) * (Yl ω (domainTestMapZero hs.le U (ψ φ))
          + ∫ x, F x ω * (ψ φ).1 x) := by
    intro φ ω
    simp only [hΓ, smul_apply, ContinuousLinearMap.comp_apply,
      add_apply, hTt, smul_eq_mul]
    congr 2
    exact Q9_pair_test hs.le _ _
  refine ⟨Γ, ?_, fun φ => ?_⟩
  · obtain ⟨ψd, hψd⟩ := exists_dense_domain_tests hs.le U
    refine measurable_strongDual_of_dense_evaluations
      (fun n => domainTestMapZero hs.le U (ψd n)) hψd Γ fun n => ?_
    simp only [hΓt]
    refine Measurable.const_mul (Measurable.add ?_ ?_) _
    · exact hYlm _
    · have h : StronglyMeasurable (fun q : Ω × E4 => F q.2 q.1 * (ψ (ψd n)).1 q.2) :=
        (hFm.mul ((ψ (ψd n)).2.1.continuous.measurable.comp measurable_snd)).stronglyMeasurable
      exact (h.integral_prod_right' (ν := (volume : Measure E4))).measurable
  -- the value on a test
  have htest : IsTestFn Set.univ (ψ φ).1 :=
    ⟨(ψ φ).2.1, (ψ φ).2.2.1, Set.subset_univ _⟩
  obtain ⟨_, hlim⟩ := hXlim (ψ φ).1 htest
  have hlimk : Tendsto (fun k : ℕ => eLpNorm
      (fun ω => (∫ x, X (k : ℝ≥0) x ω * (ψ φ).1 x) - Xlim (ψ φ).1 ω) 2 P) atTop (𝓝 0) :=
    hlim.comp tendsto_natCast_atTop_atTop
  have hmeas := tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hlimk
  obtain ⟨ns, hns, hae⟩ := hmeas.exists_seq_tendsto_ae
  have hval : ∀ᵐ ω ∂P, Yl ω (domainTestMapZero hs.le U (ψ φ)) = Xlim (ψ φ).1 ω := by
    filter_upwards [hae, hYl] with ω h1 h3
    have h4 : Tendsto (fun k => Y k ω (domainTestMapZero hs.le U (ψ φ))) atTop
        (𝓝 (Yl ω (domainTestMapZero hs.le U (ψ φ)))) :=
      ((ContinuousLinearMap.apply ℝ ℝ
        (domainTestMapZero hs.le U (ψ φ))).continuous.tendsto _).comp h3
    have h5 : (fun k => Y k ω (domainTestMapZero hs.le U (ψ φ)))
        = fun k : ℕ => ∫ x, X (k : ℝ≥0) x ω * (ψ φ).1 x := by
      funext k
      exact Q9_pair_test hs.le _ _
    rw [h5] at h4
    exact tendsto_nhds_unique (h4.comp hns.tendsto_atTop) h1
  filter_upwards [hval] with ω hω
  rw [hΓt, hω]
  unfold omegaRep membraneField
  have e : (ψ φ).1 = fun x => φ.1 x - w.1 x * ∫ y in U, φ.1 y := by
    funext x
    simp [hψ, mul_comm]
  rw [e]

end D4

#print axioms D4.Q9_field_holds
