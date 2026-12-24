/-
The radial profile solves the singular equation. All functions met are bounded by a constant times
`‖x‖ ^ (1 - d)` on the ball of radius `rad`. The profile is replaced by its value at
`√(‖x‖² + ε²)`, which is continuously differentiable, integrated by parts twice in each direction,
and `ε` is sent to zero. A last integration by parts is made on each ray.
-/
import ArwPoint.PiecesB

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks
open scoped Topology NNReal ENNReal Classical

namespace ArwPoint

variable {d : ℕ}

/-! ### The one dimensional profile -/

private noncomputable def gfun (d : ℕ) (R t : ℝ) : ℝ := t ^ ((1 : ℤ) - d) - t * (R ^ d)⁻¹

private noncomputable def kfun (d : ℕ) (R t : ℝ) : ℝ := gfun d R (min t R)

private noncomputable def Kfun (d : ℕ) (R a : ℝ) : ℝ := ∫ t in a..R, kfun d R t

private lemma zpow_one_sub_mul {t : ℝ} (ht : t ≠ 0) : t ^ ((1 : ℤ) - d) * t ^ d = t := by
  rw [← zpow_natCast t d, ← zpow_add₀ ht, sub_add_cancel, zpow_one]

private lemma gfun_end {R : ℝ} (hR : 0 < R) : gfun d R R = 0 := by
  have h : R ^ ((1 : ℤ) - d) = R * (R ^ d)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ (pow_pos hR d).ne']
    exact zpow_one_sub_mul hR.ne'
  simp [gfun, h]

private lemma kfun_of_le {R t : ℝ} (ht : t ≤ R) : kfun d R t = gfun d R t := by
  rw [kfun, min_eq_left ht]

private lemma kfun_of_ge {R t : ℝ} (hR : 0 < R) (ht : R ≤ t) : kfun d R t = 0 := by
  rw [kfun, min_eq_right ht, gfun_end hR]

private lemma kfun_eq {R t : ℝ} (ht : 0 < t) (htR : t ≤ R) :
    kfun d R t = t ^ ((1 : ℤ) - d) * (1 - t ^ d * (R ^ d)⁻¹) := by
  rw [kfun_of_le htR, gfun, mul_sub, mul_one, ← mul_assoc, zpow_one_sub_mul ht.ne']

private lemma kfun_pos (hd : 1 ≤ d) {R t : ℝ} (ht : 0 < t) (htR : t < R) : 0 < kfun d R t := by
  have hR : 0 < R := ht.trans htR
  rw [kfun_eq ht htR.le]
  refine mul_pos (zpow_pos ht _) (sub_pos.2 ?_)
  rw [← div_eq_mul_inv, div_lt_one (pow_pos hR d)]
  exact pow_lt_pow_left₀ htR ht.le (by omega)

private lemma kfun_nonneg (hd : 1 ≤ d) {R t : ℝ} (hR : 0 < R) (ht : 0 < t) : 0 ≤ kfun d R t := by
  rcases lt_or_ge t R with h | h
  · exact (kfun_pos hd ht h).le
  · rw [kfun_of_ge hR h]

private lemma kfun_le {R t : ℝ} (hR : 0 < R) (ht : 0 < t) : kfun d R t ≤ t ^ ((1 : ℤ) - d) := by
  rcases le_or_gt t R with h | h
  · rw [kfun_of_le h, gfun]
    have : 0 ≤ t * (R ^ d)⁻¹ := mul_nonneg ht.le (inv_nonneg.2 (pow_nonneg hR.le _))
    linarith
  · rw [kfun_of_ge hR h.le]
    exact (zpow_pos ht _).le

private lemma kfun_continuousOn {R : ℝ} (hR : 0 < R) : ContinuousOn (kfun d R) (Set.Ioi 0) := by
  intro t ht
  have h0 : min t R ≠ 0 := (lt_min ht hR).ne'
  have hg : ContinuousAt (gfun d R) (min t R) :=
    (continuousAt_zpow₀ _ _ (Or.inl h0)).sub (continuousAt_id.mul continuousAt_const)
  exact (hg.comp (f := fun s => min s R)
    (continuous_id.min continuous_const).continuousAt).continuousWithinAt

private lemma kfun_intervalIntegrable {R a b : ℝ} (hR : 0 < R) (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (kfun d R) volume a b :=
  ((kfun_continuousOn hR).mono fun _ ht => lt_of_lt_of_le (lt_min ha hb) ht.1).intervalIntegrable

private lemma Kfun_hasDerivAt {R a : ℝ} (hR : 0 < R) (ha : 0 < a) :
    HasDerivAt (Kfun d R) (-kfun d R a) a :=
  intervalIntegral.integral_hasDerivAt_left (kfun_intervalIntegrable hR ha hR)
    ((kfun_continuousOn hR).stronglyMeasurableAtFilter isOpen_Ioi a ha)
    ((kfun_continuousOn hR).continuousAt (Ioi_mem_nhds ha))

private lemma Kfun_of_ge {R a : ℝ} (hR : 0 < R) (ha : R ≤ a) : Kfun d R a = 0 := by
  rw [Kfun, intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => ?_]
  · simp
  · rw [Set.uIcc_of_ge ha] at ht
    exact kfun_of_ge hR ht.1

private lemma Kfun_pos (hd : 1 ≤ d) {R a : ℝ} (ha : 0 < a) (haR : a < R) : 0 < Kfun d R a := by
  have hR : 0 < R := ha.trans haR
  exact intervalIntegral.intervalIntegral_pos_of_pos_on (kfun_intervalIntegrable hR ha hR)
    (fun t ht => kfun_pos hd (ha.trans ht.1) ht.2) haR

private lemma Kfun_nonneg (hd : 1 ≤ d) {R a : ℝ} (hR : 0 < R) (ha : 0 < a) : 0 ≤ Kfun d R a := by
  rcases lt_or_ge a R with h | h
  · exact (Kfun_pos hd ha h).le
  · rw [Kfun_of_ge hR h]

private lemma Kfun_le (hd : 1 ≤ d) {R a : ℝ} (hR : 0 < R) (ha : 0 < a) :
    Kfun d R a ≤ R * a ^ ((1 : ℤ) - d) := by
  rcases lt_or_ge a R with h | h
  · have h1 : Kfun d R a ≤ ∫ _ in a..R, a ^ ((1 : ℤ) - d) := by
      refine intervalIntegral.integral_mono_on h.le (kfun_intervalIntegrable hR ha hR)
        intervalIntegrable_const fun t ht => ?_
      refine (kfun_le hR (ha.trans_le ht.1)).trans ?_
      rw [show (1 : ℤ) - d = -((d - 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_neg, zpow_natCast,
        zpow_natCast]
      exact inv_anti₀ (pow_pos ha _) (pow_le_pow_left₀ ha.le ht.1 _)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (zpow_pos ha _).le)
  · rw [Kfun_of_ge hR h]
    exact mul_nonneg hR.le (zpow_pos ha _).le

/-! ### The integrable bound -/

/-- `‖x‖ ^ (1 - d)` is integrable on balls. -/
lemma integrable_ball_zpow_norm [NeZero d] (R : ℝ) :
    Integrable ((Metric.ball (0 : E d) R).indicator fun x => ‖x‖ ^ ((1 : ℤ) - d)) volume := by
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  rw [integrable_indicator_iff measurableSet_ball,
    integrableOn_fun_norm_addHaar volume (f := fun r : ℝ => r ^ ((1 : ℤ) - d)),
    finrank_euclideanSpace_fin]
  refine (integrableOn_const (C := (1 : ℝ)) measure_Ioo_lt_top.ne).congr_fun (fun y hy => ?_)
    measurableSet_Ioo
  have hy0 : y ≠ 0 := hy.1.ne'
  rw [smul_eq_mul, ← zpow_natCast y (d - 1), ← zpow_add₀ hy0,
    show ((d - 1 : ℕ) : ℤ) + (1 - d) = 0 by omega, zpow_zero]

/-! ### Polar coordinates -/

/-- Integration in polar coordinates. -/
lemma integral_eq_toSphere_integral [NeZero d] {h : E d → ℝ} (hh : Integrable h volume) :
    ∫ x, h x = ∫ θ : Metric.sphere (0 : E d) 1,
      (∫ r in Set.Ioi (0 : ℝ), r ^ (d - 1) * h (r • (θ : E d)))
        ∂(volume : Measure (E d)).toSphere := by
  have hmp := (volume : Measure (E d)).measurePreserving_homeomorphUnitSphereProd
  have he := (homeomorphUnitSphereProd (E d)).measurableEmbedding
  set H : Metric.sphere (0 : E d) 1 × Set.Ioi (0 : ℝ) → ℝ :=
    fun p => h ((p.2 : ℝ) • (p.1 : E d)) with hH
  have hcomp : H ∘ homeomorphUnitSphereProd (E d)
      = fun x : ({0}ᶜ : Set (E d)) => h x.1 := by
    funext x
    exact congrArg h
      (congrArg Subtype.val ((homeomorphUnitSphereProd (E d)).symm_apply_apply x))
  have hsub : ∫ x, h x
      = ∫ x : ({0}ᶜ : Set (E d)), h x.1 ∂((volume : Measure (E d)).comap Subtype.val) := by
    rw [integral_subtype_comap (measurableSet_singleton _).compl h, restrict_compl_singleton]
  have hInt : Integrable H ((volume : Measure (E d)).toSphere.prod
      (Measure.volumeIoiPow (Module.finrank ℝ (E d) - 1))) := by
    rw [← hmp.integrable_comp_emb he, hcomp]
    have := (integrableOn_iff_comap_subtypeVal (μ := volume) (f := h)
      (measurableSet_singleton (0 : E d)).compl).1 hh.integrableOn
    exact this
  have h1 : ∫ x : ({0}ᶜ : Set (E d)), h x.1 ∂((volume : Measure (E d)).comap Subtype.val)
      = ∫ p, H p ∂((volume : Measure (E d)).toSphere.prod
          (Measure.volumeIoiPow (Module.finrank ℝ (E d) - 1))) := by
    rw [← hmp.integral_comp he H]
    exact integral_congr_ae (Eventually.of_forall fun x => (congrFun hcomp x).symm)
  rw [hsub, h1, integral_prod _ hInt]
  refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
  simp only [finrank_euclideanSpace_fin, Measure.volumeIoiPow, ENNReal.ofReal, hH]
  rw [integral_withDensity_eq_integral_smul (measurable_subtype_coe.pow_const _).real_toNNReal,
    ← integral_subtype_comap measurableSet_Ioi fun r : ℝ => r ^ (d - 1) * h (r • (θ : E d))]
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  have hr : 0 ≤ (r : ℝ) ^ (d - 1) := pow_nonneg r.2.out.le _
  change ((Real.toNNReal ((r : ℝ) ^ (d - 1)) : ℝ≥0) : ℝ) * h ((r : ℝ) • (θ : E d)) = _
  rw [Real.coe_toNNReal _ hr]

/-! ### One ray -/

private lemma ray_integral (hd : 1 ≤ d) {R : ℝ} (hR : 0 < R) {ψ ψ' : ℝ → ℝ}
    (hψ : ∀ t, HasDerivAt ψ (ψ' t) t) (hψ' : Continuous ψ') :
    ∫ r in Set.Ioi (0 : ℝ), r ^ (d - 1) * (kfun d R r * ψ' r)
      = -ψ 0 + d * (R ^ d)⁻¹ * ∫ r in (0 : ℝ)..R, r ^ (d - 1) * ψ r := by
  have hψc : Continuous ψ := continuous_iff_continuousAt.2 fun t => (hψ t).continuousAt
  have h1 : ∫ r in Set.Ioi (0 : ℝ), r ^ (d - 1) * (kfun d R r * ψ' r)
      = ∫ r in Set.Ioc (0 : ℝ) R, (1 - r ^ d * (R ^ d)⁻¹) * ψ' r := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (show Set.Ioc (0 : ℝ) R ⊆ Set.Ioi 0 from fun _ hr => hr.1) fun r hr => ?_]
    · refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
      have h0 : r ≠ 0 := hr.1.ne'
      have hz : r ^ ((1 : ℤ) - d) * r ^ (d - 1) = 1 := by
        rw [← zpow_natCast r (d - 1), ← zpow_add₀ h0,
          show (1 : ℤ) - d + ((d - 1 : ℕ) : ℤ) = 0 by omega, zpow_zero]
      simp only [kfun_eq hr.1 hr.2]
      linear_combination (1 - r ^ d * (R ^ d)⁻¹) * ψ' r * hz
    · have : R ≤ r := le_of_lt (not_le.1 fun h => hr.2 ⟨hr.1, h⟩)
      rw [kfun_of_ge hR this, zero_mul, mul_zero]
  have hu : ∀ t : ℝ, HasDerivAt (fun r => 1 - r ^ d * (R ^ d)⁻¹)
      (-(d * t ^ (d - 1) * (R ^ d)⁻¹)) t := fun t =>
    ((hasDerivAt_pow d t).mul_const _).const_sub 1
  have h2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := R)
    (fun t _ => hu t) (fun t _ => hψ t)
    (Continuous.intervalIntegrable (by fun_prop) _ _) (hψ'.intervalIntegrable _ _)
  have h3 : ∫ r in (0 : ℝ)..R, -(d * r ^ (d - 1) * (R ^ d)⁻¹) * ψ r
      = -(d * (R ^ d)⁻¹ * ∫ r in (0 : ℝ)..R, r ^ (d - 1) * ψ r) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun r _ => by ring
  have hR1 : R ^ d * (R ^ d)⁻¹ = 1 := mul_inv_cancel₀ (pow_pos hR d).ne'
  rw [h1, ← intervalIntegral.integral_of_le hR.le, h2, h3, hR1,
    zero_pow (by omega : d ≠ 0)]
  ring

/-! ### The profile -/

private lemma laplacian_eq_sum {φ : E d → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (x : E d) :
    Laplacian.laplacian φ x = ∑ i, fderiv ℝ
      (fun y => fderiv ℝ φ y (EuclideanSpace.basisFun (Fin d) ℝ i)) x
      (EuclideanSpace.basisFun (Fin d) ℝ i) := by
  have h2 : ContDiff ℝ 1 (fderiv ℝ φ) :=
    hφ.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis φ
    (EuclideanSpace.basisFun (Fin d) ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply,
    fderiv_clm_apply (h2.differentiable one_ne_zero x) (differentiableAt_const _)]
  simp

theorem ProfileSolves_holds : ProfileSolves := by
  intro d _ hd2 ρ hρ
  have hd : 1 ≤ d := by omega
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  set ω : ℝ := ballVol d with hω
  set R : ℝ := critRad d ρ with hRdef
  have hω0 : 0 < ω :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : E d) one_pos).ne'
      measure_ball_lt_top.ne
  have hR : 0 < R := Real.rpow_pos_of_pos (mul_pos hω0 hρ) _
  have hRd : (R ^ d)⁻¹ = ω * ρ := by
    have h : R ^ d = (ω * ρ)⁻¹ := by
      rw [hRdef, critRad, ← hω, Real.rpow_neg (mul_pos hω0 hρ).le, inv_pow,
        Real.rpow_inv_natCast_pow (mul_pos hω0 hρ).le (by omega)]
    rw [h, inv_inv]
  have hprof : ∀ x : E d, x ≠ 0 → profile d ρ x = 2 / ω * Kfun d R ‖x‖ := by
    intro x hx
    have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
    rw [profile, ← hRdef, ← hω]
    split_ifs with h
    · congr 1
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le h.le] at ht
      exact (kfun_of_le ht.2).symm
    · rw [Kfun_of_ge hR (not_lt.1 h), mul_zero]
  have h2ω : 0 < 2 / ω := div_pos two_pos hω0
  have hzero : ∀ x : E d, x ≠ 0 → R ≤ ‖x‖ → profile d ρ x = 0 := fun x hx h => by
    rw [hprof x hx, Kfun_of_ge hR h, mul_zero]
  have hpos : ∀ x : E d, x ≠ 0 → ‖x‖ < R → 0 < profile d ρ x := fun x hx h => by
    rw [hprof x hx]
    exact mul_pos h2ω (Kfun_pos hd (norm_pos_iff.2 hx) h)
  have hnonneg : ∀ x : E d, x ≠ 0 → 0 ≤ profile d ρ x := fun x hx => by
    rw [hprof x hx]
    exact mul_nonneg h2ω.le (Kfun_nonneg hd hR (norm_pos_iff.2 hx))
  have hcont : ContinuousOn (profile d ρ) {0}ᶜ := by
    refine ContinuousOn.congr (f := fun x : E d => 2 / ω * Kfun d R ‖x‖) (fun x hx => ?_)
      fun x hx => hprof x hx
    have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
    exact (continuousAt_const.mul ((Kfun_hasDerivAt hR hx0).continuousAt.comp
      (f := fun y : E d => ‖y‖) continuous_norm.continuousAt)).continuousWithinAt
  set B : E d → ℝ := (Metric.ball (0 : E d) R).indicator fun x => ‖x‖ ^ ((1 : ℤ) - d) with hB
  have hBint : Integrable B volume := integrable_ball_zpow_norm R
  have hae : ∀ᵐ x : E d, x ≠ 0 := Measure.ae_ne volume 0
  have hFmeas : AEStronglyMeasurable (profile d ρ) volume := by
    have := hcont.aestronglyMeasurable (μ := volume) (measurableSet_singleton _).compl
    rwa [restrict_compl_singleton] at this
  have hKB : ∀ (x : E d) (a : ℝ), x ≠ 0 → ‖x‖ ≤ a → |2 / ω * Kfun d R a| ≤ 2 / ω * R * B x := by
    intro x a hx hxa
    have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
    have ha : 0 < a := hx0.trans_le hxa
    rw [abs_of_nonneg (mul_nonneg h2ω.le (Kfun_nonneg hd hR ha)), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ h2ω.le
    rcases lt_or_ge ‖x‖ R with h | h
    · rw [hB, Set.indicator_of_mem (mem_ball_zero_iff.2 h)]
      refine (Kfun_le hd hR ha).trans (mul_le_mul_of_nonneg_left ?_ hR.le)
      rw [show (1 : ℤ) - d = -((d - 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_neg, zpow_natCast,
        zpow_natCast]
      exact inv_anti₀ (pow_pos hx0 _) (pow_le_pow_left₀ hx0.le hxa _)
    · rw [Kfun_of_ge hR (h.trans hxa), hB,
        Set.indicator_of_notMem (by simpa using h), mul_zero]
  have hFint : Integrable (profile d ρ) volume := by
    refine (hBint.const_mul (2 / ω * R)).mono' hFmeas ?_
    filter_upwards [hae] with x hx
    rw [Real.norm_eq_abs, hprof x hx]
    exact hKB x _ hx le_rfl
  refine ⟨hFint.locallyIntegrable, hcont, hzero, hpos, hnonneg, fun φ hφ hφc => ?_⟩
  set b := EuclideanSpace.basisFun (Fin d) ℝ with hbdef
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
  have hDφ : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)
  have hφi : ∀ i, ContDiff ℝ 1 fun y => fderiv ℝ φ y (b i) := fun i =>
    hDφ.clm_apply contDiff_const
  have hφic : ∀ i, HasCompactSupport fun y => fderiv ℝ φ y (b i) := fun i =>
    hφc.fderiv_apply ℝ (b i)
  have hΔ : Continuous (Laplacian.laplacian φ) := by
    rw [funext (laplacian_eq_sum hφ)]
    exact continuous_finsetSum _ fun i _ =>
      ((hφi i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hΔc : HasCompactSupport (Laplacian.laplacian φ) := by
    refine HasCompactSupport.intro hφc fun x hx => ?_
    have h : φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.1 hx
    rw [(InnerProductSpace.laplacian_congr_nhds h).eq_of_nhds]
    simp
  obtain ⟨CΔ, hCΔ⟩ := hΔc.exists_bound_of_continuous hΔ
  obtain ⟨C1, hC1⟩ := (hφc.fderiv ℝ).exists_bound_of_continuous
    (hφ1.continuous_fderiv one_ne_zero)
  set m : ℝ → ℝ := fun a => kfun d R a / a with hm
  have hm0 : ∀ a, 0 < a → 0 ≤ m a := fun a ha => div_nonneg (kfun_nonneg hd hR ha) ha.le
  have hmB : ∀ (x : E d) (a : ℝ), x ≠ 0 → ‖x‖ ≤ a → |m a * fderiv ℝ φ x x| ≤ C1 * B x := by
    intro x a hx hxa
    have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
    have ha : 0 < a := hx0.trans_le hxa
    have hC10 : 0 ≤ C1 := (norm_nonneg _).trans (hC1 0)
    rcases lt_or_ge ‖x‖ R with h | h
    · rw [hB, Set.indicator_of_mem (mem_ball_zero_iff.2 h), abs_mul, abs_of_nonneg (hm0 a ha)]
      have h1 : |fderiv ℝ φ x x| ≤ C1 * ‖x‖ := by
        rw [← Real.norm_eq_abs]
        exact (fderiv ℝ φ x).le_of_opNorm_le (hC1 x) x
      have h2 : m a ≤ (‖x‖ ^ d)⁻¹ := by
        have h3 : m a ≤ (a ^ d)⁻¹ := by
          rw [hm]
          rw [div_le_iff₀ ha]
          refine (kfun_le hR ha).trans_eq ?_
          rw [eq_inv_mul_iff_mul_eq₀ (pow_pos ha d).ne', mul_comm]
          exact zpow_one_sub_mul ha.ne'
        exact h3.trans (inv_anti₀ (pow_pos hx0 _) (pow_le_pow_left₀ hx0.le hxa _))
      have h4 : (‖x‖ ^ d)⁻¹ * ‖x‖ = ‖x‖ ^ ((1 : ℤ) - d) := by
        rw [inv_mul_eq_iff_eq_mul₀ (pow_pos hx0 d).ne', mul_comm]
        exact (zpow_one_sub_mul hx0.ne').symm
      calc m a * |fderiv ℝ φ x x| ≤ (‖x‖ ^ d)⁻¹ * (C1 * ‖x‖) :=
            mul_le_mul h2 h1 (abs_nonneg _) (inv_nonneg.2 (pow_nonneg hx0.le _))
        _ = C1 * ‖x‖ ^ ((1 : ℤ) - d) := by rw [← h4]; ring
    · have : m a = 0 := by
        simp only [hm, kfun_of_ge hR (h.trans hxa), zero_div]
      rw [this, zero_mul, abs_zero, hB, Set.indicator_of_notMem (by simpa using h), mul_zero]
  have hbyparts : ∫ x, profile d ρ x * Laplacian.laplacian φ x
      = 2 / ω * ∫ x, m ‖x‖ * fderiv ℝ φ x x := by
    set ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hε
    have hε0 : ∀ n, 0 < ε n := fun n => Nat.one_div_pos_of_nat
    set s : ℕ → E d → ℝ := fun n x => Real.sqrt (‖x‖ ^ 2 + ε n ^ 2) with hs
    have hsq : ∀ (n : ℕ) (x : E d), 0 < ‖x‖ ^ 2 + ε n ^ 2 := fun n x => by
      have := pow_pos (hε0 n) 2
      positivity
    have hs0 : ∀ n x, 0 < s n x := fun n x => Real.sqrt_pos.2 (hsq n x)
    have hsx : ∀ n x, ‖x‖ ≤ s n x := fun n x =>
      Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
    have hslim : ∀ x, Tendsto (fun n => s n x) atTop (𝓝 ‖x‖) := by
      intro x
      have h : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      have := ((h.pow 2).const_add (‖x‖ ^ 2)).sqrt
      simpa [Real.sqrt_sq (norm_nonneg x)] using this
    set F : ℕ → E d → ℝ := fun n x => 2 / ω * Kfun d R (s n x) with hF
    have hFd : ∀ n x, HasFDerivAt (F n) (-(2 / ω * m (s n x)) • innerSL ℝ x) x := by
      intro n x
      have h1 : HasFDerivAt (fun y : E d => ‖y‖ ^ 2 + ε n ^ 2) (2 • innerSL ℝ x) x :=
        (hasStrictFDerivAt_norm_sq x).hasFDerivAt.add_const _
      have h2 := h1.sqrt (hsq n x).ne'
      have h3 := ((Kfun_hasDerivAt (d := d) hR (hs0 n x)).comp_hasFDerivAt x h2).const_mul (2 / ω)
      refine h3.congr_fderiv ?_
      ext v
      have h0 : s n x ≠ 0 := (hs0 n x).ne'
      have hsqrt : Real.sqrt (‖x‖ ^ 2 + ε n ^ 2) = s n x := rfl
      simp only [hsqrt, hm, neg_smul, neg_apply, smul_apply, smul_eq_mul, nsmul_eq_mul]
      field_simp
      ring
    have hFC : ∀ n, ContDiff ℝ 1 (F n) := by
      intro n
      rw [contDiff_one_iff_fderiv]
      refine ⟨fun x => (hFd n x).differentiableAt, ?_⟩
      rw [funext fun x => (hFd n x).fderiv]
      have hsc : Continuous (s n) := by
        exact ((continuous_norm.pow 2).add continuous_const).sqrt
      have hmc : Continuous fun x => m (s n x) :=
        ((kfun_continuousOn hR).comp_continuous hsc (hs0 n)).div hsc fun x => (hs0 n x).ne'
      exact ((continuous_const.mul hmc).neg).smul (innerSL ℝ).continuous
    have hstep : ∀ n, ∫ x, F n x * Laplacian.laplacian φ x
        = 2 / ω * ∫ x, m (s n x) * fderiv ℝ φ x x := by
      intro n
      have hFc := (hFC n).continuous
      have hFdc : ∀ v, Continuous fun x => fderiv ℝ (F n) x v := fun v =>
        ((hFC n).continuous_fderiv one_ne_zero).clm_apply continuous_const
      have hdd : ∀ i, Continuous fun x => fderiv ℝ (fun y => fderiv ℝ φ y (b i)) x (b i) :=
        fun i => ((hφi i).continuous_fderiv one_ne_zero).clm_apply continuous_const
      have hI1 : ∀ i, Integrable fun x =>
          F n x * fderiv ℝ (fun y => fderiv ℝ φ y (b i)) x (b i) := fun i =>
        (hFc.mul (hdd i)).integrable_of_hasCompactSupport
          (((hφic i).fderiv_apply ℝ (b i)).mul_left)
      have hI2 : ∀ i, Integrable fun x => fderiv ℝ (F n) x (b i) * fderiv ℝ φ x (b i) := fun i =>
        ((hFdc _).mul (hφi i).continuous).integrable_of_hasCompactSupport (hφic i).mul_left
      have hI3 : ∀ i, Integrable fun x => F n x * fderiv ℝ φ x (b i) := fun i =>
        (hFc.mul (hφi i).continuous).integrable_of_hasCompactSupport (hφic i).mul_left
      have hibp : ∀ i, ∫ x, F n x * fderiv ℝ (fun y => fderiv ℝ φ y (b i)) x (b i)
          = -∫ x, fderiv ℝ (F n) x (b i) * fderiv ℝ φ x (b i) := fun i =>
        integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hI2 i) (hI1 i) (hI3 i)
          (fun x _ => (hFd n x).differentiableAt)
          (fun x _ => (hφi i).differentiable one_ne_zero x)
      have hsum : ∀ x, ∑ i, fderiv ℝ (F n) x (b i) * fderiv ℝ φ x (b i)
          = -(2 / ω * (m (s n x) * fderiv ℝ φ x x)) := by
        intro x
        have hx : ∑ i, inner ℝ x (b i) * fderiv ℝ φ x (b i) = fderiv ℝ φ x x := by
          conv_rhs => arg 2; rw [← b.sum_repr' x]
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, smul_eq_mul, real_inner_comm]
        rw [← hx, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [(hFd n x).fderiv, smul_apply, innerSL_apply_apply, smul_eq_mul]
        ring
      calc ∫ x, F n x * Laplacian.laplacian φ x
          = ∑ i, ∫ x, F n x * fderiv ℝ (fun y => fderiv ℝ φ y (b i)) x (b i) := by
            rw [← integral_finsetSum _ fun i _ => hI1 i]
            exact integral_congr_ae (Eventually.of_forall fun x => by
              simp only [laplacian_eq_sum hφ, Finset.mul_sum, hbdef])
        _ = -∫ x, ∑ i, fderiv ℝ (F n) x (b i) * fderiv ℝ φ x (b i) := by
            rw [integral_finsetSum _ fun i _ => hI2 i, ← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun i _ => hibp i
        _ = 2 / ω * ∫ x, m (s n x) * fderiv ℝ φ x x := by
            simp only [hsum, integral_neg, neg_neg, integral_const_mul]
    have hL : Tendsto (fun n => ∫ x, F n x * Laplacian.laplacian φ x) atTop
        (𝓝 (∫ x, profile d ρ x * Laplacian.laplacian φ x)) := by
      refine tendsto_integral_of_dominated_convergence (fun x => 2 / ω * R * B x * CΔ)
        (fun n => ((hFC n).continuous.mul hΔ).aestronglyMeasurable)
        ((hBint.const_mul _).mul_const _) (fun n => ?_) ?_
      · filter_upwards [hae] with x hx
        rw [norm_mul]
        have h1 := hKB x _ hx (hsx n x)
        exact mul_le_mul h1 (hCΔ x) (norm_nonneg _) ((abs_nonneg _).trans h1)
      · filter_upwards [hae] with x hx
        rw [hprof x hx]
        exact (((Kfun_hasDerivAt hR (norm_pos_iff.2 hx)).continuousAt.tendsto.comp
          (hslim x)).const_mul _).mul_const _
    have hRlim : Tendsto (fun n => 2 / ω * ∫ x, m (s n x) * fderiv ℝ φ x x) atTop
        (𝓝 (2 / ω * ∫ x, m ‖x‖ * fderiv ℝ φ x x)) := by
      refine Tendsto.const_mul _ (tendsto_integral_of_dominated_convergence (fun x => C1 * B x)
        (fun n => ?_) (hBint.const_mul _) (fun n => ?_) ?_)
      · have hsc : Continuous (s n) := by
          exact ((continuous_norm.pow 2).add continuous_const).sqrt
        have hmc : Continuous fun x => m (s n x) :=
          ((kfun_continuousOn hR).comp_continuous hsc (hs0 n)).div hsc fun x => (hs0 n x).ne'
        exact (hmc.mul ((hφ1.continuous_fderiv one_ne_zero).clm_apply
          continuous_id)).aestronglyMeasurable
      · filter_upwards [hae] with x hx
        exact hmB x _ hx (hsx n x)
      · filter_upwards [hae] with x hx
        have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
        have hmc : ContinuousAt m ‖x‖ :=
          ((kfun_continuousOn hR).continuousAt (Ioi_mem_nhds hx0)).div continuousAt_id hx0.ne'
        exact (hmc.tendsto.comp (hslim x)).mul_const _
    exact tendsto_nhds_unique (hL.congr hstep) hRlim
  have hhint : Integrable (fun x => m ‖x‖ * fderiv ℝ φ x x) volume := by
    refine (hBint.const_mul C1).mono' ?_ ?_
    · have hmm : Measurable m := by
        have hk : AEStronglyMeasurable (fun x : E d => kfun d R ‖x‖) volume := by
          have h : ContinuousOn (fun x : E d => kfun d R ‖x‖) {0}ᶜ :=
            (kfun_continuousOn hR).comp continuous_norm.continuousOn
              fun x hx => norm_pos_iff.2 hx
          have := h.aestronglyMeasurable (μ := volume) (measurableSet_singleton _).compl
          rwa [restrict_compl_singleton] at this
        have : Measurable (kfun d R) := by
          unfold kfun gfun
          fun_prop
        exact this.div measurable_id
      exact ((hmm.comp measurable_norm).mul ((hφ1.continuous_fderiv one_ne_zero).clm_apply
        continuous_id).measurable).aestronglyMeasurable
    · filter_upwards [hae] with x hx
      exact hmB x _ hx le_rfl
  have hφint : Integrable φ volume := hφ.continuous.integrable_of_hasCompactSupport hφc
  set ball : Set (E d) := Metric.ball 0 R with hball
  have hIint : Integrable (ball.indicator φ) volume := hφint.indicator measurableSet_ball
  set σ := (volume : Measure (E d)).toSphere with hσ
  set J : Metric.sphere (0 : E d) 1 → ℝ :=
    fun θ => ∫ r in (0 : ℝ)..R, r ^ (d - 1) * φ (r • (θ : E d)) with hJ
  have hnorm : ∀ (θ : Metric.sphere (0 : E d) 1) (r : ℝ), 0 < r → ‖r • (θ : E d)‖ = r := by
    intro θ r hr
    rw [norm_smul, Real.norm_of_nonneg hr.le, mem_sphere_zero_iff_norm.1 θ.2, mul_one]
  have hball_int : ∫ x, ball.indicator φ x = ∫ θ, J θ ∂σ := by
    rw [integral_eq_toSphere_integral hIint]
    refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
    simp only [hJ]
    rw [intervalIntegral.integral_of_le hR.le, integral_Ioc_eq_integral_Ioo,
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (show Set.Ioo (0 : ℝ) R ⊆ Set.Ioi 0 from fun _ hr => hr.1) fun r hr => ?_]
    · refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
      have : r • (θ : E d) ∈ ball := by
        rw [hball, mem_ball_zero_iff, hnorm θ r hr.1]
        exact hr.2
      simp only [Set.indicator_of_mem this]
    · have : r • (θ : E d) ∉ ball := by
        rw [hball, mem_ball_zero_iff, hnorm θ r hr.1]
        exact fun h => hr.2 ⟨hr.1, h⟩
      rw [Set.indicator_of_notMem this, mul_zero]
  have hray : ∀ θ : Metric.sphere (0 : E d) 1,
      ∫ r in Set.Ioi (0 : ℝ), r ^ (d - 1) * (m ‖r • (θ : E d)‖ *
        fderiv ℝ φ (r • (θ : E d)) (r • (θ : E d))) = -φ 0 + d * (R ^ d)⁻¹ * J θ := by
    intro θ
    have hψ : ∀ t : ℝ, HasDerivAt (fun r : ℝ => φ (r • (θ : E d)))
        (fderiv ℝ φ (t • (θ : E d)) (θ : E d)) t := by
      intro t
      have h1 : HasDerivAt (fun r : ℝ => r • (θ : E d)) (θ : E d) t := by
        simpa using (hasDerivAt_id t).smul_const (θ : E d)
      exact (hφ1.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t h1
    have hψ' : Continuous fun t : ℝ => fderiv ℝ φ (t • (θ : E d)) (θ : E d) :=
      ((hφ1.continuous_fderiv one_ne_zero).comp (continuous_id.smul continuous_const)).clm_apply
        continuous_const
    have h := ray_integral hd hR hψ hψ'
    rw [zero_smul] at h
    rw [hJ, ← h]
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
    have h0 : r ≠ 0 := hr.ne'
    simp only [hnorm θ r hr, map_smul, smul_eq_mul, hm]
    field_simp
  have hJint : Integrable J σ := by
    have hc : Continuous J := by
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 R
      exact (continuous_snd.pow _).mul (hφ.continuous.comp
        (continuous_snd.smul (continuous_subtype_val.comp continuous_fst)))
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hσuniv : σ.real Set.univ = d * ω := by
    rw [hσ, Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin]
    rfl
  have hpolar : ∫ x, m ‖x‖ * fderiv ℝ φ x x
      = -(φ 0 * (d * ω)) + d * (ω * ρ) * ∫ x, ball.indicator φ x := by
    rw [integral_eq_toSphere_integral hhint, ← hσ]
    simp only [hray]
    rw [integral_add (integrable_const _) (hJint.const_mul _), integral_const,
      integral_const_mul, ← hball_int, hσuniv, hRd, smul_eq_mul]
    ring
  have hrhs : ∫ x, (if 0 < profile d ρ x then ρ else 0) * φ x = ρ * ∫ x, ball.indicator φ x := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx
    rcases lt_or_ge ‖x‖ R with h | h
    · rw [ite_eq_left (hpos x hx h),
        Set.indicator_of_mem (show x ∈ ball from mem_ball_zero_iff.2 h)]
    · rw [ite_eq_right (by rw [hzero x hx h]; exact lt_irrefl _),
        Set.indicator_of_notMem (show x ∉ ball by simpa [hball] using h), zero_mul, mul_zero]
  rw [hbyparts, hpolar, hrhs]
  have hd0 : (d : ℝ) ≠ 0 := by
    exact_mod_cast (show d ≠ 0 by omega)
  have hω' : ω ≠ 0 := hω0.ne'
  field_simp
  ring

end ArwPoint
