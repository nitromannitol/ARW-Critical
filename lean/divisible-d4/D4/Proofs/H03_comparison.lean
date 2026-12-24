-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
The comparison for the heat equation with a measure as source (lem:heat, l.815-885), from its
four steps and the finiteness of the potentials almost everywhere.
-/
import D4.Proofs.Shared.H03a
import D4.Proofs.Shared.H03b
import D4.Proofs.Shared.H03c
import D4.Proofs.Shared.H03d

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology

namespace D4

private lemma H03_eta_of_nonpos {s : ℝ} (hs : s ≤ 0) : heatEta s = 0 := by
  unfold heatEta
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)), intervalIntegral.integral_zero]
  intro u hu
  rw [Set.uIcc_of_ge hs] at hu
  exact Real.smoothTransition.zero_of_nonpos hu.2

private lemma H03_eta_pos {s : ℝ} (hs : 0 < s) : 0 < heatEta s :=
  intervalIntegral.intervalIntegral_pos_of_pos_on
    (Real.smoothTransition.continuous.intervalIntegrable _ _)
    (fun _ hu => Real.smoothTransition.pos_of_pos hu.1) hs

private lemma H03_eta_nonneg (s : ℝ) : 0 ≤ heatEta s := by
  rcases le_or_gt s 0 with hs | hs
  · exact (H03_eta_of_nonpos hs).ge
  · exact (H03_eta_pos hs).le

private lemma H03_kernel_nonneg {t : ℝ} (ht : 0 ≤ t) (x y : E4) :
    0 ≤ heatKernelBM 4 t x y := by
  unfold heatKernelBM
  exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_nonneg _)

private lemma H03_kernel_measurable (x : E4) :
    Measurable (fun p : ℝ × E4 => heatKernelBM 4 p.1 x p.2) := by
  unfold heatKernelBM
  fun_prop

/-- The kernel has mass one. -/
private lemma H03_kernel_mass {ε : ℝ} (hε : 0 < ε) (x : E4) :
    ∫⁻ z : E4, ENNReal.ofReal (heatKernelBM 4 ε x z) = 1 := by
  have hb : (0 : ℝ) < 2 / ε := by positivity
  have hπ := Real.pi_pos
  have h1 : ∫ z : E4, Real.exp (-(2 / ε) * ‖z‖ ^ 2) = (Real.pi / (2 / ε)) ^ 2 := by
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
    have : (Module.finrank ℝ E4 : ℝ) / 2 = ((2 : ℕ) : ℝ) := by
      rw [finrank_euclideanSpace_fin]
      norm_num
    rw [this, Real.rpow_natCast]
  have hfun : (fun z : E4 => heatKernelBM 4 ε x z) = fun z =>
      ((Real.pi / (2 / ε)) ^ 2)⁻¹ * Real.exp (-(2 / ε) * ‖x - z‖ ^ 2) := by
    funext z
    unfold heatKernelBM
    have e1 : 4 * Real.pi * ε / (2 * ((4 : ℕ) : ℝ)) = Real.pi / (2 / ε) := by
      push_cast
      field_simp
    have e2 : (-((4 : ℕ) : ℝ) / 2) = -((2 : ℕ) : ℝ) := by norm_num
    have e3 : -((4 : ℕ) : ℝ) * ‖x - z‖ ^ 2 / (2 * ε) = -(2 / ε) * ‖x - z‖ ^ 2 := by
      push_cast
      field_simp
      ring
    rw [e1, e2, e3, Real.rpow_neg (by positivity), Real.rpow_natCast]
  have hint : Integrable (fun z : E4 => heatKernelBM 4 ε x z) := by
    rw [hfun]
    refine (Integrable.comp_sub_left (f := fun u : E4 => Real.exp (-(2 / ε) * ‖u‖ ^ 2))
      ?_ x).const_mul _
    refine Integrable.of_integral_ne_zero ?_
    rw [h1]
    positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun z => H03_kernel_nonneg hε.le x z), hfun, integral_const_mul,
    integral_sub_left_eq_self (fun u : E4 => Real.exp (-(2 / ε) * ‖u‖ ^ 2)) volume x, h1,
    inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]

/-- At a point of finite potentials, a source of polynomial growth has a finite potential. -/
private lemma H03_finite {μ : Measure E4} {x : E4} (hx : FinitePot μ x) {s C : ℝ} {k : ℕ}
    (hs : 0 < s) (hC : 0 ≤ C) (h : ℝ → E4 → ℝ≥0∞)
    (hh : ∀ r y, h r y ≤ ENNReal.ofReal (C * (1 + ‖y‖) ^ k)) :
    ∫⁻ r in Set.Ioo 0 s, ∫⁻ y, ENNReal.ofReal (heatKernelBM 4 (s - r) x y) * h r y ∂μ < ∞ := by
  set F : ℝ → ℝ≥0∞ := fun r => ∫⁻ y,
    ENNReal.ofReal (heatKernelBM 4 r x y * (1 + ‖y‖ ^ 2) ^ k) ∂μ with hF
  have hrev : ∫⁻ r in Set.Ioo 0 s, F (s - r) = ∫⁻ r in Set.Ioo 0 s, F r := by
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo,
      ← lintegral_sub_left_eq_self ((Set.Ioo 0 s).indicator F) s]
    refine lintegral_congr fun r => ?_
    have hiff : r ∈ Set.Ioo 0 s ↔ s - r ∈ Set.Ioo 0 s := by
      simp only [Set.mem_Ioo]
      constructor <;> intro hr <;> constructor <;> linarith [hr.1, hr.2]
    by_cases hr : r ∈ Set.Ioo 0 s
    · rw [Set.indicator_of_mem hr, Set.indicator_of_mem (hiff.1 hr)]
    · rw [Set.indicator_of_notMem hr, Set.indicator_of_notMem (mt hiff.2 hr)]
  have hpt : ∀ r ∈ Set.Ioo 0 s, ∀ y : E4,
      ENNReal.ofReal (heatKernelBM 4 (s - r) x y) * h r y ≤
        ENNReal.ofReal (C * 2 ^ k) *
          ENNReal.ofReal (heatKernelBM 4 (s - r) x y * (1 + ‖y‖ ^ 2) ^ k) := by
    intro r hr y
    have hk : 0 ≤ heatKernelBM 4 (s - r) x y :=
      H03_kernel_nonneg (by linarith [hr.2]) x y
    refine (mul_le_mul' le_rfl (hh r y)).trans ?_
    rw [← ENNReal.ofReal_mul hk, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : (1 + ‖y‖) ^ k ≤ 2 ^ k * (1 + ‖y‖ ^ 2) ^ k := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ k
      nlinarith [sq_nonneg (‖y‖ - 1), norm_nonneg y]
    have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hC) hk
    refine h3.trans_eq ?_
    ring
  calc _ ≤ ∫⁻ r in Set.Ioo 0 s, ENNReal.ofReal (C * 2 ^ k) * F (s - r) := by
        refine setLIntegral_mono' measurableSet_Ioo fun r hr => ?_
        rw [hF]
        dsimp only
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact lintegral_mono fun y => hpt r hr y
    _ = ENNReal.ofReal (C * 2 ^ k) * ∫⁻ r in Set.Ioo 0 s, F r := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hrev]
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hx s hs k)

/-- A nonnegative function on time and space with finite iterated lower integral is integrable,
and its Bochner integral is that lower integral. -/
private lemma H03_prod {μ : Measure E4} [SFinite μ] {s : ℝ} {F : ℝ → E4 → ℝ}
    (hF : Measurable (Function.uncurry F)) (h0 : ∀ r ∈ Set.Ioo 0 s, ∀ y, 0 ≤ F r y)
    (hfin : ∫⁻ r in Set.Ioo 0 s, ∫⁻ y, ENNReal.ofReal (F r y) ∂μ < ∞) :
    Integrable (Function.uncurry F) ((volume.restrict (Set.Ioo 0 s)).prod μ) ∧
      ∫ p, Function.uncurry F p ∂(volume.restrict (Set.Ioo 0 s)).prod μ =
        (∫⁻ r in Set.Ioo 0 s, ∫⁻ y, ENNReal.ofReal (F r y) ∂μ).toReal := by
  have hnn : 0 ≤ᵐ[(volume.restrict (Set.Ioo 0 s)).prod μ] Function.uncurry F := by
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const hF)).2 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact Eventually.of_forall fun y => h0 r hr y
  have hl : ∫⁻ p, ENNReal.ofReal (Function.uncurry F p) ∂(volume.restrict (Set.Ioo 0 s)).prod μ
      = ∫⁻ r in Set.Ioo 0 s, ∫⁻ y, ENNReal.ofReal (F r y) ∂μ :=
    lintegral_prod _ hF.ennreal_ofReal.aemeasurable
  refine ⟨⟨hF.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal hnn, hl]
    exact hfin
  · rw [integral_eq_lintegral_of_nonneg_ae hnn hF.aestronglyMeasurable, hl]

/-- Comparison for the heat equation with a measure as source. -/
private theorem H03_of_steps (h01 : H01_finitePoints) (a : H03a_mollified) (b : H03b_trace)
    (c : H03c_subsolution) (d : H03d_duality) : H03_comparison := by
  intro μ1 μ2 hμ1 hμ2 hle g1 g2 hg1 hg2 c0 hc0 hg T v1 v2 hv1 hv2 t ht x hx
  rcases le_or_gt t 0 with ht0 | ht0
  · rw [hv1.2 t ht x, Set.Ioo_eq_empty (not_lt.2 ht0)]
    simp
  have hT : 0 < T := lt_of_lt_of_le ht0 ht
  have _ : IsLocallyFiniteMeasure μ1 := hμ1.1
  have _ : IsLocallyFiniteMeasure μ2 := hμ2.1
  -- the density of the first measure relative to the second
  set ρ : E4 → ℝ≥0∞ := fun y => min (μ1.rnDeriv μ2 y) 1 with hρ
  have hρm : Measurable ρ := (μ1.measurable_rnDeriv μ2).min measurable_const
  have hρ1 : ∀ y, ρ y ≤ 1 := fun y => min_le_right _ _
  have hμρ : μ2.withDensity ρ = μ1 := by
    have h1 : ρ =ᵐ[μ2] μ1.rnDeriv μ2 := by
      filter_upwards [Measure.rnDeriv_le_one_of_le hle] with y hy
      exact min_eq_left hy
    rw [withDensity_congr_ae h1]
    exact Measure.withDensity_rnDeriv_eq _ _ (Measure.absolutelyContinuous_of_le hle)
  set σ : E4 → ℝ := fun y => (ρ y).toReal with hσ
  have hσ0 : ∀ y, 0 ≤ σ y := fun y => ENNReal.toReal_nonneg
  have hσ1 : ∀ y, σ y ≤ 1 := fun y => by
    have := ENNReal.toReal_mono ENNReal.one_ne_top (hρ1 y)
    simpa using this
  have hσρ : ∀ y, ENNReal.ofReal (σ y) = ρ y := fun y =>
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hρ1 y))
  -- the two sources
  have hsrc : ∀ (g : E4 → ℝ → ℝ), IsSource g → ∀ (v : ℝ → E4 → ℝ≥0∞),
      Measurable (Function.uncurry v) →
      ∃ h : ℝ → E4 → ℝ, Measurable (Function.uncurry h) ∧ (∀ r y, 0 ≤ h r y) ∧
        (∀ r y, ENNReal.ofReal (h r y) = srcVal g y (v r y)) ∧
        (∀ r y, v r y ≠ ∞ → h r y = g y (v r y).toReal) ∧
        ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ r y, h r y ≤ C * (1 + ‖y‖) ^ k := by
    intro g hgs v hv
    have htop : ∀ r y, srcVal g y (v r y) ≠ ∞ := fun r y => by
      unfold srcVal
      split
      · exact ENNReal.zero_ne_top
      · exact ENNReal.ofReal_ne_top
    have hval : ∀ r y, v r y ≠ ∞ → (srcVal g y (v r y)).toReal = g y (v r y).toReal := by
      intro r y h
      rw [srcVal, ite_eq_right h, ENNReal.toReal_ofReal (hgs.nonneg _ _ ENNReal.toReal_nonneg)]
    obtain ⟨C, k, hC⟩ := hgs.growth
    refine ⟨fun r y => (srcVal g y (v r y)).toReal, ?_, fun r y => ENNReal.toReal_nonneg,
      fun r y => ENNReal.ofReal_toReal (htop r y), hval, max C 0, k, le_max_right _ _,
      fun r y => ?_⟩
    · refine Measurable.ennreal_toReal ?_
      have hv' : Measurable fun p : ℝ × E4 => v p.1 p.2 := hv
      have hg' : Measurable fun p : ℝ × E4 => g p.2 (v p.1 p.2).toReal :=
        hgs.measurable.comp (measurable_snd.prodMk hv'.ennreal_toReal)
      exact Measurable.ite (hv' (measurableSet_singleton ∞)) measurable_const hg'.ennreal_ofReal
    · by_cases h : v r y = ∞
      · change (srcVal g y (v r y)).toReal ≤ _
        simp only [srcVal, ite_eq_left h, ENNReal.toReal_zero]
        exact mul_nonneg (le_max_right _ _) (by positivity)
      · change (srcVal g y (v r y)).toReal ≤ _
        rw [hval r y h]
        exact (hC _ _ ENNReal.toReal_nonneg).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  obtain ⟨s1, s1m, s10, s1e, s1v, C1, k1, hC1, s1b⟩ := hsrc g1 hg1 v1 hv1.1
  obtain ⟨s2, s2m, s20, s2e, s2v, C2, k2, hC2, s2b⟩ := hsrc g2 hg2 v2 hv2.1
  set q : ℝ → E4 → ℝ := fun r y => σ y * s1 r y - s2 r y with hqdef
  have hσm : Measurable σ := hρm.ennreal_toReal
  have hq : PolyDensity q := by
    refine ⟨((hσm.comp measurable_snd).mul s1m).sub s2m, C1 + C2, max k1 k2, fun r y => ?_⟩
    have hbase : (1 : ℝ) ≤ 1 + ‖y‖ := le_add_of_nonneg_right (norm_nonneg y)
    have h1 : σ y * s1 r y ≤ C1 * (1 + ‖y‖) ^ max k1 k2 :=
      (mul_le_of_le_one_left (s10 r y) (hσ1 y)).trans ((s1b r y).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hbase (le_max_left _ _)) hC1))
    have h2 : s2 r y ≤ C2 * (1 + ‖y‖) ^ max k1 k2 :=
      (s2b r y).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hbase (le_max_right _ _)) hC2)
    have h3 := mul_nonneg (hσ0 y) (s10 r y)
    have h4 := s20 r y
    rw [abs_le, add_mul]
    constructor <;> simp only [hqdef] <;> linarith
  -- the potential of the difference
  have hdiff : ∀ s : ℝ, 0 < s → s ≤ T → ∀ y : E4, FinitePot μ2 y →
      v1 s y ≠ ∞ ∧ v2 s y ≠ ∞ ∧ potQ μ2 q s y = (v1 s y).toReal - (v2 s y).toReal := by
    intro s hs hsT y hy
    set F1 : ℝ → E4 → ℝ := fun r z => heatKernelBM 4 (s - r) y z * (σ z * s1 r z) with hF1
    set F2 : ℝ → E4 → ℝ := fun r z => heatKernelBM 4 (s - r) y z * s2 r z with hF2
    have hkm : Measurable fun p : ℝ × E4 => heatKernelBM 4 (s - p.1) y p.2 :=
      (H03_kernel_measurable y).comp ((measurable_const.sub measurable_fst).prodMk measurable_snd)
    have hk0 : ∀ r ∈ Set.Ioo 0 s, ∀ z, 0 ≤ heatKernelBM 4 (s - r) y z := fun r hr z =>
      H03_kernel_nonneg (by linarith [hr.2]) y z
    have e1 : v1 s y = ∫⁻ r in Set.Ioo 0 s, ∫⁻ z, ENNReal.ofReal (F1 r z) ∂μ2 := by
      rw [hv1.2 s hsT y]
      refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
      have hkr : Measurable fun z => ENNReal.ofReal (heatKernelBM 4 (s - r) y z) * srcVal g1 z (v1 r
          z) := by
        simp only [← s1e]
        exact ((hkm.comp measurable_prodMk_left).ennreal_ofReal).mul
          ((s1m.comp measurable_prodMk_left).ennreal_ofReal)
      rw [← hμρ, lintegral_withDensity_eq_lintegral_mul _ hρm hkr]
      refine lintegral_congr fun z => ?_
      rw [Pi.mul_apply, ← hσρ, ← s1e, hF1]
      dsimp only
      rw [ENNReal.ofReal_mul (hk0 r hr z), ENNReal.ofReal_mul (hσ0 z), mul_left_comm]
    have e2 : v2 s y = ∫⁻ r in Set.Ioo 0 s, ∫⁻ z, ENNReal.ofReal (F2 r z) ∂μ2 := by
      rw [hv2.2 s hsT y]
      refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
      refine lintegral_congr fun z => ?_
      rw [← s2e, hF2]
      dsimp only
      rw [ENNReal.ofReal_mul (hk0 r hr z)]
    have f1 : ∫⁻ r in Set.Ioo 0 s, ∫⁻ z, ENNReal.ofReal (F1 r z) ∂μ2 < ∞ := by
      have := H03_finite (μ := μ2) hy hs hC1 (fun r z => ENNReal.ofReal (σ z * s1 r z))
        (k := k1) (fun r z => ENNReal.ofReal_le_ofReal
          ((mul_le_of_le_one_left (s10 r z) (hσ1 z)).trans (s1b r z)))
      refine lt_of_eq_of_lt (setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_) this
      exact lintegral_congr fun z => ENNReal.ofReal_mul (hk0 r hr z)
    have f2 : ∫⁻ r in Set.Ioo 0 s, ∫⁻ z, ENNReal.ofReal (F2 r z) ∂μ2 < ∞ := by
      have := H03_finite (μ := μ2) hy hs hC2 (fun r z => ENNReal.ofReal (s2 r z))
        (k := k2) (fun r z => ENNReal.ofReal_le_ofReal (s2b r z))
      refine lt_of_eq_of_lt (setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_) this
      exact lintegral_congr fun z => ENNReal.ofReal_mul (hk0 r hr z)
    obtain ⟨i1, j1⟩ := H03_prod (μ := μ2) (F := F1)
      (hkm.mul ((hσm.comp measurable_snd).mul s1m))
      (fun r hr z => mul_nonneg (hk0 r hr z) (mul_nonneg (hσ0 z) (s10 r z))) f1
    obtain ⟨i2, j2⟩ := H03_prod (μ := μ2) (F := F2) (hkm.mul s2m)
      (fun r hr z => mul_nonneg (hk0 r hr z) (s20 r z)) f2
    refine ⟨e1 ▸ f1.ne, e2 ▸ f2.ne, ?_⟩
    have hpq : ∀ r z, heatKernelBM 4 (s - r) y z * q r z = F1 r z - F2 r z := fun r z => by
      simp only [hqdef, hF1, hF2]
      ring
    have hi : Integrable (Function.uncurry fun r z => F1 r z - F2 r z)
        ((volume.restrict (Set.Ioo 0 s)).prod μ2) := i1.sub i2
    unfold potQ
    simp only [hpq]
    rw [integral_integral hi, e1, e2, ← j1, ← j2]
    exact integral_sub i1 i2
  -- the sign of the density where the difference is positive
  have hsign : ∀ᵐ r ∂volume.restrict (Set.Ioo 0 T), ∀ᵐ y ∂μ2,
      0 < -c0 + potQ μ2 q r y → q r y ≤ 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    filter_upwards [(h01 μ2 hμ2).2] with y hy hpos
    obtain ⟨n1, n2, e⟩ := hdiff r hr.1 hr.2.le y hy
    rw [e] at hpos
    have h2 : (v2 r y).toReal + c0 ≤ (v1 r y).toReal := by linarith
    have h3 : s1 r y ≤ s2 r y := by
      rw [s1v r y n1, s2v r y n2]
      refine le_trans (hg1.antitoneOn y ?_ ?_ h2) (hg y _ ENNReal.toReal_nonneg)
      · exact Set.mem_Ici.2 (add_nonneg ENNReal.toReal_nonneg hc0)
      · exact Set.mem_Ici.2 ENNReal.toReal_nonneg
    have h4 : σ y * s1 r y ≤ s1 r y := mul_le_of_le_one_left (s10 r y) (hσ1 y)
    simp only [hqdef]
    linarith
  obtain ⟨hfm, hfg, hft⟩ := c μ2 hμ2 q hq (-c0) (by linarith) T hT hsign
  have hzero := d T hT _ hfm (fun p => H03_eta_nonneg _) hfg hft
  have hslice : ∀ᵐ r ∂volume.restrict (Set.Ioo 0 T), ∀ᵐ z : E4, -c0 + potQ μ2 q r z ≤ 0 := by
    have h1 : (volume : Measure (ℝ × E4)).restrict (Set.Ioo 0 T ×ˢ Set.univ)
        = (volume.restrict (Set.Ioo 0 T)).prod (volume : Measure E4) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    rw [h1] at hzero
    filter_upwards [Measure.ae_ae_of_ae_prod hzero] with r hr
    filter_upwards [hr] with z hz
    by_contra h
    exact (H03_eta_pos (not_le.1 h)).ne' hz
  -- from almost every point to the given point
  have hpoint : ∀ᵐ r ∂volume.restrict (Set.Ioo 0 T), potQ μ2 q r x ≤ c0 := by
    filter_upwards [hslice, ae_restrict_mem measurableSet_Ioo] with r hr hrT
    have hmoll : ∀ ε : ℝ, 0 < ε → ∀ z : E4, potMoll μ2 q ε r z ≤ c0 := by
      intro ε hε z
      have h1 := (a μ2 hμ2 q hq ε hε (-c0) (by linarith)).1 r hrT.1.le z
      have h2 : ∫ u : E4, heatKernelBM 4 ε z u * (-c0 + potQ μ2 q r u) ≤ 0 := by
        refine integral_nonpos_of_ae ?_
        filter_upwards [hr] with u hu
        exact mul_nonpos_of_nonneg_of_nonpos (H03_kernel_nonneg hε.le z u) hu
      linarith
    by_contra hcon
    set A := potQ μ2 q r x - c0 with hA
    have hA0 : 0 < A := by
      rw [hA]
      linarith [not_le.1 hcon]
    have hlim := ((b μ2 hμ2 q hq x hx).2 r hrT.1.le)
    have hge : ENNReal.ofReal A ≤ 0 := by
      refine ge_of_tendsto hlim ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε0 : (0 : ℝ) < ε := hε
      calc ENNReal.ofReal A
          = ∫⁻ z : E4, ENNReal.ofReal A * ENNReal.ofReal (heatKernelBM 4 ε x z) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, H03_kernel_mass hε0, mul_one]
        _ ≤ _ := by
            refine lintegral_mono fun z => ?_
            dsimp only
            rw [mul_comm, ← ENNReal.ofReal_mul (H03_kernel_nonneg hε0.le x z)]
            refine ENNReal.ofReal_le_ofReal
              (mul_le_mul_of_nonneg_left ?_ (H03_kernel_nonneg hε0.le x z))
            rw [abs_sub_comm]
            refine le_trans ?_ (le_abs_self _)
            have := hmoll ε hε0 z
            linarith
    exact hA0.not_ge (ENNReal.ofReal_eq_zero.1 (nonpos_iff_eq_zero.1 hge))
  -- continuity in time
  have hcont : ContinuousOn (fun r => max (potQ μ2 q r x) c0) (Set.Icc 0 T) :=
    ContinuousOn.sup (ContinuousOn.mono (b μ2 hμ2 q hq x hx).1 Set.Icc_subset_Ici_self)
      continuousOn_const
  have heq : Set.EqOn (fun r => max (potQ μ2 q r x) c0) (fun _ => c0) (Set.Ioo 0 T) := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isOpen_Ioo
      (hcont.mono Set.Ioo_subset_Icc_self) continuousOn_const
    filter_upwards [hpoint] with r hr
    exact max_eq_right hr
  have heq' := heq.of_subset_closure hcont continuousOn_const Set.Ioo_subset_Icc_self
    (by rw [closure_Ioo hT.ne])
  have hfin : potQ μ2 q t x ≤ c0 := by
    have := heq' ⟨ht0.le, ht⟩
    exact max_eq_right_iff.1 this
  obtain ⟨n1, n2, e⟩ := hdiff t ht0 ht x hx
  rw [e] at hfin
  rw [← ENNReal.ofReal_toReal n1, ← ENNReal.ofReal_toReal n2,
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg hc0]
  exact ENNReal.ofReal_le_ofReal (by linarith)

theorem H03_comparison_holds (h01 : H01_finitePoints) : H03_comparison :=
  H03_of_steps h01 H03a_proof H03b_proof (H03c_proof h01 H03a_proof H03b_proof) H03d_proof

end D4
