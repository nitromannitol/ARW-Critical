/-
Facts on the heat kernel of dimension four, for the steps of H03: measurability,
comparison of two times, moving the centre, the Gaussian integral, the semigroup law,
the substitution `z = x + √ε w`, the vanishing of the difference at a positive age,
and the finiteness of the weighted kernel under a measure with finite potential.
-/
import D4.Proofs.Shared.HeatPot
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology

namespace D4

lemma heatSemi_kernel_meas :
    Measurable (fun p : ℝ × E4 × E4 => heatKernelBM 4 p.1 p.2.1 p.2.2) := by
  unfold heatKernelBM
  fun_prop

/-- A shorter time costs a power of the ratio of the times. -/
lemma heatSemi_kernel_le {s u : ℝ} (hs : 0 < s) (hsu : s ≤ u) (x y : E4) :
    heatKernelBM 4 s x y ≤ (u / s) ^ 2 * heatKernelBM 4 u x y := by
  have hu : 0 < u := lt_of_lt_of_le hs hsu
  have e : (u / s) ^ 2 * heatKernelBM 4 u x y
      = 4 / Real.pi ^ 2 * (s ^ 2)⁻¹ * Real.exp (-(2 * ‖x - y‖ ^ 2 / u)) := by
    rw [HeatPot_kernel_eq hu]
    field_simp
  rw [e, HeatPot_kernel_eq hs]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (by positivity)
  exact div_le_div_of_nonneg_left (by positivity) hs hsu

/-- Moving the centre of the kernel, at the price of a longer time. -/
lemma heatSemi_kernel_shift {s u : ℝ} (hs : 0 < s) (hsu : s < u) (x y z : E4) :
    heatKernelBM 4 s z y
      ≤ (u / s) ^ 2 * Real.exp (2 * ‖x - z‖ ^ 2 / (u - s)) * heatKernelBM 4 u x y := by
  have hu : 0 < u := lt_trans hs hsu
  have hus : 0 < u - s := sub_pos.2 hsu
  have e : (u / s) ^ 2 * Real.exp (2 * ‖x - z‖ ^ 2 / (u - s)) * heatKernelBM 4 u x y
      = 4 / Real.pi ^ 2 * (s ^ 2)⁻¹ *
        Real.exp (2 * ‖x - z‖ ^ 2 / (u - s) - 2 * ‖x - y‖ ^ 2 / u) := by
    rw [HeatPot_kernel_eq hu, sub_eq_add_neg (2 * ‖x - z‖ ^ 2 / (u - s)), Real.exp_add]
    field_simp
  rw [e, HeatPot_kernel_eq hs]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have htri : ‖x - y‖ ≤ ‖x - z‖ + ‖z - y‖ := by
    have h := norm_add_le (x - z) (z - y)
    rwa [sub_add_sub_cancel] at h
  set a := ‖x - z‖
  set b := ‖z - y‖
  have h1 : ‖x - y‖ ^ 2 ≤ (a + b) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
  have h2 : (a + b) ^ 2 / u ≤ a ^ 2 / (u - s) + b ^ 2 / s := by
    rw [div_add_div _ _ hus.ne' hs.ne', div_le_div_iff₀ hu (mul_pos hus hs)]
    nlinarith [sq_nonneg (s * a - (u - s) * b)]
  have h3 : ‖x - y‖ ^ 2 / u ≤ a ^ 2 / (u - s) + b ^ 2 / s :=
    le_trans (div_le_div_of_nonneg_right h1 hu.le) h2
  have e1 : 2 * a ^ 2 / (u - s) = 2 * (a ^ 2 / (u - s)) := by ring
  have e2 : 2 * ‖x - y‖ ^ 2 / u = 2 * (‖x - y‖ ^ 2 / u) := by ring
  have e3 : 2 * b ^ 2 / s = 2 * (b ^ 2 / s) := by ring
  rw [e1, e2, e3]
  linarith

lemma heatSemi_gauss {b : ℝ} (hb : 0 < b) (m : E4) :
    ∫⁻ z : E4, ENNReal.ofReal (Real.exp (-b * ‖z - m‖ ^ 2))
      = ENNReal.ofReal ((Real.pi / b) ^ 2) := by
  have hI : ∫ v : E4, Real.exp (-b * ‖v‖ ^ 2) = (Real.pi / b) ^ 2 := by
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb, finrank_euclideanSpace_fin,
      show (((4 : ℕ) : ℝ) / 2) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hint : Integrable fun v : E4 => Real.exp (-b * ‖v‖ ^ 2) :=
    Integrable.of_integral_ne_zero (by rw [hI]; positivity)
  rw [lintegral_sub_right_eq_self (fun v => ENNReal.ofReal (Real.exp (-b * ‖v‖ ^ 2))) m,
    ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => Real.exp_nonneg _),
    hI]

/-- The semigroup law. -/
lemma heatSemi_semigroup {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y : E4) :
    ∫⁻ z : E4, ENNReal.ofReal (heatKernelBM 4 s x z * heatKernelBM 4 t z y)
      = ENNReal.ofReal (heatKernelBM 4 (s + t) x y) := by
  have hπ := Real.pi_pos
  set m : E4 := (s + t)⁻¹ • (t • x + s • y) with hm
  set b : ℝ := 2 * (s + t) / (s * t) with hb
  have hb0 : 0 < b := by positivity
  set K : ℝ := 4 / Real.pi ^ 2 * (s ^ 2)⁻¹ * (4 / Real.pi ^ 2 * (t ^ 2)⁻¹) *
    Real.exp (-(2 * ‖x - y‖ ^ 2 / (s + t))) with hK
  have hK0 : 0 ≤ K := by positivity
  have hsq : ∀ z : E4, ‖x - z‖ ^ 2 / s + ‖z - y‖ ^ 2 / t
      = (s + t) / (s * t) * ‖z - m‖ ^ 2 + ‖x - y‖ ^ 2 / (s + t) := by
    intro z
    have hst : s + t ≠ 0 := by positivity
    simp only [hm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, PiLp.sub_apply,
      PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    field_simp
    ring
  have hpt : ∀ z : E4, heatKernelBM 4 s x z * heatKernelBM 4 t z y
      = K * Real.exp (-b * ‖z - m‖ ^ 2) := by
    intro z
    have e : -(2 * ‖x - z‖ ^ 2 / s) + -(2 * ‖z - y‖ ^ 2 / t)
        = -(2 * ‖x - y‖ ^ 2 / (s + t)) + -b * ‖z - m‖ ^ 2 := by
      have h := hsq z
      have e1 : 2 * ‖x - z‖ ^ 2 / s = 2 * (‖x - z‖ ^ 2 / s) := by ring
      have e2 : 2 * ‖z - y‖ ^ 2 / t = 2 * (‖z - y‖ ^ 2 / t) := by ring
      have e3 : 2 * ‖x - y‖ ^ 2 / (s + t) = 2 * (‖x - y‖ ^ 2 / (s + t)) := by ring
      have e4 : b * ‖z - m‖ ^ 2 = 2 * ((s + t) / (s * t) * ‖z - m‖ ^ 2) := by
        rw [hb]; ring
      rw [e1, e2, e3, neg_mul, e4]
      linarith
    have h1 := congrArg Real.exp e
    rw [Real.exp_add, Real.exp_add] at h1
    rw [HeatPot_kernel_eq hs, HeatPot_kernel_eq ht, hK]
    linear_combination (4 / Real.pi ^ 2 * (s ^ 2)⁻¹ * (4 / Real.pi ^ 2 * (t ^ 2)⁻¹)) * h1
  simp only [hpt, ENNReal.ofReal_mul hK0]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, heatSemi_gauss hb0, ← ENNReal.ofReal_mul hK0]
  congr 1
  rw [HeatPot_kernel_eq (add_pos hs ht), hK, hb]
  have hst : s + t ≠ 0 := by positivity
  field_simp
  ring

lemma heatSemi_total_ne_top : ∫⁻ w : E4, ENNReal.ofReal (heatKernelBM 4 1 0 w) ≠ ∞ := by
  have e : ∀ w : E4, heatKernelBM 4 1 0 w
      = 4 / Real.pi ^ 2 * Real.exp (-2 * ‖w - 0‖ ^ 2) := by
    intro w
    rw [HeatPot_kernel_eq one_pos, zero_sub, norm_neg, sub_zero, one_pow, inv_one, mul_one,
      div_one, neg_mul]
  simp only [e, ENNReal.ofReal_mul (show (0 : ℝ) ≤ 4 / Real.pi ^ 2 by positivity)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, heatSemi_gauss two_pos]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

/-- `z = x + √ε w`. -/
lemma heatSemi_rescale {ε : ℝ} (hε : 0 < ε) (x : E4) (G : E4 → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ z : E4, ENNReal.ofReal (heatKernelBM 4 ε x z) * G z
      = ∫⁻ w : E4, ENNReal.ofReal (heatKernelBM 4 1 0 w) * G (x + Real.sqrt ε • w) := by
  set r := Real.sqrt ε with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hε
  have hr2 : r ^ 2 = ε := Real.sq_sqrt hε.le
  have hr4 : r ^ 4 = ε ^ 2 := by rw [← hr2]; ring
  set H : E4 → ℝ≥0∞ := fun z => ENNReal.ofReal (heatKernelBM 4 ε x z) * G z with hH
  have hHm : Measurable H := by
    refine Measurable.mul (Measurable.ennreal_ofReal ?_) hG
    exact heatSemi_kernel_meas.comp (measurable_const.prodMk (measurable_const.prodMk
        measurable_id))
  have h1 : ∫⁻ w : E4, H (x + r • w)
      = ENNReal.ofReal ((ε ^ 2)⁻¹) * ∫⁻ z : E4, H z := by
    have hm : Measurable fun w : E4 => r • w := measurable_const_smul r
    have h2 : ∫⁻ w : E4, H (x + r • w)
        = ∫⁻ z : E4, H (x + z) ∂(Measure.map (fun w : E4 => r • w) volume) :=
      (lintegral_map (hHm.comp (measurable_const.add measurable_id)) hm).symm
    rw [h2, Measure.map_addHaar_smul volume hr0.ne', lintegral_smul_measure,
      finrank_euclideanSpace_fin, lintegral_add_left_eq_self H x, hr4,
      abs_of_nonneg (by positivity), smul_eq_mul]
  have h3 : ∀ w : E4, ENNReal.ofReal (heatKernelBM 4 1 0 w) * G (x + r • w)
      = ENNReal.ofReal (ε ^ 2) * H (x + r • w) := by
    intro w
    have e : heatKernelBM 4 1 0 w = ε ^ 2 * heatKernelBM 4 ε x (x + r • w) := by
      rw [HeatPot_kernel_eq one_pos, HeatPot_kernel_eq hε]
      have hn : ‖x - (x + r • w)‖ ^ 2 = ε * ‖w‖ ^ 2 := by
        rw [sub_add_cancel_left, norm_neg, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hr2]
      rw [hn, zero_sub, norm_neg]
      have : 2 * (ε * ‖w‖ ^ 2) / ε = 2 * ‖w‖ ^ 2 / 1 := by
        field_simp
      rw [this]
      field_simp
    rw [e, ENNReal.ofReal_mul (by positivity), mul_assoc]
  simp only [h3]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h1, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity),
    mul_inv_cancel₀ (show ε ^ 2 ≠ 0 by positivity), ENNReal.ofReal_one, one_mul]

/-- At a positive age the difference vanishes in the limit. -/
lemma heatSemi_tendsto {a : ℝ} (ha : 0 < a) (x y : E4) :
    Tendsto (fun ε => ∫⁻ z : E4, ENNReal.ofReal (heatKernelBM 4 ε x z) *
        ENNReal.ofReal |heatKernelBM 4 (a + ε) z y - heatKernelBM 4 a x y|) (𝓝[>] 0) (𝓝 0) := by
  set G : ℝ → E4 → ℝ≥0∞ := fun ε z =>
    ENNReal.ofReal |heatKernelBM 4 (a + ε) z y - heatKernelBM 4 a x y| with hG
  have hGm : ∀ ε, Measurable (G ε) := fun ε => by
    have h1 : Measurable fun z => heatKernelBM 4 (a + ε) z y - heatKernelBM 4 a x y :=
      (heatSemi_kernel_meas.comp
        (measurable_const.prodMk (measurable_id.prodMk measurable_const))).sub measurable_const
    exact (continuous_abs.measurable.comp h1).ennreal_ofReal
  set F : ℝ → E4 → ℝ≥0∞ := fun ε w =>
    ENNReal.ofReal (heatKernelBM 4 1 0 w) * G ε (x + Real.sqrt ε • w) with hF
  have hFm : ∀ ε, Measurable (F ε) := fun ε => by
    refine Measurable.mul (Measurable.ennreal_ofReal ?_)
      ((hGm ε).comp (measurable_const.add (measurable_const_smul _)))
    exact heatSemi_kernel_meas.comp (measurable_const.prodMk (measurable_const.prodMk
        measurable_id))
  have hlim : Tendsto (fun ε => ∫⁻ w, F ε w) (𝓝[>] 0) (𝓝 (∫⁻ _ : E4, (0 : ℝ≥0∞))) := by
    set B : ℝ := 2 * (4 / Real.pi ^ 2 * (a ^ 2)⁻¹) with hB
    refine tendsto_lintegral_filter_of_dominated_convergence
      (fun w => ENNReal.ofReal (heatKernelBM 4 1 0 w) * ENNReal.ofReal B)
      (Eventually.of_forall hFm) ?_ ?_ (Eventually.of_forall fun w => ?_)
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε0 : (0 : ℝ) < ε := hε
      refine Eventually.of_forall fun w => mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
      have hsup : ∀ s : ℝ, a ≤ s → ∀ z : E4,
          heatKernelBM 4 s z y ≤ 4 / Real.pi ^ 2 * (a ^ 2)⁻¹ := by
        intro s hs z
        have hs0 : 0 < s := lt_of_lt_of_le ha hs
        rw [HeatPot_kernel_eq hs0]
        have h1 : Real.exp (-(2 * ‖z - y‖ ^ 2 / s)) ≤ 1 := by
          rw [Real.exp_le_one_iff, neg_nonpos]
          positivity
        have h2 : (s ^ 2)⁻¹ ≤ (a ^ 2)⁻¹ :=
          inv_anti₀ (by positivity) (pow_le_pow_left₀ ha.le hs 2)
        calc _ ≤ 4 / Real.pi ^ 2 * (a ^ 2)⁻¹ * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left h2 (by positivity)) h1
                (Real.exp_nonneg _) (by positivity)
          _ = _ := mul_one _
      have h3 := hsup (a + ε) (by linarith) (x + Real.sqrt ε • w)
      have h4 := hsup a le_rfl x
      have h5 := HeatPot_kernel_nonneg (show 0 ≤ a + ε by linarith) (x + Real.sqrt ε • w) y
      have h6 := HeatPot_kernel_nonneg ha.le x y
      rw [hB, abs_le]
      constructor <;> linarith
    · rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_ne_top heatSemi_total_ne_top ENNReal.ofReal_ne_top
    · have hc : ContinuousAt (fun ε : ℝ => 4 / Real.pi ^ 2 * ((a + ε) ^ 2)⁻¹ *
          Real.exp (-(2 * ‖x + Real.sqrt ε • w - y‖ ^ 2 / (a + ε)))) 0 := by
        have h1 : ContinuousAt (fun ε : ℝ => a + ε) 0 := by fun_prop
        have h2 : ContinuousAt (fun ε : ℝ => 2 * ‖x + Real.sqrt ε • w - y‖ ^ 2) 0 := by fun_prop
        refine ContinuousAt.mul (continuousAt_const.mul ((h1.pow 2).inv₀ ?_))
          (Real.continuous_exp.continuousAt.comp (h2.div h1 ?_).neg)
        · simp [ha.ne']
        · simp [ha.ne']
      have h0 : Tendsto (fun ε : ℝ => heatKernelBM 4 (a + ε) (x + Real.sqrt ε • w) y)
          (𝓝[>] 0) (𝓝 (heatKernelBM 4 a x y)) := by
        have hv := hc.tendsto
        rw [Real.sqrt_zero, zero_smul, add_zero, add_zero, ← HeatPot_kernel_eq ha] at hv
        refine (hv.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with ε hε
        have hε0 : (0 : ℝ) < ε := hε
        rw [HeatPot_kernel_eq (show 0 < a + ε by linarith)]
      have h1 := ENNReal.tendsto_ofReal ((h0.sub_const (heatKernelBM 4 a x y)).abs)
      rw [sub_self, abs_zero, ENNReal.ofReal_zero] at h1
      have h2 := ENNReal.Tendsto.const_mul h1
        (Or.inr (ENNReal.ofReal_ne_top (r := heatKernelBM 4 1 0 w)))
      rwa [mul_zero] at h2
  rw [lintegral_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (heatSemi_rescale hε x (G ε) (hGm ε)).symm

/-- The weighted kernel is `μ`-integrable at every positive time. -/
lemma heatSemi_weight {μ : Measure E4} {x : E4} (hx : FinitePot μ x) {s : ℝ} (hs : 0 < s)
    (k : ℕ) :
    ∫⁻ y, ENNReal.ofReal (heatKernelBM 4 s x y * (1 + ‖y‖ ^ 2) ^ k) ∂μ ≠ ∞ := by
  set F : ℝ → ℝ≥0∞ := fun u =>
    ∫⁻ y, ENNReal.ofReal (heatKernelBM 4 u x y * (1 + ‖y‖ ^ 2) ^ k) ∂μ with hF
  change F s ≠ ∞
  have hle : ∀ u ∈ Set.Ioo s (2 * s), F s ≤ ENNReal.ofReal 4 * F u := by
    intro u hu
    simp only [hF]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun y => ?_
    rw [← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine le_trans (heatSemi_kernel_le hs hu.1.le x y) ?_
    refine mul_le_mul_of_nonneg_right ?_
      (HeatPot_kernel_nonneg (le_of_lt (lt_trans hs hu.1)) x y)
    have h1 : u / s ≤ 2 := by
      rw [div_le_iff₀ hs]
      exact hu.2.le
    have h2 : 0 ≤ u / s := div_nonneg (le_of_lt (lt_trans hs hu.1)) hs.le
    exact le_trans (pow_le_pow_left₀ h2 h1 2) (by norm_num)
  have hfin : ∫⁻ u in Set.Ioo 0 (2 * s), F u < ∞ := hx (2 * s) (by positivity) k
  have h1 : F s * ENNReal.ofReal s ≤ ENNReal.ofReal 4 * ∫⁻ u in Set.Ioo 0 (2 * s), F u := by
    have h2 : ∫⁻ _ in Set.Ioo s (2 * s), F s
        ≤ ∫⁻ u in Set.Ioo s (2 * s), ENNReal.ofReal 4 * F u :=
      setLIntegral_mono' measurableSet_Ioo hle
    rw [setLIntegral_const, Real.volume_Ioo, show 2 * s - s = s by ring,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h2
    refine le_trans h2 (mul_le_mul' le_rfl (lintegral_mono_set ?_))
    exact Set.Ioo_subset_Ioo hs.le le_rfl
  intro htop
  rw [htop, ENNReal.top_mul (by simpa using hs)] at h1
  exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin).ne (top_le_iff.1 h1)

end D4
