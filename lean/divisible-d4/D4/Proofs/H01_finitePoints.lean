-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
Lebesgue almost every point and `μ`-almost every point has finite potentials (eq:finiteheat).
-/
import D4.Proofs.Shared.HeatPot

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology

namespace D4

/-- A Gaussian weight with any polynomial is integrable for a measure of polynomial growth. -/
private lemma H01_gauss {μ : Measure E4} {C : ℝ} {k : ℕ}
    (hμ : ∀ R : ℝ, 1 ≤ R → μ (Metric.closedBall 0 R) ≤ ENNReal.ofReal (C * R ^ k))
    (j : ℕ) {a : ℝ} (ha : 0 < a) :
    ∫⁻ y, ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ j * Real.exp (-(a * ‖y‖ ^ 2))) ∂μ < ∞ := by
  set C' := max C 0 with hC'
  set A : ℕ → Set E4 := fun n => {y | (n : ℝ) ≤ ‖y‖ ∧ ‖y‖ < n + 1} with hA
  have hcover : (Set.univ : Set E4) ⊆ ⋃ n, A n := fun y _ => by
    refine Set.mem_iUnion.2 ⟨⌊‖y‖⌋₊, Nat.floor_le (norm_nonneg y), Nat.lt_floor_add_one _⟩
  set b : ℕ → ℝ := fun n =>
    2 ^ j * C' * (((n : ℝ) + 1) ^ (2 * j + k) * Real.exp (-a * n)) with hb
  have hb0 : ∀ n, 0 ≤ b n := fun n => by
    have : 0 ≤ C' := le_max_right _ _
    positivity
  have hbs : Summable b := by
    refine Summable.mul_left _ ?_
    have h1 := Real.summable_pow_mul_exp_neg_nat_mul (2 * j + k) ha
    have h2 := (summable_nat_add_iff 1).2 h1
    refine (h2.mul_left (Real.exp a)).congr fun n => ?_
    have e : Real.exp (-a * n) = Real.exp a * Real.exp (-a * ((n + 1 : ℕ) : ℝ)) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [e]
    push_cast
    ring
  have hterm : ∀ n, ∫⁻ y in A n,
      ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ j * Real.exp (-(a * ‖y‖ ^ 2))) ∂μ ≤
        ENNReal.ofReal (b n) := by
    intro n
    set c : ℝ := 2 ^ j * ((n : ℝ) + 1) ^ (2 * j) * Real.exp (-a * n) with hc
    have hpt : ∀ y ∈ A n,
        ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ j * Real.exp (-(a * ‖y‖ ^ 2))) ≤
          ENNReal.ofReal c := by
      intro y hy
      refine ENNReal.ofReal_le_ofReal ?_
      obtain ⟨h1, h2⟩ := hy
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have h3 : (1 + ‖y‖ ^ 2) ^ j ≤ 2 ^ j * ((n : ℝ) + 1) ^ (2 * j) := by
        rw [pow_mul, ← mul_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ j
        nlinarith [norm_nonneg y]
      have h4 : Real.exp (-(a * ‖y‖ ^ 2)) ≤ Real.exp (-a * n) := by
        refine Real.exp_le_exp.2 ?_
        have h5 : (n : ℝ) ≤ ‖y‖ ^ 2 := by
          have h6 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
            exact_mod_cast Nat.le_self_pow two_ne_zero n
          exact h6.trans (pow_le_pow_left₀ hn h1 2)
        have := mul_le_mul_of_nonneg_left h5 ha.le
        linarith
      exact mul_le_mul h3 h4 (Real.exp_nonneg _) (by positivity)
    have hsub : A n ⊆ Metric.closedBall 0 ((n : ℝ) + 1) := fun y hy => by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hy.2.le
    calc _ ≤ ∫⁻ _ in A n, ENNReal.ofReal c ∂μ := by
          refine setLIntegral_mono measurable_const hpt
      _ = ENNReal.ofReal c * μ (A n) := by rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal c * ENNReal.ofReal (C' * ((n : ℝ) + 1) ^ k) := by
          refine mul_le_mul' le_rfl ((measure_mono hsub).trans ?_)
          refine (hμ _ (le_add_of_nonneg_left (Nat.cast_nonneg n))).trans
            (ENNReal.ofReal_le_ofReal ?_)
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ = ENNReal.ofReal (b n) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          simp only [hc, hb, pow_add]
          ring
  calc _ = ∫⁻ y in (Set.univ : Set E4),
        ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ j * Real.exp (-(a * ‖y‖ ^ 2))) ∂μ := by
        rw [Measure.restrict_univ]
    _ ≤ ∫⁻ y in ⋃ n, A n,
        ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ j * Real.exp (-(a * ‖y‖ ^ 2))) ∂μ :=
        lintegral_mono_set hcover
    _ ≤ ∑' n, ∫⁻ y in A n,
        ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ j * Real.exp (-(a * ‖y‖ ^ 2))) ∂μ :=
        lintegral_iUnion_le _ _
    _ ≤ ∑' n, ENNReal.ofReal (b n) := ENNReal.tsum_le_tsum hterm
    _ = ENNReal.ofReal (∑' n, b n) := (ENNReal.ofReal_tsum_of_nonneg hb0 hbs).symm
    _ < ∞ := ENNReal.ofReal_lt_top

/-- `∫_0^T p_r(x - y) dr ≤ 2 |x - y|^{-2}` (l.772-774). -/
private lemma H01_time (T : ℝ) (x y : E4) :
    ∫⁻ r in Set.Ioo 0 T, ENNReal.ofReal (heatKernelBM 4 r x y) ≤
      2 * (ENNReal.ofReal (‖x - y‖ ^ 2))⁻¹ := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  set a : ℝ := ‖x - y‖ ^ 2 with ha
  have ha0 : 0 < a := by
    have : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
    positivity
  have hπ : 4 / Real.pi ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith [Real.pi_gt_three]
  have hker : ∀ r : ℝ, 0 < r →
      heatKernelBM 4 r x y ≤ (r ^ 2)⁻¹ * Real.exp (-(2 * a / r)) := by
    intro r hr
    rw [HeatPot_kernel_eq hr, ← ha, mul_assoc]
    exact mul_le_of_le_one_left (by positivity) hπ
  have hsmall : ∫⁻ r in Set.Ioc 0 a, ENNReal.ofReal (heatKernelBM 4 r x y) ≤
      ENNReal.ofReal a⁻¹ := by
    calc _ ≤ ∫⁻ _ in Set.Ioc 0 a, ENNReal.ofReal (a ^ 2)⁻¹ := by
          refine setLIntegral_mono' measurableSet_Ioc fun r hr => ENNReal.ofReal_le_ofReal ?_
          refine (hker r hr.1).trans ?_
          have hr0 := hr.1
          have h1 : a / r ≤ Real.exp (a / r) := by
            have := Real.add_one_le_exp (a / r)
            linarith
          have h2 : (a / r) ^ 2 ≤ Real.exp (2 * a / r) := by
            have e : Real.exp (2 * a / r) = Real.exp (a / r) ^ 2 := by
              rw [sq, ← Real.exp_add]
              congr 1
              ring
            rw [e]
            exact pow_le_pow_left₀ (by positivity) h1 2
          rw [Real.exp_neg, ← mul_inv]
          refine inv_anti₀ (by positivity) ?_
          rw [div_pow, div_le_iff₀ (by positivity)] at h2
          rw [mul_comm]
          exact h2
      _ = ENNReal.ofReal a⁻¹ := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp
  have hlarge : ∫⁻ r in Set.Ioi a, ENNReal.ofReal (heatKernelBM 4 r x y) ≤
      ENNReal.ofReal a⁻¹ := by
    have hint : IntegrableOn (fun r : ℝ => r ^ (-2 : ℝ)) (Set.Ioi a) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) ha0
    have hval : ∫ r in Set.Ioi a, r ^ (-2 : ℝ) = a⁻¹ := by
      rw [integral_Ioi_rpow_of_lt (by norm_num) ha0]
      have e : (-2 : ℝ) + 1 = -1 := by norm_num
      rw [e, Real.rpow_neg_one, neg_div_neg_eq, div_one]
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi a)] fun r : ℝ => r ^ (-2 : ℝ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact Real.rpow_nonneg (ha0.trans hr).le _
    rw [← hval, ofReal_integral_eq_lintegral_ofReal hint hnn]
    refine setLIntegral_mono' measurableSet_Ioi fun r hr => ENNReal.ofReal_le_ofReal ?_
    have hr0 : 0 < r := ha0.trans hr
    refine (hker r hr0).trans ?_
    rw [Real.rpow_neg hr0.le, Real.rpow_two]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [Real.exp_le_one_iff, neg_nonpos]
    positivity
  calc _ ≤ ∫⁻ r in Set.Ioc 0 a ∪ Set.Ioi a, ENNReal.ofReal (heatKernelBM 4 r x y) := by
        refine lintegral_mono_set fun r hr => ?_
        rcases le_or_gt r a with h | h
        · exact Or.inl ⟨hr.1, h⟩
        · exact Or.inr h
    _ ≤ (∫⁻ r in Set.Ioc 0 a, ENNReal.ofReal (heatKernelBM 4 r x y))
        + ∫⁻ r in Set.Ioi a, ENNReal.ofReal (heatKernelBM 4 r x y) := lintegral_union_le _ _ _
    _ ≤ ENNReal.ofReal a⁻¹ + ENNReal.ofReal a⁻¹ := add_le_add hsmall hlarge
    _ = 2 * (ENNReal.ofReal a)⁻¹ := by rw [ENNReal.ofReal_inv_of_pos ha0, two_mul]

/-- The kernel far from the origin (Gaussian tail). -/
private lemma H01_far {T r : ℝ} (hr : 0 < r) (hrT : r ≤ T) {x y : E4} (hy : 2 ≤ ‖y‖)
    (hxy : 2 * ‖x‖ ≤ ‖y‖) :
    heatKernelBM 4 r x y ≤ 4 * Real.exp (-((4 * T)⁻¹ * ‖y‖ ^ 2)) := by
  have hT : 0 < T := hr.trans_le hrT
  have hπ : 4 / Real.pi ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith [Real.pi_gt_three]
  have hdist : ‖y‖ / 2 ≤ ‖x - y‖ := by
    have h1 := norm_sub_norm_le y x
    rw [norm_sub_rev] at h1
    linarith
  have h2 : ‖y‖ ^ 2 / 4 ≤ ‖x - y‖ ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hdist 2
    nlinarith
  have h4 : 4 ≤ ‖y‖ ^ 2 := by nlinarith
  have hexp : Real.exp (-(2 * ‖x - y‖ ^ 2 / r)) ≤
      Real.exp (-r⁻¹) * Real.exp (-((4 * T)⁻¹ * ‖y‖ ^ 2)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h5 : r⁻¹ + (4 * T)⁻¹ * ‖y‖ ^ 2 ≤ 2 * ‖x - y‖ ^ 2 / r := by
      have h6 : (4 * T)⁻¹ * ‖y‖ ^ 2 ≤ ‖y‖ ^ 2 / 4 / r := by
        have e : (4 * T)⁻¹ * ‖y‖ ^ 2 = ‖y‖ ^ 2 / 4 / T := by
          field_simp
        rw [e]
        exact div_le_div_of_nonneg_left (by positivity) hr hrT
      have h7 : r⁻¹ ≤ ‖y‖ ^ 2 / 4 / r := by
        rw [inv_eq_one_div]
        exact div_le_div_of_nonneg_right (by linarith) hr.le
      have h8 : ‖y‖ ^ 2 / 4 / r + ‖y‖ ^ 2 / 4 / r ≤ 2 * ‖x - y‖ ^ 2 / r := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by linarith) hr.le
      linarith
    linarith
  have hpoly : (r ^ 2)⁻¹ * Real.exp (-r⁻¹) ≤ 4 := by
    have h1 : r⁻¹ / 2 ≤ Real.exp (r⁻¹ / 2) := by
      have := Real.add_one_le_exp (r⁻¹ / 2)
      linarith
    have h3 : (r⁻¹ / 2) ^ 2 ≤ Real.exp r⁻¹ := by
      have e : Real.exp r⁻¹ = Real.exp (r⁻¹ / 2) ^ 2 := by
        rw [sq, ← Real.exp_add, add_halves]
      rw [e]
      exact pow_le_pow_left₀ (by positivity) h1 2
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), ← inv_pow]
    nlinarith
  rw [HeatPot_kernel_eq hr, mul_assoc]
  refine (mul_le_of_le_one_left (by positivity) hπ).trans ?_
  refine (mul_le_mul_of_nonneg_left hexp (by positivity)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hpoly (Real.exp_nonneg _)

/-- `|z|^{-2}` is integrable near the origin in four dimensions. -/
private lemma H01_singular (M : ℝ) :
    ∫⁻ z in Metric.closedBall (0 : E4) M, (ENNReal.ofReal (‖z‖ ^ 2))⁻¹ < ∞ := by
  have hli : LocallyIntegrable (fun z : E4 => ‖z‖ ^ (-2 : ℝ)) volume := by
    refine locallyIntegrable_of_norm_le_rpow (by rw [finrank_euclideanSpace_fin]; norm_num)
      (C := 1) (α := 2) (by rw [finrank_euclideanSpace_fin]; norm_num)
      (Eventually.of_forall fun z => ?_) (Measurable.aestronglyMeasurable (by fun_prop))
    rw [one_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  have hint : IntegrableOn (fun z : E4 => ‖z‖ ^ (-2 : ℝ)) (Metric.closedBall 0 M) :=
    hli.integrableOn_isCompact (isCompact_closedBall _ _)
  have hae : ∀ᵐ z ∂volume.restrict (Metric.closedBall (0 : E4) M),
      (ENNReal.ofReal (‖z‖ ^ 2))⁻¹ = ENNReal.ofReal (‖z‖ ^ (-2 : ℝ)) := by
    have : ∀ᵐ z : E4, z ≠ 0 := by
      refine (measure_eq_zero_iff_ae_notMem.1 (measure_singleton (0 : E4))).mono fun z hz => ?_
      simpa using hz
    filter_upwards [ae_restrict_of_ae this] with z hz
    have h0 : 0 < ‖z‖ := norm_pos_iff.2 hz
    rw [Real.rpow_neg h0.le, Real.rpow_two, ENNReal.ofReal_inv_of_pos (by positivity)]
  rw [lintegral_congr_ae hae]
  exact hint.lintegral_lt_top

/-- Lebesgue almost every point and `μ`-almost every point has finite potentials. -/
theorem H01_finitePoints_holds : H01_finitePoints := by
  intro μ hμ
  have _ : IsLocallyFiniteMeasure μ := hμ.1
  obtain ⟨C, k, hgrow⟩ := hμ.2.1
  set I : ℕ → E4 → ℝ≥0∞ := fun m x =>
    ∫⁻ y in Metric.closedBall 0 (2 * ((m : ℝ) + 1)), (ENNReal.ofReal (‖x - y‖ ^ 2))⁻¹ ∂μ with hI
  have hImeas : ∀ m, Measurable (I m) := fun m => by
    refine Measurable.lintegral_prod_right' (f := fun p : E4 × E4 =>
      (ENNReal.ofReal (‖p.1 - p.2‖ ^ 2))⁻¹) ?_
    fun_prop
  -- the local energy at the point gives finite potentials
  have hfin : ∀ x, (∀ m : ℕ, ‖x‖ ≤ (m : ℝ) + 1 → I m x < ∞) → FinitePot μ x := by
    intro x hx T hT j
    set m : ℕ := ⌈‖x‖⌉₊ with hm
    have hxm : ‖x‖ ≤ (m : ℝ) + 1 := (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)
    set R : ℝ := (m : ℝ) + 1 with hR
    have hR1 : 1 ≤ R := le_add_of_nonneg_left (Nat.cast_nonneg _)
    set B : Set E4 := Metric.closedBall 0 (2 * R) with hB
    set W : ℝ := (1 + (2 * R) ^ 2) ^ j with hW
    set g : E4 → ℝ≥0∞ := fun y =>
      ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ j * Real.exp (-((4 * T)⁻¹ * ‖y‖ ^ 2))) with hg
    have hG : ∫⁻ y, g y ∂μ < ∞ := H01_gauss hgrow j (by positivity)
    have hgm : Measurable g := by
      rw [hg]
      fun_prop
    have hmeas : Measurable fun p : ℝ × E4 =>
        ENNReal.ofReal (heatKernelBM 4 p.1 x p.2 * (1 + ‖p.2‖ ^ 2) ^ j) :=
      ((HeatPot_kernel_measurable x).mul
        ((measurable_const.add (measurable_snd.norm.pow_const 2)).pow_const j)).ennreal_ofReal
    rw [lintegral_lintegral_swap hmeas.aemeasurable]
    have hpt : ∀ y, ∫⁻ r in Set.Ioo 0 T,
        ENNReal.ofReal (heatKernelBM 4 r x y * (1 + ‖y‖ ^ 2) ^ j) ≤
          B.indicator (fun y => ENNReal.ofReal W * (2 * (ENNReal.ofReal (‖x - y‖ ^ 2))⁻¹)) y
            + ENNReal.ofReal (4 * T) * g y := by
      intro y
      have hkm : Measurable fun r => ENNReal.ofReal (heatKernelBM 4 r x y) :=
        ((HeatPot_kernel_measurable x).comp measurable_prodMk_right).ennreal_ofReal
      by_cases hy : y ∈ B
      · refine le_add_right ?_
        rw [Set.indicator_of_mem hy]
        have hyn : ‖y‖ ≤ 2 * R := by
          rwa [hB, Metric.mem_closedBall, dist_zero_right] at hy
        calc _ ≤ ∫⁻ r in Set.Ioo 0 T,
              ENNReal.ofReal W * ENNReal.ofReal (heatKernelBM 4 r x y) := by
              refine setLIntegral_mono' measurableSet_Ioo fun r hr => ?_
              have hk := HeatPot_kernel_nonneg hr.1.le x y
              rw [ENNReal.ofReal_mul hk, mul_comm]
              refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
              refine pow_le_pow_left₀ (by positivity) ?_ j
              have := pow_le_pow_left₀ (norm_nonneg y) hyn 2
              linarith
          _ = ENNReal.ofReal W * ∫⁻ r in Set.Ioo 0 T, ENNReal.ofReal (heatKernelBM 4 r x y) :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ ≤ _ := mul_le_mul' le_rfl (H01_time T x y)
      · refine le_add_left ?_
        have hyn : 2 * R < ‖y‖ := by
          rw [hB, Metric.mem_closedBall, dist_zero_right] at hy
          exact not_le.1 hy
        calc _ ≤ ∫⁻ _ in Set.Ioo 0 T, ENNReal.ofReal 4 * g y := by
              refine setLIntegral_mono' measurableSet_Ioo fun r hr => ?_
              rw [hg]
              dsimp only
              rw [← ENNReal.ofReal_mul (by norm_num)]
              refine ENNReal.ofReal_le_ofReal ?_
              have h1 := H01_far (x := x) (y := y) hr.1 hr.2.le (by linarith) (by linarith)
              refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq ?_
              ring
          _ = ENNReal.ofReal (4 * T) * g y := by
              rw [setLIntegral_const, Real.volume_Ioo, sub_zero,
                ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
              ring
    refine lt_of_le_of_lt (lintegral_mono hpt) ?_
    have hBm : MeasurableSet B := measurableSet_closedBall
    rw [lintegral_add_right _ (hgm.const_mul _), lintegral_indicator hBm,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine ENNReal.add_lt_top.2 ⟨?_, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hG⟩
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top (by simp) ?_)
    exact hx m hxm
  have hball : ∀ (m : ℕ) (x : E4), ‖x‖ ≤ (m : ℝ) + 1 →
      x ∈ Metric.closedBall (0 : E4) ((m : ℝ) + 1) := fun m x h => by
    rwa [Metric.mem_closedBall, dist_zero_right]
  constructor
  · -- Lebesgue almost everywhere
    have h : ∀ᵐ x : E4, ∀ m : ℕ, x ∈ Metric.closedBall (0 : E4) ((m : ℝ) + 1) → I m x < ∞ := by
      refine ae_all_iff.2 fun m => ?_
      refine (ae_restrict_iff' measurableSet_closedBall).1 (ae_lt_top (hImeas m) ?_)
      set R : ℝ := (m : ℝ) + 1 with hR
      set K := ∫⁻ z in Metric.closedBall (0 : E4) (3 * R), (ENNReal.ofReal (‖z‖ ^ 2))⁻¹ with hK
      have hKt : K < ∞ := H01_singular _
      have hsw : ∫⁻ x in Metric.closedBall 0 R, I m x
          = ∫⁻ y in Metric.closedBall 0 (2 * R),
              (∫⁻ x in Metric.closedBall 0 R, (ENNReal.ofReal (‖x - y‖ ^ 2))⁻¹) ∂μ := by
        refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
        change Measurable fun p : E4 × E4 => (ENNReal.ofReal (‖p.1 - p.2‖ ^ 2))⁻¹
        fun_prop
      have hle : ∀ y ∈ Metric.closedBall (0 : E4) (2 * R),
          ∫⁻ x in Metric.closedBall 0 R, (ENNReal.ofReal (‖x - y‖ ^ 2))⁻¹ ≤ K := by
        intro y hy
        have hyn : ‖y‖ ≤ 2 * R := by rwa [Metric.mem_closedBall, dist_zero_right] at hy
        set φ : E4 → ℝ≥0∞ := (Metric.closedBall (0 : E4) (3 * R)).indicator
          (fun z => (ENNReal.ofReal (‖z‖ ^ 2))⁻¹) with hφ
        have h1 : ∫⁻ x in Metric.closedBall 0 R, (ENNReal.ofReal (‖x - y‖ ^ 2))⁻¹
            ≤ ∫⁻ x, φ (x - y) := by
          rw [← lintegral_indicator measurableSet_closedBall]
          refine lintegral_mono fun x => ?_
          by_cases hxR : x ∈ Metric.closedBall (0 : E4) R
          · rw [Set.indicator_of_mem hxR]
            have hxn : ‖x‖ ≤ R := by rwa [Metric.mem_closedBall, dist_zero_right] at hxR
            have : x - y ∈ Metric.closedBall (0 : E4) (3 * R) := by
              rw [Metric.mem_closedBall, dist_zero_right]
              exact (norm_sub_le _ _).trans (by linarith)
            rw [hφ, Set.indicator_of_mem this]
          · rw [Set.indicator_of_notMem hxR]
            exact zero_le
        refine h1.trans_eq ?_
        rw [lintegral_sub_right_eq_self φ y, hφ, lintegral_indicator measurableSet_closedBall]
      refine ne_of_lt ?_
      rw [hsw]
      refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_closedBall hle) ?_
      rw [setLIntegral_const]
      exact ENNReal.mul_lt_top hKt (isCompact_closedBall (0 : E4) (2 * R)).measure_lt_top
    filter_upwards [h] with x hx
    exact hfin x fun m hm => hx m (hball m x hm)
  · -- `μ`-almost everywhere
    have h : ∀ᵐ x ∂μ, ∀ m : ℕ, x ∈ Metric.closedBall (0 : E4) ((m : ℝ) + 1) → I m x < ∞ := by
      refine ae_all_iff.2 fun m => ?_
      have hE := hμ.2.2 (2 * ((m : ℝ) + 1))
      have h2 : ∀ᵐ x ∂μ.restrict (Metric.closedBall 0 (2 * ((m : ℝ) + 1))), I m x < ∞ :=
        ae_lt_top (hImeas m) hE.ne
      filter_upwards [(ae_restrict_iff' measurableSet_closedBall).1 h2] with x hx hxm
      refine hx (Metric.closedBall_subset_closedBall ?_ hxm)
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    filter_upwards [h] with x hx
    exact hfin x fun m hm => hx m (hball m x hm)

end D4
