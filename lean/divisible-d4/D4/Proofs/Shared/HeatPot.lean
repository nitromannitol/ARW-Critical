-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
Elementary facts on potentials of a measure source (§5, l.763-800): the heat kernel, the
finiteness of potentials of densities of polynomial growth at the points of eq:finiteheat,
and their continuity in time (l.779-781).
-/
import D4.Pieces.Heat
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology

namespace D4

lemma HeatPot_kernel_nonneg {t : ℝ} (ht : 0 ≤ t) (x y : E4) : 0 ≤ heatKernelBM 4 t x y := by
  unfold heatKernelBM
  exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_nonneg _)

lemma HeatPot_kernel_measurable (x : E4) :
    Measurable (fun p : ℝ × E4 => heatKernelBM 4 p.1 x p.2) := by
  unfold heatKernelBM
  fun_prop

/-- The kernel at a positive time, in closed form. -/
lemma HeatPot_kernel_eq {r : ℝ} (hr : 0 < r) (x y : E4) :
    heatKernelBM 4 r x y = 4 / Real.pi ^ 2 * (r ^ 2)⁻¹ * Real.exp (-(2 * ‖x - y‖ ^ 2 / r)) := by
  have hπ := Real.pi_pos
  unfold heatKernelBM
  have e1 : 4 * Real.pi * r / (2 * ((4 : ℕ) : ℝ)) = Real.pi * r / 2 := by
    push_cast
    ring
  have e2 : (-((4 : ℕ) : ℝ) / 2) = -((2 : ℕ) : ℝ) := by norm_num
  have e3 : -((4 : ℕ) : ℝ) * ‖x - y‖ ^ 2 / (2 * r) = -(2 * ‖x - y‖ ^ 2 / r) := by
    push_cast
    field_simp
    ring
  rw [e1, e2, e3, Real.rpow_neg (by positivity), Real.rpow_natCast]
  congr 1
  field_simp
  ring

/-- At a point of finite potentials, a source of polynomial growth has a finite potential. -/
lemma HeatPot_finite {μ : Measure E4} {x : E4} (hx : FinitePot μ x) {s C : ℝ} {k : ℕ}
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
      HeatPot_kernel_nonneg (by linarith [hr.2]) x y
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

/-- The potential of a measurable density of polynomial growth is continuous in time at a
point of finite potentials. -/
lemma HeatPot_continuous {μ : Measure E4} [IsLocallyFiniteMeasure μ] {x : E4} (hx : FinitePot μ x)
    {q : ℝ → E4 → ℝ} (hqm : Measurable (Function.uncurry q)) {C0 : ℝ} {k : ℕ}
    (hC0 : ∀ r y, |q r y| ≤ C0 * (1 + ‖y‖) ^ k) :
    Continuous fun t => ∫ r in Set.Ioo 0 t, ∫ y, heatKernelBM 4 (t - r) x y * q r y ∂μ := by
  set C := max C0 0 with hCdef
  have hC : 0 ≤ C := le_max_right _ _
  have hqC : ∀ r y, |q r y| ≤ C * (1 + ‖y‖) ^ k := fun r y =>
    (hC0 r y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  refine continuous_iff_continuousAt.2 fun t0 => ?_
  set M : ℝ := |t0| + 1 with hM
  have hM0 : 0 < M := by positivity
  -- the kernel up to age `M`, with the weight
  set f : ℝ × E4 → ℝ := fun p =>
    (Set.Ioo 0 M).indicator (fun s => heatKernelBM 4 s x p.2) p.1 * (1 + ‖p.2‖) ^ k with hf
  have hfm : Measurable f := by
    have h1 : Measurable fun p : ℝ × E4 =>
        (Set.Ioo 0 M).indicator (fun s => heatKernelBM 4 s x p.2) p.1 := by
      have e : (fun p : ℝ × E4 => (Set.Ioo 0 M).indicator (fun s => heatKernelBM 4 s x p.2) p.1)
          = (Set.Ioo 0 M ×ˢ Set.univ).indicator (fun p => heatKernelBM 4 p.1 x p.2) := by
        funext p
        by_cases hp : p.1 ∈ Set.Ioo 0 M
        · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (Set.mk_mem_prod hp (Set.mem_univ _))]
        · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem (fun h => hp h.1)]
      rw [e]
      exact (HeatPot_kernel_measurable x).indicator (measurableSet_Ioo.prod MeasurableSet.univ)
    exact h1.mul ((measurable_const.add measurable_snd.norm).pow_const k)
  have hf0 : ∀ p, 0 ≤ f p := fun p => by
    refine mul_nonneg (Set.indicator_nonneg (fun s hs => ?_) _) (by positivity)
    exact HeatPot_kernel_nonneg hs.1.le x p.2
  have hfi : Integrable f (volume.prod μ) := by
    refine ⟨hfm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hf0),
      lintegral_prod _ hfm.ennreal_ofReal.aemeasurable]
    have hfin := HeatPot_finite (μ := μ) hx hM0 zero_le_one
      (fun _ y => ENNReal.ofReal ((1 + ‖y‖) ^ k)) (k := k) (fun _ y => by rw [one_mul])
    have e : ∫⁻ s, ∫⁻ y, ENNReal.ofReal (f (s, y)) ∂μ
        = ∫⁻ s in Set.Ioo 0 M, ∫⁻ y,
            ENNReal.ofReal (heatKernelBM 4 s x y * (1 + ‖y‖) ^ k) ∂μ := by
      rw [← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun s => ?_
      by_cases hs : s ∈ Set.Ioo 0 M
      · simp only [hf, Set.indicator_of_mem hs]
      · simp only [hf, Set.indicator_of_notMem hs, zero_mul, ENNReal.ofReal_zero, lintegral_zero]
    have hrev : ∫⁻ s in Set.Ioo 0 M, ∫⁻ y,
          ENNReal.ofReal (heatKernelBM 4 s x y * (1 + ‖y‖) ^ k) ∂μ
        = ∫⁻ r in Set.Ioo 0 M, ∫⁻ y, ENNReal.ofReal (heatKernelBM 4 (M - r) x y) *
            ENNReal.ofReal ((1 + ‖y‖) ^ k) ∂μ := by
      set G : ℝ → ℝ≥0∞ := fun s => ∫⁻ y,
        ENNReal.ofReal (heatKernelBM 4 s x y * (1 + ‖y‖) ^ k) ∂μ with hG
      have h1 : ∫⁻ r in Set.Ioo 0 M, G (M - r) = ∫⁻ r in Set.Ioo 0 M, G r := by
        rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo,
          ← lintegral_sub_left_eq_self ((Set.Ioo 0 M).indicator G) M]
        refine lintegral_congr fun r => ?_
        have hiff : r ∈ Set.Ioo 0 M ↔ M - r ∈ Set.Ioo 0 M := by
          simp only [Set.mem_Ioo]
          constructor <;> intro hr <;> constructor <;> linarith [hr.1, hr.2]
        by_cases hr : r ∈ Set.Ioo 0 M
        · rw [Set.indicator_of_mem hr, Set.indicator_of_mem (hiff.1 hr)]
        · rw [Set.indicator_of_notMem hr, Set.indicator_of_notMem (mt hiff.2 hr)]
      rw [← h1]
      refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
      refine lintegral_congr fun y => ?_
      exact ENNReal.ofReal_mul (HeatPot_kernel_nonneg (by linarith [hr.2]) x y)
    rw [e, hrev]
    exact hfin
  -- the density, cut to positive times and divided by the weight
  set h : ℝ × E4 → ℝ := fun p =>
    (Set.Ioi (0 : ℝ)).indicator (fun r => q r p.2) p.1 / (1 + ‖p.2‖) ^ k with hh
  have hhm : Measurable h := by
    have h1 : Measurable fun p : ℝ × E4 =>
        (Set.Ioi (0 : ℝ)).indicator (fun r => q r p.2) p.1 := by
      have e : (fun p : ℝ × E4 => (Set.Ioi (0 : ℝ)).indicator (fun r => q r p.2) p.1)
          = (Set.Ioi 0 ×ˢ Set.univ).indicator (Function.uncurry q) := by
        funext p
        by_cases hp : p.1 ∈ Set.Ioi (0 : ℝ)
        · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (Set.mk_mem_prod hp (Set.mem_univ _))]
          rfl
        · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem (fun h => hp h.1)]
      rw [e]
      exact hqm.indicator (measurableSet_Ioi.prod MeasurableSet.univ)
    exact h1.div ((measurable_const.add measurable_snd.norm).pow_const k)
  have hhC : ∀ p, |h p| ≤ C := fun p => by
    have hw : (0 : ℝ) < (1 + ‖p.2‖) ^ k := by positivity
    simp only [hh]
    rw [abs_div, abs_of_pos hw, div_le_iff₀ hw]
    by_cases hp : p.1 ∈ Set.Ioi (0 : ℝ)
    · rw [Set.indicator_of_mem hp]
      exact hqC _ _
    · rw [Set.indicator_of_notMem hp, abs_zero]
      positivity
  -- translation in time is continuous in `L¹`
  set F : Lp ℝ 1 (volume.prod μ) := (memLp_one_iff_integrable.2 hfi).toLp f with hF
  set g : ℝ → C(ℝ × E4, ℝ × E4) := fun t =>
    ⟨fun p => (t - p.1, p.2), by fun_prop⟩ with hg
  have hgc : Continuous g := by
    have : Continuous fun a : ℝ × (ℝ × E4) => (a.1 - a.2.1, a.2.2) := by fun_prop
    exact (ContinuousMap.curry ⟨_, this⟩).continuous
  have hgm : ∀ t, MeasurePreserving (g t) (volume.prod μ) (volume.prod μ) := fun t =>
    (Measure.measurePreserving_sub_left volume t).prod (MeasurePreserving.id μ)
  have hL : Continuous fun t => Lp.compMeasurePreserving (g t) (hgm t) F :=
    continuous_const.compMeasurePreservingLp hgc hgm ENNReal.one_ne_top
  have hcomp : ∀ t, Integrable (fun p => f (g t p)) (volume.prod μ) := fun t =>
    (hgm t).integrable_comp_of_integrable hfi
  have hint : ∀ t, Integrable (fun p => f (g t p) * h p) (volume.prod μ) := fun t =>
    (hcomp t).mul_bdd hhm.aestronglyMeasurable
      (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hhC p)
  have hae : ∀ t, ⇑(Lp.compMeasurePreserving (g t) (hgm t) F) =ᵐ[volume.prod μ]
      fun p => f (g t p) := fun t =>
    (Lp.coeFn_compMeasurePreserving F (hgm t)).trans
      ((hgm t).quasiMeasurePreserving.ae_eq_comp (MemLp.coeFn_toLp _))
  have hW : ContinuousAt (fun t => ∫ p, f (g t p) * h p ∂volume.prod μ) t0 := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
    have hlim : Tendsto (fun t => C * dist (Lp.compMeasurePreserving (g t) (hgm t) F)
        (Lp.compMeasurePreserving (g t0) (hgm t0) F)) (𝓝 t0) (𝓝 0) := by
      have := (tendsto_iff_dist_tendsto_zero.1 (hL.tendsto t0)).const_mul C
      rwa [mul_zero] at this
    refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) hlim
    have hd : dist (Lp.compMeasurePreserving (g t) (hgm t) F)
        (Lp.compMeasurePreserving (g t0) (hgm t0) F)
        = ∫ p, |f (g t p) - f (g t0 p)| ∂volume.prod μ := by
      rw [dist_eq_norm, L1.norm_eq_integral_norm]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (Lp.compMeasurePreserving (g t) (hgm t) F)
        (Lp.compMeasurePreserving (g t0) (hgm t0) F), hae t, hae t0] with p h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3, Real.norm_eq_abs]
    rw [hd, ← integral_sub (hint t) (hint t0), ← integral_const_mul]
    refine norm_integral_le_of_norm_le
      (((hcomp t).sub (hcomp t0)).abs.const_mul C) (Eventually.of_forall fun p => ?_)
    rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (hhC p) (abs_nonneg _)
  -- the potential is this integral for times below `M`
  have heq : ∀ᶠ t in 𝓝 t0, ∫ r in Set.Ioo 0 t, ∫ y, heatKernelBM 4 (t - r) x y * q r y ∂μ
      = ∫ p, f (g t p) * h p ∂volume.prod μ := by
    have htM : t0 < M := lt_of_le_of_lt (le_abs_self t0) (by rw [hM]; linarith)
    filter_upwards [Iio_mem_nhds htM] with t ht
    rw [integral_prod _ (hint t)]
    rw [← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    by_cases hr : r ∈ Set.Ioo 0 t
    · rw [Set.indicator_of_mem hr]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      have h1 : t - r ∈ Set.Ioo 0 M := ⟨by linarith [hr.2], by linarith [hr.1, Set.mem_Iio.1 ht]⟩
      have h2 : r ∈ Set.Ioi (0 : ℝ) := hr.1
      have hw : (1 + ‖y‖) ^ k ≠ 0 := by positivity
      simp only [hf, hh, hg, ContinuousMap.coe_mk, Set.indicator_of_mem h1,
        Set.indicator_of_mem h2]
      field_simp
    · rw [Set.indicator_of_notMem hr]
      symm
      refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
      simp only [Set.mem_Ioo, not_and_or, not_lt] at hr
      rcases hr with hr | hr
      · have h2 : r ∉ Set.Ioi (0 : ℝ) := not_lt.2 hr
        simp only [hh, Set.indicator_of_notMem h2, zero_div, mul_zero, Pi.zero_apply]
      · have h1 : t - r ∉ Set.Ioo 0 M := fun h => by linarith [h.1]
        simp only [hf, hg, ContinuousMap.coe_mk, Set.indicator_of_notMem h1, zero_mul,
          Pi.zero_apply]
  exact hW.congr (heq.mono fun _ e => e.symm)

/-- A Gaussian weight with any polynomial is integrable for a measure of polynomial growth. -/
lemma HeatPot_gauss {μ : Measure E4} {C : ℝ} {k : ℕ}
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

/-- The kernel far from the origin (Gaussian tail). -/
lemma HeatPot_far {T r : ℝ} (hr : 0 < r) (hrT : r ≤ T) {x y : E4} (hy : 2 ≤ ‖y‖)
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

end D4
