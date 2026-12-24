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

end D4
