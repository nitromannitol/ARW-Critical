-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
Step H03b: eq:molltrace (l.853-856) and the continuity in time (l.782-783).

The continuity is `HeatPot_continuous`.  For the trace, after the order of
integration is exchanged, everything is carried by
`∫ p_ε(x,z) |p_{a+ε}(z,y) - p_a(x,y)| dz`.  At ages `a < h` the semigroup law
bounds it by `p_{a+2ε}(x,y) + p_a(x,y)`, and the potential of these ages is small.
At ages `a ≥ h` it tends to zero and is dominated.
-/
import D4.Proofs.Shared.HeatSteps
import D4.Proofs.Shared.HeatSemigroup

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology

namespace D4

theorem H03b_proof : H03b_trace := by
  intro μ hμ q hq x hx
  have := hμ.1
  obtain ⟨C0, k, hC0⟩ := hq.growth
  refine ⟨(HeatPot_continuous hx hq.measurable hC0).continuousOn, fun t ht => ?_⟩
  rcases ht.eq_or_lt with h0 | ht0
  · have e1 : ∀ (ε : ℝ) (z : E4), potMoll μ q ε t z = 0 := fun ε z => by
      simp only [potMoll, ← h0, Set.Ioo_self, Measure.restrict_empty, integral_zero_measure]
    have e2 : potQ μ q t x = 0 := by
      simp only [potQ, ← h0, Set.Ioo_self, Measure.restrict_empty, integral_zero_measure]
    simp only [e1, e2, sub_self, abs_zero, mul_zero, ENNReal.ofReal_zero, lintegral_zero]
    exact tendsto_const_nhds
  set w : E4 → ℝ := fun y => (1 + ‖y‖ ^ 2) ^ k with hw
  have hw0 : ∀ y, 0 ≤ w y := fun y => by positivity
  have hwm : Measurable w := (measurable_const.add (measurable_norm.pow_const 2)).pow_const k
  set C : ℝ := max C0 0 * 2 ^ k with hC
  have hC00 : 0 ≤ C := mul_nonneg (le_max_right _ _) (by positivity)
  have hqw : ∀ r y, |q r y| ≤ C * w y := by
    intro r y
    refine le_trans (hC0 r y) ?_
    have h1 : (1 + ‖y‖) ^ k ≤ 2 ^ k * w y := by
      simp only [hw]
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ k
      nlinarith [sq_nonneg (‖y‖ - 1), norm_nonneg y]
    rw [hC, mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      (mul_le_mul_of_nonneg_left h1 (le_max_right _ _))
  have hqm : Measurable fun p : ℝ × E4 => q p.1 p.2 := hq.measurable
  set ν : Measure (ℝ × E4) := (volume.restrict (Set.Ioo 0 t)).prod μ with hν
  have hνmem : ∀ᵐ p ∂ν, p.1 ∈ Set.Ioo 0 t :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  -- the weighted kernel
  set F : ℝ → ℝ≥0∞ := fun s => ∫⁻ y, ENNReal.ofReal (heatKernelBM 4 s x y * w y) ∂μ with hF
  have hFm : Measurable F := by
    have : Measurable fun p : ℝ × E4 => ENNReal.ofReal (heatKernelBM 4 p.1 x p.2 * w p.2) :=
      ((HeatPot_kernel_measurable x).mul (hwm.comp measurable_snd)).ennreal_ofReal
    exact this.lintegral_prod_right'
  have hwint : ∀ s : ℝ, 0 < s → Integrable (fun y => heatKernelBM 4 s x y * w y) μ := by
    intro s hs
    have hm : Measurable fun y => heatKernelBM 4 s x y * w y :=
      (heatSemi_kernel_meas.comp (measurable_const.prodMk
        (measurable_const.prodMk measurable_id))).mul hwm
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun y =>
      mul_nonneg (HeatPot_kernel_nonneg hs.le x y) (hw0 y))]
    exact (heatSemi_weight hx hs k).lt_top
  -- integrability of the two potentials
  have hker : ∀ (c : ℝ) (z : E4), Measurable fun p : ℝ × E4 =>
      heatKernelBM 4 (t - p.1 + c) z p.2 * q p.1 p.2 := fun c z =>
    (heatSemi_kernel_meas.comp (((measurable_const.sub measurable_fst).add measurable_const).prodMk
      (measurable_const.prodMk measurable_snd))).mul hqm
  have hdom : ∀ (ε : ℝ), 0 ≤ ε → ∀ (z : E4) (K : ℝ) (u : ℝ), 0 < u → 0 ≤ K →
      (∀ a ∈ Set.Ioo 0 t, ∀ y, heatKernelBM 4 (a + ε) z y ≤ K * heatKernelBM 4 u x y) →
      Integrable (fun p : ℝ × E4 => heatKernelBM 4 (t - p.1 + ε) z p.2 * q p.1 p.2) ν := by
    intro ε hε z K u hu hK hb
    have hg : Integrable (fun p : ℝ × E4 => K * C * (heatKernelBM 4 u x p.2 * w p.2)) ν :=
      (integrable_const (K * C)).mul_prod (hwint u hu)
    refine hg.mono' (hker ε z).aestronglyMeasurable ?_
    filter_upwards [hνmem] with p hp
    have ha : t - p.1 ∈ Set.Ioo 0 t := ⟨by linarith [hp.2], by linarith [hp.1]⟩
    have h1 := HeatPot_kernel_nonneg (show 0 ≤ t - p.1 + ε by linarith [ha.1]) z p.2
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1]
    refine le_trans (mul_le_mul (hb _ ha p.2) (hqw p.1 p.2) (abs_nonneg _)
      (mul_nonneg hK (HeatPot_kernel_nonneg hu.le x p.2))) (le_of_eq ?_)
    ring
  have hint0 : Integrable (fun p : ℝ × E4 => heatKernelBM 4 (t - p.1) x p.2 * q p.1 p.2) ν := by
    have hm : Measurable fun p : ℝ × E4 => heatKernelBM 4 (t - p.1) x p.2 * q p.1 p.2 := by
      simpa only [add_zero] using hker 0 x
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, lintegral_prod _ hm.enorm.aemeasurable]
    have hfin := HeatPot_finite (μ := μ) hx ht0 hC00
      (fun _ y => ENNReal.ofReal (C * (1 + ‖y‖) ^ (2 * k))) (k := 2 * k) (fun _ _ => le_rfl)
    refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioo fun r hr => ?_) hfin
    refine lintegral_mono fun y => ?_
    have h1 := HeatPot_kernel_nonneg (show 0 ≤ t - r by linarith [hr.2]) x y
    rw [Real.enorm_eq_ofReal_abs, abs_mul, abs_of_nonneg h1, ENNReal.ofReal_mul h1]
    refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (le_trans (hqw r y) ?_))
    refine mul_le_mul_of_nonneg_left ?_ hC00
    simp only [hw]
    rw [pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ k
    nlinarith [norm_nonneg y]
  have hintε : ∀ ε : ℝ, 0 < ε → ∀ z : E4,
      Integrable (fun p : ℝ × E4 => heatKernelBM 4 (t - p.1 + ε) z p.2 * q p.1 p.2) ν := by
    intro ε hε z
    set T := t + ε with hT
    have hT0 : 0 < T := by positivity
    refine hdom ε hε.le z
      ((T / ε) ^ 2 * ((2 * T / T) ^ 2 * Real.exp (2 * ‖x - z‖ ^ 2 / (2 * T - T)))) (2 * T)
      (by positivity) (by positivity) fun a ha y => ?_
    have hs : 0 < a + ε := by linarith [ha.1]
    have hsT : a + ε ≤ T := by linarith [ha.2]
    have h1 := heatSemi_kernel_le hs hsT z y
    have h2 := heatSemi_kernel_shift hT0 (show T < 2 * T by linarith) x y z
    have h3 : (T / (a + ε)) ^ 2 ≤ (T / ε) ^ 2 :=
      pow_le_pow_left₀ (div_nonneg hT0.le hs.le)
        (div_le_div_of_nonneg_left hT0.le hε (by linarith [ha.1])) 2
    rw [mul_assoc]
    exact le_trans h1 (mul_le_mul h3 h2 (HeatPot_kernel_nonneg hT0.le z y) (by positivity))
  -- the difference of the potentials
  set D : ℝ → ℝ × E4 → ℝ≥0∞ := fun ε p => ∫⁻ z : E4, ENNReal.ofReal (heatKernelBM 4 ε x z) *
    ENNReal.ofReal |heatKernelBM 4 (t - p.1 + ε) z p.2 - heatKernelBM 4 (t - p.1) x p.2| with hD
  have hjm : ∀ ε : ℝ, Measurable fun v : (ℝ × E4) × E4 =>
      ENNReal.ofReal (heatKernelBM 4 ε x v.2) *
        ENNReal.ofReal |heatKernelBM 4 (t - v.1.1 + ε) v.2 v.1.2
          - heatKernelBM 4 (t - v.1.1) x v.1.2| := by
    intro ε
    have h1 : Measurable fun v : (ℝ × E4) × E4 => heatKernelBM 4 ε x v.2 :=
      heatSemi_kernel_meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_snd))
    have h2 : Measurable fun v : (ℝ × E4) × E4 =>
        heatKernelBM 4 (t - v.1.1 + ε) v.2 v.1.2 :=
      heatSemi_kernel_meas.comp (((measurable_const.sub measurable_fst.fst).add
        measurable_const).prodMk (measurable_snd.prodMk measurable_fst.snd))
    have h3 : Measurable fun v : (ℝ × E4) × E4 => heatKernelBM 4 (t - v.1.1) x v.1.2 :=
      heatSemi_kernel_meas.comp ((measurable_const.sub measurable_fst.fst).prodMk
        (measurable_const.prodMk measurable_fst.snd))
    exact h1.ennreal_ofReal.mul (h2.sub h3).norm.ennreal_ofReal
  have hDm : ∀ ε, Measurable (D ε) := fun ε => (hjm ε).lintegral_prod_right'
  have hqe : Measurable fun p : ℝ × E4 => ENNReal.ofReal |q p.1 p.2| :=
    hqm.norm.ennreal_ofReal
  have hmain : ∀ ε : ℝ, 0 < ε →
      ∫⁻ z : E4, ENNReal.ofReal
          (heatKernelBM 4 ε x z * |potMoll μ q ε t z - potQ μ q t x|)
        ≤ ∫⁻ p, D ε p * ENNReal.ofReal |q p.1 p.2| ∂ν := by
    intro ε hε
    have hpt : ∀ z : E4, ENNReal.ofReal
          (heatKernelBM 4 ε x z * |potMoll μ q ε t z - potQ μ q t x|)
        ≤ ∫⁻ p, ENNReal.ofReal (heatKernelBM 4 ε x z) *
            ENNReal.ofReal |heatKernelBM 4 (t - p.1 + ε) z p.2 - heatKernelBM 4 (t - p.1) x p.2|
            * ENNReal.ofReal |q p.1 p.2| ∂ν := by
      intro z
      have e1 : potMoll μ q ε t z
          = ∫ p, heatKernelBM 4 (t - p.1 + ε) z p.2 * q p.1 p.2 ∂ν :=
        (integral_prod _ (hintε ε hε z)).symm
      have e2 : potQ μ q t x = ∫ p, heatKernelBM 4 (t - p.1) x p.2 * q p.1 p.2 ∂ν :=
        (integral_prod _ hint0).symm
      have h0' := HeatPot_kernel_nonneg hε.le x z
      rw [ENNReal.ofReal_mul h0', e1, e2, ← integral_sub (hintε ε hε z) hint0]
      simp only [mul_assoc]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine mul_le_mul' le_rfl ?_
      rw [← Real.enorm_eq_ofReal_abs]
      refine le_trans (enorm_integral_le_lintegral_enorm _) (le_of_eq (lintegral_congr fun p => ?_))
      rw [← sub_mul, Real.enorm_eq_ofReal_abs, abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
    refine le_trans (lintegral_mono hpt) (le_of_eq ?_)
    have hm : Measurable (Function.uncurry fun (z : E4) (p : ℝ × E4) =>
        ENNReal.ofReal (heatKernelBM 4 ε x z) *
          ENNReal.ofReal |heatKernelBM 4 (t - p.1 + ε) z p.2 - heatKernelBM 4 (t - p.1) x p.2|
          * ENNReal.ofReal |q p.1 p.2|) :=
      ((hjm ε).comp measurable_swap).mul (hqe.comp measurable_snd)
    rw [lintegral_lintegral_swap hm.aemeasurable]
    refine lintegral_congr fun p => ?_
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  have hDle : ∀ ε : ℝ, 0 < ε → ∀ (a : ℝ), 0 < a → ∀ y : E4,
      ∫⁻ z : E4, ENNReal.ofReal (heatKernelBM 4 ε x z) *
          ENNReal.ofReal |heatKernelBM 4 (a + ε) z y - heatKernelBM 4 a x y|
        ≤ ENNReal.ofReal (heatKernelBM 4 (a + 2 * ε) x y)
          + ENNReal.ofReal (heatKernelBM 4 a x y) := by
    intro ε hε a ha y
    have haε : 0 < a + ε := by positivity
    have h1 : ∀ z : E4, ENNReal.ofReal (heatKernelBM 4 ε x z) *
          ENNReal.ofReal |heatKernelBM 4 (a + ε) z y - heatKernelBM 4 a x y|
        ≤ ENNReal.ofReal (heatKernelBM 4 ε x z * heatKernelBM 4 (a + ε) z y)
          + ENNReal.ofReal (heatKernelBM 4 ε x z * heatKernelBM 4 1 z z *
              (heatKernelBM 4 a x y / heatKernelBM 4 1 z z)) := by
      intro z
      have p1 := HeatPot_kernel_nonneg hε.le x z
      have p2 := HeatPot_kernel_nonneg haε.le z y
      have p3 := HeatPot_kernel_nonneg ha.le x y
      have p4 : heatKernelBM 4 1 z z ≠ 0 := by
        rw [HeatPot_kernel_eq one_pos]
        positivity
      rw [mul_assoc (heatKernelBM 4 ε x z), mul_div_cancel₀ _ p4, ← ENNReal.ofReal_mul p1,
        ← ENNReal.ofReal_add (mul_nonneg p1 p2) (mul_nonneg p1 p3), ← mul_add]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ p1)
      rw [abs_le]
      constructor <;> linarith
    have h2 : ∀ z : E4, heatKernelBM 4 ε x z * heatKernelBM 4 1 z z *
          (heatKernelBM 4 a x y / heatKernelBM 4 1 z z)
        = heatKernelBM 4 ε x z * heatKernelBM 4 a x y := by
      intro z
      have p4 : heatKernelBM 4 1 z z ≠ 0 := by
        rw [HeatPot_kernel_eq one_pos]
        positivity
      rw [mul_assoc, mul_div_cancel₀ _ p4]
    have hmass : ∫⁻ z : E4, ENNReal.ofReal (heatKernelBM 4 ε x z) = 1 := by
      have e : ∀ z : E4, heatKernelBM 4 ε x z
          = 4 / Real.pi ^ 2 * (ε ^ 2)⁻¹ * Real.exp (-(2 / ε) * ‖z - x‖ ^ 2) := by
        intro z
        rw [HeatPot_kernel_eq hε, norm_sub_rev]
        congr 2
        ring
      have hK : (0 : ℝ) ≤ 4 / Real.pi ^ 2 * (ε ^ 2)⁻¹ := by positivity
      simp only [e, ENNReal.ofReal_mul hK]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, heatSemi_gauss (by positivity),
        ← ENNReal.ofReal_mul hK, ← ENNReal.ofReal_one]
      congr 1
      have hπ := Real.pi_pos
      field_simp
      ring
    have hm1 : Measurable fun z : E4 =>
        ENNReal.ofReal (heatKernelBM 4 ε x z * heatKernelBM 4 (a + ε) z y) :=
      ((heatSemi_kernel_meas.comp (measurable_const.prodMk
        (measurable_const.prodMk measurable_id))).mul
        (heatSemi_kernel_meas.comp (measurable_const.prodMk
          (measurable_id.prodMk measurable_const)))).ennreal_ofReal
    refine le_trans (lintegral_mono h1) (le_of_eq ?_)
    rw [lintegral_add_left hm1, heatSemi_semigroup hε haε]
    congr 1
    · rw [show ε + (a + ε) = a + 2 * ε by ring]
    · simp only [h2, ENNReal.ofReal_mul (HeatPot_kernel_nonneg hε.le x _)]
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, hmass, one_mul]
  -- the young ages
  set A : ℝ → ℝ≥0∞ := fun h => ∫⁻ a in Set.Ioo 0 (2 * h), F a with hA
  have hAlim : Tendsto (fun h => ENNReal.ofReal C * (A h + A h)) (𝓝[>] 0) (𝓝 0) := by
    have hfin : ∫⁻ a in Set.Ioo (0 : ℝ) 1, F a ≠ ∞ := (hx 1 one_pos k).ne
    have h1 : Tendsto (fun h : ℝ => (volume.restrict (Set.Ioo (0 : ℝ) 1)) (Set.Ioo 0 (2 * h)))
        (𝓝[>] 0) (𝓝 0) := by
      have h2 : Tendsto (fun h : ℝ => ENNReal.ofReal (2 * h)) (𝓝[>] 0) (𝓝 0) := by
        have h3 : Tendsto (fun h : ℝ => 2 * h) (𝓝 0) (𝓝 (2 * 0)) := tendsto_id.const_mul 2
        rw [mul_zero] at h3
        have h4 := ENNReal.tendsto_ofReal (h3.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
        rwa [ENNReal.ofReal_zero] at h4
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
        fun h => le_trans (Measure.restrict_apply_le _ _) ?_
      rw [Real.volume_Ioo, sub_zero]
    have h5 := tendsto_setLIntegral_zero hfin h1
    have h6 : Tendsto A (𝓝[>] 0) (𝓝 0) := by
      refine h5.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with h hh
      simp only [hA]
      rw [Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.2
        (Set.Ioo_subset_Ioo le_rfl (by linarith [hh.2]))]
    have h7 := ENNReal.Tendsto.const_mul (h6.add h6)
      (Or.inr (ENNReal.ofReal_ne_top (r := C)))
    rwa [add_zero, mul_zero] at h7
  have hyoung : ∀ h ε : ℝ, 0 < ε → 2 * ε ≤ h → 0 < h →
      ∫⁻ p in {p : ℝ × E4 | t - p.1 < h}, D ε p * ENNReal.ofReal |q p.1 p.2| ∂ν
        ≤ ENNReal.ofReal C * (A h + A h) := by
    intro h ε hε hεh hh
    have hS : MeasurableSet {p : ℝ × E4 | t - p.1 < h} :=
      measurableSet_lt (measurable_const.sub measurable_fst) measurable_const
    set G : ℝ → ℝ≥0∞ := fun a => F (a + 2 * ε) + F a with hG
    have hGm : Measurable G := (hFm.comp (measurable_add_const _)).add hFm
    have h1 : ∫⁻ p in {p : ℝ × E4 | t - p.1 < h}, D ε p * ENNReal.ofReal |q p.1 p.2| ∂ν
        ≤ ∫⁻ r, ENNReal.ofReal C * (Set.Ioo 0 h).indicator G (t - r) := by
      have hmi : Measurable ({p : ℝ × E4 | t - p.1 < h}.indicator
          fun p => D ε p * ENNReal.ofReal |q p.1 p.2|) := ((hDm ε).mul hqe).indicator hS
      rw [← lintegral_indicator hS, hν, lintegral_prod _ hmi.aemeasurable,
        ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_mono fun r => ?_
      by_cases hr : r ∈ Set.Ioo 0 t
      swap
      · rw [Set.indicator_of_notMem hr]
        exact zero_le
      rw [Set.indicator_of_mem hr]
      have ha : 0 < t - r := by linarith [hr.2]
      by_cases hrh : t - r < h
      swap
      · refine le_of_eq_of_le ?_ zero_le
        refine (lintegral_congr fun y => ?_).trans lintegral_zero
        exact Set.indicator_of_notMem (show (r, y) ∉ {p : ℝ × E4 | t - p.1 < h} from hrh) _
      rw [Set.indicator_of_mem (show t - r ∈ Set.Ioo 0 h from ⟨ha, hrh⟩)]
      have hm1 : ∀ s : ℝ, Measurable fun y => ENNReal.ofReal (heatKernelBM 4 s x y * w y) :=
        fun s => ((heatSemi_kernel_meas.comp (measurable_const.prodMk
          (measurable_const.prodMk measurable_id))).mul hwm).ennreal_ofReal
      simp only [hG, hF]
      rw [← lintegral_add_left (hm1 _), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun y => ?_
      refine le_trans (Set.indicator_le_self _ _ _) ?_
      have p1 := HeatPot_kernel_nonneg (show 0 ≤ t - r + 2 * ε by positivity) x y
      have p2 := HeatPot_kernel_nonneg ha.le x y
      refine le_trans (mul_le_mul' (hDle ε hε (t - r) ha y)
        (ENNReal.ofReal_le_ofReal (hqw r y))) (le_of_eq ?_)
      rw [← ENNReal.ofReal_add p1 p2,
        ← ENNReal.ofReal_add (mul_nonneg p1 (hw0 y)) (mul_nonneg p2 (hw0 y)),
        ← ENNReal.ofReal_mul (add_nonneg p1 p2), ← ENNReal.ofReal_mul hC00]
      congr 1
      ring
    refine le_trans h1 ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_sub_left_eq_self ((Set.Ioo 0 h).indicator G) t,
      lintegral_indicator measurableSet_Ioo]
    refine mul_le_mul' le_rfl ?_
    simp only [hG]
    rw [lintegral_add_right _ hFm]
    refine add_le_add ?_ (lintegral_mono_set (Set.Ioo_subset_Ioo le_rfl (by linarith)))
    have h2 : ∫⁻ a in Set.Ioo 0 h, F (a + 2 * ε)
        ≤ ∫⁻ a, (Set.Ioo 0 (2 * h)).indicator F (a + 2 * ε) := by
      rw [← lintegral_indicator measurableSet_Ioo]
      refine lintegral_mono fun a => ?_
      by_cases ha : a ∈ Set.Ioo 0 h
      · have hb : a + 2 * ε ∈ Set.Ioo 0 (2 * h) :=
          ⟨by linarith [ha.1], by linarith [ha.2]⟩
        rw [Set.indicator_of_mem ha, Set.indicator_of_mem hb]
      · rw [Set.indicator_of_notMem ha]
        exact zero_le
    refine le_trans h2 (le_of_eq ?_)
    rw [lintegral_add_right_eq_self ((Set.Ioo 0 (2 * h)).indicator F) (2 * ε),
      lintegral_indicator measurableSet_Ioo]
  -- the old ages
  have hold : ∀ h : ℝ, 0 < h → Tendsto (fun ε =>
      ∫⁻ p in {p : ℝ × E4 | t - p.1 < h}ᶜ, D ε p * ENNReal.ofReal |q p.1 p.2| ∂ν)
      (𝓝[>] 0) (𝓝 0) := by
    intro h hh
    have hS : MeasurableSet {p : ℝ × E4 | t - p.1 < h} :=
      measurableSet_lt (measurable_const.sub measurable_fst) measurable_const
    set u := t + h with hu
    have hu0 : 0 < u := by positivity
    set K : ℝ := (u / h) ^ 2 with hK
    have hK0 : 0 ≤ K := by positivity
    have hmem : ∀ᵐ p ∂ν.restrict {p : ℝ × E4 | t - p.1 < h}ᶜ, h ≤ t - p.1 ∧ t - p.1 < t := by
      filter_upwards [ae_restrict_mem hS.compl, ae_restrict_of_ae hνmem] with p h1 h2
      exact ⟨not_lt.1 h1, by linarith [h2.1]⟩
    have hle : ∀ s : ℝ, h ≤ s → s ≤ u → ∀ y : E4,
        heatKernelBM 4 s x y ≤ K * heatKernelBM 4 u x y := by
      intro s hs hsu y
      have hs0 : 0 < s := lt_of_lt_of_le hh hs
      refine le_trans (heatSemi_kernel_le hs0 hsu x y)
        (mul_le_mul_of_nonneg_right ?_ (HeatPot_kernel_nonneg hu0.le x y))
      exact pow_le_pow_left₀ (div_nonneg hu0.le hs0.le)
        (div_le_div_of_nonneg_left hu0.le hh hs) 2
    have hlim : Tendsto (fun ε =>
        ∫⁻ p in {p : ℝ × E4 | t - p.1 < h}ᶜ, D ε p * ENNReal.ofReal |q p.1 p.2| ∂ν)
        (𝓝[>] 0) (𝓝 (∫⁻ _ in {p : ℝ × E4 | t - p.1 < h}ᶜ, (0 : ℝ≥0∞) ∂ν)) := by
      refine tendsto_lintegral_filter_of_dominated_convergence
        (fun p => ENNReal.ofReal (2 * K * C * (heatKernelBM 4 u x p.2 * w p.2)))
        (Eventually.of_forall fun ε => (hDm ε).mul hqe) ?_ ?_ ?_
      · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < h / 2 by positivity)] with ε hε
        filter_upwards [hmem] with p hp
        have ha : 0 < t - p.1 := lt_of_lt_of_le hh hp.1
        have p1 := HeatPot_kernel_nonneg
          (show 0 ≤ t - p.1 + 2 * ε by linarith [hε.1]) x p.2
        have p2 := HeatPot_kernel_nonneg ha.le x p.2
        refine le_trans (mul_le_mul' (hDle ε hε.1 (t - p.1) ha p.2)
          (ENNReal.ofReal_le_ofReal (hqw p.1 p.2))) ?_
        rw [← ENNReal.ofReal_add p1 p2, ← ENNReal.ofReal_mul (add_nonneg p1 p2)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 := hle (t - p.1 + 2 * ε) (by linarith [hp.1, hε.1])
          (by rw [hu]; linarith [hp.2, hε.2]) p.2
        have h2 := hle (t - p.1) hp.1 (by rw [hu]; linarith [hp.2]) p.2
        refine le_trans (mul_le_mul_of_nonneg_right (add_le_add h1 h2)
          (mul_nonneg hC00 (hw0 _))) (le_of_eq ?_)
        ring
      · have hg : Integrable (fun p : ℝ × E4 => 2 * K * C * (heatKernelBM 4 u x p.2 * w p.2)) ν :=
          (integrable_const (2 * K * C)).mul_prod (hwint u hu0)
        refine ne_top_of_le_ne_top (hg.lintegral_lt_top).ne
          (lintegral_mono' Measure.restrict_le_self le_rfl)
      · filter_upwards [hmem] with p hp
        have ha : 0 < t - p.1 := lt_of_lt_of_le hh hp.1
        have h1 := ENNReal.Tendsto.mul_const (heatSemi_tendsto ha x p.2)
          (Or.inr (ENNReal.ofReal_ne_top (r := |q p.1 p.2|)))
        rwa [zero_mul] at h1
    rwa [lintegral_zero] at hlim
  -- conclusion
  refine ENNReal.tendsto_nhds_zero.2 fun η hη => ?_
  have hη2 : (0 : ℝ≥0∞) < η / 2 := ENNReal.half_pos hη.ne'
  obtain ⟨h, hhA, hh0⟩ := ((ENNReal.tendsto_nhds_zero.1 hAlim (η / 2) hη2).and
    self_mem_nhdsWithin).exists
  have hh : (0 : ℝ) < h := hh0
  filter_upwards [ENNReal.tendsto_nhds_zero.1 (hold h hh) (η / 2) hη2,
    Ioo_mem_nhdsGT (show (0 : ℝ) < h / 2 by positivity)] with ε h1 hε
  have hS : MeasurableSet {p : ℝ × E4 | t - p.1 < h} :=
    measurableSet_lt (measurable_const.sub measurable_fst) measurable_const
  refine le_trans (hmain ε hε.1) ?_
  rw [← lintegral_add_compl _ hS]
  refine le_trans (add_le_add (le_trans (hyoung h ε hε.1 (by linarith [hε.2]) hh) hhA) h1) ?_
  rw [ENNReal.add_halves]

end D4
