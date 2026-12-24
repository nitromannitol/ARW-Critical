/- A sequence within bounded `L²` distance of centred Gaussian variables has, after division by
`√a_k`, the same Gaussian limit and the same limit of variances. -/
import D4.Stage3.Pieces

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-- Characteristic functions of two real variables differ by at most `|t| E|X - Y|`. -/
private lemma GB0_gaussBounded_charFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hi : Integrable (fun ω => X ω - Y ω) P) (t : ℝ) :
    ‖charFun (P.map X) t - charFun (P.map Y) t‖ ≤ |t| * ∫ ω, |X ω - Y ω| ∂P := by
  have hrep : ∀ (Z : Ω → ℝ), AEMeasurable Z P →
      charFun (P.map Z) t = ∫ ω, Complex.exp ((t : ℂ) * (Z ω : ℂ) * Complex.I) ∂P ∧
      Integrable (fun ω => Complex.exp ((t : ℂ) * (Z ω : ℂ) * Complex.I)) P := by
    intro Z hZ
    have hc : Continuous fun x : ℝ => Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) := by fun_prop
    constructor
    · rw [charFun_apply_real, integral_map hZ hc.aestronglyMeasurable]
    · refine Integrable.of_bound (hc.comp_aestronglyMeasurable hZ.aestronglyMeasurable) 1
        (ae_of_all _ fun ω => ?_)
      rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  rw [(hrep X hX).1, (hrep Y hY).1, ← integral_sub (hrep X hX).2 (hrep Y hY).2,
    ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.abs.const_mul _) (ae_of_all _ fun ω => ?_)
  have e : Complex.exp ((t : ℂ) * (X ω : ℂ) * Complex.I) -
      Complex.exp ((t : ℂ) * (Y ω : ℂ) * Complex.I) =
      Complex.exp (((t * Y ω : ℝ) : ℂ) * Complex.I) *
        (Complex.exp (Complex.I * ((t * (X ω - Y ω) : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 1
    · congr 1
      push_cast
      ring
    · push_cast
      ring_nf
  rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, abs_mul]

/-- The variance of a sum, up to the Cauchy-Schwarz bound for the covariance. -/
private lemma GB0_gaussBounded_var {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    |variance (X + Y) P - variance X P| ≤
      2 * Real.sqrt (variance Y P * variance X P) + variance Y P := by
  have hq : ∀ t : ℝ, 0 ≤ variance Y P * (t * t) + 2 * covariance X Y P * t + variance X P := by
    intro t
    have h := variance_add hX (hY.const_mul t)
    rw [variance_const_mul, covariance_const_mul_right] at h
    have h0 := variance_nonneg (X + fun ω => t * Y ω) P
    rw [h] at h0
    linarith
  have hd := discrim_le_zero hq
  unfold discrim at hd
  have hc : |covariance X Y P| ≤ Real.sqrt (variance Y P * variance X P) :=
    Real.abs_le_sqrt (by nlinarith)
  have hv := variance_nonneg Y P
  have h2 := abs_le.1 hc
  rw [variance_add hX hY, abs_le]
  constructor <;> linarith [h2.1, h2.2]

theorem GB0_gaussBounded_holds : GB0_gaussBounded := by
  intro Ω _ P _ U G s a V C hU hG hlaw hD ha hV hsa
  have hC : 0 ≤ C := by
    obtain ⟨k, -, hk⟩ := hD.exists
    exact (integral_nonneg fun ω => sq_nonneg _).trans hk
  have ha1 : ∀ᶠ k in atTop, 0 < a k :=
    (ha.eventually_ge_atTop 1).mono fun k hk => lt_of_lt_of_le one_pos hk
  have hCa : Tendsto (fun k => C / a k) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ha
  have hfm : ∀ k, AEMeasurable (fun ω => U k ω / Real.sqrt (a k)) (P k) := fun k =>
    (hU k).div_const _
  have hgm : ∀ k, AEMeasurable (fun ω => G k ω / Real.sqrt (a k)) (P k) := fun k =>
    (hG k).div_const _
  constructor
  · refine (tendstoInDistribution_iff_tendsto_charFun hfm aemeasurable_id).2 fun t => ?_
    rw [Measure.map_id]
    have hg : Tendsto (fun k => charFun ((P k).map fun ω => G k ω / Real.sqrt (a k)) t) atTop
        (𝓝 (charFun (gaussianReal 0 V.toNNReal) t)) := by
      have h3 : Continuous fun x : ℝ => Complex.exp (-((x : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2) := by
        fun_prop
      have hlim : charFun (gaussianReal 0 V.toNNReal) t =
          Complex.exp (-((V : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2) := by
        rw [charFun_gaussianReal, Real.coe_toNNReal _ hV]
        congr 1
        push_cast
        ring
      rw [hlim]
      refine ((h3.tendsto V).comp hsa).congr' ?_
      filter_upwards [hlaw, ha1] with k hk hak
      have e : charFun ((P k).map fun ω => G k ω / Real.sqrt (a k)) t =
          charFun ((P k).map (G k)) (t / Real.sqrt (a k)) := by
        have h : (P k).map (fun ω => G k ω / Real.sqrt (a k)) =
            ((P k).map (G k)).map (fun x => (Real.sqrt (a k))⁻¹ * x) := by
          rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hG k)]
          congr 1
          funext ω
          simp only [Function.comp_apply, div_eq_inv_mul]
        rw [h, charFun_map_mul, inv_mul_eq_div]
      rw [Function.comp_apply, e, hk.2, charFun_gaussianReal, Real.coe_toNNReal _ hk.1]
      congr 1
      have hsq : (Real.sqrt (a k) : ℂ) ^ 2 = (a k : ℂ) := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt hak.le]
      push_cast
      rw [div_pow, hsq]
      ring
    have hdiff : Tendsto (fun k => charFun ((P k).map fun ω => U k ω / Real.sqrt (a k)) t -
        charFun ((P k).map fun ω => G k ω / Real.sqrt (a k)) t) atTop (𝓝 0) := by
      have hb : Tendsto (fun k => |t| * Real.sqrt (C / a k)) atTop (𝓝 0) := by
        simpa using (hCa.sqrt).const_mul |t|
      refine squeeze_zero_norm' ?_ hb
      filter_upwards [hD, ha1] with k hk hak
      have e : ∀ ω, U k ω / Real.sqrt (a k) - G k ω / Real.sqrt (a k) =
          (U k ω - G k ω) / Real.sqrt (a k) := fun ω => by rw [sub_div]
      have hi : Integrable (fun ω => U k ω / Real.sqrt (a k) - G k ω / Real.sqrt (a k)) (P k) := by
        simp only [e]
        exact (hk.1.integrable one_le_two).div_const _
      refine (GB0_gaussBounded_charFun (hfm k) (hgm k) hi t).trans
        (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
      simp only [e, abs_div, abs_of_nonneg (Real.sqrt_nonneg (a k))]
      rw [integral_div, Real.sqrt_div hC]
      refine div_le_div_of_nonneg_right (Real.le_sqrt_of_sq_le ?_) (Real.sqrt_nonneg _)
      have habs : MemLp (fun ω => |U k ω - G k ω|) 2 (P k) := hk.1.abs
      have h := variance_eq_sub habs
      have h0 := variance_nonneg (fun ω => |U k ω - G k ω|) (P k)
      rw [h] at h0
      simp only [Pi.pow_apply, sq_abs] at h0
      linarith [hk.2]
    have := hdiff.add hg
    simpa using this
  · have hb : Tendsto (fun k => 2 * Real.sqrt (C / a k * (s k / a k)) + C / a k) atTop (𝓝 0) := by
      simpa using (((hCa.mul hsa).sqrt).const_mul 2).add hCa
    have hd : Tendsto (fun k => variance (U k) (P k) / a k - s k / a k) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hb
      filter_upwards [hlaw, hD, ha1] with k hk hkD hak
      have hG2 : MemLp (G k) 2 (P k) := by
        have h : MemLp id 2 ((P k).map (G k)) := by
          rw [hk.2]
          exact IsGaussian.memLp_two_id
        exact h.comp_of_map (hG k)
      have hvG : variance (G k) (P k) = s k := by
        rw [← variance_id_map (hG k), hk.2, variance_id_gaussianReal, Real.coe_toNNReal _ hk.1]
      have hvD : variance (fun ω => U k ω - G k ω) (P k) ≤ C :=
        (variance_le_expectation_sq hkD.1.aestronglyMeasurable).trans hkD.2
      have hUe : U k = G k + fun ω => U k ω - G k ω := by
        funext ω
        simp only [Pi.add_apply, add_sub_cancel]
      have h := GB0_gaussBounded_var hG2 hkD.1
      rw [← hUe, hvG] at h
      have h' : |variance (U k) (P k) - s k| ≤ 2 * Real.sqrt (C * s k) + C :=
        h.trans (add_le_add (mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hvD hk.1)) zero_le_two) hvD)
      have e : Real.sqrt (C / a k * (s k / a k)) = Real.sqrt (C * s k) / a k := by
        rw [div_mul_div_comm, Real.sqrt_div (mul_nonneg hC hk.1),
          Real.sqrt_mul_self hak.le]
      rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hak, e, mul_div_assoc', ← add_div]
      exact div_le_div_of_nonneg_right h' hak.le
    simpa using hd.add hsa

end D4
