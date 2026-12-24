/-
The central limit theorem for triangular arrays of independent, centred variables that are
bounded uniformly by constants tending to zero, and whose total variance converges.
The proof compares the characteristic function of each row sum with a product of Gaussian factors
and concludes with the continuity theorem for characteristic functions.
-/
import ArwInterface.VarPieces
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.CharacteristicFunction

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal

namespace ArwInterface

/-- If all factors have norm at most one, the difference of two products is bounded by the sum of
the differences of the factors. -/
private lemma norm_prod_sub_prod_le {ι : Type*} (s : Finset ι) (a c : ι → ℂ)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ 1) (hc : ∀ i ∈ s, ‖c i‖ ≤ 1) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, c i‖ ≤ ∑ i ∈ s, ‖a i - c i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have ha' : ∀ i ∈ s, ‖a i‖ ≤ 1 := fun i hi => ha i (Finset.mem_insert_of_mem hi)
    have hc' : ∀ i ∈ s, ‖c i‖ ≤ 1 := fun i hi => hc i (Finset.mem_insert_of_mem hi)
    have hC : ‖∏ i ∈ s, c i‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) hc'
    have hA : ‖a j‖ ≤ 1 := ha j (Finset.mem_insert_self j s)
    calc ‖a j * ∏ i ∈ s, a i - c j * ∏ i ∈ s, c i‖
        = ‖a j * (∏ i ∈ s, a i - ∏ i ∈ s, c i) + (a j - c j) * ∏ i ∈ s, c i‖ := by
          congr 1; ring
      _ ≤ ‖a j‖ * ‖∏ i ∈ s, a i - ∏ i ∈ s, c i‖ + ‖a j - c j‖ * ‖∏ i ∈ s, c i‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul]
      _ ≤ 1 * ∑ i ∈ s, ‖a i - c i‖ + ‖a j - c j‖ * 1 := by
          gcongr
          exact ih ha' hc'
      _ = ‖a j - c j‖ + ∑ i ∈ s, ‖a i - c i‖ := by ring

/-- Second order expansion of the characteristic function of a centred variable bounded by `B`:
the error is at most `|t| B e^{|t| B}` times `t²` times the second moment. -/
private lemma charFun_taylor_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {B : ℝ} (hX : Measurable X)
    (h0 : ∫ ω, X ω ∂μ = 0) (hB : ∀ᵐ ω ∂μ, |X ω| ≤ B) (t : ℝ) :
    ‖charFun (μ.map X) t - (1 - ((t ^ 2 * (∫ ω, X ω ^ 2 ∂μ) / 2 : ℝ) : ℂ))‖
      ≤ |t| * B * Real.exp (|t| * B) * (t ^ 2 * ∫ ω, X ω ^ 2 ∂μ) := by
  have hXi : Integrable X μ := Integrable.of_bound hX.aestronglyMeasurable B
    (by filter_upwards [hB] with ω h using by rwa [Real.norm_eq_abs])
  have hX2 : Integrable (fun ω => X ω ^ 2) μ := Integrable.of_bound
    (hX.pow_const 2).aestronglyMeasurable (B ^ 2) (by
      filter_upwards [hB] with ω h
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) h 2)
  have hfi : Integrable (fun ω => Complex.exp (((t * X ω : ℝ) : ℂ) * Complex.I)) μ :=
    Integrable.of_bound
      ((by fun_prop : Continuous fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I)).measurable.comp
        (hX.const_mul t)).aestronglyMeasurable 1
      (Eventually.of_forall fun _ => (Complex.norm_exp_ofReal_mul_I _).le)
  have hL : Integrable (fun ω => ((t * X ω : ℝ) : ℂ) * Complex.I) μ :=
    (Integrable.ofReal (𝕜 := ℂ) (hXi.const_mul t)).mul_const Complex.I
  have hA : Integrable (fun ω => (1 : ℂ) + ((t * X ω : ℝ) : ℂ) * Complex.I) μ :=
    (integrable_const 1).add hL
  have hC : Integrable (fun ω => ((t ^ 2 * X ω ^ 2 / 2 : ℝ) : ℂ)) μ :=
    Integrable.ofReal (𝕜 := ℂ) ((hX2.const_mul (t ^ 2)).div_const 2)
  have hchar : charFun (μ.map X) t
      = ∫ ω, Complex.exp (((t * X ω : ℝ) : ℂ) * Complex.I) ∂μ := by
    rw [charFun_apply_real, integral_map hX.aemeasurable]
    · congr 1 with ω
      simp [Complex.ofReal_mul]
    · exact Continuous.aestronglyMeasurable (by fun_prop)
  have hpoly : ∫ ω, ((1 : ℂ) + ((t * X ω : ℝ) : ℂ) * Complex.I
      - ((t ^ 2 * X ω ^ 2 / 2 : ℝ) : ℂ)) ∂μ
      = 1 - ((t ^ 2 * (∫ ω, X ω ^ 2 ∂μ) / 2 : ℝ) : ℂ) := by
    rw [integral_sub hA hC, integral_add (integrable_const 1) hL, integral_mul_const,
      integral_complex_ofReal, integral_complex_ofReal, integral_const_mul, integral_div,
      integral_const_mul, h0]
    simp
  have hpi : Integrable (fun ω => (1 : ℂ) + ((t * X ω : ℝ) : ℂ) * Complex.I
      - ((t ^ 2 * X ω ^ 2 / 2 : ℝ) : ℂ)) μ := hA.sub hC
  rw [hchar, ← hpoly, ← integral_sub hfi hpi]
  refine (norm_integral_le_of_norm_le
    ((hX2.const_mul (t ^ 2)).const_mul (|t| * B * Real.exp (|t| * B))) ?_).trans_eq ?_
  · filter_upwards [hB] with ω h
    have key := Complex.norm_exp_sub_sum_le_norm_mul_exp (((t * X ω : ℝ) : ℂ) * Complex.I) 3
    have hsum : ∑ m ∈ Finset.range 3,
        (((t * X ω : ℝ) : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)
        = 1 + ((t * X ω : ℝ) : ℂ) * Complex.I - ((t ^ 2 * X ω ^ 2 / 2 : ℝ) : ℂ) := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero,
        Nat.factorial_one, Nat.factorial_two]
      push_cast
      linear_combination ((t : ℂ) * (X ω : ℂ)) ^ 2 / 2 * Complex.I_sq
    have hn : ‖((t * X ω : ℝ) : ℂ) * Complex.I‖ = |t| * |X ω| := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    rw [hsum, hn] at key
    have ha : |t| * |X ω| ≤ |t| * B := mul_le_mul_of_nonneg_left h (abs_nonneg t)
    have ha0 : 0 ≤ |t| * |X ω| := by positivity
    calc _ ≤ (|t| * |X ω|) ^ 3 * Real.exp (|t| * |X ω|) := key
      _ = (|t| * |X ω| * Real.exp (|t| * |X ω|)) * (t ^ 2 * X ω ^ 2) := by
          rw [show t ^ 2 * X ω ^ 2 = (|t| * |X ω|) ^ 2 by rw [mul_pow, sq_abs, sq_abs]]
          ring
      _ ≤ (|t| * B * Real.exp (|t| * B)) * (t ^ 2 * X ω ^ 2) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul ha (Real.exp_le_exp.2 ha) (Real.exp_pos _).le (ha0.trans ha)
  · rw [integral_const_mul, integral_const_mul]

/-- For `0 ≤ u ≤ d`, the Gaussian factor `e^{-u}` differs from `1 - u` by at most `d e^d u`. -/
private lemma gauss_factor_bound {u d : ℝ} (hu : 0 ≤ u) (hud : u ≤ d) :
    ‖Complex.exp ((-u : ℝ) : ℂ) - (1 - (u : ℂ))‖ ≤ d * Real.exp d * u := by
  have key := Complex.norm_exp_sub_sum_le_norm_mul_exp ((-u : ℝ) : ℂ) 2
  have hs : ∑ m ∈ Finset.range 2, ((-u : ℝ) : ℂ) ^ m / (m.factorial : ℂ) = 1 - (u : ℂ) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero,
      Nat.factorial_one]
    push_cast
    ring
  have hn : ‖((-u : ℝ) : ℂ)‖ = u := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg hu]
  rw [hs, hn] at key
  calc _ ≤ u ^ 2 * Real.exp u := key
    _ = (u * Real.exp u) * u := by ring
    _ ≤ (d * Real.exp d) * u :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hud (Real.exp_le_exp.2 hud) (Real.exp_pos u).le (hu.trans hud)) hu

/-- One row of the array: the characteristic function of the row sum is close to the Gaussian characteristic
function with the variance of the row, with an error proportional to the total variance. -/
private lemma row_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K : Type*} [Fintype K] (Z : K → Ω → ℝ) {B : ℝ} (hm : ∀ k, Measurable (Z k)) (hind : iIndepFun Z μ) (h0 : ∀ k, ∫ ω, Z k ω ∂μ = 0)
    (hB : ∀ k, ∀ᵐ ω ∂μ, |Z k ω| ≤ B) (t : ℝ) :
    ‖charFun (μ.map fun ω => ∑ k, Z k ω) t
        - Complex.exp ((-(t ^ 2 * (∑ k, ∫ ω, Z k ω ^ 2 ∂μ) / 2) : ℝ) : ℂ)‖
      ≤ (|t| * B * Real.exp (|t| * B) + t ^ 2 * B ^ 2 / 2 * Real.exp (t ^ 2 * B ^ 2 / 2) / 2)
        * (t ^ 2 * ∑ k, ∫ ω, Z k ω ^ 2 ∂μ) := by
  have hs0 : ∀ k, 0 ≤ ∫ ω, Z k ω ^ 2 ∂μ := fun _ => integral_nonneg fun _ => sq_nonneg _
  have hs : ∀ k, ∫ ω, Z k ω ^ 2 ∂μ ≤ B ^ 2 := by
    intro k
    calc ∫ ω, Z k ω ^ 2 ∂μ ≤ ∫ _, B ^ 2 ∂μ :=
          integral_mono_of_nonneg (Eventually.of_forall fun ω => sq_nonneg (Z k ω))
            (integrable_const _) (by
              filter_upwards [hB k] with ω h
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) h 2)
      _ = B ^ 2 := by simp
  have hexp : Complex.exp ((-(t ^ 2 * (∑ k, ∫ ω, Z k ω ^ 2 ∂μ) / 2) : ℝ) : ℂ)
      = ∏ k, Complex.exp ((-(t ^ 2 * (∫ ω, Z k ω ^ 2 ∂μ) / 2) : ℝ) : ℂ) := by
    rw [← Complex.exp_sum, ← Complex.ofReal_sum]
    congr 2
    rw [Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_div]
  rw [hind.charFun_map_fun_sum_eq_prod (fun k => (hm k).aemeasurable), Finset.prod_apply, hexp]
  have hprod := norm_prod_sub_prod_le Finset.univ (fun k => charFun (μ.map (Z k)) t)
    (fun k => Complex.exp ((-(t ^ 2 * (∫ ω, Z k ω ^ 2 ∂μ) / 2) : ℝ) : ℂ))
    (fun _ _ => norm_charFun_le_one _) (fun k _ => by
      show ‖Complex.exp _‖ ≤ 1
      rw [Complex.norm_exp_ofReal, Real.exp_le_one_iff, neg_nonpos]
      exact div_nonneg (mul_nonneg (sq_nonneg t) (hs0 k)) zero_le_two)
  refine hprod.trans ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have hud : t ^ 2 * (∫ ω, Z k ω ^ 2 ∂μ) / 2 ≤ t ^ 2 * B ^ 2 / 2 := by
    have := hs k
    gcongr
  have h1 := charFun_taylor_bound (hm k) (h0 k) (hB k) t
  have h2 := gauss_factor_bound (div_nonneg (mul_nonneg (sq_nonneg t) (hs0 k)) zero_le_two) hud
  rw [norm_sub_rev] at h2
  calc _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _
        (1 - ((t ^ 2 * (∫ ω, Z k ω ^ 2 ∂μ) / 2 : ℝ) : ℂ)) _
    _ ≤ _ := add_le_add h1 h2
    _ = _ := by ring

/-- The central limit theorem for arrays of independent centred variables bounded uniformly by
constants tending to zero, whose total variance converges to `v`. -/
theorem BoundedCLT_holds : BoundedCLT := by
  intro Ω _ P _ K _ Z b v hm hind h0 hbd hb hS
  refine TendstoInDistribution.of_tendsto_charFun
    (fun n => (Finset.measurable_fun_sum _ fun k _ => hm n k).aemeasurable) aemeasurable_id
    fun t => ?_
  have e : charFun (gaussianReal 0 v) t = Complex.exp ((-(t ^ 2 * v / 2) : ℝ) : ℂ) := by
    rw [charFun_gaussianReal]
    congr 1
    push_cast
    ring
  rw [Measure.map_id, e]
  have hrow := fun n => row_bound (Z n) (B := max (b n) 0) (hm n) (hind n) (h0 n)
    (fun k => (hbd n k).mono fun _ h => h.trans (le_max_left _ _)) t
  have hB : Tendsto (fun n => max (b n) 0) atTop (𝓝 0) := by
    simpa using hb.max (tendsto_const_nhds (x := (0 : ℝ)))
  have hc : Tendsto (fun n => |t| * max (b n) 0) atTop (𝓝 0) := by
    simpa using hB.const_mul |t|
  have hd : Tendsto (fun n => t ^ 2 * max (b n) 0 ^ 2 / 2) atTop (𝓝 0) := by
    simpa using ((hB.pow 2).const_mul (t ^ 2)).div_const 2
  have hbound : Tendsto (fun n => (|t| * max (b n) 0 * Real.exp (|t| * max (b n) 0)
      + t ^ 2 * max (b n) 0 ^ 2 / 2 * Real.exp (t ^ 2 * max (b n) 0 ^ 2 / 2) / 2)
      * (t ^ 2 * ∑ k, ∫ ω, Z n k ω ^ 2 ∂(P n))) atTop (𝓝 0) := by
    simpa using
      ((hc.mul hc.rexp).add ((hd.mul hd.rexp).div_const 2)).mul (hS.const_mul (t ^ 2))
  have h1 := squeeze_zero_norm hrow hbound
  have h2 : Tendsto
      (fun n => Complex.exp ((-(t ^ 2 * (∑ k, ∫ ω, Z n k ω ^ 2 ∂(P n)) / 2) : ℝ) : ℂ)) atTop (𝓝 (Complex.exp ((-(t ^ 2 * v / 2) : ℝ) : ℂ))) :=
    ((Complex.continuous_exp.comp Complex.continuous_ofReal).tendsto _).comp
      ((hS.const_mul (t ^ 2)).div_const 2).neg
  have h3 := h1.add h2
  simp only [sub_add_cancel, zero_add] at h3
  exact h3

end ArwInterface
