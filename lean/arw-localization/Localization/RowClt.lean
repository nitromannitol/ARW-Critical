/-
A central limit theorem for a row of independent centred variables with small fourth moments, by
characteristic functions, and the two facts that carry it to nearby variables.
-/
import Mathlib

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology BoundedContinuousFunction

namespace ArwLocalization

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The second order Taylor bound for `exp (i x)`, with a cubic error for every real `x`. -/
lemma norm_exp_I_taylor_le (x : ℝ) :
    ‖Complex.exp (Complex.I * x) - (1 + Complex.I * x - (x : ℂ) ^ 2 / 2)‖ ≤ 4 * |x| ^ 3 := by
  have hn : ‖Complex.I * (x : ℂ)‖ = |x| := by simp
  rcases le_or_gt |x| 1 with hx | hx
  · have h := Complex.exp_bound (x := Complex.I * x) (hn.le.trans hx) (n := 3) (by norm_num)
    have hs : ∑ m ∈ Finset.range 3, (Complex.I * (x : ℂ)) ^ m / m.factorial
        = 1 + Complex.I * x - (x : ℂ) ^ 2 / 2 := by
      simp [Finset.sum_range_succ, mul_pow, Complex.I_sq]
      ring
    rw [hs, hn] at h
    refine h.trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    norm_num [Nat.factorial]
  · have h1 : ‖Complex.exp (Complex.I * x)‖ = 1 := by
      rw [mul_comm]
      exact Complex.norm_exp_ofReal_mul_I x
    have h2 : ‖1 + Complex.I * x - (x : ℂ) ^ 2 / 2‖ ≤ 1 + |x| + |x| ^ 2 / 2 := by
      refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
      · rw [norm_one, hn]
      · simp
    refine (norm_sub_le _ _).trans ?_
    rw [h1]
    have h3 : (1 : ℝ) ≤ |x| ^ 3 := one_le_pow₀ hx.le
    have h4 : |x| ≤ |x| ^ 3 := le_self_pow₀ hx.le (by norm_num)
    have h5 : |x| ^ 2 ≤ |x| ^ 3 := pow_le_pow_right₀ hx.le (by norm_num)
    linarith

/-- Two products of complex numbers of norm at most one differ by at most the sum of the
differences of the factors. -/
lemma norm_prod_sub_prod_le_sum {ι : Type*} (s : Finset ι) {a b : ι → ℂ}
    (ha : ∀ i ∈ s, ‖a i‖ ≤ 1) (hb : ∀ i ∈ s, ‖b i‖ ≤ 1) :
    ‖(∏ i ∈ s, a i) - ∏ i ∈ s, b i‖ ≤ ∑ i ∈ s, ‖a i - b i‖ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons j s hj ih =>
    rw [Finset.prod_cons, Finset.prod_cons, Finset.sum_cons]
    have e : a j * ∏ i ∈ s, a i - b j * ∏ i ∈ s, b i
        = a j * ((∏ i ∈ s, a i) - ∏ i ∈ s, b i) + (a j - b j) * ∏ i ∈ s, b i := by ring
    have h1 : ‖∏ i ∈ s, b i‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _)
        fun i hi => hb i (Finset.mem_cons_of_mem hi)
    rw [e, add_comm ‖a j - b j‖]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (ha j (Finset.mem_cons_self _ _))).trans
        (ih (fun i hi => ha i (Finset.mem_cons_of_mem hi))
          fun i hi => hb i (Finset.mem_cons_of_mem hi))
    · rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) h1

/-- The square of the `L²` norm is the integral of the square. -/
lemma lpNorm_two_sq {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ) :
    lpNorm f 2 μ ^ 2 = ∫ ω, f ω ^ 2 ∂μ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top hf]
  have h : ∫ ω, ‖f ω‖ ^ (2 : ℝ≥0∞).toReal ∂μ = ∫ ω, f ω ^ 2 ∂μ :=
    integral_congr_ae (.of_forall fun ω => by
      simp [sq_abs])
  rw [h, ENNReal.toReal_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul
    (integral_nonneg fun ω => sq_nonneg _)]
  norm_num

/-- Rows of independent centred variables whose variances add up to `s` and whose fourth moments
add up to zero: the characteristic functions of the row sums tend to the Gaussian one. -/
lemma tendsto_row_charFun [IsProbabilityMeasure μ] {J : ℕ → Type*} [∀ n, Fintype (J n)]
    (X : ∀ n, J n → Ω → ℝ) (hm : ∀ n j, Measurable (X n j)) (hind : ∀ n, iIndepFun (X n) μ)
    (h4 : ∀ n j, MemLp (X n j) 4 μ) (h0 : ∀ n j, ∫ ω, X n j ω ∂μ = 0) (s : ℝ)
    (hvar : Filter.Tendsto (fun n => ∑ j, ∫ ω, X n j ω ^ 2 ∂μ) Filter.atTop (𝓝 s))
    (hfour : Filter.Tendsto (fun n => ∑ j, ∫ ω, X n j ω ^ 4 ∂μ) Filter.atTop (𝓝 0)) (t : ℝ) :
    Filter.Tendsto (fun n => ∫ ω, Complex.exp (Complex.I * (t * ∑ j, X n j ω : ℝ)) ∂μ)
      Filter.atTop (𝓝 (Complex.exp (-(t ^ 2 * s / 2 : ℝ)))) := by
  set φ : ∀ n, J n → ℂ := fun n j => ∫ ω, Complex.exp (Complex.I * (t * X n j ω : ℝ)) ∂μ with hφ
  set v : ∀ n, J n → ℝ := fun n j => ∫ ω, X n j ω ^ 2 ∂μ with hv
  set m4 : ∀ n, J n → ℝ := fun n j => ∫ ω, X n j ω ^ 4 ∂μ with hm4
  have hprod : ∀ n, ∫ ω, Complex.exp (Complex.I * (t * ∑ j, X n j ω : ℝ)) ∂μ = ∏ j, φ n j := by
    intro n
    have h1 : ∀ ω, Complex.exp (Complex.I * (t * ∑ j, X n j ω : ℝ))
        = ∏ j, Complex.exp (Complex.I * (t * X n j ω : ℝ)) := by
      intro ω
      rw [← Complex.exp_sum]
      push_cast
      rw [Finset.mul_sum, Finset.mul_sum]
    simp only [h1, hφ]
    have hg : Measurable fun x : ℝ => Complex.exp (Complex.I * (t * x : ℝ)) := by fun_prop
    exact ((hind n).comp (fun _ x => Complex.exp (Complex.I * (t * x : ℝ)))
      fun _ => hg).integral_fun_prod_eq_prod_integral
        fun j => (hg.comp (hm n j)).aestronglyMeasurable
  have hint : ∀ n j (k : ℕ), k ≤ 4 → Integrable (fun ω => X n j ω ^ k) μ := by
    intro n j k hk
    have h := ((h4 n j).mono_exponent (p := (k : ℝ≥0∞)) (by exact_mod_cast hk)).integrable_norm_pow'
    refine (integrable_norm_iff ((hm n j).pow_const k).aestronglyMeasurable).1 ?_
    simpa [norm_pow] using h
  have hsq : ∀ n j, v n j ^ 2 ≤ m4 n j := by
    intro n j
    have h2 : MemLp (fun ω => X n j ω ^ 2) 2 μ := by
      refine (memLp_two_iff_integrable_sq ((hm n j).pow_const 2).aestronglyMeasurable).2 ?_
      simpa [← pow_mul] using hint n j 4 le_rfl
    have h := variance_nonneg (fun ω => X n j ω ^ 2) μ
    rw [variance_eq_sub h2] at h
    simp only [Pi.pow_apply, ← pow_mul] at h
    exact sub_nonneg.1 h
  have hv0 : ∀ n j, 0 ≤ v n j := fun n j => integral_nonneg fun ω => sq_nonneg _
  have hφ1 : ∀ n j, ‖φ n j‖ ≤ 1 := by
    intro n j
    refine (norm_integral_le_of_norm_le_const (C := 1) (.of_forall fun ω => ?_)).trans (by simp)
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have he1 : ∀ n j, ‖Complex.exp (-(t ^ 2 * v n j / 2 : ℝ))‖ ≤ 1 := by
    intro n j
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    simp only [Complex.neg_re, Complex.ofReal_re, neg_nonpos]
    have := hv0 n j
    positivity
  have htaylor : ∀ n j (ε : ℝ), 0 < ε →
      ‖φ n j - (1 - (t ^ 2 * v n j / 2 : ℝ))‖ ≤ 2 * |t| ^ 3 * (ε * v n j + m4 n j / ε) := by
    intro n j ε hε
    have hX1 : Integrable (X n j) μ := by simpa using hint n j 1 (by norm_num)
    have hX2 := hint n j 2 (by norm_num)
    have hexp : Integrable (fun ω => Complex.exp (Complex.I * (t * X n j ω : ℝ))) μ := by
      refine Integrable.of_bound ?_ 1 (.of_forall fun ω => ?_)
      · exact (by fun_prop : Measurable fun ω =>
          Complex.exp (Complex.I * (t * X n j ω : ℝ))).aestronglyMeasurable
      · rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    have hlin : Integrable (fun ω => Complex.I * (t * X n j ω : ℝ)) μ :=
      ((hX1.const_mul t).ofReal).const_mul _
    have hquad : Integrable (fun ω => ((t * X n j ω : ℝ) : ℂ) ^ 2 / 2) μ := by
      have h := (((hX2.const_mul (t ^ 2)).ofReal (𝕜 := ℂ)).div_const 2)
      refine h.congr (.of_forall fun ω => ?_)
      change (((t ^ 2 * X n j ω ^ 2 : ℝ)) : ℂ) / 2 = ((t * X n j ω : ℝ) : ℂ) ^ 2 / 2
      rw [← Complex.ofReal_pow, mul_pow]
    have hpoly : Integrable (fun ω => 1 + Complex.I * (t * X n j ω : ℝ)
        - ((t * X n j ω : ℝ) : ℂ) ^ 2 / 2) μ := ((integrable_const 1).add hlin).sub hquad
    have hI : ∫ ω, (1 + Complex.I * (t * X n j ω : ℝ) - ((t * X n j ω : ℝ) : ℂ) ^ 2 / 2) ∂μ
        = (1 : ℂ) - ((t ^ 2 * v n j / 2 : ℝ) : ℂ) := by
      have hbase : Integrable (fun ω => (1 : ℂ) + Complex.I * (t * X n j ω : ℝ)) μ :=
        (integrable_const 1).add hlin
      rw [integral_sub hbase hquad,
        integral_add (integrable_const 1) hlin, integral_const_mul]
      have e1 : ∫ ω, ((t * X n j ω : ℝ) : ℂ) ∂μ = 0 := by
        rw [integral_complex_ofReal, integral_const_mul, h0, mul_zero, Complex.ofReal_zero]
      have e2 : ∫ ω, ((t * X n j ω : ℝ) : ℂ) ^ 2 / 2 ∂μ = ((t ^ 2 * v n j / 2 : ℝ) : ℂ) := by
        have : ∀ ω, ((t * X n j ω : ℝ) : ℂ) ^ 2 / 2 = ((t ^ 2 * X n j ω ^ 2 / 2 : ℝ) : ℂ) := by
          intro ω
          push_cast
          ring
        simp only [this]
        rw [integral_complex_ofReal, integral_div, integral_const_mul]
      rw [e1, e2]
      simp
    have hb : ∀ ω, ‖Complex.exp (Complex.I * (t * X n j ω : ℝ))
          - (1 + Complex.I * (t * X n j ω : ℝ) - ((t * X n j ω : ℝ) : ℂ) ^ 2 / 2)‖
        ≤ 2 * |t| ^ 3 * (ε * X n j ω ^ 2 + X n j ω ^ 4 / ε) := by
      intro ω
      refine (norm_exp_I_taylor_le _).trans ?_
      set x := X n j ω
      have h3 : |x| ^ 3 ≤ (ε * x ^ 2 + x ^ 4 / ε) / 2 := by
        have h2 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
        have h4' : x ^ 4 = |x| ^ 4 := (Even.pow_abs (by decide) x).symm
        have key : ε * |x| ^ 2 + |x| ^ 4 / ε - 2 * |x| ^ 3 = (ε * |x| - |x| ^ 2) ^ 2 / ε := by
          field_simp
          ring
        have : 0 ≤ (ε * |x| - |x| ^ 2) ^ 2 / ε := by positivity
        rw [h2, h4']
        linarith
      rw [abs_mul, mul_pow]
      calc 4 * (|t| ^ 3 * |x| ^ 3)
          ≤ 4 * (|t| ^ 3 * ((ε * x ^ 2 + x ^ 4 / ε) / 2)) := by gcongr
        _ = 2 * |t| ^ 3 * (ε * x ^ 2 + x ^ 4 / ε) := by ring
    have hbi : Integrable (fun ω => 2 * |t| ^ 3 * (ε * X n j ω ^ 2 + X n j ω ^ 4 / ε)) μ :=
      ((hX2.const_mul ε).add ((hint n j 4 le_rfl).div_const ε)).const_mul _
    have h := norm_integral_le_of_norm_le hbi (.of_forall hb)
    rw [integral_sub hexp hpoly, hI, integral_const_mul,
      integral_add (hX2.const_mul ε) ((hint n j 4 le_rfl).div_const ε), integral_const_mul,
      integral_div] at h
    exact h
  have hexpbound : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → ‖(1 - (x : ℂ)) - Complex.exp (-(x : ℂ))‖ ≤ x ^ 2 := by
    intro x hx hx1
    have h := Real.abs_exp_sub_one_sub_id_le (x := -x) (by rwa [abs_neg, abs_of_nonneg hx])
    have e : (1 - (x : ℂ)) - Complex.exp (-(x : ℂ))
        = ((-(Real.exp (-x) - 1 - -x) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_neg]
    simpa using h
  have hdiff : Filter.Tendsto (fun n => (∏ j, φ n j)
      - ∏ j, Complex.exp (-(t ^ 2 * v n j / 2 : ℝ))) Filter.atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have hε : ∃ ε : ℝ, 0 < ε ∧ 2 * |t| ^ 3 * ε * (|s| + 1) < δ / 2 := by
      refine ⟨δ / 2 / (2 * |t| ^ 3 * (|s| + 1) + 1), by positivity, ?_⟩
      have h1 : 0 ≤ 2 * |t| ^ 3 * (|s| + 1) := by positivity
      rw [show ∀ e : ℝ, 2 * |t| ^ 3 * e * (|s| + 1) = 2 * |t| ^ 3 * (|s| + 1) * e from
        fun e => by ring, mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    obtain ⟨ε, hε0, hεδ⟩ := hε
    have hsmall : Filter.Tendsto (fun n => (2 * |t| ^ 3 / ε + t ^ 4 / 4) * ∑ j, m4 n j)
        Filter.atTop (𝓝 0) := by simpa using hfour.const_mul (2 * |t| ^ 3 / ε + t ^ 4 / 4)
    have hsmall4 : Filter.Tendsto (fun n => t ^ 4 * ∑ j, m4 n j) Filter.atTop (𝓝 0) := by
      simpa using hfour.const_mul (t ^ 4)
    filter_upwards [hsmall.eventually_lt_const (half_pos hδ),
      hsmall4.eventually_lt_const one_pos,
      hvar.eventually_lt_const (show s < |s| + 1 by linarith [le_abs_self s])] with n h1 h2 h3
    have hx1 : ∀ j, t ^ 2 * v n j / 2 ≤ 1 := by
      intro j
      have hm40 : ∀ i, 0 ≤ m4 n i := fun i => (sq_nonneg _).trans (hsq n i)
      have h6 : v n j ^ 2 ≤ ∑ i, m4 n i :=
        (hsq n j).trans (Finset.single_le_sum (fun i _ => hm40 i) (Finset.mem_univ j))
      have h5 : (t ^ 2 * v n j) ^ 2 ≤ t ^ 4 * ∑ i, m4 n i := by
        have e : (t ^ 2 * v n j) ^ 2 = t ^ 4 * v n j ^ 2 := by ring
        have e4 : (0 : ℝ) ≤ t ^ 4 := Even.pow_nonneg (by decide) t
        rw [e]
        exact mul_le_mul_of_nonneg_left h6 e4
      have := hv0 n j
      nlinarith [sq_nonneg (t ^ 2 * v n j - 1)]
    have hterm : ∀ j, ‖φ n j - Complex.exp (-(t ^ 2 * v n j / 2 : ℝ))‖
        ≤ 2 * |t| ^ 3 * (ε * v n j + m4 n j / ε) + t ^ 4 / 4 * m4 n j := by
      intro j
      have h0x : 0 ≤ t ^ 2 * v n j / 2 := by
        have := hv0 n j
        positivity
      refine (norm_sub_le_norm_sub_add_norm_sub _ ((1 : ℂ) - ((t ^ 2 * v n j / 2 : ℝ) : ℂ)) _).trans
        (add_le_add (htaylor n j ε hε0) ((hexpbound _ h0x (hx1 j)).trans ?_))
      have e : (t ^ 2 * v n j / 2) ^ 2 = t ^ 4 / 4 * v n j ^ 2 := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_left (hsq n j) (by positivity)
    have hsum : ∑ j, ‖φ n j - Complex.exp (-(t ^ 2 * v n j / 2 : ℝ))‖
        ≤ 2 * |t| ^ 3 * ε * ∑ j, v n j + (2 * |t| ^ 3 / ε + t ^ 4 / 4) * ∑ j, m4 n j := by
      refine (Finset.sum_le_sum fun j _ => hterm j).trans_eq ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [dist_zero_right]
    refine (norm_prod_sub_prod_le_sum Finset.univ (fun j _ => hφ1 n j)
      (fun j _ => he1 n j)).trans_lt (hsum.trans_lt ?_)
    have h6 : 2 * |t| ^ 3 * ε * ∑ j, v n j ≤ 2 * |t| ^ 3 * ε * (|s| + 1) :=
      mul_le_mul_of_nonneg_left h3.le (by positivity)
    linarith
  have hlim : Filter.Tendsto (fun n => ∏ j, Complex.exp (-(t ^ 2 * v n j / 2 : ℝ)))
      Filter.atTop (𝓝 (Complex.exp (-(t ^ 2 * s / 2 : ℝ)))) := by
    have e : ∀ n, ∏ j, Complex.exp (-(t ^ 2 * v n j / 2 : ℝ))
        = Complex.exp (-(t ^ 2 * (∑ j, v n j) / 2 : ℝ)) := by
      intro n
      rw [← Complex.exp_sum]
      push_cast
      rw [Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_div]
    simp only [e]
    exact (Complex.continuous_exp.tendsto _).comp
      ((Complex.continuous_ofReal.tendsto _).comp
        ((hvar.const_mul (t ^ 2)).div_const 2)).neg
  simpa only [hprod, sub_add_cancel, zero_add] using hdiff.add hlim

/-- Variables that are close in mean have the same limit of characteristic functions. -/
lemma tendsto_charFun_of_close [IsProbabilityMeasure μ] (S Y : ℕ → Ω → ℝ)
    (hS : ∀ n, Measurable (S n)) (hY : ∀ n, Measurable (Y n))
    (hi : ∀ n, Integrable (fun ω => S n ω - Y n ω) μ)
    (hclose : Filter.Tendsto (fun n => ∫ ω, |S n ω - Y n ω| ∂μ) Filter.atTop (𝓝 0)) (t : ℝ)
    (L : ℂ) (h : Filter.Tendsto (fun n => ∫ ω, Complex.exp (Complex.I * (t * Y n ω : ℝ)) ∂μ)
      Filter.atTop (𝓝 L)) :
    Filter.Tendsto (fun n => ∫ ω, Complex.exp (Complex.I * (t * S n ω : ℝ)) ∂μ)
      Filter.atTop (𝓝 L) := by
  have hint : ∀ f : Ω → ℝ, Measurable f →
      Integrable (fun ω => Complex.exp (Complex.I * (t * f ω : ℝ))) μ := by
    intro f hf
    refine Integrable.of_bound ?_ 1 (.of_forall fun ω => ?_)
    · exact (by fun_prop : Measurable fun ω =>
        Complex.exp (Complex.I * (t * f ω : ℝ))).aestronglyMeasurable
    · rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hb : ∀ n, ‖(∫ ω, Complex.exp (Complex.I * (t * S n ω : ℝ)) ∂μ)
      - ∫ ω, Complex.exp (Complex.I * (t * Y n ω : ℝ)) ∂μ‖
      ≤ |t| * ∫ ω, |S n ω - Y n ω| ∂μ := by
    intro n
    rw [← integral_sub (hint _ (hS n)) (hint _ (hY n)), ← integral_const_mul]
    refine norm_integral_le_of_norm_le ((hi n).abs.const_mul _) (.of_forall fun ω => ?_)
    have e : Complex.exp (Complex.I * (t * S n ω : ℝ)) - Complex.exp (Complex.I * (t * Y n ω : ℝ))
        = Complex.exp (Complex.I * (t * Y n ω : ℝ))
          * (Complex.exp (Complex.I * (t * (S n ω - Y n ω) : ℝ)) - 1) := by
      rw [mul_sub, ← Complex.exp_add, mul_one]
      congr 2
      push_cast
      ring
    rw [e, norm_mul, mul_comm Complex.I (_ : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul,
      ← abs_mul]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  have h0 : Filter.Tendsto (fun n => (∫ ω, Complex.exp (Complex.I * (t * S n ω : ℝ)) ∂μ)
      - ∫ ω, Complex.exp (Complex.I * (t * Y n ω : ℝ)) ∂μ) Filter.atTop (𝓝 0) :=
    squeeze_zero_norm hb (by simpa using hclose.const_mul |t|)
  simpa only [sub_add_cancel, zero_add] using h0.add h

/-- Convergence of characteristic functions to the Gaussian one gives convergence of the integrals
of bounded continuous functions. -/
lemma tendsto_integral_of_charFun [IsProbabilityMeasure μ] (S : ℕ → Ω → ℝ)
    (hS : ∀ n, Measurable (S n)) (σ2 : ℝ≥0)
    (h : ∀ t : ℝ, Filter.Tendsto (fun n => ∫ ω, Complex.exp (Complex.I * (t * S n ω : ℝ)) ∂μ)
      Filter.atTop (𝓝 (Complex.exp (-(t ^ 2 * σ2 / 2 : ℝ))))) (f : ℝ →ᵇ ℝ) :
    Filter.Tendsto (fun n => ∫ ω, f (S n ω) ∂μ) Filter.atTop (𝓝 (∫ y, f y ∂gaussianReal 0 σ2)) := by
  have hp : ∀ n, IsProbabilityMeasure (μ.map (S n)) := fun n =>
    (Measure.isProbabilityMeasure_map_iff (hS n).aemeasurable).2 inferInstance
  let P : ℕ → ProbabilityMeasure ℝ := fun n => ⟨μ.map (S n), hp n⟩
  let ν : ProbabilityMeasure ℝ := ⟨gaussianReal 0 σ2, inferInstance⟩
  have hPν : Filter.Tendsto P Filter.atTop (𝓝 ν) := by
    refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun t => ?_
    have e1 : ∀ n, charFun (P n : Measure ℝ) t
        = ∫ ω, Complex.exp (Complex.I * (t * S n ω : ℝ)) ∂μ := by
      intro n
      change charFun (μ.map (S n)) t = _
      rw [charFun_apply_real, integral_map (hS n).aemeasurable
        (by fun_prop : AEStronglyMeasurable (fun x : ℝ => Complex.exp (t * x * Complex.I)) _)]
      congr 1 with ω
      push_cast
      ring_nf
    have e2 : charFun (ν : Measure ℝ) t = Complex.exp (-(t ^ 2 * σ2 / 2 : ℝ)) := by
      change charFun (gaussianReal 0 σ2) t = _
      rw [charFun_gaussianReal]
      congr 1
      push_cast
      ring
    simp only [e1, e2]
    exact h t
  have h2 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hPν f
  have e3 : ∀ n, ∫ y, f y ∂(P n : Measure ℝ) = ∫ ω, f (S n ω) ∂μ := fun n =>
    integral_map (hS n).aemeasurable f.continuous.aestronglyMeasurable
  have e4 : (ν : Measure ℝ) = gaussianReal 0 σ2 := rfl
  rw [e4] at h2
  simpa only [e3] using h2

end ArwLocalization
