/-
Lemma heat (ii), the local limit theorem of the walk.
-/
import DirectedSandpile.Defs

open MeasureTheory Filter Topology

namespace DirectedSandpile

open LatticeProb (Site unit)

variable {d : ℕ}

/-! ### The characteristic function on the torus -/

private noncomputable def local_clt_chi (d : ℕ) (θ : Fin d → ℝ) : ℝ :=
  (1 + 2 * ∑ j, Real.cos (θ j)) / (2 * (d : ℝ) + 1)

private def local_clt_box (d : ℕ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun _ => Set.Icc (-Real.pi) Real.pi

private noncomputable def local_clt_dot (θ : Fin d → ℝ) (y : Site d) : ℝ := ∑ j, θ j * (y j : ℝ)

private theorem local_clt_dot_add (θ : Fin d → ℝ) (y : Site d) (i : Fin d) :
    local_clt_dot θ (y + unit i) = local_clt_dot θ y + θ i := by
  simp [local_clt_dot, LatticeProb.unit, Pi.single_apply, mul_add, Finset.sum_add_distrib]

private theorem local_clt_dot_sub (θ : Fin d → ℝ) (y : Site d) (i : Fin d) :
    local_clt_dot θ (y - unit i) = local_clt_dot θ y - θ i := by
  simp [local_clt_dot, LatticeProb.unit, Pi.single_apply, mul_sub, Finset.sum_sub_distrib]

private theorem local_clt_one (n : ℤ) :
    ∫ t in Set.Icc (-Real.pi) Real.pi, Complex.exp (((t * n : ℝ) : ℂ) * Complex.I) =
      if n = 0 then (2 * Real.pi : ℂ) else 0 := by
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  split_ifs with h
  · subst h
    simp [two_mul]
  · have hc : (n : ℂ) * Complex.I ≠ 0 := by simp [h]
    have e : ∀ t : ℝ, Complex.exp (((t * n : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((n : ℂ) * Complex.I) * t) := fun t => by
      push_cast
      ring_nf
    simp_rw [e]
    rw [integral_exp_mul_complex hc, div_eq_zero_iff]
    left
    rw [sub_eq_zero]
    have h2 : (n : ℂ) * Complex.I * (Real.pi : ℂ) =
        (n : ℂ) * Complex.I * (-(Real.pi : ℂ)) + n * (2 * Real.pi * Complex.I) := by ring
    rw [Complex.ofReal_neg, h2, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private theorem local_clt_orth (y : Site d) :
    ∫ θ in local_clt_box d, Real.cos (local_clt_dot θ y) =
      if y = 0 then (2 * Real.pi) ^ d else 0 := by
  set f : (Fin d → ℝ) → ℂ := fun θ => ∏ j, Complex.exp (((θ j * y j : ℝ) : ℂ) * Complex.I)
    with hf
  have hre : ∀ θ, Real.cos (local_clt_dot θ y) = (f θ).re := by
    intro θ
    simp only [hf]
    rw [← Complex.exp_sum, ← Finset.sum_mul, ← Complex.ofReal_sum, Complex.exp_ofReal_mul_I_re]
    rfl
  have hint : IntegrableOn f (local_clt_box d) :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_compact
      (isCompact_univ_pi fun _ => isCompact_Icc)
  have e : ∫ θ in local_clt_box d, f θ = ∏ j, (if y j = 0 then (2 * Real.pi : ℂ) else 0) := by
    rw [local_clt_box, volume_pi, Measure.restrict_pi_pi, hf,
      integral_fintype_prod_eq_prod (fun j (t : ℝ) =>
        Complex.exp (((t * y j : ℝ) : ℂ) * Complex.I))]
    exact Finset.prod_congr rfl fun j _ => local_clt_one (y j)
  have h1 : ∫ θ in local_clt_box d, (f θ).re = (∫ θ in local_clt_box d, f θ).re :=
    integral_re hint
  simp_rw [hre]
  rw [h1, e]
  split_ifs with h
  · subst h
    have h2 : (∏ j : Fin d, (if (0 : Site d) j = 0 then (2 * Real.pi : ℂ) else 0)) =
        (((2 * Real.pi) ^ d : ℝ) : ℂ) := by simp
    rw [h2, Complex.ofReal_re]
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 h
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simpa using hj), Complex.zero_re]

/-- Fourier inversion. -/
private theorem local_clt_fourier (k : ℕ) (y : Site d) :
    walk d k y = ((2 * Real.pi) ^ d)⁻¹ *
      ∫ θ in local_clt_box d, local_clt_chi d θ ^ k * Real.cos (local_clt_dot θ y) := by
  induction k generalizing y with
  | zero =>
    simp only [pow_zero, one_mul, local_clt_orth, walk]
    split_ifs
    · rw [inv_mul_cancel₀ (by positivity)]
    · rw [mul_zero]
  | succ k ih =>
    have hint : ∀ z : Site d, IntegrableOn
        (fun θ => local_clt_chi d θ ^ k * Real.cos (local_clt_dot θ z)) (local_clt_box d) := by
      intro z
      refine (Continuous.continuousOn ?_).integrableOn_compact
        (isCompact_univ_pi fun _ => isCompact_Icc)
      unfold local_clt_chi local_clt_dot
      fun_prop
    have key : ∀ θ : Fin d → ℝ,
        local_clt_chi d θ ^ (k + 1) * Real.cos (local_clt_dot θ y) =
          (local_clt_chi d θ ^ k * Real.cos (local_clt_dot θ y) +
            ∑ i, (local_clt_chi d θ ^ k * Real.cos (local_clt_dot θ (y + unit i)) +
              local_clt_chi d θ ^ k * Real.cos (local_clt_dot θ (y - unit i)))) /
            (2 * (d : ℝ) + 1) := by
      intro θ
      have h : ∀ i, Real.cos (local_clt_dot θ (y + unit i)) +
          Real.cos (local_clt_dot θ (y - unit i)) =
          Real.cos (local_clt_dot θ y) * (2 * Real.cos (θ i)) := by
        intro i
        rw [local_clt_dot_add, local_clt_dot_sub, Real.cos_add, Real.cos_sub]
        ring
      simp_rw [← mul_add, h]
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, pow_succ, local_clt_chi]
      ring
    have hsum : ∫ θ in local_clt_box d, local_clt_chi d θ ^ (k + 1) *
          Real.cos (local_clt_dot θ y) =
        ((∫ θ in local_clt_box d, local_clt_chi d θ ^ k * Real.cos (local_clt_dot θ y)) +
          ∑ i, ((∫ θ in local_clt_box d,
              local_clt_chi d θ ^ k * Real.cos (local_clt_dot θ (y + unit i))) +
            ∫ θ in local_clt_box d,
              local_clt_chi d θ ^ k * Real.cos (local_clt_dot θ (y - unit i)))) /
          (2 * (d : ℝ) + 1) := by
      simp_rw [key]
      rw [integral_div, integral_add (hint y)
          (integrable_finsetSum _ fun i _ => (hint _).fun_add (hint _)),
        integral_finsetSum _ fun i _ => (hint _).fun_add (hint _)]
      simp_rw [integral_add (hint _) (hint _)]
    rw [hsum]
    simp only [walk, nbr, ih]
    rw [← mul_div_assoc, mul_add, Finset.mul_sum]
    simp only [mul_add]

private theorem local_clt_chi_le (hd : 1 ≤ d) (θ : Fin d → ℝ) (hθ : θ ∈ local_clt_box d) :
    |local_clt_chi d θ| ≤
      Real.exp (-(2 / (Real.pi ^ 2 * d * (2 * d + 1)) * ∑ j, θ j ^ 2)) := by
  set c : ℝ := 2 / (Real.pi ^ 2 * d * (2 * d + 1)) with hc
  set s : ℝ := ∑ j, θ j ^ 2 with hs
  have hθ' : ∀ j, |θ j| ≤ Real.pi := fun j => abs_le.2 (hθ j (Set.mem_univ _))
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hπ := Real.pi_pos
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hsle : s ≤ Real.pi ^ 2 * d := by
    have h := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
      show θ j ^ 2 ≤ Real.pi ^ 2 from sq_le_sq' (abs_le.1 (hθ' j)).1 (abs_le.1 (hθ' j)).2
    simpa [mul_comm] using h
  have hcos : ∑ j, Real.cos (θ j) ≤ d - 2 / Real.pi ^ 2 * s := by
    have h := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
      Real.cos_le_one_sub_mul_cos_sq (hθ' j)
    simpa [Finset.sum_sub_distrib, ← Finset.mul_sum, hs] using h
  have hcos' : -(d : ℝ) ≤ ∑ j, Real.cos (θ j) := by
    have h := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => Real.neg_one_le_cos (θ j)
    simpa using h
  have hN : (0 : ℝ) < 2 * d + 1 := by positivity
  have hcs : c * s * (2 * d + 1) ≤ 2 := by
    calc c * s * (2 * d + 1) ≤ c * (Real.pi ^ 2 * d) * (2 * d + 1) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsle (by positivity)) hN.le
      _ = 2 := by
          rw [hc]
          have : (d : ℝ) ≠ 0 := by positivity
          field_simp
  have hcs' : c * s * (2 * d + 1) ≤ 4 / Real.pi ^ 2 * s := by
    have h1 : c * (2 * d + 1) ≤ 4 / Real.pi ^ 2 := by
      have h2 : c * (2 * d + 1) = 2 / Real.pi ^ 2 / d := by
        rw [hc]
        have : (d : ℝ) ≠ 0 := by positivity
        field_simp
      rw [h2]
      refine (div_le_self (by positivity) hd').trans ?_
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    calc c * s * (2 * d + 1) = c * (2 * d + 1) * s := by ring
      _ ≤ 4 / Real.pi ^ 2 * s := mul_le_mul_of_nonneg_right h1 hs0
  refine le_trans ?_ (Real.one_sub_le_exp_neg (c * s))
  have e4 : 4 / Real.pi ^ 2 * s = 2 * (2 / Real.pi ^ 2 * s) := by ring
  rw [abs_le, local_clt_chi, le_div_iff₀ hN, div_le_iff₀ hN]
  constructor <;> nlinarith

/-! ### The Gaussian integral -/

private theorem local_clt_gauss1 (a x : ℝ) (ha : 0 < a) :
    ∫ t : ℝ, Complex.exp (Complex.I * x * t) * Complex.exp (-(a : ℂ) * (t : ℂ) ^ 2) =
      ((Real.sqrt (Real.pi / a) * Real.exp (-x ^ 2 / (4 * a)) : ℝ) : ℂ) := by
  rw [fourierIntegral_gaussian (by simpa using ha) (x : ℂ), Real.sqrt_eq_rpow,
    Complex.ofReal_mul, Complex.ofReal_cpow (by positivity)]
  push_cast
  rfl

private theorem local_clt_gauss (a : ℝ) (ha : 0 < a) (x : Fin d → ℝ) :
    ∫ ξ : Fin d → ℝ, Real.exp (-a * ∑ j, ξ j ^ 2) * Real.cos (∑ j, ξ j * x j) =
      Real.sqrt (Real.pi / a) ^ d * Real.exp (-(∑ j, x j ^ 2) / (4 * a)) := by
  set g : Fin d → ℝ → ℂ := fun j t =>
    Complex.exp (Complex.I * (x j) * t) * Complex.exp (-(a : ℂ) * (t : ℂ) ^ 2) with hg
  have hre : ∀ ξ : Fin d → ℝ,
      Real.exp (-a * ∑ j, ξ j ^ 2) * Real.cos (∑ j, ξ j * x j) = (∏ j, g j (ξ j)).re := by
    intro ξ
    have e : ∏ j, g j (ξ j) = Complex.exp (((-a * ∑ j, ξ j ^ 2 : ℝ) : ℂ) +
        ((∑ j, ξ j * x j : ℝ) : ℂ) * Complex.I) := by
      simp only [hg, ← Complex.exp_add]
      rw [← Complex.exp_sum]
      congr 1
      push_cast
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e, Complex.exp_re]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_re, Complex.I_im, mul_zero,
      mul_one, add_zero, zero_add]
  have hg1 : ∀ j, Integrable (g j) := by
    intro j
    refine (integrable_exp_neg_mul_sq ha).mono'
      (Continuous.aestronglyMeasurable (by simp only [hg]; fun_prop))
      (Eventually.of_forall fun t => le_of_eq ?_)
    simp [hg, Complex.norm_exp, ← Complex.ofReal_pow]
  have hint : Integrable (fun ξ : Fin d → ℝ => ∏ j, g j (ξ j)) := Integrable.fintype_prod hg1
  have h1 : ∫ ξ : Fin d → ℝ, (∏ j, g j (ξ j)).re = (∫ ξ : Fin d → ℝ, ∏ j, g j (ξ j)).re :=
    integral_re hint
  have h2 : ∫ ξ : Fin d → ℝ, ∏ j, g j (ξ j) = ∏ j, ∫ t, g j t :=
    integral_fintype_prod_volume_eq_prod g
  have h3 : ∀ j, ∫ t, g j t =
      ((Real.sqrt (Real.pi / a) * Real.exp (-x j ^ 2 / (4 * a)) : ℝ) : ℂ) :=
    fun j => local_clt_gauss1 a (x j) ha
  simp_rw [hre]
  rw [h1, h2, Finset.prod_congr rfl fun j _ => h3 j, ← Complex.ofReal_prod, Complex.ofReal_re,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum, ← Finset.sum_neg_distrib, Finset.sum_div]

/-! ### The pointwise limit -/

private theorem local_clt_cos_limit (x : ℝ) :
    Tendsto (fun k : ℕ => (k : ℝ) * (1 - Real.cos ((Real.sqrt k)⁻¹ * x))) atTop
      (𝓝 (x ^ 2 / 2)) := by
  have h0 : Tendsto (fun k : ℕ => (Real.sqrt k)⁻¹ * x / 2) atTop (𝓝 0) := by
    have h := ((tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).mul_const x).div_const 2
    simpa using h
  have h1 : Tendsto (fun k : ℕ => Real.sinc ((Real.sqrt k)⁻¹ * x / 2) ^ 2 * (x ^ 2 / 2)) atTop
      (𝓝 (x ^ 2 / 2)) := by
    have h := (((Real.continuous_sinc.tendsto 0).comp h0).pow 2).mul_const (x ^ 2 / 2)
    simpa using h
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hsin : ∀ u : ℝ, Real.sin u = Real.sinc u * u := by
    intro u
    rcases eq_or_ne u 0 with h | h
    · simp [h]
    · rw [Real.sinc_of_ne_zero h, div_mul_cancel₀ _ h]
  set t : ℝ := (Real.sqrt k)⁻¹ * x with ht
  have hcos : 1 - Real.cos t = 2 * Real.sin (t / 2) ^ 2 := by
    rw [Real.sin_sq_eq_half_sub, show 2 * (t / 2) = t by ring]
    ring
  have htt : t ^ 2 = x ^ 2 / k := by
    rw [ht, mul_pow, inv_pow, Real.sq_sqrt hk0.le]
    ring
  rw [hcos, hsin (t / 2), mul_pow, div_pow t 2, htt]
  have := hk0.ne'
  field_simp

private theorem local_clt_chi_limit (ξ : Fin d → ℝ) :
    Tendsto (fun k : ℕ => local_clt_chi d ((Real.sqrt k)⁻¹ • ξ) ^ k) atTop
      (𝓝 (Real.exp (-(2 * (d : ℝ) + 1)⁻¹ * ∑ j, ξ j ^ 2))) := by
  have hN : (2 * (d : ℝ) + 1) ≠ 0 := by positivity
  set g : ℕ → ℝ := fun k => local_clt_chi d ((Real.sqrt k)⁻¹ • ξ) - 1 with hg
  have hlim : Tendsto (fun k : ℕ => (k : ℝ) * g k) atTop
      (𝓝 (-(2 * (d : ℝ) + 1)⁻¹ * ∑ j, ξ j ^ 2)) := by
    have h := (tendsto_finsetSum Finset.univ fun j (_ : j ∈ Finset.univ) =>
      local_clt_cos_limit (ξ j)).const_mul (-(2 * (2 * (d : ℝ) + 1)⁻¹))
    have e : -(2 * (2 * (d : ℝ) + 1)⁻¹) * ∑ j, ξ j ^ 2 / 2 =
        -(2 * (d : ℝ) + 1)⁻¹ * ∑ j, ξ j ^ 2 := by
      rw [← Finset.sum_div]
      ring
    rw [e] at h
    refine h.congr fun k => ?_
    have e2 : g k = -(2 * (2 * (d : ℝ) + 1)⁻¹) *
        ∑ j, (1 - Real.cos ((Real.sqrt k)⁻¹ * ξ j)) := by
      simp only [hg, local_clt_chi, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      field_simp
      ring
    rw [e2, ← Finset.mul_sum]
    ring
  refine (Real.tendsto_one_add_pow_exp_of_tendsto hlim).congr fun k => ?_
  simp only [hg, add_sub_cancel]

/-! ### The result -/

theorem local_clt (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ y : Site d,
      |(k : ℝ) ^ ((d : ℝ) / 2) * walk d k y - gaussG d ((Real.sqrt k)⁻¹ • toRd y)| ≤ ε := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set a : ℝ := (2 * (d : ℝ) + 1)⁻¹ with ha
  set c : ℝ := 2 / (Real.pi ^ 2 * d * (2 * d + 1)) with hc
  have ha0 : 0 < a := by positivity
  have hc0 : 0 < c := by
    have := Real.pi_pos
    have : (0 : ℝ) < d := by linarith
    positivity
  set F : ℕ → (Fin d → ℝ) → ℝ := fun k ξ =>
    (local_clt_box d).indicator (fun θ => local_clt_chi d θ ^ k) ((Real.sqrt k)⁻¹ • ξ) with hF
  set G : (Fin d → ℝ) → ℝ := fun ξ => Real.exp (-a * ∑ j, ξ j ^ 2) with hG
  have hgi : ∀ b : ℝ, 0 < b → Integrable (fun ξ : Fin d → ℝ => Real.exp (-b * ∑ j, ξ j ^ 2)) := by
    intro b hb
    have h : Integrable (fun ξ : Fin d → ℝ => ∏ j, Real.exp (-b * ξ j ^ 2)) :=
      Integrable.fintype_prod fun _ => integrable_exp_neg_mul_sq hb
    refine h.congr (Eventually.of_forall fun ξ => ?_)
    simp only [Finset.mul_sum, Real.exp_sum]
  have hbox : MeasurableSet (local_clt_box d) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hchim : ∀ k : ℕ, Measurable fun θ : Fin d → ℝ => local_clt_chi d θ ^ k := by
    intro k
    refine Continuous.measurable ?_
    unfold local_clt_chi
    fun_prop
  have hFm : ∀ k, Measurable (F k) := fun k =>
    ((hchim k).indicator hbox).comp (measurable_const_smul ((Real.sqrt k)⁻¹))
  have hFb : ∀ k : ℕ, 1 ≤ k → ∀ ξ, |F k ξ| ≤ Real.exp (-c * ∑ j, ξ j ^ 2) := by
    intro k hk ξ
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    simp only [hF]
    by_cases h : (Real.sqrt k)⁻¹ • ξ ∈ local_clt_box d
    · rw [Set.indicator_of_mem h]
      have h1 := pow_le_pow_left₀ (abs_nonneg _) (local_clt_chi_le hd _ h) k
      rw [← abs_pow, ← Real.exp_nat_mul] at h1
      refine h1.trans (le_of_eq (congrArg Real.exp ?_))
      have e : ∑ j, ((Real.sqrt k)⁻¹ • ξ) j ^ 2 = (∑ j, ξ j ^ 2) / k := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow, Real.sq_sqrt hk0.le]
        ring
      rw [e, ← hc]
      have := hk0.ne'
      field_simp
    · rw [Set.indicator_of_notMem h, abs_zero]
      exact (Real.exp_pos _).le
  have hlim : Tendsto (fun k => ∫ ξ, |F k ξ - G ξ|) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _ : Fin d → ℝ, (0 : ℝ) := by rw [integral_zero]
    rw [h0]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun ξ => Real.exp (-c * ∑ j, ξ j ^ 2) + G ξ)
      (Eventually.of_forall fun k => (((hFm k).sub (by simp only [hG]; fun_prop)).norm
        ).aestronglyMeasurable) ?_ ((hgi c hc0).add (hgi a ha0)) (Eventually.of_forall fun ξ => ?_)
    · filter_upwards [eventually_ge_atTop 1] with k hk
      refine Eventually.of_forall fun ξ => ?_
      rw [Real.norm_eq_abs, abs_abs]
      refine (abs_sub _ _).trans (add_le_add (hFb k hk ξ) (le_of_eq ?_))
      exact abs_of_pos (Real.exp_pos _)
    · have h1 : Tendsto (fun k => F k ξ) atTop (𝓝 (G ξ)) := by
        have hmem : ∀ᶠ k : ℕ in atTop, (Real.sqrt k)⁻¹ • ξ ∈ local_clt_box d := by
          have h2 : Tendsto (fun k : ℕ => (Real.sqrt k)⁻¹ • ξ) atTop (𝓝 0) := by
            have h3 := (tendsto_inv_atTop_zero.comp
              (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).smul_const ξ
            simpa using h3
          refine h2.eventually_mem (set_pi_mem_nhds Set.finite_univ fun j _ => ?_)
          exact Icc_mem_nhds (by simpa using Real.pi_pos) (by simpa using Real.pi_pos)
        refine (local_clt_chi_limit ξ).congr' ?_
        filter_upwards [hmem] with k hk
        simp only [hF, Set.indicator_of_mem hk]
      simpa using (h1.sub_const (G ξ)).abs
  filter_upwards [hlim.eventually_le_const
    (show (0 : ℝ) < ε * (2 * Real.pi) ^ d by have := Real.pi_pos; positivity),
    eventually_ge_atTop 1] with k hk hk1 y
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hπ := Real.pi_pos
  set x : Fin d → ℝ := fun j => (Real.sqrt k)⁻¹ * (y j : ℝ) with hx
  have hpow : ∀ s : ℝ, 0 ≤ s → Real.sqrt s ^ d = s ^ ((d : ℝ) / 2) := by
    intro s hs
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hs]
    congr 1
    ring
  have h1 : (k : ℝ) ^ ((d : ℝ) / 2) * walk d k y =
      ((2 * Real.pi) ^ d)⁻¹ * ∫ ξ, F k ξ * Real.cos (∑ j, ξ j * x j) := by
    set h : (Fin d → ℝ) → ℝ := (local_clt_box d).indicator
      (fun θ => local_clt_chi d θ ^ k * Real.cos (local_clt_dot θ y)) with hh
    have h2 : ∀ ξ : Fin d → ℝ, h ((Real.sqrt k)⁻¹ • ξ) = F k ξ * Real.cos (∑ j, ξ j * x j) := by
      intro ξ
      have e : local_clt_dot ((Real.sqrt k)⁻¹ • ξ) y = ∑ j, ξ j * x j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [hx, Pi.smul_apply, smul_eq_mul]
        ring
      simp only [hh, hF]
      by_cases hm : (Real.sqrt k)⁻¹ • ξ ∈ local_clt_box d
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm, e]
      · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, zero_mul]
    have h3 := Measure.integral_comp_inv_smul_of_nonneg volume h (Real.sqrt_nonneg k)
    simp_rw [h2] at h3
    rw [Module.finrank_fin_fun, smul_eq_mul, hh, integral_indicator hbox,
      hpow k hk0.le] at h3
    rw [h3, local_clt_fourier]
    ring
  have h2 : gaussG d ((Real.sqrt k)⁻¹ • toRd y) =
      ((2 * Real.pi) ^ d)⁻¹ * ∫ ξ, G ξ * Real.cos (∑ j, ξ j * x j) := by
    have hnorm : ‖(Real.sqrt k)⁻¹ • toRd y‖ ^ 2 = ∑ j, x j ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact Finset.sum_congr rfl fun j _ => by simp [toRd, hx]
    set s : ℝ := (2 * (d : ℝ) + 1) / (4 * Real.pi) with hs
    have hs0 : 0 ≤ s := by positivity
    have e1 : Real.sqrt (Real.pi / a) = 2 * Real.pi * Real.sqrt s := by
      have e2 : Real.pi / a = (2 * Real.pi) ^ 2 * s := by
        rw [ha, hs, div_inv_eq_mul]
        field_simp
        ring
      rw [e2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have e3 : -(∑ j, x j ^ 2) / (4 * a) = -(2 * (d : ℝ) + 1) * (∑ j, x j ^ 2) / 4 := by
      rw [ha]
      have : (2 * (d : ℝ) + 1) ≠ 0 := by positivity
      field_simp
    simp only [hG]
    rw [local_clt_gauss a ha0 x, e1, e3, mul_pow (2 * Real.pi) (Real.sqrt s), hpow s hs0, gaussG, hnorm, ← hs]
    have : (2 * Real.pi) ^ d ≠ 0 := by positivity
    field_simp
  have hFi : Integrable (F k) :=
    (hgi c hc0).mono' (hFm k).aestronglyMeasurable
      (Eventually.of_forall fun ξ => hFb k hk1 ξ)
  have hGi : Integrable G := hgi a ha0
  have hcosm : AEStronglyMeasurable (fun ξ : Fin d → ℝ => Real.cos (∑ j, ξ j * x j)) volume :=
    Continuous.aestronglyMeasurable (by fun_prop)
  have hcosb : ∀ᵐ ξ : Fin d → ℝ, ‖Real.cos (∑ j, ξ j * x j)‖ ≤ 1 :=
    Eventually.of_forall fun ξ => Real.abs_cos_le_one _
  have i1 : Integrable (fun ξ => F k ξ * Real.cos (∑ j, ξ j * x j)) :=
    hFi.mul_bdd hcosm hcosb
  have i2 : Integrable (fun ξ => G ξ * Real.cos (∑ j, ξ j * x j)) := hGi.mul_bdd hcosm hcosb
  rw [h1, h2, ← mul_sub, ← integral_sub i1 i2, abs_mul, abs_of_pos (by positivity),
    inv_mul_le_iff₀ (by positivity), mul_comm _ ε]
  refine (abs_integral_le_integral_abs.trans
    (integral_mono (i1.sub i2).abs (hFi.sub hGi).abs fun ξ => ?_)).trans hk
  simp only [Pi.sub_apply, ← sub_mul, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

end DirectedSandpile
