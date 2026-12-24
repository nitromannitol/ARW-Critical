-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
eq:decomp (l.213, proof l.231-244).  The two series `S_2`, `S_4` come from the
expansion of the cotangent and its derivatives; then the two terms of eq:kernel
are integrated.
-/
import D4.Pieces.Scales

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap FourierTransform

namespace D4

/-- Real values of `∑ (z + n)^{-(k+1)}` from the values on the upper half plane. -/
private lemma S05_decomp_limit (k : ℕ) (hk : 1 ≤ k) (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (g : ℂ → ℂ) (hg : ContinuousAt g x)
    (h : ∀ z : ℂ, 0 < z.im → ∑' n : ℤ, 1 / (z + n) ^ (k + 1) = g z) :
    ∑' n : ℤ, 1 / ((x : ℂ) + n) ^ (k + 1) = g x := by
  obtain ⟨z, hz⟩ : ∃ z : ℕ → ℂ, ∀ m, z m = (x : ℂ) + ((1 / ((m : ℝ) + 1) : ℝ) : ℂ) * Complex.I :=
    ⟨_, fun m => rfl⟩
  have hzim : ∀ m, 0 < (z m).im := by
    intro m
    rw [hz]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
    positivity
  have hzre : ∀ (m : ℕ) (n : ℤ), (z m + n).re = x + n := by
    intro m n
    rw [hz]
    simp
  have hzx : Tendsto z atTop (𝓝 (x : ℂ)) := by
    have h1 : Tendsto (fun m : ℕ => ((1 / ((m : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 := (tendsto_const_nhds (x := (x : ℂ))).add (h1.mul_const Complex.I)
    rw [Complex.ofReal_zero, zero_mul, add_zero] at h2
    exact h2.congr fun m => (hz m).symm
  have hne : ∀ n : ℤ, x + n ≠ 0 := by
    intro n h0
    have h1 : (n : ℝ) = -x := by linarith
    have h2 : (-1 : ℝ) < n := by linarith
    have h3 : (n : ℝ) < 0 := by linarith
    have h4 : (-1 : ℤ) < n := by exact_mod_cast h2
    have h5 : n < 0 := by exact_mod_cast h3
    omega
  have hsum : Summable (fun n : ℤ => 1 / |(n : ℝ) + x| ^ (k + 1)) := by
    have h1 := (Real.summable_one_div_int_add_rpow x ((k + 1 : ℕ) : ℝ)).2
      (by exact_mod_cast (show 1 < k + 1 by omega))
    simpa only [Real.rpow_natCast] using h1
  have hlim : Tendsto (fun m => ∑' n : ℤ, 1 / (z m + n) ^ (k + 1)) atTop
      (𝓝 (∑' n : ℤ, 1 / ((x : ℂ) + n) ^ (k + 1))) := by
    refine tendsto_tsum_of_dominated_convergence hsum (fun n => ?_) (Eventually.of_forall ?_)
    · have h0 : ((x : ℂ) + n) ≠ 0 := by exact_mod_cast hne n
      exact tendsto_const_nhds.div ((hzx.add_const _).pow _) (pow_ne_zero _ h0)
    · intro m n
      rw [norm_div, norm_one, norm_pow]
      have h1 : |(n : ℝ) + x| ≤ ‖z m + n‖ := by
        rw [add_comm, ← hzre m n]
        exact Complex.abs_re_le_norm _
      have h2 : 0 < |(n : ℝ) + x| := abs_pos.2 (by rw [add_comm]; exact hne n)
      exact one_div_le_one_div_of_le (pow_pos h2 _) (pow_le_pow_left₀ h2.le h1 _)
  have hlim2 : Tendsto (fun m => ∑' n : ℤ, 1 / (z m + n) ^ (k + 1)) atTop (𝓝 (g x)) := by
    have h1 := hg.tendsto.comp hzx
    exact h1.congr fun m => (h (z m) (hzim m)).symm
  exact tendsto_nhds_unique hlim hlim2

private lemma S05_decomp_sin_ne {z : ℂ} (hz : 0 < z.im) : Complex.sin (Real.pi * z) ≠ 0 := by
  rw [Complex.sin_ne_zero_iff]
  intro k h
  have h1 := congrArg Complex.im h
  have h2 : ((k : ℂ) * (Real.pi : ℂ)).im = 0 := by simp
  rw [Complex.im_ofReal_mul, h2] at h1
  exact (mul_pos Real.pi_pos hz).ne' h1

/-- The first three derivatives of `π cot (π z)` on the upper half plane. -/
private lemma S05_decomp_derivs :
    ∀ z : ℂ, 0 < z.im →
      iteratedDeriv 1 (fun w : ℂ => Real.pi * Complex.cot (Real.pi * w)) z
          = -(Real.pi : ℂ) ^ 2 / Complex.sin (Real.pi * z) ^ 2 ∧
      iteratedDeriv 3 (fun w : ℂ => Real.pi * Complex.cot (Real.pi * w)) z
          = -2 * (Real.pi : ℂ) ^ 4 *
              (Complex.sin (Real.pi * z) ^ 2 + 3 * Complex.cos (Real.pi * z) ^ 2)
              / Complex.sin (Real.pi * z) ^ 4 := by
  have hopen : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have hsin : ∀ w : ℂ, HasDerivAt (fun v : ℂ => Complex.sin (Real.pi * v))
      (Complex.cos (Real.pi * w) * Real.pi) w := by
    intro w
    have h1 : HasDerivAt (fun v : ℂ => (Real.pi : ℂ) * v) (Real.pi : ℂ) w := by
      simpa using (hasDerivAt_id w).const_mul (Real.pi : ℂ)
    exact (Complex.hasDerivAt_sin _).comp w h1
  have hcos : ∀ w : ℂ, HasDerivAt (fun v : ℂ => Complex.cos (Real.pi * v))
      (-Complex.sin (Real.pi * w) * Real.pi) w := by
    intro w
    have h1 : HasDerivAt (fun v : ℂ => (Real.pi : ℂ) * v) (Real.pi : ℂ) w := by
      simpa using (hasDerivAt_id w).const_mul (Real.pi : ℂ)
    exact (Complex.hasDerivAt_cos _).comp w h1
  have d1 : ∀ w : ℂ, 0 < w.im → HasDerivAt (fun v : ℂ => Real.pi * Complex.cot (Real.pi * v))
      (-(Real.pi : ℂ) ^ 2 / Complex.sin (Real.pi * w) ^ 2) w := by
    intro w hw
    have hs := S05_decomp_sin_ne hw
    have h1 := ((hcos w).div (hsin w) hs).const_mul (Real.pi : ℂ)
    have e : (fun v : ℂ => Real.pi * Complex.cot (Real.pi * v))
        = fun v : ℂ => Real.pi * (Complex.cos (Real.pi * v) / Complex.sin (Real.pi * v)) := by
      funext v
      rw [Complex.cot_eq_cos_div_sin]
    rw [e]
    refine h1.congr_deriv ?_
    have h2 := Complex.sin_sq_add_cos_sq (Real.pi * w)
    field_simp
    linear_combination (-1 : ℂ) * h2
  have d2 : ∀ w : ℂ, 0 < w.im → HasDerivAt
      (fun v : ℂ => -(Real.pi : ℂ) ^ 2 / Complex.sin (Real.pi * v) ^ 2)
      (2 * (Real.pi : ℂ) ^ 3 * Complex.cos (Real.pi * w) / Complex.sin (Real.pi * w) ^ 3) w := by
    intro w hw
    have hs := S05_decomp_sin_ne hw
    have h1 := (hasDerivAt_const w (-(Real.pi : ℂ) ^ 2)).div ((hsin w).pow 2) (pow_ne_zero 2 hs)
    refine h1.congr_deriv ?_
    simp only [Pi.pow_apply]
    field_simp
    push_cast
    ring
  have d3 : ∀ w : ℂ, 0 < w.im → HasDerivAt
      (fun v : ℂ => 2 * (Real.pi : ℂ) ^ 3 * Complex.cos (Real.pi * v)
        / Complex.sin (Real.pi * v) ^ 3)
      (-2 * (Real.pi : ℂ) ^ 4 *
        (Complex.sin (Real.pi * w) ^ 2 + 3 * Complex.cos (Real.pi * w) ^ 2)
        / Complex.sin (Real.pi * w) ^ 4) w := by
    intro w hw
    have hs := S05_decomp_sin_ne hw
    have h1 := ((hcos w).const_mul (2 * (Real.pi : ℂ) ^ 3)).div ((hsin w).pow 3) (pow_ne_zero 3 hs)
    refine h1.congr_deriv ?_
    simp only [Pi.pow_apply]
    field_simp
    push_cast
    ring
  have e1 : ∀ w : ℂ, 0 < w.im →
      deriv (fun v : ℂ => Real.pi * Complex.cot (Real.pi * v)) w
        = -(Real.pi : ℂ) ^ 2 / Complex.sin (Real.pi * w) ^ 2 := fun w hw => (d1 w hw).deriv
  have e2 : ∀ w : ℂ, 0 < w.im →
      deriv (deriv (fun v : ℂ => Real.pi * Complex.cot (Real.pi * v))) w
        = 2 * (Real.pi : ℂ) ^ 3 * Complex.cos (Real.pi * w) / Complex.sin (Real.pi * w) ^ 3 := by
    intro w hw
    have h1 : deriv (fun v : ℂ => Real.pi * Complex.cot (Real.pi * v))
        =ᶠ[𝓝 w] fun v => -(Real.pi : ℂ) ^ 2 / Complex.sin (Real.pi * v) ^ 2 :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hw) fun v hv => e1 v hv
    rw [h1.deriv_eq]
    exact (d2 w hw).deriv
  intro z hz
  constructor
  · rw [iteratedDeriv_one]
    exact e1 z hz
  · rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
    have h1 : deriv (deriv (fun v : ℂ => Real.pi * Complex.cot (Real.pi * v)))
        =ᶠ[𝓝 z] fun v => 2 * (Real.pi : ℂ) ^ 3 * Complex.cos (Real.pi * v)
          / Complex.sin (Real.pi * v) ^ 3 :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hz) fun v hv => e2 v hv
    rw [h1.deriv_eq]
    exact (d3 z hz).deriv

/-- `∑ (x + n)^{-2}` and `∑ (x + n)^{-4}` over the integers. -/
private lemma S05_decomp_series (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    ∑' n : ℤ, 1 / (x + n) ^ 2 = Real.pi ^ 2 / Real.sin (Real.pi * x) ^ 2 ∧
    ∑' n : ℤ, 1 / (x + n) ^ 4
      = Real.pi ^ 4 * (3 - 2 * Real.sin (Real.pi * x) ^ 2) / (3 * Real.sin (Real.pi * x) ^ 4) := by
  have hs : 0 < Real.sin (Real.pi * x) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx0)
      (by nlinarith [Real.pi_pos])
  have hsC : Complex.sin (Real.pi * x) ≠ 0 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_sin]
    exact_mod_cast hs.ne'
  have hcontS : ContinuousAt (fun z : ℂ => Complex.sin (Real.pi * z)) x := by fun_prop
  have hcontC : ContinuousAt (fun z : ℂ => Complex.cos (Real.pi * z)) x := by fun_prop
  have hcot : ∀ (k : ℕ), 1 ≤ k → ∀ z : ℂ, 0 < z.im →
      iteratedDeriv k (fun w : ℂ => Real.pi * Complex.cot (Real.pi * w)) z
        = (-1) ^ k * (k.factorial : ℂ) * ∑' n : ℤ, 1 / (z + n) ^ (k + 1) := by
    intro k hk z hz
    have hz' : z ∈ UpperHalfPlane.upperHalfPlaneSet := hz
    rw [← iteratedDerivWithin_of_isOpen UpperHalfPlane.isOpen_upperHalfPlaneSet hz']
    exact iteratedDerivWithin_cot_pi_mul_eq_mul_tsum_div_pow hk hz'
  have two : ∑' n : ℤ, 1 / ((x : ℂ) + n) ^ (1 + 1)
      = (Real.pi : ℂ) ^ 2 / Complex.sin (Real.pi * x) ^ 2 := by
    refine S05_decomp_limit 1 le_rfl x hx0 hx1
      (fun z => (Real.pi : ℂ) ^ 2 / Complex.sin (Real.pi * z) ^ 2)
      (continuousAt_const.div (hcontS.pow 2) (pow_ne_zero 2 hsC)) fun z hz => ?_
    have h1 := hcot 1 le_rfl z hz
    rw [(S05_decomp_derivs z hz).1] at h1
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, mul_one, neg_mul, one_mul] at h1
    rw [neg_div, neg_inj] at h1
    exact h1.symm
  have four : ∑' n : ℤ, 1 / ((x : ℂ) + n) ^ (3 + 1)
      = (Real.pi : ℂ) ^ 4 *
          (Complex.sin (Real.pi * x) ^ 2 + 3 * Complex.cos (Real.pi * x) ^ 2)
          / (3 * Complex.sin (Real.pi * x) ^ 4) := by
    refine S05_decomp_limit 3 (by norm_num) x hx0 hx1
      (fun z => (Real.pi : ℂ) ^ 4 *
          (Complex.sin (Real.pi * z) ^ 2 + 3 * Complex.cos (Real.pi * z) ^ 2)
          / (3 * Complex.sin (Real.pi * z) ^ 4))
      ((continuousAt_const.mul ((hcontS.pow 2).add (continuousAt_const.mul (hcontC.pow 2)))).div
        (continuousAt_const.mul (hcontS.pow 4)) (mul_ne_zero three_ne_zero (pow_ne_zero 4 hsC)))
      fun z hz => ?_
    have h1 := hcot 3 (by norm_num) z hz
    rw [(S05_decomp_derivs z hz).2] at h1
    have h2 : ((-1 : ℂ) ^ 3 * ((3 : ℕ).factorial : ℂ)) = -6 := by
      norm_num [Nat.factorial]
    rw [h2] at h1
    have hsz := S05_decomp_sin_ne hz
    have h3 : ∑' n : ℤ, 1 / (z + n) ^ (3 + 1)
        = (-2 * (Real.pi : ℂ) ^ 4 *
            (Complex.sin (Real.pi * z) ^ 2 + 3 * Complex.cos (Real.pi * z) ^ 2)
            / Complex.sin (Real.pi * z) ^ 4) / (-6) := by
      rw [h1]
      ring
    rw [h3]
    field_simp
    ring
  constructor
  · apply Complex.ofReal_injective
    rw [Complex.ofReal_tsum]
    push_cast
    exact two
  · apply Complex.ofReal_injective
    rw [Complex.ofReal_tsum]
    push_cast
    rw [show (3 : ℕ) + 1 = 4 from rfl] at four
    rw [four]
    have h1 := Complex.sin_sq_add_cos_sq (Real.pi * x)
    congr 1
    linear_combination (3 * (Real.pi : ℂ) ^ 4) * h1

/-- `∫_0^∞ t^m χ(t a) dt = |a|^{-(m+1)} I_{m+1}` for even `χ`. -/
private lemma S05_decomp_scale (χ : 𝓢(ℝ, ℝ)) (heven : ∀ t, χ (-t) = χ t) (m : ℕ) {a : ℝ}
    (ha : a ≠ 0) :
    ∫ t in Set.Ioi 0, t ^ m * χ (t * a) = (|a| ^ (m + 1))⁻¹ * moment χ (m + 1) := by
  have hb : 0 < |a| := abs_pos.2 ha
  have h1 : Set.EqOn (fun t => t ^ m * χ (t * a))
      (fun t => (|a| ^ m)⁻¹ * ((|a| * t) ^ m * χ (|a| * t))) (Set.Ioi 0) := by
    intro t _
    have h2 : χ (t * a) = χ (|a| * t) := by
      rcases abs_choice a with h | h
      · rw [h, mul_comm]
      · rw [h, neg_mul, heven, mul_comm]
    simp only [h2, mul_pow]
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi h1, integral_const_mul,
    integral_comp_mul_left_Ioi (fun s => s ^ m * χ s) 0 hb, mul_zero, smul_eq_mul, moment,
    Nat.add_sub_cancel, pow_succ, mul_inv, mul_assoc]

private lemma S05_decomp_integrable (χ : 𝓢(ℝ, ℝ)) (m : ℕ) {a : ℝ} (ha : a ≠ 0) :
    IntegrableOn (fun t => t ^ m * χ (t * a)) (Set.Ioi 0) := by
  have h1 : Integrable (fun s : ℝ => s ^ m * χ s) := by
    refine (χ.integrable_pow_mul volume m).mono' (by fun_prop) (Eventually.of_forall fun s => ?_)
    rw [norm_mul, norm_pow]
  have h2 := (h1.comp_mul_right' ha).const_mul (a ^ m)⁻¹
  refine (h2.congr (Eventually.of_forall fun t => ?_)).integrableOn
  simp only [mul_pow]
  field_simp

private lemma S05_decomp_moment_pos (χ : 𝓢(ℝ, ℝ)) (hχ : Admissible χ) (m : ℕ) :
    0 < moment χ (m + 1) := by
  have h1 : ∃ t : ℝ, 0 < t ∧ χ t ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hχ.ne_zero
    have h2 : Set.EqOn (χ : ℝ → ℝ) 0 (Set.Ioi 0) := fun t ht => hcon t ht
    have h3 : Set.EqOn (χ : ℝ → ℝ) 0 (Set.Ici 0) := by
      have := h2.closure χ.continuous continuous_const
      rwa [closure_Ioi] at this
    ext t
    rcases le_total 0 t with h | h
    · exact h3 h
    · rw [← hχ.even]
      exact h3 (show 0 ≤ -t by linarith)
  obtain ⟨t, ht, hχt⟩ := h1
  have hint : IntegrableOn (fun s => s ^ m * χ s) (Set.Ioi 0) := by
    simpa only [mul_one] using S05_decomp_integrable χ m one_ne_zero
  rw [moment, Nat.add_sub_cancel]
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi 0)] fun s => s ^ m * χ s := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with s hs
    exact mul_nonneg (pow_nonneg (le_of_lt hs) _) (hχ.nonneg s)
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hint]
  have hopen : IsOpen (Function.support (fun s => s ^ m * χ s) ∩ Set.Ioi 0) :=
    (isOpen_ne_fun (by fun_prop) continuous_const).inter isOpen_Ioi
  exact hopen.measure_pos volume ⟨t, mul_ne_zero (pow_ne_zero _ ht.ne') hχt, ht⟩

theorem S05_decomp_holds : S05_decomp := by
  intro χ hχ ξ hξ hξ0
  -- the angle
  have hlam1 : lam ξ < 1 := by
    have h1 : ∃ i, ξ i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hξ0 (by ext i; simpa using hcon i)
    obtain ⟨i, hi⟩ := h1
    have h2 : Real.cos (ξ i) < 1 := by
      refine lt_of_le_of_ne (Real.cos_le_one _) fun h => hi ?_
      have h3 := hξ i
      exact (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [h3.1, Real.pi_pos])
        (by linarith [h3.2, Real.pi_pos])).1 h
    have h4 : ∑ j, Real.cos (ξ j) < ∑ _j : Fin 4, (1 : ℝ) :=
      Finset.sum_lt_sum (fun j _ => Real.cos_le_one _) ⟨i, Finset.mem_univ i, h2⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] at h4
    unfold lam
    rw [div_lt_one (by norm_num)]
    simpa using h4
  have hlam0 : -1 ≤ lam ξ := by
    have h4 : ∑ _j : Fin 4, (-1 : ℝ) ≤ ∑ j, Real.cos (ξ j) :=
      Finset.sum_le_sum fun j _ => Real.neg_one_le_cos _
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h4
    unfold lam
    rw [le_div_iff₀ (by norm_num)]
    norm_num at h4 ⊢
    linarith
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = theta ξ := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by rw [hθ]; exact Real.arccos_pos.2 hlam1
  have hθπ : θ ≤ Real.pi := by rw [hθ]; exact Real.arccos_le_pi _
  have hcosθ : Real.cos θ = lam ξ := by rw [hθ]; exact Real.cos_arccos hlam0 hlam1.le
  have h2π : (0 : ℝ) < 2 * Real.pi := by positivity
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = θ / (2 * Real.pi) := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hx]; positivity
  have hx1 : x < 1 := by
    rw [hx, div_lt_one h2π]
    linarith [Real.pi_pos]
  obtain ⟨a, ha⟩ : ∃ a : ℤ → ℝ, ∀ j : ℤ, a j = θ + 2 * Real.pi * j := ⟨_, fun j => rfl⟩
  have hax : ∀ j : ℤ, a j = 2 * Real.pi * (x + j) := by
    intro j
    rw [ha, hx, mul_add, mul_div_cancel₀ _ h2π.ne']
  have ha0 : ∀ j : ℤ, a j ≠ 0 := by
    intro j h
    rw [hax] at h
    have h1 : x + j = 0 := by
      rcases mul_eq_zero.1 h with h | h
      · exact absurd h h2π.ne'
      · exact h
    have h2 : (-1 : ℝ) < j := by linarith
    have h3 : (j : ℝ) < 0 := by linarith
    have h4 : (-1 : ℤ) < j := by exact_mod_cast h2
    have h5 : j < 0 := by exact_mod_cast h3
    omega
  -- the two series
  have hsum : ∀ p : ℕ, 1 < p → Summable (fun j : ℤ => (|a j| ^ p)⁻¹) := by
    intro p hp
    have h1 := (Real.summable_one_div_int_add_rpow x (p : ℝ)).2 (by exact_mod_cast hp)
    refine (h1.mul_left ((2 * Real.pi) ^ p)⁻¹).congr fun j => ?_
    rw [Real.rpow_natCast, hax, abs_mul, abs_of_pos h2π, mul_pow, mul_inv, one_div,
      add_comm x]
    simp only [mul_pow, mul_inv]
  have hseries : ∀ p : ℕ, Even p →
      ∑' j : ℤ, (|a j| ^ p)⁻¹ = ((2 * Real.pi) ^ p)⁻¹ * ∑' j : ℤ, 1 / (x + j) ^ p := by
    intro p hp
    rw [← tsum_mul_left]
    refine tsum_congr fun j => ?_
    rw [hp.pow_abs, hax, mul_pow, mul_inv, one_div]
  obtain ⟨hS2, hS4⟩ := S05_decomp_series x hx0 hx1
  have hπx : Real.pi * x = θ / 2 := by
    rw [hx]
    field_simp
  rw [hπx] at hS2 hS4
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sin (θ / 2) := ⟨_, rfl⟩
  rw [← hs] at hS2 hS4
  have hs0 : 0 < s := by
    rw [hs]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hs2 : s ^ 2 = (1 - lam ξ) / 2 := by
    have h1 := Real.sin_sq_eq_half_sub (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring, hcosθ] at h1
    rw [hs, h1]
    ring
  -- the terms
  have hI4 : 0 < moment χ 4 := S05_decomp_moment_pos χ hχ 3
  have hI2 : 0 < moment χ 2 := S05_decomp_moment_pos χ hχ 1
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 4 * nuStar ^ 2 := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  obtain ⟨f, hf⟩ : ∃ f : ℤ → ℝ → ℝ, ∀ j t, f j t =
      c / moment χ 4 * (t ^ 3 * χ (t * a j)) + c / (6 * moment χ 2) * (t ^ 1 * χ (t * a j)) :=
    ⟨_, fun j t => rfl⟩
  have hfint : ∀ j, IntegrableOn (f j) (Set.Ioi 0) := by
    intro j
    have h1 := ((S05_decomp_integrable χ 3 (ha0 j)).const_mul (c / moment χ 4)).add
      ((S05_decomp_integrable χ 1 (ha0 j)).const_mul (c / (6 * moment χ 2)))
    exact h1.congr (Eventually.of_forall fun t => by rw [hf]; rfl)
  have hfval : ∀ j, ∫ t in Set.Ioi 0, f j t = c * (|a j| ^ 4)⁻¹ + c / 6 * (|a j| ^ 2)⁻¹ := by
    intro j
    simp only [hf]
    rw [integral_add ((S05_decomp_integrable χ 3 (ha0 j)).const_mul _)
      ((S05_decomp_integrable χ 1 (ha0 j)).const_mul _), integral_const_mul,
      integral_const_mul, S05_decomp_scale χ hχ.even 3 (ha0 j),
      S05_decomp_scale χ hχ.even 1 (ha0 j)]
    rw [show (3 : ℕ) + 1 = 4 from rfl, show (1 : ℕ) + 1 = 2 from rfl]
    field_simp
  have hfnn : ∀ j, ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ f j t := by
    intro j t ht
    have ht0 : (0 : ℝ) ≤ t := le_of_lt ht
    have h1 := hχ.nonneg (t * a j)
    have h2 : 0 ≤ c / moment χ 4 := div_nonneg hc0 hI4.le
    have h3 : 0 ≤ c / (6 * moment χ 2) := div_nonneg hc0 (by linarith)
    rw [hf]
    exact add_nonneg (mul_nonneg h2 (mul_nonneg (pow_nonneg ht0 _) h1))
      (mul_nonneg h3 (mul_nonneg (pow_nonneg ht0 _) h1))
  -- pointwise summability, from the decay of `χ`
  have hfsum : ∀ t ∈ Set.Ioi (0 : ℝ), Summable (fun j => f j t) := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    obtain ⟨C, -, hC⟩ := χ.decay 2 0
    have h1 : Summable (fun j => χ (t * a j)) := by
      refine Summable.of_nonneg_of_le (fun j => hχ.nonneg _) (fun j => ?_)
        ((hsum 2 one_lt_two).mul_left (C / t ^ 2))
      have h2 := hC (t * a j)
      rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (hχ.nonneg _), Real.norm_eq_abs,
        abs_mul, abs_of_pos ht0, mul_pow] at h2
      have h3 : 0 < |a j| ^ 2 := pow_pos (abs_pos.2 (ha0 j)) 2
      rw [div_mul_eq_mul_div, ← div_eq_mul_inv, le_div_iff₀ (pow_pos ht0 2), le_div_iff₀ h3]
      linarith
    have h4 := (h1.mul_left (c / moment χ 4 * t ^ 3)).add
      (h1.mul_left (c / (6 * moment χ 2) * t ^ 1))
    exact h4.congr fun j => by rw [hf]; ring
  -- the integrand is the sum of the terms
  have hF : Set.EqOn (fun t => Khat χ t ξ / t) (fun t => ∑' j, f j t) (Set.Ioi 0) := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    have h1 : ∀ j : ℤ, f j t = (c / moment χ 4 * t ^ 3 + c / (6 * moment χ 2) * t)
        * χ (t * (theta ξ + 2 * Real.pi * j)) := by
      intro j
      rw [hf, ha, hθ]
      ring
    simp only [h1]
    rw [tsum_mul_left]
    unfold Khat
    rw [← hc]
    field_simp
  -- the total
  have htot : Summable (fun j : ℤ => c * (|a j| ^ 4)⁻¹ + c / 6 * (|a j| ^ 2)⁻¹) :=
    ((hsum 4 (by norm_num)).mul_left c).add ((hsum 2 one_lt_two).mul_left (c / 6))
  have htotv : ∑' j : ℤ, (c * (|a j| ^ 4)⁻¹ + c / 6 * (|a j| ^ 2)⁻¹)
      = nuStar ^ 2 / (1 - lam ξ) ^ 2 := by
    rw [((hsum 4 (by norm_num)).mul_left c).tsum_add ((hsum 2 one_lt_two).mul_left (c / 6)),
      tsum_mul_left, tsum_mul_left, hseries 4 (by decide), hseries 2 even_two, hS2, hS4]
    have h1 : 1 - lam ξ = 2 * s ^ 2 := by rw [hs2]; ring
    rw [h1, hc]
    have hπ := Real.pi_ne_zero
    have hs' := hs0.ne'
    field_simp
    ring
  have hnn : ∀ j : ℤ, 0 ≤ c * (|a j| ^ 4)⁻¹ + c / 6 * (|a j| ^ 2)⁻¹ := by
    intro j
    exact add_nonneg (mul_nonneg hc0 (by positivity)) (mul_nonneg (by linarith) (by positivity))
  -- exchange of sum and integral, with nonnegative terms
  have hmeas : ∀ j, AEMeasurable (fun t => ENNReal.ofReal (f j t))
      (volume.restrict (Set.Ioi 0)) := fun j =>
    (hfint j).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hlint : ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (∑' j, f j t)
      = ENNReal.ofReal (nuStar ^ 2 / (1 - lam ξ) ^ 2) := by
    have h1 : ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (∑' j, f j t)
        = ∫⁻ t in Set.Ioi 0, ∑' j, ENNReal.ofReal (f j t) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      exact ENNReal.ofReal_tsum_of_nonneg (fun j => hfnn j t ht) (hfsum t ht)
    have h2 : ∀ j, ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (f j t)
        = ENNReal.ofReal (c * (|a j| ^ 4)⁻¹ + c / 6 * (|a j| ^ 2)⁻¹) := by
      intro j
      rw [← hfval j]
      exact (ofReal_integral_eq_lintegral_ofReal (hfint j)
        ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall (hfnn j)))).symm
    rw [h1, lintegral_tsum hmeas]
    simp only [h2]
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn htot, htotv]
  have hFmeas : AEStronglyMeasurable (fun t => ∑' j, f j t) (volume.restrict (Set.Ioi 0)) := by
    have h1 : AEMeasurable (fun t => (∑' j, ENNReal.ofReal (f j t)).toReal)
        (volume.restrict (Set.Ioi 0)) := (AEMeasurable.tsum hmeas).ennreal_toReal
    refine h1.aestronglyMeasurable.congr ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => hfnn j t ht) (hfsum t ht),
      ENNReal.toReal_ofReal (tsum_nonneg fun j => hfnn j t ht)]
  have hFnn : 0 ≤ᵐ[volume.restrict (Set.Ioi 0)] fun t => ∑' j, f j t := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    exact tsum_nonneg fun j => hfnn j t ht
  have hFint : IntegrableOn (fun t => ∑' j, f j t) (Set.Ioi 0) := by
    refine ⟨hFmeas, (hasFiniteIntegral_iff_ofReal hFnn).2 ?_⟩
    rw [hlint]
    exact ENNReal.ofReal_lt_top
  have hFae : (fun t => Khat χ t ξ / t) =ᵐ[volume.restrict (Set.Ioi 0)] fun t => ∑' j, f j t := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    exact hF ht
  refine ⟨hFint.congr hFae.symm, ?_⟩
  rw [integral_congr_ae hFae, integral_eq_lintegral_of_nonneg_ae hFnn hFmeas, hlint,
    ENNReal.toReal_ofReal]
  exact div_nonneg (sq_nonneg _) (sq_nonneg _)

end D4
