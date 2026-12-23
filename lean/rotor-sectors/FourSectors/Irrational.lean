import FourSectors.Statements

/-! # Badly approximable directions

The directions of `±(q, p + √2)`, with integers `p` and `q > 0`, are dense, and each of them is badly approximable by
lattice directions: the product with the conjugate is a nonzero integer. -/

namespace AlignedRotor.FourSectors

open LaplacianGrowth AlignedRotor

namespace IrrationalProofs

lemma sq_ne_two_mul_sq {m n : ℤ} (hn : n ≠ 0) : m ^ 2 ≠ 2 * n ^ 2 := by
  intro h
  have hn' : (n : ℝ) ≠ 0 := Int.cast_ne_zero.2 hn
  have h2 : Real.sqrt 2 = |(m : ℝ) / n| := by
    rw [← Real.sqrt_sq_eq_abs, div_pow]
    congr 1
    rw [eq_div_iff (pow_ne_zero 2 hn')]
    exact_mod_cast h.symm
  refine irrational_sqrt_two ⟨|(m : ℚ) / n|, ?_⟩
  rw [h2]
  push_cast
  rfl

/-- The lower bound for one such direction. -/
lemma lower (p q : ℤ) (hq : 0 < q) (d : Z2) (hd : d ≠ 0) :
    1 ≤ |(q : ℝ) * d 0 + (p + Real.sqrt 2) * d 1| * ((q + |(p : ℝ)| + 2) * zdNorm d) := by
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs2 : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sqrt_nonneg 2]
  set X : ℤ := (q * d 0 + p * d 1) ^ 2 - 2 * d 1 ^ 2 with hX
  have hX0 : X ≠ 0 := by
    intro h
    by_cases h1 : d 1 = 0
    · rw [hX, h1] at h
      have h0 : d 0 = 0 := by
        have : q * d 0 = 0 := by simpa using h
        exact (mul_eq_zero.1 this).resolve_left hq.ne'
      refine hd (funext fun i => ?_)
      fin_cases i
      · exact h0
      · exact h1
    · exact sq_ne_two_mul_sq h1 (sub_eq_zero.1 h)
  have hX1 : (1 : ℝ) ≤ |(X : ℝ)| := by exact_mod_cast Int.one_le_abs hX0
  have hprod : (X : ℝ) = ((q : ℝ) * d 0 + (p + Real.sqrt 2) * d 1) * ((q : ℝ) * d 0 + (p - Real.sqrt 2) * d 1) := by
    rw [hX]
    push_cast
    linear_combination ((d 1 : ℝ)) ^ 2 * hs
  have hcomp : ∀ i : Fin 2, |(d i : ℝ)| ≤ zdNorm d := by
    intro i
    rw [zdNorm, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j => ((d j : ℤ) : ℝ) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  have hconj : |(q : ℝ) * d 0 + (p - Real.sqrt 2) * d 1| ≤ (q + |(p : ℝ)| + 2) * zdNorm d := by
    have hq' : (0 : ℝ) ≤ q := by exact_mod_cast hq.le
    have h1 : |(p : ℝ) - Real.sqrt 2| ≤ |(p : ℝ)| + 2 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (Real.sqrt_nonneg 2)]
      linarith
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hq']
    have h2 := mul_le_mul_of_nonneg_left (hcomp 0) hq'
    have h3 := mul_le_mul h1 (hcomp 1) (abs_nonneg _) (by positivity)
    linarith
  rw [hprod, abs_mul] at hX1
  exact hX1.trans (mul_le_mul_of_nonneg_left hconj (abs_nonneg _))

/-- The direction of `(q, p + √2)`, or its opposite, is badly approximable. -/
lemma badly (p q : ℤ) (hq : 0 < q) (k : ℤ) : ∃ b : ℝ, 0 < b ∧ BadlyApprox
    (Complex.exp (((Real.arctan ((p + Real.sqrt 2) / q) + k * Real.pi : ℝ) : ℂ) * Complex.I)) b := by
  set t : ℝ := (p + Real.sqrt 2) / q with ht
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  set W : ℝ := Real.sqrt (1 + t ^ 2) with hW
  have hW0 : 0 < W := Real.sqrt_pos.2 (by positivity)
  set K : ℝ := q + |(p : ℝ)| + 2 with hK
  have hK0 : 0 < K := by positivity
  refine ⟨1 / (K * (q * W)), by positivity, fun d hd => ?_⟩
  have hinner : |Inner.inner ℝ (Complex.exp (((Real.arctan t + k * Real.pi : ℝ) : ℂ) * Complex.I)) (toC d)|
      = |(q : ℝ) * d 0 + (p + Real.sqrt 2) * d 1| / (q * W) := by
    have h : Inner.inner ℝ (Complex.exp (((Real.arctan t + k * Real.pi : ℝ) : ℂ) * Complex.I)) (toC d)
        = Real.cos (Real.arctan t + k * Real.pi) * d 0 + Real.sin (Real.arctan t + k * Real.pi) * d 1 := by
      simp only [Complex.inner, toC, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      ring
    have hpm : |((-1 : ℝ)) ^ k| = 1 := by
      rw [abs_zpow, abs_neg, abs_one, one_zpow]
    rw [h, Real.cos_add_int_mul_pi, Real.sin_add_int_mul_pi, mul_assoc, mul_assoc, ← mul_add, abs_mul, hpm, one_mul,
      Real.cos_arctan, Real.sin_arctan, ← hW]
    have h2 : 1 / W * (d 0 : ℝ) + t / W * (d 1 : ℝ) = ((q : ℝ) * d 0 + (p + Real.sqrt 2) * d 1) / (q * W) := by
      rw [ht]
      field_simp
    rw [h2, abs_div, abs_of_pos (mul_pos hq' hW0)]
  rw [hinner, div_mul_eq_mul_div, div_le_div_iff₀ (mul_pos hK0 (mul_pos hq' hW0)) (mul_pos hq' hW0), one_mul]
  have h := mul_le_mul_of_nonneg_right (lower p q hq d hd) (mul_pos hq' hW0).le
  rw [one_mul] at h
  refine h.trans_eq ?_
  rw [hK]
  ring

end IrrationalProofs

open IrrationalProofs in
theorem irrational2_holds : Irrational2 := by
  intro θ₁ θ₂ h12
  have hpi := Real.pi_pos
  -- an interval inside one branch of the tangent
  set k : ℤ := ⌊(θ₁ + Real.pi / 2) / Real.pi⌋ with hk
  have hk1 : (k : ℝ) * Real.pi ≤ θ₁ + Real.pi / 2 := (le_div_iff₀ hpi).1 (Int.floor_le _)
  have hk2 : θ₁ + Real.pi / 2 < (k + 1) * Real.pi := (div_lt_iff₀ hpi).1 (Int.lt_floor_add_one _)
  set a : ℝ := θ₁ - k * Real.pi with ha
  set c : ℝ := min (θ₂ - k * Real.pi) (Real.pi / 2) with hc
  have hac : a < c := lt_min (by linarith) (by linarith)
  have hc2 : c ≤ Real.pi / 2 := min_le_right _ _
  have hc1 : c ≤ θ₂ - k * Real.pi := min_le_left _ _
  have ha1 : -(Real.pi / 2) ≤ a := by linarith
  set a' : ℝ := a + (c - a) / 3 with ha'
  set c' : ℝ := a + 2 * (c - a) / 3 with hc'
  have h1 : a' ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, by linarith⟩
  have h2 : c' ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, by linarith⟩
  have htan : Real.tan a' < Real.tan c' := Real.strictMonoOn_tan h1 h2 (by linarith)
  -- a fraction `(p + √2) / q` in the image
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (Real.tan c' - Real.tan a'))
  have hn0 : (0 : ℝ) < n := lt_trans (by
    have : 0 < Real.tan c' - Real.tan a' := by linarith
    positivity) hn
  set q : ℤ := (n : ℤ) with hq
  have hq0 : 0 < q := by
    have : 0 < n := by exact_mod_cast hn0
    omega
  have hqr : (q : ℝ) = n := by simp [hq]
  have hwide : 1 < (q : ℝ) * (Real.tan c' - Real.tan a') := by
    rw [hqr]
    rw [div_lt_iff₀ (by linarith)] at hn
    exact hn
  set p : ℤ := ⌊(q : ℝ) * Real.tan a' - Real.sqrt 2⌋ + 1 with hp
  have hp1 : (q : ℝ) * Real.tan a' - Real.sqrt 2 < p := by
    rw [hp]
    push_cast
    exact Int.lt_floor_add_one _
  have hp2 : (p : ℝ) ≤ (q : ℝ) * Real.tan a' - Real.sqrt 2 + 1 := by
    rw [hp]
    push_cast
    linarith [Int.floor_le ((q : ℝ) * Real.tan a' - Real.sqrt 2)]
  have hqr0 : (0 : ℝ) < q := by rw [hqr]; exact hn0
  set t : ℝ := (p + Real.sqrt 2) / q with ht
  have ht1 : Real.tan a' < t := by
    rw [ht, lt_div_iff₀ hqr0]
    linarith
  have ht2 : t < Real.tan c' := by
    rw [ht, div_lt_iff₀ hqr0]
    linarith
  have h3 : a' < Real.arctan t := by
    have := Real.arctan_strictMono ht1
    rwa [Real.arctan_tan h1.1 h1.2] at this
  have h4 : Real.arctan t < c' := by
    have := Real.arctan_strictMono ht2
    rwa [Real.arctan_tan h2.1 h2.2] at this
  obtain ⟨b, hb, hbad⟩ := badly p q hq0 k
  exact ⟨Real.arctan t + k * Real.pi, ⟨by linarith, by linarith⟩, b, hb, hbad⟩

end AlignedRotor.FourSectors
