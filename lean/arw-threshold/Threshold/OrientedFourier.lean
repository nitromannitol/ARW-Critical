/-
The Fourier formula for the meetings of two oriented walks in `ℤ^k`: the probability that they
are at the same point after `n` steps is the mean of `Q^n` over the torus, where `Q` is the
squared modulus of the mean of the `e^{i t_j}`.
-/
import Threshold.Pieces

open MeasureTheory ProbabilityTheory
open scoped ENNReal Real

namespace ArwThreshold.Oriented

/-- The uniform law of one angle. -/
noncomputable def angle : Measure ℝ :=
  (ENNReal.ofReal (2 * π))⁻¹ • volume.restrict (Set.Ioc 0 (2 * π))

instance : IsProbabilityMeasure angle := by
  constructor
  rw [angle, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
    smul_eq_mul, ENNReal.inv_mul_cancel _ ENNReal.ofReal_ne_top]
  simp [Real.pi_pos]

/-- The uniform law of `k` angles. -/
noncomputable def angles (k : ℕ) : Measure (Fin k → ℝ) :=
  Measure.pi fun _ => angle

instance (k : ℕ) : IsProbabilityMeasure (angles k) := by
  unfold angles
  infer_instance

lemma angles_eq (k : ℕ) :
    angles k = (ENNReal.ofReal (2 * π))⁻¹ ^ k •
      volume.restrict (Set.univ.pi fun _ : Fin k => Set.Ioc (0 : ℝ) (2 * π)) := by
  rw [volume_pi, Measure.restrict_pi_pi]
  refine Measure.pi_eq fun s _ => ?_
  simp only [Measure.smul_apply, Measure.pi_pi, smul_eq_mul, angle, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-! ## The Fourier formula -/

private lemma integral_character (a b : ℕ) :
    ∫ x, Complex.exp (x * Complex.I) ^ a * Complex.exp (-(x * Complex.I)) ^ b ∂angle
      = if a = b then 1 else 0 := by
  have e : ∀ x : ℝ, Complex.exp (x * Complex.I) ^ a * Complex.exp (-(x * Complex.I)) ^ b
      = Complex.exp ((((a : ℤ) - b : ℤ) : ℂ) * Complex.I * x) := by
    intro x
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    push_cast
    ring_nf
  simp_rw [e]
  split_ifs with h
  · simp [h]
  have hc : (((a : ℤ) - b : ℤ) : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (by exact_mod_cast sub_ne_zero.2 (by exact_mod_cast h : (a : ℤ) ≠ b))
      Complex.I_ne_zero
  have h1 : Complex.exp ((((a : ℤ) - b : ℤ) : ℂ) * Complex.I * ((2 * π : ℝ) : ℂ)) = 1 := by
    rw [← Complex.exp_int_mul_two_pi_mul_I ((a : ℤ) - b)]
    congr 1
    push_cast
    ring
  rw [angle, integral_smul_measure, ← intervalIntegral.integral_of_le Real.two_pi_pos.le,
    integral_exp_mul_complex hc, h1]
  simp

private lemma prod_word {n k : ℕ} (σ : Fin n → Fin k) (f : Fin k → ℂ) :
    ∏ i, f (σ i) = ∏ j, f j ^ (Finset.univ.filter fun i => σ i = j).card := by
  rw [← Finset.prod_fiberwise_of_maps_to' (s := Finset.univ) (t := Finset.univ) (g := σ)
    (fun _ _ => Finset.mem_univ _) f]
  simp

private lemma torusQ_eq (k : ℕ) (t : Fin k → ℝ) :
    (torusQ k t : ℂ) = (∑ j, Complex.exp (t j * Complex.I))
      * (∑ j, Complex.exp (-(t j * Complex.I))) / (k : ℂ) ^ 2 := by
  have h1 : ∑ j, Complex.exp (t j * Complex.I)
      = (∑ j, Real.cos (t j) : ℝ) + (∑ j, Real.sin (t j) : ℝ) * Complex.I := by
    simp [Complex.exp_mul_I, Finset.sum_add_distrib, Finset.sum_mul]
  have h2 : ∑ j, Complex.exp (-(t j * Complex.I))
      = (∑ j, Real.cos (t j) : ℝ) - (∑ j, Real.sin (t j) : ℝ) * Complex.I := by
    have h : ∀ x : ℝ, Complex.exp (-(x * Complex.I))
        = (Real.cos x : ℂ) - (Real.sin x : ℂ) * Complex.I := fun x => by
      rw [← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, neg_mul,
        ← sub_eq_add_neg, Complex.ofReal_cos, Complex.ofReal_sin]
    simp_rw [h, Finset.sum_sub_distrib, ← Finset.sum_mul, Complex.ofReal_sum]
  rw [h1, h2, torusQ]
  push_cast
  congr 1
  linear_combination
    (∑ j, Complex.sin (t j)) ^ 2 * Complex.I_sq

lemma continuous_torusQ (k : ℕ) : Continuous (torusQ k) := by
  unfold torusQ
  fun_prop

lemma torusQ_nonneg (k : ℕ) (t : Fin k → ℝ) : 0 ≤ torusQ k t := by
  unfold torusQ
  positivity

/-- `1 - Q` as a mean over the pairs of angles. -/
lemma one_sub_torusQ {k : ℕ} (hk : 1 ≤ k) (t : Fin k → ℝ) :
    1 - torusQ k t = (∑ i, ∑ j, (1 - Real.cos (t i - t j))) / (k : ℝ) ^ 2 := by
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have h : ∑ i, ∑ j, Real.cos (t i - t j)
      = (∑ j, Real.cos (t j)) ^ 2 + (∑ j, Real.sin (t j)) ^ 2 := by
    simp_rw [Real.cos_sub, Finset.sum_add_distrib, sq, Finset.sum_mul_sum]
  simp only [Finset.sum_sub_distrib, h, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, torusQ]
  field_simp

lemma torusQ_le_one {k : ℕ} (hk : 1 ≤ k) (t : Fin k → ℝ) : torusQ k t ≤ 1 := by
  have h : 0 ≤ 1 - torusQ k t := by
    rw [one_sub_torusQ hk]
    exact div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      sub_nonneg.2 (Real.cos_le_one _)) (sq_nonneg _)
  linarith

lemma integrable_pow (k n : ℕ) (hk : 1 ≤ k) :
    Integrable (fun t => torusQ k t ^ n) (angles k) := by
  refine Integrable.of_bound ((continuous_torusQ k).pow n).aestronglyMeasurable 1
    (ae_of_all _ fun t => ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (torusQ_nonneg k t) n)]
  exact pow_le_one₀ (torusQ_nonneg k t) (torusQ_le_one hk t)

lemma meetP_eq (k n : ℕ) : meetP k n = ∫ t, torusQ k t ^ n ∂angles k := by
  classical
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  set c : (Fin n → Fin k) → Fin k → ℕ :=
    fun σ j => (Finset.univ.filter fun i => σ i = j).card with hc
  have e : ∀ t : Fin k → ℝ, ((torusQ k t ^ n : ℝ) : ℂ)
      = (∑ σ : Fin n → Fin k, ∑ τ : Fin n → Fin k, ∏ j,
          Complex.exp (t j * Complex.I) ^ c σ j * Complex.exp (-(t j * Complex.I)) ^ c τ j)
        / (k : ℂ) ^ (2 * n) := by
    intro t
    rw [Complex.ofReal_pow, torusQ_eq, div_pow, mul_pow, ← pow_mul, Fintype.sum_pow,
      Fintype.sum_pow, Finset.sum_mul_sum]
    simp_rw [Finset.prod_mul_distrib, hc, ← prod_word]
  have hint : ∀ σ τ : Fin n → Fin k, Integrable (fun t : Fin k → ℝ => ∏ j,
      Complex.exp (t j * Complex.I) ^ c σ j * Complex.exp (-(t j * Complex.I)) ^ c τ j)
      (angles k) := by
    intro σ τ
    refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
      (ae_of_all _ fun t => ?_)
    have h1 : ∀ x : ℝ, ‖Complex.exp (-(x * Complex.I))‖ = 1 := fun x => by
      rw [← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
    simp [norm_prod, h1, Complex.norm_exp_ofReal_mul_I]
  simp_rw [e]
  rw [integral_div, integral_finsetSum _ fun σ _ => integrable_finsetSum _ fun τ _ => hint σ τ]
  have h2 : ∀ σ τ : Fin n → Fin k, (∫ t : Fin k → ℝ, ∏ j,
      Complex.exp (t j * Complex.I) ^ c σ j * Complex.exp (-(t j * Complex.I)) ^ c τ j
        ∂angles k) = if ∀ j, c σ j = c τ j then 1 else 0 := by
    intro σ τ
    rw [angles, integral_fintype_prod_eq_prod (fun j (x : ℝ) =>
      Complex.exp (x * Complex.I) ^ c σ j * Complex.exp (-(x * Complex.I)) ^ c τ j)]
    simp_rw [integral_character]
    rw [Fintype.prod_boole]
    split_ifs <;> rfl
  simp_rw [integral_finsetSum _ fun τ _ => hint _ τ, h2]
  unfold meetP
  push_cast
  congr 1
  rw [Finset.card_filter, Fintype.sum_prod_type]
  push_cast
  rfl

end ArwThreshold.Oriented
