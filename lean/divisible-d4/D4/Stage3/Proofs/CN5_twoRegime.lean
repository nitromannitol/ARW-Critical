/-
The two-regime bound for the Gaussian laws with a bounded exponential moment, from the
Gaussian tail.
-/
import D4.Stage3.Pieces

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

theorem CN5_twoRegime_var (θ₀ K₀ ν : ℝ) (hθ : 0 < θ₀)
    (hK : ∫ z, Real.exp (θ₀ * |z|) ∂gaussianReal 0 (ν ^ 2).toNNReal ≤ K₀) :
    ν ^ 2 ≤ 2 * K₀ / θ₀ ^ 2 := by
  set γ : Measure ℝ := gaussianReal 0 (ν ^ 2).toNNReal with hγ
  have hexp : Integrable (fun z => Real.exp (θ₀ * |z|)) γ := by
    refine Integrable.mono' ((integrable_exp_mul_gaussianReal θ₀).add
      (integrable_exp_mul_gaussianReal (-θ₀)))
      (by fun_prop) (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Pi.add_apply, neg_mul]
    have h := Real.exp_abs_le (θ₀ * z)
    rwa [abs_mul, abs_of_pos hθ] at h
  have hvar : ∫ z, z ^ 2 ∂γ = ν ^ 2 := by
    have h : variance id γ = ((ν ^ 2).toNNReal : ℝ) := variance_id_gaussianReal
    rw [variance_eq_integral measurable_id.aemeasurable, Real.coe_toNNReal _ (sq_nonneg ν)] at h
    have h0 : ∫ z, id z ∂γ = 0 := integral_id_gaussianReal
    rw [h0] at h
    simpa using h
  have hsq : Integrable (fun z : ℝ => z ^ 2) γ :=
    (memLp_id_gaussianReal' 2 (by norm_num)).integrable_sq
  have h : ∫ z, θ₀ ^ 2 / 2 * z ^ 2 ∂γ ≤ ∫ z, Real.exp (θ₀ * |z|) ∂γ := by
    refine integral_mono (hsq.const_mul _) hexp fun z => ?_
    have h0 : 0 ≤ θ₀ * |z| := mul_nonneg hθ.le (abs_nonneg z)
    have h1 := Real.quadratic_le_exp_of_nonneg h0
    rw [mul_pow, sq_abs] at h1
    linarith
  rw [integral_const_mul, hvar] at h
  rw [le_div_iff₀ (by positivity)]
  linarith

theorem CN5_twoRegime_holds : CN5_twoRegime := by
  intro hT θ₀ K₀ hθ hK₀
  obtain ⟨c, hc, htail⟩ := hT
  refine ⟨c * θ₀ ^ 2 / (2 * K₀), 2, by positivity, two_pos, fun ν hν hK j hj x u hu => ?_⟩
  refine (htail ν hν j hj x u hu).trans (ENNReal.ofReal_le_ofReal ?_)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) zero_le_two
  have hv := CN5_twoRegime_var θ₀ K₀ ν hθ hK
  have hlog : 0 < Real.log j := Real.log_pos (by exact_mod_cast hj)
  have hv' : θ₀ ^ 2 / (2 * K₀) ≤ 1 / ν ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    rw [le_div_iff₀ (by positivity)] at hv
    linarith
  calc c * θ₀ ^ 2 / (2 * K₀) * min (u ^ 2 / Real.log j) u
      ≤ c * θ₀ ^ 2 / (2 * K₀) * (u ^ 2 / Real.log j) :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
    _ = θ₀ ^ 2 / (2 * K₀) * (c * u ^ 2 / Real.log j) := by ring
    _ ≤ 1 / ν ^ 2 * (c * u ^ 2 / Real.log j) :=
        mul_le_mul_of_nonneg_right hv' (by positivity)
    _ = c * u ^ 2 / (ν ^ 2 * Real.log j) := by
        have := hlog.ne'
        field_simp

end D4
