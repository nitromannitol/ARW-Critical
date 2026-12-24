-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
The covariance identity of the standard Gaussian of `ℝⁿ` for Lipschitz functions
(l.1670-1689 of the text), with its two consequences: the Poincaré inequality and
the description of the equality case.

With `U, V` independent standard Gaussian vectors and `A = cos θ U - sin θ V`,
`Var f = E|∇f|² - ½ ∫₀^{π/2} sin θ E|∇f(A) - ∇f(U)|² dθ`.
It is proved first for bounded `C¹` Lipschitz functions, by rotation invariance and
Gaussian integration by parts, and then by truncation and mollification.
-/
import LatticeProb.LQG.Dimension.Gaussian.SteinIBP
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped NNReal Convolution

namespace D4

/-- The standard Gaussian of `ℝⁿ`. -/
noncomputable abbrev gaussCov_std (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 1

/-- The `i`-th partial derivative. -/
noncomputable abbrev gaussCov_d {n : ℕ} (f : (Fin n → ℝ) → ℝ) (i : Fin n) (x : Fin n → ℝ) :
    ℝ :=
  fderiv ℝ f x (Pi.single i 1)

/-- The second copy in the interpolation. -/
noncomputable abbrev gaussCov_A {n : ℕ} (θ : ℝ) (p : (Fin n → ℝ) × (Fin n → ℝ)) :
    Fin n → ℝ :=
  Real.cos θ • p.1 - Real.sin θ • p.2

/-- `E|∇f(A_θ) - ∇f(U)|²`. -/
private noncomputable def gaussCov_D {n : ℕ} (f : (Fin n → ℝ) → ℝ) (θ : ℝ) : ℝ :=
  ∫ p, ∑ i, (gaussCov_d f i (gaussCov_A θ p) - gaussCov_d f i p.1) ^ 2
    ∂(gaussCov_std n).prod (gaussCov_std n)

private lemma gaussCov_gaussian (n : ℕ) : IsGaussian (gaussCov_std n) := by
  have h : gaussCov_std n = (stdGaussian (EuclideanSpace ℝ (Fin n))).map
      (EuclideanSpace.equiv (Fin n) ℝ) := by
    rw [← map_pi_eq_stdGaussian, Measure.map_map
      (EuclideanSpace.equiv (Fin n) ℝ).continuous.measurable (by fun_prop)]
    exact (Measure.map_id).symm
  rw [h]
  infer_instance

private lemma gaussCov_mean (n : ℕ) : ∫ x, x ∂gaussCov_std n = 0 := by
  have h : MeasurePreserving (fun x : Fin n → ℝ => -x) (gaussCov_std n) (gaussCov_std n) := by
    refine measurePreserving_pi (fun _ : Fin n => gaussianReal 0 1)
      (fun _ => gaussianReal 0 1) (f := fun _ x => -x) fun _ => ⟨measurable_neg, ?_⟩
    rw [gaussianReal_map_neg, neg_zero]
  have h2 : ∫ x, -x ∂gaussCov_std n = ∫ x, x ∂gaussCov_std n :=
    h.integral_comp (MeasurableEquiv.neg (Fin n → ℝ)).measurableEmbedding (fun x => x)
  rw [integral_neg] at h2
  have h3 : (2 : ℝ) • ∫ x, x ∂gaussCov_std n = 0 := by
    rw [two_smul]
    nth_rw 1 [← h2]
    exact neg_add_cancel _
  exact (smul_eq_zero.1 h3).resolve_left two_ne_zero

lemma gaussCov_ac (n : ℕ) : gaussCov_std n ≪ volume := by
  induction n with
  | zero =>
    have h : gaussCov_std 0 = volume := by
      rw [volume_pi]
      unfold gaussCov_std
      rw [Measure.pi_of_empty, Measure.pi_of_empty]
    rw [h]
  | succ n ih =>
    have h1 := (measurePreserving_piFinSuccAbove
      (fun _ : Fin (n + 1) => gaussianReal 0 1) 0).symm
    have h2 := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
    have h3 : (gaussianReal 0 1).prod (gaussCov_std n) ≪
        (volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ)) :=
      (gaussianReal_absolutelyContinuous 0 one_ne_zero).prod ih
    have h4 := h3.map (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm.measurable
    rw [h1.map_eq] at h4
    rw [← Measure.volume_eq_prod, h2.map_eq] at h4
    exact h4

private lemma gaussCov_norm_memLp (n : ℕ) :
    MemLp (fun x : Fin n → ℝ => ‖x‖) 2 (gaussCov_std n) := by
  have := gaussCov_gaussian n
  exact (IsGaussian.memLp_two_id (μ := gaussCov_std n)).norm

private lemma gaussCov_abs_le {n : ℕ} {f : (Fin n → ℝ) → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    (x : Fin n → ℝ) : |f x| ≤ |f 0| + K * ‖x‖ := by
  have h := hf.dist_le_mul x 0
  rw [Real.dist_eq, dist_zero_right] at h
  have h2 := abs_sub_abs_le_abs_sub (f x) (f 0)
  linarith

lemma gaussCov_memLp {n : ℕ} {f : (Fin n → ℝ) → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) :
    MemLp f 2 (gaussCov_std n) := by
  have h1 : MemLp (fun _ : Fin n → ℝ => |f 0|) 2 (gaussCov_std n) := memLp_const _
  have h2 : MemLp (fun x : Fin n → ℝ => (K : ℝ) * ‖x‖) 2 (gaussCov_std n) :=
    (gaussCov_norm_memLp n).const_mul (K : ℝ)
  have h3 : MemLp (fun x : Fin n → ℝ => |f 0| + (K : ℝ) * ‖x‖) 2 (gaussCov_std n) := h1.add h2
  refine h3.mono' hf.continuous.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs]
  exact gaussCov_abs_le hf x

lemma gaussCov_d_le {n : ℕ} {f : (Fin n → ℝ) → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    (i : Fin n) (x : Fin n → ℝ) : |gaussCov_d f i x| ≤ K := by
  have h1 : ‖fderiv ℝ f x‖ ≤ K := norm_fderiv_le_of_lipschitz ℝ hf
  have h2 : ‖(Pi.single i 1 : Fin n → ℝ)‖ ≤ 1 := by
    rw [Pi.norm_single]
    simp
  have h3 := (fderiv ℝ f x).le_opNorm (Pi.single i 1)
  rw [Real.norm_eq_abs] at h3
  calc |gaussCov_d f i x| ≤ ‖fderiv ℝ f x‖ * ‖(Pi.single i 1 : Fin n → ℝ)‖ := h3
    _ ≤ K * 1 := mul_le_mul h1 h2 (norm_nonneg _) K.2
    _ = K := mul_one _

lemma gaussCov_d_measurable {n : ℕ} (f : (Fin n → ℝ) → ℝ) (i : Fin n) :
    Measurable (gaussCov_d f i) :=
  measurable_fderiv_apply_const ℝ f _

private lemma gaussCov_A_mp (n : ℕ) (θ : ℝ) :
    MeasurePreserving (gaussCov_A (n := n) θ) ((gaussCov_std n).prod (gaussCov_std n))
      (gaussCov_std n) := by
  have := gaussCov_gaussian n
  have hrot : ((gaussCov_std n).prod (gaussCov_std n)).map (ContinuousLinearMap.rotation (-θ))
      = (gaussCov_std n).prod (gaussCov_std n) :=
    IsGaussian.map_rotation_eq_self (μ := gaussCov_std n) (gaussCov_mean n) (-θ)
  have h : MeasurePreserving (ContinuousLinearMap.rotation (-θ))
      ((gaussCov_std n).prod (gaussCov_std n)) ((gaussCov_std n).prod (gaussCov_std n)) :=
    ⟨(ContinuousLinearMap.rotation (-θ)).continuous.measurable, hrot⟩
  have h2 := (measurePreserving_fst (μ := gaussCov_std n) (ν := gaussCov_std n)).comp h
  have e : (Prod.fst ∘ ContinuousLinearMap.rotation (-θ) :
      (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ)) = gaussCov_A θ := by
    funext p
    simp only [Function.comp_apply, ContinuousLinearMap.rotation_apply, Real.cos_neg,
      Real.sin_neg, neg_smul, gaussCov_A, sub_eq_add_neg]
  rwa [e] at h2

/-- The identity for bounded `C¹` Lipschitz functions. -/
private lemma gaussCov_smooth {n : ℕ} {g : (Fin n → ℝ) → ℝ} {C : ℝ} {K : ℝ≥0}
    (hg : ContDiff ℝ 1 g) (hC : ∀ x, |g x| ≤ C) (hK : LipschitzWith K g) :
    (∫ x, g x ^ 2 ∂gaussCov_std n) - (∫ x, g x ∂gaussCov_std n) ^ 2 =
      (∫ x, ∑ i, gaussCov_d g i x ^ 2 ∂gaussCov_std n)
        - (1 / 2) * ∫ θ in (0 : ℝ)..(π / 2), Real.sin θ * gaussCov_D g θ := by
  have := gaussCov_gaussian n
  set γ := gaussCov_std n with hγ
  set ν := γ.prod γ with hν
  have hgc : Continuous g := hg.continuous
  have hdg : Differentiable ℝ g := hg.differentiable one_ne_zero
  have hfc : Continuous (fderiv ℝ g) := hg.continuous_fderiv one_ne_zero
  have hdc : ∀ i, Continuous (gaussCov_d g i) := fun i => hfc.clm_apply continuous_const
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hnorm : Integrable (fun x : Fin n → ℝ => ‖x‖) γ :=
    (gaussCov_norm_memLp n).integrable one_le_two
  have hsum : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => ‖p.1‖ + ‖p.2‖) ν :=
    (hnorm.comp_fst _).add (hnorm.comp_snd _)
  set Φ : ℝ → (Fin n → ℝ) × (Fin n → ℝ) → ℝ :=
    fun θ p => g p.1 * g (Real.cos θ • p.1 + Real.sin θ • p.2) with hΦ
  set D1 : ℝ → (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun θ p =>
    g p.1 * fderiv ℝ g (Real.cos θ • p.1 + Real.sin θ • p.2)
      (-Real.sin θ • p.1 + Real.cos θ • p.2) with hD1
  set Cc : ℝ → ℝ := fun θ => ∫ p, ∑ i, gaussCov_d g i p.1 * gaussCov_d g i (gaussCov_A θ p) ∂ν
    with hCc
  have hΦc : ∀ θ, Continuous (Φ θ) := fun θ => by
    simp only [hΦ]; fun_prop
  have hD1c : ∀ θ, Continuous (D1 θ) := fun θ => by
    simp only [hD1]
    exact (hgc.comp continuous_fst).mul ((hfc.comp (by fun_prop)).clm_apply (by fun_prop))
  have hΦint : ∀ θ, Integrable (Φ θ) ν := fun θ =>
    Integrable.of_bound (hΦc θ).aestronglyMeasurable (C * C) (ae_of_all _ fun p => by
      simp only [hΦ, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hC _) (hC _) (abs_nonneg _) hC0)
  have hD1bound : ∀ θ p, ‖D1 θ p‖ ≤ C * K * (‖p.1‖ + ‖p.2‖) := fun θ p => by
    simp only [hD1, Real.norm_eq_abs, abs_mul]
    have h1 : |fderiv ℝ g (Real.cos θ • p.1 + Real.sin θ • p.2)
        (-Real.sin θ • p.1 + Real.cos θ • p.2)| ≤ K * (‖p.1‖ + ‖p.2‖) := by
      rw [← Real.norm_eq_abs]
      refine (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (norm_fderiv_le_of_lipschitz ℝ hK) ?_ (norm_nonneg _) K.2)
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_eq_abs, abs_neg]
        exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
    calc |g p.1| * |_| ≤ C * (K * (‖p.1‖ + ‖p.2‖)) :=
          mul_le_mul (hC _) h1 (abs_nonneg _) hC0
      _ = _ := by ring
  have hderiv : ∀ θ, HasDerivAt (fun t => ∫ p, Φ t p ∂ν) (∫ p, D1 θ p ∂ν) θ := fun θ => by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ) univ_mem
      (Eventually.of_forall fun t => (hΦc t).aestronglyMeasurable) (hΦint θ)
      (hD1c θ).aestronglyMeasurable (ae_of_all _ fun p t _ => hD1bound t p)
      (hsum.const_mul (C * K)) (ae_of_all _ fun p t _ => ?_)).2
    have h1 := (Real.hasDerivAt_cos t).smul_const p.1
    have h2 := (Real.hasDerivAt_sin t).smul_const p.2
    have hc := (hdg (Real.cos t • p.1 + Real.sin t • p.2)).hasFDerivAt.comp_hasDerivAt t
      (h1.add h2)
    simpa [hΦ, hD1, Function.comp_def] using hc.const_mul (g p.1)
  have hsplit : ∀ (x w : Fin n → ℝ), fderiv ℝ g x w = ∑ i, w i * gaussCov_d g i x := by
    intro x w
    have h := LinearMap.pi_apply_eq_sum_univ (fderiv ℝ g x : (Fin n → ℝ) →ₗ[ℝ] ℝ) w
    refine h.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [smul_eq_mul]
    congr 1
    change fderiv ℝ g x _ = fderiv ℝ g x _
    congr 1
    funext j
    simp [Pi.single_apply, eq_comm]
  have hdint : ∀ θ, Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      ∑ i, gaussCov_d g i p.1 * gaussCov_d g i (gaussCov_A θ p)) ν := fun θ => by
    refine integrable_finsetSum _ fun i _ => Integrable.of_bound ?_ (K * K)
       (ae_of_all _ fun p => ?_)
    · exact (((hdc i).comp continuous_fst).mul ((hdc i).comp
        (by unfold gaussCov_A; fun_prop))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (gaussCov_d_le hK _ _) (gaussCov_d_le hK _ _) (abs_nonneg _) K.2
  have hD1int : ∀ θ, ∫ p, D1 θ p ∂ν = -Real.sin θ * Cc θ := by
    intro θ
    set c := Real.cos θ with hc
    set s := Real.sin θ with hs
    set Kf : (Fin n → ℝ) × (Fin n → ℝ) → ℝ :=
      fun q => g (c • q.1 - s • q.2) * ∑ i, q.2 i * gaussCov_d g i q.1 with hKf
    have hKc : Continuous Kf := by
      simp only [hKf]
      refine (hgc.comp (by fun_prop)).mul (continuous_finsetSum _ fun i _ => ?_)
      exact ((continuous_apply i).comp continuous_snd).mul ((hdc i).comp continuous_fst)
    have hDK : D1 θ = Kf ∘ ContinuousLinearMap.rotation θ := by
      funext p
      simp only [hD1, hKf, Function.comp_apply, ContinuousLinearMap.rotation_apply, ← hc, ← hs]
      rw [← hsplit]
      congr 2
      have : c • (c • p.1 + s • p.2) - s • (-s • p.1 + c • p.2) = (c ^ 2 + s ^ 2) • p.1 := by
        module
      rw [this, hc, hs, Real.cos_sq_add_sin_sq, one_smul]
    have hrot : ν.map (ContinuousLinearMap.rotation θ) = ν :=
      IsGaussian.map_rotation_eq_self (μ := γ) (gaussCov_mean n) θ
    have hcoord : ∀ i : Fin n, Integrable (fun q : (Fin n → ℝ) × (Fin n → ℝ) =>
        g (c • q.1 - s • q.2) * (q.2 i * gaussCov_d g i q.1)) ν := fun i => by
      refine (hsum.const_mul (C * K)).mono' ?_ (ae_of_all _ fun q => ?_)
      · exact ((hgc.comp (by fun_prop)).mul (((continuous_apply i).comp continuous_snd).mul
          ((hdc i).comp continuous_fst))).aestronglyMeasurable
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have h1 : |q.2 i| ≤ ‖q.1‖ + ‖q.2‖ :=
        (norm_le_pi_norm q.2 i).trans (le_add_of_nonneg_left (norm_nonneg _))
      calc |g (c • q.1 - s • q.2)| * (|q.2 i| * |gaussCov_d g i q.1|)
          ≤ C * ((‖q.1‖ + ‖q.2‖) * K) :=
            mul_le_mul (hC _) (mul_le_mul h1 (gaussCov_d_le hK _ _) (abs_nonneg _)
              (add_nonneg (norm_nonneg _) (norm_nonneg _)))
              (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hC0
        _ = C * K * (‖q.1‖ + ‖q.2‖) := by ring
    have hKsum : Kf = fun q => ∑ i, g (c • q.1 - s • q.2) * (q.2 i * gaussCov_d g i q.1) := by
      funext q
      simp only [hKf, Finset.mul_sum]
    have hKint : Integrable Kf ν := by
      rw [hKsum]
      exact integrable_finsetSum _ fun i _ => hcoord i
    have hDK' : ∫ p, D1 θ p ∂ν = ∫ q, Kf q ∂ν := by
      rw [hDK]
      show ∫ p, Kf (ContinuousLinearMap.rotation θ p) ∂ν = _
      rw [← integral_map (ContinuousLinearMap.rotation θ).continuous.aemeasurable
        (by rw [hrot]; exact hKc.aestronglyMeasurable), hrot]
    have hstein : ∀ (i : Fin n) (u : Fin n → ℝ),
        ∫ w, w i * g (c • u - s • w) ∂γ = -s * ∫ w, gaussCov_d g i (c • u - s • w) ∂γ := by
      intro i u
      rw [← integral_const_mul]
      refine LQGDimension.SteinIBP.integral_coord_mul_pi i
        (h := fun w => g (c • u - s • w)) (h' := fun w => -s * gaussCov_d g i (c • u - s • w))
        (C := C) (C' := K) (fun x t => ?_) (hgc.comp (by fun_prop))
        (continuous_const.mul ((hdc i).comp (by fun_prop))).measurable (fun x => hC _)
        (fun x => ?_)
      · have hcurve : HasDerivAt (fun r : ℝ => c • u - s • (x + r • (Pi.single i 1 : Fin n → ℝ)))
            (-(s • (Pi.single i 1 : Fin n → ℝ))) t := by
          have := (((hasDerivAt_id t).smul_const (Pi.single i 1 : Fin n → ℝ)).const_add
            x).const_smul s
          simpa using this.const_sub (c • u)
        have h := (hdg (c • u - s • (x + t • (Pi.single i 1 : Fin n → ℝ)))).hasFDerivAt
          |>.comp_hasDerivAt t hcurve
        refine h.congr_deriv ?_
        simp [gaussCov_d, map_neg, map_smul]
      · rw [abs_mul, abs_neg]
        calc |s| * |gaussCov_d g i (c • u - s • x)| ≤ 1 * K :=
              mul_le_mul (Real.abs_sin_le_one _) (gaussCov_d_le hK _ _) (abs_nonneg _) zero_le_one
          _ = K := one_mul _
    have hA : ∀ i : Fin n, Integrable (fun q : (Fin n → ℝ) × (Fin n → ℝ) =>
        gaussCov_d g i q.1 * gaussCov_d g i (c • q.1 - s • q.2)) ν := fun i => by
      refine Integrable.of_bound ?_ (K * K)
       (ae_of_all _ fun p => ?_)
      · exact (((hdc i).comp continuous_fst).mul ((hdc i).comp (by fun_prop))).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (gaussCov_d_le hK _ _) (gaussCov_d_le hK _ _) (abs_nonneg _) K.2
    have hone : ∀ i : Fin n, ∫ q, g (c • q.1 - s • q.2) * (q.2 i * gaussCov_d g i q.1) ∂ν
        = -s * ∫ q, gaussCov_d g i q.1 * gaussCov_d g i (c • q.1 - s • q.2) ∂ν := by
      intro i
      rw [integral_prod _ (hcoord i), integral_prod _ (hA i), ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun u => ?_)
      have h1 : ∫ w, g (c • u - s • w) * (w i * gaussCov_d g i u) ∂γ
          = gaussCov_d g i u * ∫ w, w i * g (c • u - s • w) ∂γ := by
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun w => by ring)
      simp only
      rw [h1, hstein i u, integral_const_mul]
      ring
    rw [hDK', hKsum, integral_finsetSum _ fun i _ => hcoord i]
    simp only [hCc, gaussCov_A, ← hc, ← hs]
    rw [integral_finsetSum _ fun i _ => hA i, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => hone i
  have hCcont : Continuous Cc := by
    refine continuous_of_dominated (bound := fun _ => ∑ _i : Fin n, (K : ℝ) * K)
      (fun θ => (hdint θ).aestronglyMeasurable) (fun θ => ae_of_all _ fun p => ?_)
      (integrable_const _) (ae_of_all _ fun p => ?_)
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (gaussCov_d_le hK _ _) (gaussCov_d_le hK _ _) (abs_nonneg _) K.2
    · refine continuous_finsetSum _ fun i _ => continuous_const.mul ((hdc i).comp ?_)
      unfold gaussCov_A
      fun_prop
  have hftc : ∫ θ in (0 : ℝ)..(π / 2), -Real.sin θ * Cc θ
      = (∫ p, Φ (π / 2) p ∂ν) - ∫ p, Φ 0 p ∂ν := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun θ => ∫ p, Φ θ p ∂ν)
      (fun θ _ => ?_) (Continuous.intervalIntegrable
        (by fun_prop : Continuous fun θ => -Real.sin θ * Cc θ) _ _)
    rw [← hD1int]
    exact hderiv θ
  have h0 : ∫ p, Φ 0 p ∂ν = ∫ x, g x ^ 2 ∂γ := by
    simp only [hΦ, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero]
    rw [integral_fun_fst (fun x => g x * g x)]
    simp [pow_two]
  have h1 : ∫ p, Φ (π / 2) p ∂ν = (∫ x, g x ∂γ) ^ 2 := by
    simp only [hΦ, Real.cos_pi_div_two, Real.sin_pi_div_two, one_smul, zero_smul, zero_add]
    rw [integral_prod_mul (fun x => g x) (fun y => g y), pow_two]
  have hsq : ∀ i : Fin n, Integrable (fun x => gaussCov_d g i x ^ 2) γ := fun i =>
    Integrable.of_bound ((hdc i).pow 2).aestronglyMeasurable ((K : ℝ) ^ 2) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (gaussCov_d_le hK _ _) 2)
  set E := ∫ x, ∑ i, gaussCov_d g i x ^ 2 ∂γ with hE
  have hEint : Integrable (fun x => ∑ i, gaussCov_d g i x ^ 2) γ :=
    integrable_finsetSum _ fun i _ => hsq i
  have hCD : ∀ θ, Cc θ = E - (1 / 2) * gaussCov_D g θ := by
    intro θ
    have hfst : MeasurePreserving Prod.fst ν γ := measurePreserving_fst
    have hA : MeasurePreserving (gaussCov_A θ) ν γ := gaussCov_A_mp n θ
    have hE1 : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
        ∑ i, gaussCov_d g i p.1 ^ 2) ν := hfst.integrable_comp_of_integrable hEint
    have hE2 : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
        ∑ i, gaussCov_d g i (gaussCov_A θ p) ^ 2) ν := hA.integrable_comp_of_integrable hEint
    have hI1 : ∫ p, ∑ i, gaussCov_d g i p.1 ^ 2 ∂ν = E := by
      rw [integral_fun_fst (fun x => ∑ i, gaussCov_d g i x ^ 2)]
      simp [hE]
    have hI2 : ∫ p, ∑ i, gaussCov_d g i (gaussCov_A θ p) ^ 2 ∂ν = E := by
      have h := integral_map (μ := ν) (φ := gaussCov_A θ) hA.measurable.aemeasurable
        (f := fun x => ∑ i, gaussCov_d g i x ^ 2)
        (by rw [hA.map_eq]; exact hEint.aestronglyMeasurable)
      rw [hA.map_eq] at h
      exact h.symm
    have hD : gaussCov_D g θ = E + E - 2 * Cc θ := by
      have e : (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
          ∑ i, (gaussCov_d g i (gaussCov_A θ p) - gaussCov_d g i p.1) ^ 2)
          = fun p => (∑ i, gaussCov_d g i p.1 ^ 2) + (∑ i, gaussCov_d g i (gaussCov_A θ p) ^ 2)
            - 2 * ∑ i, gaussCov_d g i p.1 * gaussCov_d g i (gaussCov_A θ p) := by
        funext p
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      have h := congrArg (fun F => ∫ p, F p ∂ν) e
      simp only at h
      rw [gaussCov_D, ← hγ, ← hν, h, integral_sub (hE1.fun_add hE2) ((hdint θ).const_mul 2),
        integral_add hE1 hE2, integral_const_mul, hI1, hI2]
    rw [hD]
    ring
  have hDcont : Continuous (gaussCov_D g) := by
    have e : gaussCov_D g = fun θ => 2 * (E - Cc θ) := by
      funext θ
      rw [hCD θ]
      ring
    rw [e]
    exact continuous_const.mul (continuous_const.sub hCcont)
  have hint : ∫ θ in (0 : ℝ)..(π / 2), Real.sin θ * Cc θ
      = E - (1 / 2) * ∫ θ in (0 : ℝ)..(π / 2), Real.sin θ * gaussCov_D g θ := by
    have e : (fun θ => Real.sin θ * Cc θ)
        = fun θ => Real.sin θ * E - (1 / 2) * (Real.sin θ * gaussCov_D g θ) := by
      funext θ
      rw [hCD θ]
      ring
    have hi1 : IntervalIntegrable (fun θ => Real.sin θ * E) volume 0 (π / 2) :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have hi2 : IntervalIntegrable (fun θ => (1 / 2 : ℝ) * (Real.sin θ * gaussCov_D g θ))
        volume 0 (π / 2) := by
      have hc : Continuous fun θ => (1 / 2 : ℝ) * (Real.sin θ * gaussCov_D g θ) :=
        continuous_const.mul (Real.continuous_sin.mul hDcont)
      exact hc.intervalIntegrable _ _
    rw [e, intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, integral_sin,
      Real.cos_zero, Real.cos_pi_div_two]
    ring
  have hneg : ∫ θ in (0 : ℝ)..(π / 2), -Real.sin θ * Cc θ
      = -∫ θ in (0 : ℝ)..(π / 2), Real.sin θ * Cc θ := by
    rw [← intervalIntegral.integral_neg]
    simp only [neg_mul]
  rw [hneg, h0, h1, hint] at hftc
  linarith

/-- The identity for Lipschitz functions, with the integrability in `θ`. -/
private lemma gaussCov_identity {n : ℕ} {f : (Fin n → ℝ) → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) :
    IntervalIntegrable (fun θ => Real.sin θ * gaussCov_D f θ) volume 0 (π / 2) ∧
    (∫ x, f x ^ 2 ∂gaussCov_std n) - (∫ x, f x ∂gaussCov_std n) ^ 2 =
      (∫ x, ∑ i, gaussCov_d f i x ^ 2 ∂gaussCov_std n)
        - (1 / 2) * ∫ θ in (0 : ℝ)..(π / 2), Real.sin θ * gaussCov_D f θ := by
  set γ := gaussCov_std n with hγ
  set ν := γ.prod γ with hν
  -- truncation and mollification
  let b : ℕ → ContDiffBump (0 : Fin n → ℝ) := fun m =>
    { rIn := 1 / (2 * (m + 1)), rOut := 1 / (m + 1), rIn_pos := by positivity
      rIn_lt_rOut := by
        apply one_div_lt_one_div_of_lt (by positivity)
        have : (0 : ℝ) < m + 1 := by positivity
        linarith }
  let h : ℕ → (Fin n → ℝ) → ℝ := fun m x => max (-(m : ℝ)) (min (m : ℝ) (f x))
  have hhl : ∀ m, LipschitzWith K (h m) := fun m => (hf.const_min (m : ℝ)).const_max (-(m : ℝ))
  have hhb : ∀ m x, |h m x| ≤ m := fun m x => by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hhf : ∀ (m : ℕ) x, |h m x| ≤ |f x| := fun m x => by
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    simp only [h]
    rcases le_total 0 (f x) with h0 | h0
    · have h1 : 0 ≤ min (m : ℝ) (f x) := le_min hm h0
      rw [max_eq_right (by linarith), abs_of_nonneg h1, abs_of_nonneg h0]
      exact min_le_right _ _
    · rw [min_eq_right (by linarith), abs_of_nonpos (max_le (by linarith) h0),
        abs_of_nonpos h0]
      exact neg_le_neg (le_max_right _ _)
  set g : ℕ → (Fin n → ℝ) → ℝ := fun m =>
    (b m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h m with hg
  have hρi : ∀ m, Integrable ((b m).normed volume) volume := fun m => (b m).integrable_normed
  have hρ0 : ∀ m y, 0 ≤ (b m).normed volume y := fun m y => (b m).nonneg_normed y
  have hρ1 : ∀ m, ∫ y, (b m).normed volume y = 1 := fun m => (b m).integral_normed
  have hgx : ∀ m x, g m x = ∫ y, (b m).normed volume y * h m (x - y) := fun m x => by
    simp only [hg, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have hint : ∀ m x, Integrable (fun y => (b m).normed volume y * h m (x - y)) volume := by
    intro m x
    refine (hρi m).mul_bdd (c := m) ?_ (ae_of_all _ fun y => ?_)
    · exact ((hhl m).continuous.comp (by fun_prop)).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      exact hhb _ _
  have hgc : ∀ m, ContDiff ℝ 1 (g m) := fun m =>
    (b m).hasCompactSupport_normed.contDiff_convolution_left _ (b m).contDiff_normed
      (hhl m).continuous.locallyIntegrable
  have hgb : ∀ m x, |g m x| ≤ m := fun m x => by
    rw [hgx, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le ((hρi m).mul_const (m : ℝ)) (ae_of_all _ fun y => ?_)).trans
      (by rw [integral_mul_const, hρ1, one_mul])
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ0 m y)]
    exact mul_le_mul_of_nonneg_left (hhb _ _) (hρ0 m y)
  have hgl : ∀ m, LipschitzWith K (g m) := fun m => by
    refine LipschitzWith.of_dist_le_mul fun x x' => ?_
    rw [dist_eq_norm, hgx, hgx, ← integral_sub (hint m x) (hint m x')]
    refine (norm_integral_le_of_norm_le ((hρi m).mul_const (K * dist x x'))
      (ae_of_all _ fun y => ?_)).trans (by rw [integral_mul_const, hρ1, one_mul])
    rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ0 m y)]
    refine mul_le_mul_of_nonneg_left ?_ (hρ0 m y)
    have := (hhl m).dist_le_mul (x - y) (x' - y)
    rwa [Real.dist_eq, dist_sub_right] at this
  have hro : Tendsto (fun m => (b m).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hgh : ∀ m x, |g m x - h m x| ≤ K * (b m).rOut := fun m x => by
    rw [← Real.dist_eq]
    refine (b m).dist_normed_convolution_le (hhl m).continuous.aestronglyMeasurable
      fun z hz => ?_
    exact ((hhl m).dist_le_mul z x).trans
      (mul_le_mul_of_nonneg_left (le_of_lt (Metric.mem_ball.1 hz)) K.2)
  have hro1 : ∀ m, (b m).rOut ≤ 1 := fun m => by
    change 1 / ((m : ℝ) + 1) ≤ 1
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hbound : ∀ m x, |g m x| ≤ |f x| + K := fun m x => by
    have h1 := (abs_sub_abs_le_abs_sub (g m x) (h m x)).trans (hgh m x)
    have h2 : (K : ℝ) * (b m).rOut ≤ K := mul_le_of_le_one_right K.2 (hro1 m)
    linarith [hhf m x]
  have hev : ∀ x, ∀ᶠ m : ℕ in atTop, ∀ z ∈ Metric.ball x 2, h m z = f z := by
    intro x
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (|f x| + 2 * K)] with m hm
    intro z hz
    have h1 : |f z - f x| ≤ 2 * K := by
      rw [← Real.dist_eq]
      refine (hf.dist_le_mul z x).trans ?_
      rw [mul_comm (2 : ℝ)]
      exact mul_le_mul_of_nonneg_left (le_of_lt (Metric.mem_ball.1 hz)) K.2
    have h2 : |f z| ≤ m := by
      have := abs_sub_abs_le_abs_sub (f z) (f x)
      linarith
    rw [abs_le] at h2
    simp only [h]
    rw [min_eq_right h2.2, max_eq_right h2.1]
  have hgf : ∀ x, Tendsto (fun m => g m x) atTop (𝓝 (f x)) := by
    intro x
    rw [tendsto_iff_dist_tendsto_zero]
    have h0 : Tendsto (fun m => (K : ℝ) * (b m).rOut) atTop (𝓝 0) := by
      simpa using hro.const_mul (K : ℝ)
    refine squeeze_zero' (Eventually.of_forall fun m => dist_nonneg) ?_ h0
    filter_upwards [hev x] with m hm
    rw [Real.dist_eq, ← hm x (Metric.mem_ball_self (by norm_num))]
    exact hgh m x
  -- derivatives
  have hgd : ∀ m i x, gaussCov_d (g m) i x
      = ((b m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          (gaussCov_d (h m) i)) x := by
    intro m i x
    set e : Fin n → ℝ := Pi.single i 1 with he
    have hae : ∀ᵐ y ∂(volume : Measure (Fin n → ℝ)), DifferentiableAt ℝ (h m) (x - y) :=
      (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae
        (hhl m).ae_differentiableAt
    have hline : ∀ (y : Fin n → ℝ), HasDerivAt (fun t : ℝ => x + t • e - y) e 0 := by
      intro y
      have := (((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x).sub_const y
      simpa using this
    have h1 : HasDerivAt (fun t : ℝ => ∫ y, (b m).normed volume y * h m (x + t • e - y))
        (∫ y, (b m).normed volume y * gaussCov_d (h m) i (x - y)) 0 := by
      refine (hasDerivAt_integral_of_dominated_loc_of_lip
        (F := fun t y => (b m).normed volume y * h m (x + t • e - y))
        (bound := fun y => (b m).normed volume y * (K * ‖e‖)) (s := univ) univ_mem
        (Eventually.of_forall fun t => (hint m (x + t • e)).aestronglyMeasurable)
        (hint m (x + (0 : ℝ) • e)) ?_ (ae_of_all _ fun y => ?_) ((hρi m).mul_const _) ?_).2
      · exact (b m).continuous_normed.aestronglyMeasurable.mul
          ((gaussCov_d_measurable (h m) i).comp (measurable_const.sub measurable_id)
            ).aestronglyMeasurable
      · refine LipschitzOnWith.of_dist_le_mul fun t _ t' _ => ?_
        rw [Real.coe_nnabs, abs_of_nonneg (mul_nonneg (hρ0 m y) (by positivity)),
          Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (hρ0 m y), mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (hρ0 m y)
        have := (hhl m).dist_le_mul (x + t • e - y) (x + t' • e - y)
        rw [Real.dist_eq, dist_sub_right, dist_add_left, dist_eq_norm, ← sub_smul,
          norm_smul, ← dist_eq_norm] at this
        calc _ ≤ (K : ℝ) * (dist t t' * ‖e‖) := this
          _ = K * ‖e‖ * dist t t' := by ring
      · filter_upwards [hae] with y hy
        have h0 : x + (0 : ℝ) • e - y = x - y := by simp
        have hd : HasFDerivAt (h m) (fderiv ℝ (h m) (x - y)) (x + (0 : ℝ) • e - y) := by
          rw [h0]
          exact hy.hasFDerivAt
        exact (hd.comp_hasDerivAt (0 : ℝ) (hline y)).const_mul _
    have h2 : HasDerivAt (fun t : ℝ => g m (x + t • e)) (gaussCov_d (g m) i x) 0 := by
      have h0 : x + (0 : ℝ) • e = x := by simp
      have hd : HasFDerivAt (g m) (fderiv ℝ (g m) x) (x + (0 : ℝ) • e) := by
        rw [h0]
        exact ((hgc m).differentiable one_ne_zero x).hasFDerivAt
      have hl : HasDerivAt (fun t : ℝ => x + t • e) e 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
      exact hd.comp_hasDerivAt (0 : ℝ) hl
    have h3 : (fun t : ℝ => g m (x + t • e))
        = fun t => ∫ y, (b m).normed volume y * h m (x + t • e - y) := by
      funext t
      exact hgx m _
    rw [h3] at h2
    rw [h2.unique h1]
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have hdf_loc : ∀ i, LocallyIntegrable (gaussCov_d f i) volume := fun i => by
    refine (locallyIntegrable_const (K : ℝ)).mono
      (gaussCov_d_measurable f i).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    simp only [Real.norm_eq_abs, NNReal.abs_eq]
    exact gaussCov_d_le hf i x
  have hdae : ∀ᵐ x ∂γ, ∀ i,
      Tendsto (fun m => gaussCov_d (g m) i x) atTop (𝓝 (gaussCov_d f i x)) := by
    refine (gaussCov_ac n).ae_le (ae_all_iff.2 fun i => ?_)
    have hc := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      (μ := volume) (φ := b) (l := atTop) (K := 2) hro (Eventually.of_forall fun m => by
        change 1 / ((m : ℝ) + 1) ≤ 2 * (1 / (2 * ((m : ℝ) + 1)))
        exact le_of_eq (by field_simp)) (hdf_loc i)
    filter_upwards [hc] with x hx
    refine hx.congr' ?_
    filter_upwards [hev x] with m hm
    rw [hgd]
    simp only [convolution_def]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    by_cases hy : (b m).normed volume y = 0
    · simp [hy]
    have hy' : y ∈ Metric.ball (0 : Fin n → ℝ) (b m).rOut := by
      rw [← (b m).support_normed_eq (μ := volume)]
      exact hy
    have hmem : x - y ∈ Metric.ball x 2 := by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]
      rw [Metric.mem_ball, dist_zero_right] at hy'
      linarith [hro1 m]
    have heq : h m =ᶠ[𝓝 (x - y)] f :=
      Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hmem) hm
    have : gaussCov_d f i (x - y) = gaussCov_d (h m) i (x - y) := by
      simp only [gaussCov_d, heq.fderiv_eq]
    simp only [this]
  -- the limit
  have hdom : MemLp (fun x => |f x| + K) 2 γ := (gaussCov_memLp hf).abs.add (memLp_const _)
  have hL1 : Tendsto (fun m => ∫ x, g m x ∂γ) atTop (𝓝 (∫ x, f x ∂γ)) :=
    tendsto_integral_of_dominated_convergence (fun x => |f x| + K)
      (fun m => (hgc m).continuous.aestronglyMeasurable) (hdom.integrable one_le_two)
      (fun m => ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hbound m x)
      (ae_of_all _ hgf)
  have hL2 : Tendsto (fun m => ∫ x, g m x ^ 2 ∂γ) atTop (𝓝 (∫ x, f x ^ 2 ∂γ)) :=
    tendsto_integral_of_dominated_convergence (fun x => (|f x| + K) ^ 2)
      (fun m => ((hgc m).continuous.pow 2).aestronglyMeasurable) hdom.integrable_sq
      (fun m => ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hbound m x) 2)
      (ae_of_all _ fun x => (hgf x).pow 2)
  have hL3 : Tendsto (fun m => ∫ x, ∑ i, gaussCov_d (g m) i x ^ 2 ∂γ) atTop
      (𝓝 (∫ x, ∑ i, gaussCov_d f i x ^ 2 ∂γ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => ∑ _i : Fin n, (K : ℝ) ^ 2)
      (fun m => ?_) (integrable_const _) (fun m => ae_of_all _ fun x => ?_) ?_
    · exact (Finset.measurable_sum _ fun i _ =>
        (gaussCov_d_measurable (g m) i).pow_const 2).aestronglyMeasurable
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (gaussCov_d_le (hgl m) _ _) 2
    · filter_upwards [hdae] with x hx
      exact tendsto_finsetSum _ fun i _ => (hx i).pow 2
  have hDb : ∀ (F : (Fin n → ℝ) → ℝ), LipschitzWith K F → ∀ p q : Fin n → ℝ,
      ‖∑ i, (gaussCov_d F i p - gaussCov_d F i q) ^ 2‖ ≤ ∑ _i : Fin n, (2 * (K : ℝ)) ^ 2 := by
    intro F hF p q
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    have h1 := gaussCov_d_le hF i p
    have h2 := gaussCov_d_le hF i q
    have h3 := abs_sub (gaussCov_d F i p) (gaussCov_d F i q)
    linarith
  have hDm : ∀ (F : (Fin n → ℝ) → ℝ) θ, Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      ∑ i, (gaussCov_d F i (gaussCov_A θ p) - gaussCov_d F i p.1) ^ 2) := by
    intro F θ
    refine Finset.measurable_sum _ fun i _ => ?_
    refine (((gaussCov_d_measurable F i).comp (gaussCov_A_mp n θ).measurable).sub
      ((gaussCov_d_measurable F i).comp measurable_fst)).pow_const 2
  have hDlim : ∀ θ, Tendsto (fun m => gaussCov_D (g m) θ) atTop (𝓝 (gaussCov_D f θ)) := by
    intro θ
    refine tendsto_integral_of_dominated_convergence (fun _ => ∑ _i : Fin n, (2 * (K : ℝ)) ^ 2)
      (fun m => (hDm (g m) θ).aestronglyMeasurable) (integrable_const _)
      (fun m => ae_of_all _ fun p => hDb _ (hgl m) _ _) ?_
    have h1 : ∀ᵐ p ∂ν, ∀ i, Tendsto (fun m => gaussCov_d (g m) i p.1) atTop
        (𝓝 (gaussCov_d f i p.1)) :=
      (measurePreserving_fst (μ := γ) (ν := γ)).quasiMeasurePreserving.ae hdae
    have h2 : ∀ᵐ p ∂ν, ∀ i, Tendsto (fun m => gaussCov_d (g m) i (gaussCov_A θ p)) atTop
        (𝓝 (gaussCov_d f i (gaussCov_A θ p))) :=
      (gaussCov_A_mp n θ).quasiMeasurePreserving.ae hdae
    filter_upwards [h1, h2] with p hp1 hp2
    exact tendsto_finsetSum _ fun i _ => ((hp2 i).sub (hp1 i)).pow 2
  have hDnorm : ∀ (F : (Fin n → ℝ) → ℝ), LipschitzWith K F → ∀ θ,
      ‖Real.sin θ * gaussCov_D F θ‖ ≤ ∑ _i : Fin n, (2 * (K : ℝ)) ^ 2 := by
    intro F hF θ
    have h1 : ‖gaussCov_D F θ‖ ≤ ∑ _i : Fin n, (2 * (K : ℝ)) ^ 2 := by
      refine (norm_integral_le_of_norm_le (integrable_const _)
        (ae_of_all _ fun p => hDb F hF _ _)).trans ?_
      simp
    rw [norm_mul]
    calc ‖Real.sin θ‖ * ‖gaussCov_D F θ‖ ≤ 1 * ∑ _i : Fin n, (2 * (K : ℝ)) ^ 2 :=
          mul_le_mul (by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _) h1 (norm_nonneg _)
            zero_le_one
      _ = _ := one_mul _
  have hDsm : ∀ m, AEStronglyMeasurable (fun θ => Real.sin θ * gaussCov_D (g m) θ)
      (volume : Measure ℝ) := by
    intro m
    have hc : Continuous (gaussCov_D (g m)) := by
      refine continuous_of_dominated (bound := fun _ => ∑ _i : Fin n, (2 * (K : ℝ)) ^ 2)
        (fun θ => (hDm (g m) θ).aestronglyMeasurable)
        (fun θ => ae_of_all _ fun p => hDb _ (hgl m) _ _) (integrable_const _)
        (ae_of_all _ fun p => ?_)
      have hdc : ∀ i, Continuous (gaussCov_d (g m) i) := fun i =>
        ((hgc m).continuous_fderiv one_ne_zero).clm_apply continuous_const
      refine continuous_finsetSum _ fun i _ => (((hdc i).comp ?_).sub continuous_const).pow 2
      unfold gaussCov_A
      fun_prop
    exact (Real.continuous_sin.mul hc).aestronglyMeasurable
  have hL4 : Tendsto (fun m => ∫ θ in (0 : ℝ)..(π / 2), Real.sin θ * gaussCov_D (g m) θ) atTop
      (𝓝 (∫ θ in (0 : ℝ)..(π / 2), Real.sin θ * gaussCov_D f θ)) :=
    intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => ∑ _i : Fin n, (2 * (K : ℝ)) ^ 2)
      (Eventually.of_forall fun m => (hDsm m).restrict)
      (Eventually.of_forall fun m => ae_of_all _ fun θ _ => hDnorm _ (hgl m) θ)
      intervalIntegrable_const (ae_of_all _ fun θ _ => (hDlim θ).const_mul _)
  have hmeas : AEStronglyMeasurable (fun θ => Real.sin θ * gaussCov_D f θ)
      (volume : Measure ℝ) :=
    aestronglyMeasurable_of_tendsto_ae atTop hDsm (ae_of_all _ fun θ => (hDlim θ).const_mul _)
  refine ⟨?_, ?_⟩
  · refine (intervalIntegrable_const
      (c := ∑ _i : Fin n, (2 * (K : ℝ)) ^ 2)).mono_fun' hmeas.restrict
      (ae_of_all _ fun θ => hDnorm f hf θ)
  have hid : ∀ m, (∫ x, g m x ^ 2 ∂γ) - (∫ x, g m x ∂γ) ^ 2 =
      (∫ x, ∑ i, gaussCov_d (g m) i x ^ 2 ∂γ)
        - (1 / 2) * ∫ θ in (0 : ℝ)..(π / 2), Real.sin θ * gaussCov_D (g m) θ :=
    fun m => gaussCov_smooth (hgc m) (hgb m) (hgl m)
  have hleft := hL2.sub (hL1.pow 2)
  have hright := hL3.sub (hL4.const_mul (1 / 2 : ℝ))
  exact tendsto_nhds_unique (hleft.congr hid) hright

private lemma gaussCov_variance {n : ℕ} {f : (Fin n → ℝ) → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) :
    variance f (gaussCov_std n)
      = (∫ x, f x ^ 2 ∂gaussCov_std n) - (∫ x, f x ∂gaussCov_std n) ^ 2 := by
  rw [variance_eq_sub (gaussCov_memLp hf)]
  rfl

private lemma gaussCov_D_nonneg {n : ℕ} (f : (Fin n → ℝ) → ℝ) (θ : ℝ) : 0 ≤ gaussCov_D f θ :=
  integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The Gaussian Poincaré inequality for Lipschitz functions. -/
theorem gaussCov_poincare {n : ℕ} {f : (Fin n → ℝ) → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) :
    variance f (gaussCov_std n) ≤ ∫ x, ∑ i, gaussCov_d f i x ^ 2 ∂gaussCov_std n := by
  rw [gaussCov_variance hf, (gaussCov_identity hf).2]
  have h : 0 ≤ ∫ θ in (0 : ℝ)..(π / 2), Real.sin θ * gaussCov_D f θ := by
    refine intervalIntegral.integral_nonneg (by positivity) fun θ hθ => ?_
    exact mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1
      (hθ.2.trans (by linarith [Real.pi_pos]))) (gaussCov_D_nonneg _ _)
  linarith

/-- Equality in the Poincaré inequality: the gradient takes the same value at `U` and at
`cos θ U - sin θ V` for some `θ` strictly between `0` and `π / 2`. -/
theorem gaussCov_equality {n : ℕ} {f : (Fin n → ℝ) → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    (h : ∫ x, ∑ i, gaussCov_d f i x ^ 2 ∂gaussCov_std n ≤ variance f (gaussCov_std n)) :
    ∃ θ ∈ Ioo (0 : ℝ) (π / 2), ∀ i, ∀ᵐ p ∂(gaussCov_std n).prod (gaussCov_std n),
      gaussCov_d f i (gaussCov_A θ p) = gaussCov_d f i p.1 := by
  obtain ⟨hint, hid⟩ := gaussCov_identity hf
  rw [gaussCov_variance hf, hid] at h
  have hpi : (0 : ℝ) < π / 2 := by positivity
  have hnn : ∀ θ ∈ Ioc (0 : ℝ) (π / 2), 0 ≤ Real.sin θ * gaussCov_D f θ := fun θ hθ =>
    mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le
      (hθ.2.trans (by linarith [Real.pi_pos]))) (gaussCov_D_nonneg _ _)
  have hnn' : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Ioc 0 (π / 2))]
      fun θ => Real.sin θ * gaussCov_D f θ :=
    (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ hnn)
  have h0 : ∫ θ in (0 : ℝ)..(π / 2), Real.sin θ * gaussCov_D f θ = 0 := by
    refine le_antisymm (by linarith) ?_
    rw [intervalIntegral.integral_of_le hpi.le]
    exact integral_nonneg_of_ae hnn'
  have hae := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hpi.le hnn' hint).1 h0
  have hex : ∃ θ ∈ Ioo (0 : ℝ) (π / 2), Real.sin θ * gaussCov_D f θ = 0 := by
    by_contra hcon
    push Not at hcon
    have hsub : Ioo (0 : ℝ) (π / 2) ⊆ {θ | ¬ (Real.sin θ * gaussCov_D f θ = (0 : ℝ → ℝ) θ)} ∩
        Ioc 0 (π / 2) := fun θ hθ => ⟨hcon θ hθ, Ioo_subset_Ioc_self hθ⟩
    have hz : volume (Ioo (0 : ℝ) (π / 2)) = 0 := by
      refine measure_mono_null hsub ?_
      have := ae_iff.1 hae
      rwa [Measure.restrict_apply' measurableSet_Ioc] at this
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hz
    linarith
  obtain ⟨θ, hθ, hz⟩ := hex
  refine ⟨θ, hθ, fun i => ?_⟩
  have hsin : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ.1 (hθ.2.trans (by linarith [Real.pi_pos]))
  have hD : gaussCov_D f θ = 0 := (mul_eq_zero.1 hz).resolve_left hsin.ne'
  have hFi : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      ∑ j, (gaussCov_d f j (gaussCov_A θ p) - gaussCov_d f j p.1) ^ 2)
      ((gaussCov_std n).prod (gaussCov_std n)) := by
    refine Integrable.of_bound ?_ (∑ _j : Fin n, (2 * (K : ℝ)) ^ 2) (ae_of_all _ fun p => ?_)
    · refine (Finset.measurable_sum _ fun j _ => ?_).aestronglyMeasurable
      exact (((gaussCov_d_measurable f j).comp (gaussCov_A_mp n θ).measurable).sub
        ((gaussCov_d_measurable f j).comp measurable_fst)).pow_const 2
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [Real.norm_eq_abs, abs_pow]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      have h1 := gaussCov_d_le hf j (gaussCov_A θ p)
      have h2 := gaussCov_d_le hf j p.1
      have h3 := abs_sub (gaussCov_d f j (gaussCov_A θ p)) (gaussCov_d f j p.1)
      linarith
  have hz2 := (integral_eq_zero_iff_of_nonneg
    (fun p => Finset.sum_nonneg fun _ _ => sq_nonneg _) hFi).1 hD
  filter_upwards [hz2] with p hp
  have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).1 hp i (Finset.mem_univ _)
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)

end D4
