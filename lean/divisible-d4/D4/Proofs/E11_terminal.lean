-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
The observation time (l.1320-1335), for one realisation.

The lattice pairing of the terminal value is moved, by the symmetry of the walk, onto the
test function.  The walk applied to the test function is compared with its Gaussian
averages one step at a time (both are averages of translates, so the errors add), the
far region is cut off with Gaussian tails, and the limit of the lattice sources is used
against the resulting continuous compactly supported function of time and place.
-/
import D4.Pieces.Evolution
import D4.Proofs.Shared.HeatPot
import D4.Proofs.Shared.HeatSemigroup
import Sandpile.Support.TightSmallPower

open MeasureTheory ProbabilityTheory Filter
open LatticeProb LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology ContDiff

-- the fourth derivative is a continuous linear map nested four deep
set_option maxSynthPendingDepth 5

namespace D4

/-! ### The Gaussian weight and its moments -/

/-- The density of the Gaussian with variance `1/4` in each coordinate. -/
private noncomputable def E11_G (w : E4) : ℝ := heatKernelBM 4 1 0 w

private lemma E11_G_eq (w : E4) : E11_G w = 4 / Real.pi ^ 2 * Real.exp (-2 * ‖w‖ ^ 2) := by
  unfold E11_G
  rw [HeatPot_kernel_eq one_pos, zero_sub, norm_neg]
  ring_nf

private lemma E11_G_nonneg (w : E4) : 0 ≤ E11_G w := by
  have := Real.pi_pos
  rw [E11_G_eq]
  positivity

private lemma E11_G_cont : Continuous E11_G := by
  have e : E11_G = fun w => 4 / Real.pi ^ 2 * Real.exp (-2 * ‖w‖ ^ 2) := funext E11_G_eq
  rw [e]
  fun_prop

private lemma E11_G_neg (w : E4) : E11_G (-w) = E11_G w := by
  rw [E11_G_eq, E11_G_eq, norm_neg]

private lemma E11_exp_int {b : ℝ} (hb : 0 < b) :
    ∫ w : E4, Real.exp (-b * ‖w‖ ^ 2) = (Real.pi / b) ^ 2 := by
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb, finrank_euclideanSpace_fin]
  norm_num

private lemma E11_exp_integrable {b : ℝ} (hb : 0 < b) :
    Integrable (fun w : E4 => Real.exp (-b * ‖w‖ ^ 2)) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [E11_exp_int hb]
  have := Real.pi_pos
  positivity

private lemma E11_G_integrable : Integrable E11_G := by
  have e : E11_G = fun w => 4 / Real.pi ^ 2 * Real.exp (-2 * ‖w‖ ^ 2) := funext E11_G_eq
  rw [e]
  exact (E11_exp_integrable two_pos).const_mul _

private lemma E11_G_total : ∫ w, E11_G w = 1 := by
  have := Real.pi_pos
  simp_rw [E11_G_eq]
  rw [integral_const_mul, E11_exp_int two_pos]
  field_simp
  ring

private lemma E11_G_exp_eq (w : E4) :
    E11_G w * Real.exp (‖w‖ ^ 2) = 4 / Real.pi ^ 2 * Real.exp (-1 * ‖w‖ ^ 2) := by
  rw [E11_G_eq, mul_assoc, ← Real.exp_add]
  ring_nf

private lemma E11_G_exp_integrable :
    Integrable (fun w => E11_G w * Real.exp (‖w‖ ^ 2)) := by
  simp_rw [E11_G_exp_eq]
  exact (E11_exp_integrable one_pos).const_mul _

private lemma E11_G_exp_total : ∫ w, E11_G w * Real.exp (‖w‖ ^ 2) = 4 := by
  have := Real.pi_pos
  simp_rw [E11_G_exp_eq]
  rw [integral_const_mul, E11_exp_int one_pos]
  field_simp

private lemma E11_G_sq_le (w : E4) : E11_G w * ‖w‖ ^ 2 ≤ E11_G w * Real.exp (‖w‖ ^ 2) := by
  refine mul_le_mul_of_nonneg_left ?_ (E11_G_nonneg w)
  linarith [Real.add_one_le_exp (‖w‖ ^ 2)]

private lemma E11_G_four_le (w : E4) :
    E11_G w * ‖w‖ ^ 4 ≤ 2 * (E11_G w * Real.exp (‖w‖ ^ 2)) := by
  have h := Real.quadratic_le_exp_of_nonneg (sq_nonneg ‖w‖)
  have h4 : ‖w‖ ^ 4 = (‖w‖ ^ 2) ^ 2 := by ring
  have h5 : ‖w‖ ^ 4 ≤ 2 * Real.exp (‖w‖ ^ 2) := by
    rw [h4]
    nlinarith [sq_nonneg ‖w‖]
  calc E11_G w * ‖w‖ ^ 4 ≤ E11_G w * (2 * Real.exp (‖w‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left h5 (E11_G_nonneg w)
    _ = _ := by ring

private lemma E11_G_sq_integrable : Integrable (fun w => E11_G w * ‖w‖ ^ 2) := by
  refine Integrable.mono' E11_G_exp_integrable
    ((E11_G_cont.mul (by fun_prop)).aestronglyMeasurable) (Eventually.of_forall fun w => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (E11_G_nonneg w) (by positivity))]
  exact E11_G_sq_le w

private lemma E11_G_four_integrable : Integrable (fun w => E11_G w * ‖w‖ ^ 4) := by
  refine Integrable.mono' (E11_G_exp_integrable.const_mul 2)
    ((E11_G_cont.mul (by fun_prop)).aestronglyMeasurable) (Eventually.of_forall fun w => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (E11_G_nonneg w) (by positivity))]
  exact E11_G_four_le w

private lemma E11_G_sq_bound : ∫ w, E11_G w * ‖w‖ ^ 2 ≤ 4 := by
  rw [← E11_G_exp_total]
  exact integral_mono E11_G_sq_integrable E11_G_exp_integrable E11_G_sq_le

private lemma E11_G_four_bound : ∫ w, E11_G w * ‖w‖ ^ 4 ≤ 8 := by
  have h := integral_mono E11_G_four_integrable (E11_G_exp_integrable.const_mul 2) E11_G_four_le
  rw [integral_const_mul, E11_G_exp_total] at h
  linarith

/-! ### Second moments, through the product of one dimensional Gaussians -/

private noncomputable def E11_p (t : ℝ) : ℝ := gaussianPDFReal 0 (1 / 4) t

private lemma E11_p_eq (t : ℝ) :
    E11_p t = (Real.sqrt (Real.pi / 2))⁻¹ * Real.exp (-2 * t ^ 2) := by
  unfold E11_p gaussianPDFReal
  have h1 : 2 * Real.pi * ((1 / 4 : ℝ≥0) : ℝ) = Real.pi / 2 := by
    push_cast
    ring
  rw [h1]
  congr 2
  push_cast
  ring

private lemma E11_p_total : ∫ t, E11_p t = 1 :=
  integral_gaussianPDFReal_eq_one 0 (by norm_num)

private lemma E11_p_mean : ∫ t, E11_p t * t = 0 := by
  have h := integral_id_gaussianReal (μ := 0) (v := 1 / 4)
  rw [integral_gaussianReal_eq_integral_smul (by norm_num)] at h
  simpa only [E11_p, smul_eq_mul] using h

private lemma E11_p_var : ∫ t, E11_p t * t ^ 2 = 1 / 4 := by
  have h := variance_id_gaussianReal (μ := 0) (v := 1 / 4)
  rw [variance_of_integral_eq_zero measurable_id.aemeasurable
    (by simpa only [id_eq] using integral_id_gaussianReal),
    integral_gaussianReal_eq_integral_smul (by norm_num)] at h
  simp only [id_eq, smul_eq_mul] at h
  unfold E11_p
  rw [h]
  norm_num

private lemma E11_G_moment (i j : Fin 4) :
    ∫ w, E11_G w * (w i * w j) = if i = j then 1 / 4 else 0 := by
  have hprod : ∀ v : Fin 4 → ℝ, E11_G (WithLp.toLp 2 v) * (v i * v j)
      = ∏ k, E11_p (v k) * (if k = i then v k else 1) * (if k = j then v k else 1) := by
    intro v
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_ite_eq',
      Finset.prod_ite_eq']
    simp only [Finset.mem_univ, ite_true]
    have h1 : E11_G (WithLp.toLp 2 v) = ∏ k, E11_p (v k) := by
      have hπ := Real.pi_pos
      simp_rw [E11_p_eq]
      rw [E11_G_eq, Finset.prod_mul_distrib, ← Real.exp_sum, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, EuclideanSpace.real_norm_sq_eq, ← Finset.mul_sum]
      congr 1
      have h2 : Real.sqrt (Real.pi / 2) ^ 4 = (Real.pi / 2) ^ 2 := by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (by positivity)]
      rw [inv_pow, h2]
      field_simp
      ring
    rw [h1]
    ring
  have h := (PiLp.volume_preserving_toLp (Fin 4)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).measurableEmbedding
    (fun w : E4 => E11_G w * (w i * w j))
  rw [← h]
  simp only
  simp_rw [hprod]
  rw [integral_fintype_prod_volume_eq_prod
    (f := fun k t => E11_p t * (if k = i then t else 1) * (if k = j then t else 1))]
  have hfac : ∀ k, ∫ t, E11_p t * (if k = i then t else 1) * (if k = j then t else 1)
      = if k = i then (if k = j then 1 / 4 else 0) else (if k = j then 0 else 1) := by
    intro k
    by_cases hi : k = i <;> by_cases hj : k = j <;> simp only [hi, hj, ite_true, ite_false]
    · rw [← hi, ← hj]
      simp only [ite_true]
      simp_rw [mul_assoc, ← pow_two]
      exact E11_p_var
    all_goals
      first
        | (subst hi; simp only [hj, ite_false, mul_one]; exact E11_p_mean)
        | (subst hj; simp only [hi, ite_false, mul_one]; exact E11_p_mean)
        | (simp only [mul_one]; exact E11_p_total)
  rw [Finset.prod_congr rfl fun k _ => hfac k]
  by_cases h : i = j
  · subst h
    rw [ite_eq_left rfl, Finset.prod_eq_single i]
    · simp
    · intro k _ hk
      simp [hk]
    · simp
  · rw [ite_eq_right h]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [h]

/-! ### Gaussian averages of a function -/

/-- `E g(z + √s W)`. -/
private noncomputable def E11_Q (g : E4 → ℝ) (s : ℝ) (z : E4) : ℝ :=
  ∫ w, E11_G w * g (z + Real.sqrt s • w)

private lemma E11_integrand_int {g : E4 → ℝ} (hg : Continuous g) {M : ℝ}
    (hM : ∀ z, |g z| ≤ M) (s : ℝ) (z : E4) :
    Integrable (fun w => E11_G w * g (z + Real.sqrt s • w)) := by
  refine Integrable.mono' (E11_G_integrable.mul_const M)
    ((E11_G_cont.mul (hg.comp (by fun_prop))).aestronglyMeasurable)
    (Eventually.of_forall fun w => ?_)
  rw [norm_mul, Real.norm_of_nonneg (E11_G_nonneg w), Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hM _) (E11_G_nonneg w)

private lemma E11_Q_zero (g : E4 → ℝ) (z : E4) : E11_Q g 0 z = g z := by
  unfold E11_Q
  simp only [Real.sqrt_zero, zero_smul, add_zero]
  rw [integral_mul_const, E11_G_total, one_mul]

private lemma E11_Q_cont {g : E4 → ℝ} (hg : Continuous g) {M : ℝ} (hM : ∀ z, |g z| ≤ M) :
    Continuous (fun p : ℝ × E4 => E11_Q g p.1 p.2) := by
  refine continuous_of_dominated (bound := fun w => E11_G w * M)
    (fun p => (E11_integrand_int hg hM p.1 p.2).aestronglyMeasurable)
    (fun p => Eventually.of_forall fun w => ?_) (E11_G_integrable.mul_const M)
    (Eventually.of_forall fun w => ?_)
  · rw [norm_mul, Real.norm_of_nonneg (E11_G_nonneg w), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hM _) (E11_G_nonneg w)
  · exact continuous_const.mul (hg.comp (by fun_prop))

/-- The average is the integral against the heat kernel. -/
private lemma E11_Q_kernel (g : E4 → ℝ) {s : ℝ} (hs : 0 < s) (z : E4) :
    E11_Q g s z = ∫ x, heatKernelBM 4 s z x * g x := by
  have hr : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  have hr2 : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le
  have h1 : ∀ w : E4, E11_G w * g (z + Real.sqrt s • w)
      = (fun u : E4 => s ^ 2 * (heatKernelBM 4 s z (z + u) * g (z + u))) (Real.sqrt s • w) := by
    intro w
    have h2 : E11_G w = s ^ 2 * heatKernelBM 4 s z (z + Real.sqrt s • w) := by
      rw [E11_G_eq, HeatPot_kernel_eq hs]
      have h3 : ‖z - (z + Real.sqrt s • w)‖ ^ 2 = s * ‖w‖ ^ 2 := by
        rw [sub_add_cancel_left, norm_neg, norm_smul, mul_pow, Real.norm_of_nonneg hr.le, hr2]
      rw [h3]
      have h4 : -(2 * (s * ‖w‖ ^ 2) / s) = -2 * ‖w‖ ^ 2 := by
        field_simp
      rw [h4]
      field_simp
    simp only [h2]
    ring
  have h5 : ∫ w : E4, E11_G w * g (z + Real.sqrt s • w)
      = ∫ u : E4, heatKernelBM 4 s z (z + u) * g (z + u) := by
    have h7 := Measure.integral_comp_smul (volume : Measure E4)
      (fun u : E4 => s ^ 2 * (heatKernelBM 4 s z (z + u) * g (z + u))) (Real.sqrt s)
    rw [finrank_euclideanSpace_fin] at h7
    rw [integral_congr_ae (Eventually.of_forall h1), h7]
    have h6 : (Real.sqrt s) ^ 4 = s ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hr2]
    rw [h6, abs_of_pos (by positivity), integral_const_mul, smul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (by positivity), one_mul]
  unfold E11_Q
  rw [h5]
  exact integral_add_left_eq_self (fun x => heatKernelBM 4 s z x * g x) z

private lemma E11_kernel_nonneg {s : ℝ} (hs : 0 < s) (x y : E4) : 0 ≤ heatKernelBM 4 s x y := by
  have := Real.pi_pos
  rw [HeatPot_kernel_eq hs]
  positivity

private lemma E11_kernel_int {s : ℝ} (hs : 0 < s) (x : E4) :
    Integrable (fun z => heatKernelBM 4 s x z) := by
  have e : (fun z => heatKernelBM 4 s x z)
      = fun z => 4 / Real.pi ^ 2 * (s ^ 2)⁻¹ * Real.exp (-(2 / s) * ‖z - x‖ ^ 2) := by
    funext z
    rw [HeatPot_kernel_eq hs, norm_sub_rev]
    ring_nf
  rw [e]
  exact ((E11_exp_integrable (b := 2 / s) (by positivity)).comp_sub_right x).const_mul _

/-- The averages form a semigroup. -/
private lemma E11_Q_semigroup {g : E4 → ℝ} (hg : Continuous g) {M : ℝ} (hM : ∀ z, |g z| ≤ M)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (z : E4) :
    E11_Q g (a + b) z = E11_Q (E11_Q g b) a z := by
  rcases ha.eq_or_lt with ha0 | ha0
  · rw [← ha0, zero_add, E11_Q_zero]
  have hab : 0 < a + b := by positivity
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  rw [E11_Q_kernel g hab, E11_Q_kernel _ ha0]
  set F : E4 × E4 → ℝ := fun p => heatKernelBM 4 a z p.1 * (heatKernelBM 4 b p.1 p.2 * g p.2)
    with hF
  have hker : ∀ s : ℝ, Measurable (fun p : E4 × E4 => heatKernelBM 4 s p.1 p.2) := fun s =>
    heatSemi_kernel_meas.comp (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))
  have hFm : Measurable F :=
    ((hker a).comp (measurable_const.prodMk measurable_fst)).mul
      ((hker b).mul (hg.measurable.comp measurable_snd))
  have hFi : Integrable F (volume.prod volume) := by
    refine (integrable_prod_iff hFm.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · refine Eventually.of_forall fun y => ?_
      simp only [hF]
      refine Integrable.const_mul ?_ _
      refine Integrable.mono' ((E11_kernel_int hb y).mul_const M)
        ((((hker b).comp (measurable_const.prodMk measurable_id)).mul
          hg.measurable).aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
      rw [norm_mul, Real.norm_of_nonneg (E11_kernel_nonneg hb y x), Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hM x) (E11_kernel_nonneg hb y x)
    · refine Integrable.mono' ((E11_kernel_int ha0 z).mul_const M)
        (hFm.aestronglyMeasurable.norm.integral_prod_right') (Eventually.of_forall fun y => ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      have hb1 : ∫ x, heatKernelBM 4 b y x = 1 := by
        have h := E11_Q_kernel (fun _ => (1 : ℝ)) hb y
        simp only [mul_one] at h
        rw [← h]
        unfold E11_Q
        simp only [mul_one, E11_G_total]
      calc ∫ x, ‖F (y, x)‖ ≤ ∫ x, heatKernelBM 4 a z y * (heatKernelBM 4 b y x * M) := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
              (((E11_kernel_int hb y).mul_const M).const_mul _)
              (Eventually.of_forall fun x => ?_)
            simp only [hF]
            rw [norm_mul, norm_mul, Real.norm_of_nonneg (E11_kernel_nonneg ha0 z y),
              Real.norm_of_nonneg (E11_kernel_nonneg hb y x), Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hM x) (E11_kernel_nonneg hb y x))
              (E11_kernel_nonneg ha0 z y)
        _ = heatKernelBM 4 a z y * M := by
            rw [integral_const_mul, integral_mul_const, hb1, one_mul]
  have hsemi : ∀ x, ∫ y, heatKernelBM 4 a z y * heatKernelBM 4 b y x
      = heatKernelBM 4 (a + b) z x := by
    intro x
    rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun y => mul_nonneg (E11_kernel_nonneg ha0 z y)
        (E11_kernel_nonneg hb y x))
      ((((hker a).comp (measurable_const.prodMk measurable_id)).mul
        ((hker b).comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable),
      heatSemi_semigroup ha0 hb, ENNReal.toReal_ofReal (E11_kernel_nonneg hab z x)]
  have e1 : (∫ y, heatKernelBM 4 a z y * E11_Q g b y)
      = ∫ y, heatKernelBM 4 a z y * ∫ x, heatKernelBM 4 b y x * g x := by
    simp_rw [E11_Q_kernel g hb]
  rw [e1]
  symm
  calc ∫ y, heatKernelBM 4 a z y * ∫ x, heatKernelBM 4 b y x * g x
      = ∫ y, ∫ x, F (y, x) := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [hF]
        rw [integral_const_mul]
    _ = ∫ x, ∫ y, F (y, x) := integral_integral_swap hFi
    _ = ∫ x, heatKernelBM 4 (a + b) z x * g x := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [hF]
        rw [← hsemi x, ← integral_mul_const]
        exact integral_congr_ae (Eventually.of_forall fun y => by ring)

/-! ### Symmetric differences of a test function -/

private lemma E11_second_diff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E4 → F}
    (hf : Differentiable ℝ f) (hf' : Differentiable ℝ (fderiv ℝ f)) {L : ℝ}
    (hL : ∀ z, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ L) (z v : E4) :
    ‖f (z + v) + f (z - v) - (2 : ℝ) • f z‖ ≤ 2 * L * ‖v‖ ^ 2 := by
  have hL0 : 0 ≤ L :=
    le_trans (ContinuousLinearMap.opNorm_nonneg (fderiv ℝ (fderiv ℝ f) 0)) (hL 0)
  have hlip : ∀ w, ‖fderiv ℝ f w - fderiv ℝ f z‖ ≤ L * ‖w - z‖ := fun w =>
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun x _ => hf' x) (fun x _ => hL x)
      (Set.mem_univ z) (Set.mem_univ w)
  have h1 : ∀ u : E4, ‖u‖ = ‖v‖ → ‖f (z + u) - f z - fderiv ℝ f z u‖ ≤ L * ‖v‖ ^ 2 := by
    intro u hu
    have h := (convex_closedBall z ‖v‖).norm_image_sub_le_of_norm_fderiv_le' (f := f)
      (𝕜 := ℝ) (φ := fderiv ℝ f z) (C := L * ‖v‖) (x := z) (y := z + u)
      (fun x _ => hf x) (fun x hx => (hlip x).trans
        (mul_le_mul_of_nonneg_left (by rwa [← dist_eq_norm]) hL0))
      (Metric.mem_closedBall_self (norm_nonneg _))
      (by rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, hu])
    rw [add_sub_cancel_left, hu] at h
    rw [pow_two, ← mul_assoc]
    exact h
  have h2 := h1 v rfl
  have h3 := h1 (-v) (norm_neg v)
  have e : f (z + v) + f (z - v) - (2 : ℝ) • f z
      = (f (z + v) - f z - fderiv ℝ f z v) + (f (z + -v) - f z - fderiv ℝ f z (-v)) := by
    rw [map_neg, ← sub_eq_add_neg, two_smul]
    abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  linarith

-- The fourth derivative is nested four deep and is slow to elaborate.
set_option maxHeartbeats 1000000 in
private lemma E11_fourth_diff {g : E4 → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) {L : ℝ}
    (hL : ∀ z, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ g))) z‖ ≤ L) (z v : E4) :
    |g (z + v) + g (z - v) - 2 * g z - fderiv ℝ (fderiv ℝ g) z v v| ≤ 2 * L * ‖v‖ ^ 4 := by
  have hle : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := le_of_eq rfl
  have hne : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ g) := hg.fderiv_right hle
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ (fderiv ℝ g)) := h1.fderiv_right hle
  have h3 : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ (fderiv ℝ (fderiv ℝ g))) := h2.fderiv_right hle
  have hL0 : 0 ≤ L :=
    le_trans (ContinuousLinearMap.opNorm_nonneg (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ g))) 0))
      (hL 0)
  set D := fderiv ℝ (fderiv ℝ g) with hD
  have hDsym : ∀ t : ℝ, ‖D (z + t • v) + D (z - t • v) - (2 : ℝ) • D z‖ ≤ 2 * L * ‖t • v‖ ^ 2 :=
    fun t => E11_second_diff (h2.differentiable hne) (h3.differentiable hne) hL z (t • v)
  set f : ℝ → ℝ := fun t => g (z + t • v) + g (z - t • v) - 2 * g z - t ^ 2 * D z v v with hf
  set f1 : ℝ → ℝ := fun t =>
    fderiv ℝ g (z + t • v) v - fderiv ℝ g (z - t • v) v - 2 * t * D z v v with hf1
  set f2 : ℝ → ℝ := fun t => D (z + t • v) v v + D (z - t • v) v v - 2 * D z v v with hf2
  have hp : ∀ t : ℝ, HasDerivAt (fun τ : ℝ => z + τ • v) v t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const v).const_add z
  have hm : ∀ t : ℝ, HasDerivAt (fun τ : ℝ => z - τ • v) (-v) t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const v).const_sub z
  have hd1 : ∀ t, HasDerivAt f (f1 t) t := by
    intro t
    have ha := (hg.differentiable hne (z + t • v)).hasFDerivAt.comp_hasDerivAt t (hp t)
    have hb := (hg.differentiable hne (z - t • v)).hasFDerivAt.comp_hasDerivAt t (hm t)
    have h := ((ha.add hb).sub_const (2 * g z)).sub ((hasDerivAt_pow 2 t).mul_const (D z v v))
    refine h.congr_deriv ?_
    simp only [hf1, map_neg]
    push_cast
    ring
  have hd2 : ∀ t, HasDerivAt f1 (f2 t) t := by
    intro t
    have ha := ((h1.differentiable hne (z + t • v)).hasFDerivAt.comp_hasDerivAt t (hp t)).clm_apply
      (hasDerivAt_const t v)
    have hb := ((h1.differentiable hne (z - t • v)).hasFDerivAt.comp_hasDerivAt t (hm t)).clm_apply
      (hasDerivAt_const t v)
    have h := (ha.sub hb).sub (((hasDerivAt_id t).const_mul 2).mul_const (D z v v))
    refine h.congr_deriv ?_
    simp only [hf2, hD, Function.comp_apply, map_zero, add_zero, map_neg,
      neg_apply]
    ring
  have hb2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f2 t‖ ≤ 2 * L * ‖v‖ ^ 4 := by
    intro t ht
    have e : f2 t = (D (z + t • v) + D (z - t • v) - (2 : ℝ) • D z) v v := by
      simp [hf2, two_smul, two_mul]
    rw [e]
    have htv : ‖t • v‖ ≤ ‖v‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    refine (ContinuousLinearMap.le_opNorm₂ _ v v).trans ?_
    have h := (hDsym t).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) htv 2) (by positivity))
    calc _ ≤ (2 * L * ‖v‖ ^ 2) * ‖v‖ * ‖v‖ := by gcongr
      _ = 2 * L * ‖v‖ ^ 4 := by ring
  have hf10 : f1 0 = 0 := by simp [hf1]
  have hf0 : f 0 = 0 := by
    simp only [hf, zero_smul, add_zero, sub_zero]
    ring
  have hb1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f1 t‖ ≤ 2 * L * ‖v‖ ^ 4 := by
    intro t ht
    have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ => (hd2 x).hasDerivWithinAt) hb2 (Set.left_mem_Icc.2 zero_le_one) ht
    rw [hf10, sub_zero, sub_zero, Real.norm_of_nonneg ht.1] at h
    exact h.trans (mul_le_of_le_one_right (by positivity) ht.2)
  have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (hd1 x).hasDerivWithinAt) hb1 (Set.left_mem_Icc.2 zero_le_one)
    (Set.right_mem_Icc.2 zero_le_one)
  rw [hf0, sub_zero, sub_zero, norm_one, mul_one] at h
  have e : f 1 = g (z + v) + g (z - v) - 2 * g z - D z v v := by
    simp [hf]
  rwa [e, Real.norm_eq_abs] at h

/-- The bounds on a test function that are used below. -/
private structure E11_Test (g : E4 → ℝ) (M : ℝ) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) g
  nonneg : 0 ≤ M
  bound : ∀ z, |g z| ≤ M
  lip : ∀ z v, |g (z + v) - g z| ≤ M * ‖v‖
  second : ∀ z v, |g (z + v) + g (z - v) - 2 * g z| ≤ M * ‖v‖ ^ 2
  fourth : ∀ z v,
    |g (z + v) + g (z - v) - 2 * g z - fderiv ℝ (fderiv ℝ g) z v v| ≤ M * ‖v‖ ^ 4

private lemma E11_test_exists {g : E4 → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hc : HasCompactSupport g) : ∃ M, E11_Test g M := by
  have hle : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := le_of_eq rfl
  have hne : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ g) := hg.fderiv_right hle
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ (fderiv ℝ g)) := h1.fderiv_right hle
  have h3 : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ (fderiv ℝ (fderiv ℝ g))) := h2.fderiv_right hle
  have h4 : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ g)))) :=
    h3.fderiv_right hle
  have c1 := hc.fderiv (𝕜 := ℝ)
  have c2 := c1.fderiv (𝕜 := ℝ)
  have c3 := c2.fderiv (𝕜 := ℝ)
  have c4 := c3.fderiv (𝕜 := ℝ)
  obtain ⟨B0, b0⟩ := hc.exists_bound_of_continuous hg.continuous
  obtain ⟨B1, b1⟩ := c1.exists_bound_of_continuous h1.continuous
  obtain ⟨B2, b2⟩ := c2.exists_bound_of_continuous h2.continuous
  obtain ⟨B4, b4⟩ := c4.exists_bound_of_continuous h4.continuous
  have n0 : 0 ≤ B0 := le_trans (norm_nonneg _) (b0 0)
  have n1 : 0 ≤ B1 := le_trans (norm_nonneg _) (b1 0)
  have n2 : 0 ≤ B2 := le_trans (norm_nonneg _) (b2 0)
  have n4 : 0 ≤ B4 := le_trans (norm_nonneg _) (b4 0)
  refine ⟨B0 + B1 + 2 * B2 + 2 * B4, hg, by positivity, fun z => ?_, fun z v => ?_,
    fun z v => ?_, fun z v => ?_⟩
  · rw [← Real.norm_eq_abs]
    exact (b0 z).trans (by linarith)
  · have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := g)
      (fun x _ => hg.differentiable hne x) (fun x _ => b1 x) (Set.mem_univ z)
      (Set.mem_univ (z + v))
    rw [add_sub_cancel_left, Real.norm_eq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  · have h := E11_second_diff (hg.differentiable hne) (h1.differentiable hne) b2 z v
    rw [smul_eq_mul, Real.norm_eq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · exact (E11_fourth_diff hg b4 z v).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

/-! ### One step of the walk and one Gaussian step -/

private noncomputable def E11_e (i : Fin 4) : E4 := EuclideanSpace.single i 1

/-- The average over the eight neighbours at distance `c`. -/
private noncomputable def E11_P (c : ℝ) (g : E4 → ℝ) (z : E4) : ℝ :=
  (∑ i, (g (z + c • E11_e i) + g (z - c • E11_e i))) / 8

private lemma E11_G_quad (B : E4 →L[ℝ] E4 →L[ℝ] ℝ) :
    Integrable (fun w => E11_G w * B w w)
      ∧ ∫ w, E11_G w * B w w = (∑ i, B (E11_e i) (E11_e i)) / 4 := by
  have hexp : ∀ w : E4, E11_G w * B w w
      = ∑ i, ∑ j, E11_G w * (w i * w j) * B (E11_e i) (E11_e j) := by
    intro w
    have hw : w = ∑ i, w i • E11_e i := by
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr w]
      simp [E11_e]
    have h : B w w = ∑ i, ∑ j, w i * w j * B (E11_e i) (E11_e j) := by
      conv_lhs => rw [hw]
      simp only [map_sum, map_smul, sum_apply,
        smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hint : ∀ i j : Fin 4, Integrable (fun w : E4 => E11_G w * (w i * w j)) := by
    intro i j
    have hc : Continuous (fun w : E4 => w i * w j) :=
      ((PiLp.continuous_apply 2 _ i).mul (PiLp.continuous_apply 2 _ j))
    refine Integrable.mono' E11_G_sq_integrable (E11_G_cont.mul hc).aestronglyMeasurable
      (Eventually.of_forall fun w => ?_)
    rw [norm_mul, Real.norm_of_nonneg (E11_G_nonneg w), norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (E11_G_nonneg w)
    rw [pow_two]
    exact mul_le_mul (PiLp.norm_apply_le w i) (PiLp.norm_apply_le w j) (norm_nonneg _)
      (norm_nonneg _)
  simp_rw [hexp]
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (hint i j).mul_const _, ?_⟩
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hint i j).mul_const _,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (hint i j).mul_const _]
  simp_rw [integral_mul_const, E11_G_moment]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

private lemma E11_gauss_step {g : E4 → ℝ} {M : ℝ} (hg : E11_Test g M) {c : ℝ} (hc : 0 ≤ c)
    (z : E4) :
    |E11_Q g (c ^ 2) z - g z
      - c ^ 2 * (∑ i, fderiv ℝ (fderiv ℝ g) z (E11_e i) (E11_e i)) / 8| ≤ 4 * M * c ^ 4 := by
  set B := fderiv ℝ (fderiv ℝ g) z with hB
  have hcont := hg.smooth.continuous
  have hQ : E11_Q g (c ^ 2) z = ∫ w, E11_G w * g (z + c • w) := by
    unfold E11_Q
    rw [Real.sqrt_sq hc]
  have hi1 : Integrable (fun w => E11_G w * g (z + c • w)) := by
    have h := E11_integrand_int hcont hg.bound (c ^ 2) z
    rwa [Real.sqrt_sq hc] at h
  have hi2 : Integrable (fun w => E11_G w * g (z - c • w)) := by
    have h := hi1.comp_neg
    simpa only [E11_G_neg, smul_neg, ← sub_eq_add_neg] using h
  have hsym : ∫ w, E11_G w * g (z - c • w) = ∫ w, E11_G w * g (z + c • w) := by
    have h := integral_neg_eq_self (fun w : E4 => E11_G w * g (z + c • w)) volume
    simpa only [E11_G_neg, smul_neg, ← sub_eq_add_neg] using h
  have hi3 : Integrable (fun w => E11_G w * g z) := E11_G_integrable.mul_const _
  obtain ⟨hqi, hq⟩ := E11_G_quad B
  set R : E4 → ℝ := fun w => E11_G w * g (z + c • w) + E11_G w * g (z - c • w)
    - 2 * (E11_G w * g z) - c ^ 2 * (E11_G w * B w w) with hR
  have hRi : Integrable R := ((hi1.add hi2).sub (hi3.const_mul 2)).sub (hqi.const_mul _)
  have hRint : ∫ w, R w = 2 * (E11_Q g (c ^ 2) z - g z
      - c ^ 2 * (∑ i, B (E11_e i) (E11_e i)) / 8) := by
    have e1 : ∫ w, R w
        = (∫ w, E11_G w * g (z + c • w)) + (∫ w, E11_G w * g (z - c • w))
          - 2 * (∫ w, E11_G w * g z) - c ^ 2 * ∫ w, E11_G w * B w w := by
      have a1 := integral_sub ((hi1.add hi2).sub (hi3.const_mul 2)) (hqi.const_mul (c ^ 2))
      have a2 := integral_sub (hi1.add hi2) (hi3.const_mul 2)
      have a3 := integral_add hi1 hi2
      simp only [Pi.add_apply, Pi.sub_apply] at a1 a2 a3
      simp only [hR]
      rw [a1, a2, a3, integral_const_mul, integral_const_mul]
    rw [e1, hsym, hq, integral_mul_const, E11_G_total, hQ]
    ring
  have hRb : ∀ w, ‖R w‖ ≤ M * c ^ 4 * (E11_G w * ‖w‖ ^ 4) := by
    intro w
    have e : R w = E11_G w * (g (z + c • w) + g (z - c • w) - 2 * g z - B (c • w) (c • w)) := by
      simp only [hR, map_smul, smul_apply, smul_eq_mul]
      ring
    have h := hg.fourth z (c • w)
    rw [norm_smul, Real.norm_of_nonneg hc, mul_pow] at h
    rw [e, norm_mul, Real.norm_of_nonneg (E11_G_nonneg w), Real.norm_eq_abs]
    calc E11_G w * _ ≤ E11_G w * (M * (c ^ 4 * ‖w‖ ^ 4)) :=
          mul_le_mul_of_nonneg_left h (E11_G_nonneg w)
      _ = _ := by ring
  have h := norm_integral_le_of_norm_le (E11_G_four_integrable.const_mul (M * c ^ 4))
    (Eventually.of_forall hRb)
  rw [integral_const_mul, hRint, Real.norm_eq_abs, abs_mul, abs_two] at h
  have h2 : M * c ^ 4 * ∫ w, E11_G w * ‖w‖ ^ 4 ≤ M * c ^ 4 * 8 :=
    mul_le_mul_of_nonneg_left E11_G_four_bound (mul_nonneg hg.nonneg (by positivity))
  linarith

private lemma E11_walk_step {g : E4 → ℝ} {M : ℝ} (hg : E11_Test g M) {c : ℝ} (hc : 0 ≤ c)
    (z : E4) :
    |E11_P c g z - g z
      - c ^ 2 * (∑ i, fderiv ℝ (fderiv ℝ g) z (E11_e i) (E11_e i)) / 8| ≤ M * c ^ 4 := by
  set B := fderiv ℝ (fderiv ℝ g) z with hB
  set R : Fin 4 → ℝ := fun i => g (z + c • E11_e i) + g (z - c • E11_e i) - 2 * g z
    - B (c • E11_e i) (c • E11_e i) with hR
  have e : E11_P c g z - g z - c ^ 2 * (∑ i, B (E11_e i) (E11_e i)) / 8 = (∑ i, R i) / 8 := by
    have h1 : ∀ i, R i = (g (z + c • E11_e i) + g (z - c • E11_e i)) - 2 * g z
        - c ^ 2 * B (E11_e i) (E11_e i) := by
      intro i
      simp only [hR, map_smul, smul_apply, smul_eq_mul]
      ring
    unfold E11_P
    simp_rw [h1]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin]
    simp only [nsmul_eq_mul, ← Finset.mul_sum]
    push_cast
    ring
  have hRb : ∀ i, |R i| ≤ M * c ^ 4 := by
    intro i
    have h := hg.fourth z (c • E11_e i)
    have hn : ‖c • E11_e i‖ = c := by
      simp [E11_e, norm_smul, abs_of_nonneg hc]
    rwa [hn] at h
  have h : |∑ i, R i| ≤ ∑ _i : Fin 4, M * c ^ 4 :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hRb i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  push_cast at h
  rw [e, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
  have h0 : 0 ≤ M * c ^ 4 := mul_nonneg hg.nonneg (by positivity)
  linarith

/-! ### Many steps -/

private lemma E11_P_diff {c K : ℝ} {f f' : E4 → ℝ} (h : ∀ z, |f z - f' z| ≤ K) (z : E4) :
    |E11_P c f z - E11_P c f' z| ≤ K := by
  unfold E11_P
  rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
  have h1 : ∀ i : Fin 4, |(f (z + c • E11_e i) + f (z - c • E11_e i))
      - (f' (z + c • E11_e i) + f' (z - c • E11_e i))| ≤ 2 * K := by
    intro i
    rw [add_sub_add_comm, two_mul]
    exact (abs_add_le _ _).trans (add_le_add (h _) (h _))
  have h2 := (Finset.abs_sum_le_sum_abs (fun i : Fin 4 =>
    (f (z + c • E11_e i) + f (z - c • E11_e i))
      - (f' (z + c • E11_e i) + f' (z - c • E11_e i))) Finset.univ).trans
    (Finset.sum_le_sum fun i _ => h1 i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  push_cast at h2
  linarith

private lemma E11_P_cont {c : ℝ} {f : E4 → ℝ} (hf : Continuous f) : Continuous (E11_P c f) := by
  unfold E11_P
  refine (continuous_finsetSum _ fun i _ => ?_).div_const _
  exact (hf.comp (continuous_id.add continuous_const)).add
    (hf.comp (continuous_id.sub continuous_const))

private lemma E11_P_iter_cont {c : ℝ} {f : E4 → ℝ} (hf : Continuous f) (n : ℕ) :
    Continuous ((E11_P c)^[n] f) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact E11_P_cont ih

private lemma E11_P_bound {c M : ℝ} {f : E4 → ℝ} (hM : ∀ z, |f z| ≤ M) (z : E4) :
    |E11_P c f z| ≤ M := by
  have h := E11_P_diff (c := c) (f := f) (f' := fun _ => 0) (K := M)
    (fun z => by simpa using hM z) z
  have e : E11_P c (fun _ => 0) z = 0 := by simp [E11_P]
  rwa [e, sub_zero] at h

/-- The average over neighbours commutes with the Gaussian average. -/
private lemma E11_P_Q {g : E4 → ℝ} (hg : Continuous g) {M : ℝ} (hM : ∀ z, |g z| ≤ M)
    (c s : ℝ) (z : E4) : E11_P c (E11_Q g s) z = E11_Q (E11_P c g) s z := by
  have hi : ∀ y : E4, Integrable (fun w => E11_G w * g (y + Real.sqrt s • w)) :=
    fun y => E11_integrand_int hg hM s y
  have e : ∀ w : E4, E11_G w * E11_P c g (z + Real.sqrt s • w)
      = (∑ i, (E11_G w * g (z + c • E11_e i + Real.sqrt s • w)
          + E11_G w * g (z - c • E11_e i + Real.sqrt s • w))) / 8 := by
    intro w
    unfold E11_P
    rw [← mul_div_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_add, add_right_comm, ← add_sub_right_comm]
  unfold E11_Q
  simp_rw [e]
  rw [integral_div, integral_finsetSum _ fun i _ => ?_]
  swap
  · exact (hi _).add (hi _)
  unfold E11_P
  congr 1
  exact Finset.sum_congr rfl fun i _ => (integral_add (hi _) (hi _)).symm

private lemma E11_iterate {g : E4 → ℝ} {M : ℝ} (hg : E11_Test g M) {c : ℝ} (hc : 0 < c)
    (n : ℕ) (z : E4) :
    |(E11_P c)^[n] g z - E11_Q g (n * c ^ 2) z| ≤ n * (5 * M * c ^ 4) := by
  have hcont := hg.smooth.continuous
  induction n generalizing z with
  | zero => simp [E11_Q_zero]
  | succ n ih =>
      have hc2 : 0 < c ^ 2 := by positivity
      rw [Function.iterate_succ_apply']
      have h1 := E11_P_diff (c := c) ih z
      rw [E11_P_Q hcont hg.bound] at h1
      have h2 : E11_Q g (((n + 1 : ℕ) : ℝ) * c ^ 2) z
          = E11_Q (E11_Q g (c ^ 2)) (n * c ^ 2) z := by
        rw [← E11_Q_semigroup hcont hg.bound (by positivity) hc2]
        push_cast
        ring_nf
      have hstep : ∀ y, |E11_P c g y - E11_Q g (c ^ 2) y| ≤ 5 * M * c ^ 4 := by
        intro y
        have a := abs_le.1 (E11_walk_step hg hc.le y)
        have b := abs_le.1 (E11_gauss_step hg hc.le y)
        rw [abs_le]
        constructor <;> linarith [a.1, a.2, b.1, b.2]
      have hQc : Continuous (E11_Q g (c ^ 2)) :=
        (E11_Q_cont hcont hg.bound).comp (Continuous.prodMk_right (c ^ 2))
      have hQb : ∀ y, |E11_Q g (c ^ 2) y| ≤ M := by
        intro y
        have h := norm_integral_le_of_norm_le (E11_G_integrable.mul_const M)
          (f := fun w => E11_G w * g (y + Real.sqrt (c ^ 2) • w))
          (Eventually.of_forall fun w => by
            rw [norm_mul, Real.norm_of_nonneg (E11_G_nonneg w), Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (hg.bound _) (E11_G_nonneg w))
        rwa [integral_mul_const, E11_G_total, one_mul, Real.norm_eq_abs] at h
      have h3 : |E11_Q (E11_P c g) (n * c ^ 2) z - E11_Q (E11_Q g (c ^ 2)) (n * c ^ 2) z|
          ≤ 5 * M * c ^ 4 := by
        show |(∫ w, E11_G w * E11_P c g (z + Real.sqrt (n * c ^ 2) • w))
            - ∫ w, E11_G w * E11_Q g (c ^ 2) (z + Real.sqrt (n * c ^ 2) • w)| ≤ 5 * M * c ^ 4
        rw [← integral_sub (E11_integrand_int (E11_P_cont hcont) (E11_P_bound hg.bound) _ _)
          (E11_integrand_int hQc hQb _ _)]
        have h := norm_integral_le_of_norm_le (E11_G_integrable.mul_const (5 * M * c ^ 4))
          (f := fun w => E11_G w * E11_P c g (z + Real.sqrt (n * c ^ 2) • w)
            - E11_G w * E11_Q g (c ^ 2) (z + Real.sqrt (n * c ^ 2) • w))
          (Eventually.of_forall fun w => by
            rw [← mul_sub, norm_mul, Real.norm_of_nonneg (E11_G_nonneg w), Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (hstep _) (E11_G_nonneg w))
        rw [integral_mul_const, E11_G_total, one_mul, Real.norm_eq_abs] at h
        exact h
      rw [h2]
      refine (abs_sub_le _ (E11_Q (E11_P c g) (n * c ^ 2) z) _).trans ?_
      push_cast
      linarith

/-! ### Gaussian tails -/

private lemma E11_Q_tail {g : E4 → ℝ} (_hg : Continuous g) {M R0 T : ℝ} (hM : ∀ z, |g z| ≤ M)
    (h0 : ∀ z, R0 < ‖z‖ → g z = 0) (hT : 0 < T) {s : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T) (z : E4) :
    |E11_Q g s z| ≤ 4 * M * Real.exp (R0 ^ 2 / T) * Real.exp (-(‖z‖ ^ 2 / (16 * T))) := by
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  set A : ℝ := M * Real.exp (R0 ^ 2 / T) * Real.exp (-(‖z‖ ^ 2 / (16 * T))) with hA
  have hpt : ∀ w, ‖E11_G w * g (z + Real.sqrt s • w)‖
      ≤ A * (E11_G w * Real.exp (‖w‖ ^ 2)) := by
    intro w
    rw [norm_mul, Real.norm_of_nonneg (E11_G_nonneg w), Real.norm_eq_abs]
    have key : |g (z + Real.sqrt s • w)| ≤ A * Real.exp (‖w‖ ^ 2) := by
      by_cases h : R0 < ‖z + Real.sqrt s • w‖
      · rw [h0 _ h, abs_zero]
        positivity
      refine (hM _).trans ?_
      have h1 : ‖z‖ ≤ R0 + Real.sqrt s * ‖w‖ := by
        have h2 := norm_le_norm_add_norm_sub' z (z + Real.sqrt s • w)
        rw [sub_add_cancel_left, norm_neg, norm_smul,
          Real.norm_of_nonneg (Real.sqrt_nonneg _)] at h2
        exact h2.trans (add_le_add (not_lt.1 h) le_rfl)
      have h3 : ‖z‖ ^ 2 ≤ 2 * R0 ^ 2 + 2 * (T * ‖w‖ ^ 2) := by
        have h4 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        have h5 : (Real.sqrt s * ‖w‖) ^ 2 ≤ T * ‖w‖ ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hs]
          exact mul_le_mul_of_nonneg_right hsT (sq_nonneg _)
        nlinarith [sq_nonneg (R0 - Real.sqrt s * ‖w‖)]
      have h6 : ‖z‖ ^ 2 / (16 * T) ≤ R0 ^ 2 / T + ‖w‖ ^ 2 := by
        rw [div_le_iff₀ (by positivity)]
        have h7 : (R0 ^ 2 / T + ‖w‖ ^ 2) * (16 * T) = 16 * R0 ^ 2 + 16 * (T * ‖w‖ ^ 2) := by
          field_simp
        have h8 : 0 ≤ T * ‖w‖ ^ 2 := by positivity
        nlinarith [sq_nonneg R0]
      rw [hA, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
      exact le_mul_of_one_le_right hM0 (Real.one_le_exp (by linarith))
    calc E11_G w * |g (z + Real.sqrt s • w)| ≤ E11_G w * (A * Real.exp (‖w‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left key (E11_G_nonneg w)
      _ = _ := by ring
  have h := norm_integral_le_of_norm_le (E11_G_exp_integrable.const_mul A)
    (Eventually.of_forall hpt)
  rw [integral_const_mul, E11_G_exp_total, Real.norm_eq_abs] at h
  refine h.trans_eq ?_
  rw [hA]
  ring

private lemma E11_P_mono {c : ℝ} {f h : E4 → ℝ} (hfh : ∀ z, |f z| ≤ h z) (z : E4) :
    |E11_P c f z| ≤ E11_P c h z := by
  unfold E11_P
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact (abs_add_le _ _).trans (add_le_add (hfh _) (hfh _))

private lemma E11_walk_tail {g : E4 → ℝ} {M R0 T c : ℝ} (hM : ∀ z, |g z| ≤ M)
    (h0 : ∀ z, R0 < ‖z‖ → g z = 0) (hT : 0 < T) {n : ℕ} (hn : (n : ℝ) * c ^ 2 ≤ T) (z : E4) :
    |(E11_P c)^[n] g z| ≤ M * Real.exp (R0 ^ 2 / T) * Real.exp (-(‖z‖ ^ 2 / (16 * T))) := by
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => |z i|)
    Finset.univ_nonempty
  have hzi : ‖z‖ ≤ 2 * |z i| := by
    have h : ‖z‖ ^ 2 ≤ (2 * |z i|) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      have h1 : ∀ j, (z j) ^ 2 ≤ |z i| ^ 2 := fun j => by
        rw [← sq_abs (z j)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hi j (Finset.mem_univ _)) 2
      refine (Finset.sum_le_sum fun j _ => h1 j).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h
  obtain ⟨σ, hσ, hσz⟩ : ∃ σ : ℝ, |σ| = 1 ∧ σ * z i = |z i| := by
    rcases le_total 0 (z i) with h | h
    · exact ⟨1, abs_one, by rw [one_mul, abs_of_nonneg h]⟩
    · exact ⟨-1, by rw [abs_neg, abs_one], by rw [neg_one_mul, abs_of_nonpos h]⟩
  set a : ℝ := ‖z‖ / (2 * T) with ha
  have ha0 : 0 ≤ a := by positivity
  set h : E4 → ℝ := fun x => M * Real.exp (a * (R0 - σ * x i)) with hh
  have hgh : ∀ x, |g x| ≤ h x := by
    intro x
    by_cases hx : R0 < ‖x‖
    · rw [h0 x hx, abs_zero]
      positivity
    refine (hM x).trans (le_mul_of_one_le_right hM0 (Real.one_le_exp (mul_nonneg ha0 ?_)))
    have h1 : σ * x i ≤ ‖x‖ := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, hσ, one_mul, ← Real.norm_eq_abs]
      exact PiLp.norm_apply_le x i
    linarith [not_lt.1 hx]
  set k : ℝ := (3 + Real.cosh (a * c)) / 4 with hk
  have hk0 : 0 ≤ k := by
    have := Real.cosh_pos (a * c)
    positivity
  have hPh : E11_P c h = fun x => k * h x := by
    funext x
    have hcos : Real.cosh (a * c)
        = (Real.exp (a * (σ * c)) + Real.exp (-(a * (σ * c)))) / 2 := by
      have h2 : Real.cosh (a * c) = Real.cosh (a * (σ * c)) := by
        rcases abs_eq (zero_le_one' ℝ) |>.1 hσ with h3 | h3 <;> rw [h3]
        · rw [one_mul]
        · rw [neg_one_mul, mul_neg, Real.cosh_neg]
      rw [h2, Real.cosh_eq]
    have h1 : ∀ j : Fin 4, h (x + c • E11_e j) + h (x - c • E11_e j)
        = h x * (2 + if j = i then 2 * Real.cosh (a * c) - 2 else 0) := by
      intro j
      by_cases hj : j = i
      · subst hj
        have e1 : (x + c • E11_e j) j = x j + c := by simp [E11_e]
        have e2 : (x - c • E11_e j) j = x j - c := by simp [E11_e]
        have f1 : h (x + c • E11_e j) = h x * Real.exp (-(a * (σ * c))) := by
          simp only [hh, e1]
          rw [mul_assoc, ← Real.exp_add]
          ring_nf
        have f2 : h (x - c • E11_e j) = h x * Real.exp (a * (σ * c)) := by
          simp only [hh, e2]
          rw [mul_assoc, ← Real.exp_add]
          ring_nf
        rw [f1, f2, ite_eq_left rfl, hcos]
        ring
      · have e1 : (x + c • E11_e j) i = x i := by simp [E11_e, Ne.symm hj]
        have e2 : (x - c • E11_e j) i = x i := by simp [E11_e, Ne.symm hj]
        have f1 : h (x + c • E11_e j) = h x := by simp only [hh, e1]
        have f2 : h (x - c • E11_e j) = h x := by simp only [hh, e2]
        rw [f1, f2, ite_eq_right hj]
        ring
    unfold E11_P
    simp_rw [h1]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i,
      ite_eq_left (Finset.mem_univ _), Finset.sum_const, Finset.card_univ, Fintype.card_fin, hk]
    simp only [nsmul_eq_mul]
    push_cast
    ring
  have hP_smul : ∀ (b : ℝ) (f : E4 → ℝ), E11_P c (fun x => b * f x) = fun x => b * E11_P c f x := by
    intro b f
    funext x
    unfold E11_P
    rw [← mul_div_assoc, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  have hiter : ∀ (m : ℕ) (x : E4), |(E11_P c)^[m] g x| ≤ k ^ m * h x := by
    intro m
    induction m with
    | zero => intro x; simpa using hgh x
    | succ m ih =>
        intro x
        rw [Function.iterate_succ_apply']
        refine (E11_P_mono ih x).trans_eq ?_
        rw [hP_smul, hPh, pow_succ, mul_assoc]
  refine (hiter n z).trans ?_
  have hk1 : k ≤ Real.exp ((a * c) ^ 2 / 2) := by
    refine le_trans ?_ (Real.cosh_le_exp_half_sq _)
    rw [hk]
    linarith [Real.one_le_cosh (a * c)]
  have hkn : k ^ n ≤ Real.exp (T * a ^ 2 / 2) := by
    refine (pow_le_pow_left₀ hk0 hk1 n).trans ?_
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have h1 := mul_le_mul_of_nonneg_left hn (sq_nonneg a)
    nlinarith
  refine (mul_le_mul_of_nonneg_right hkn (by positivity)).trans ?_
  have hexp : T * a ^ 2 / 2 + a * (R0 - σ * z i) ≤ R0 ^ 2 / T + -(‖z‖ ^ 2 / (16 * T)) := by
    have h1 : a * (R0 - σ * z i) ≤ a * (R0 - ‖z‖ / 2) := by
      refine mul_le_mul_of_nonneg_left ?_ ha0
      rw [hσz]
      linarith
    have h2 : T * a ^ 2 / 2 + a * (R0 - ‖z‖ / 2)
        = (R0 ^ 2 / T + -(‖z‖ ^ 2 / (16 * T))) - (‖z‖ - 4 * R0) ^ 2 / (16 * T) := by
      rw [ha]
      field_simp
      ring
    have h3 : 0 ≤ (‖z‖ - 4 * R0) ^ 2 / (16 * T) := by positivity
    linarith
  calc Real.exp (T * a ^ 2 / 2) * h z
      = M * Real.exp (T * a ^ 2 / 2 + a * (R0 - σ * z i)) := by
        simp only [hh]
        rw [Real.exp_add]
        ring
    _ ≤ M * Real.exp (R0 ^ 2 / T + -(‖z‖ ^ 2 / (16 * T))) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp) hM0
    _ = _ := by rw [Real.exp_add, mul_assoc]

/-! ### Gaussian weights of a good measure -/

private lemma E11_weight {μ : Measure E4} (hμ : GoodMeasure μ) {S : ℝ} (hS : 0 < S) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (-(‖y‖ ^ 2 / S))) ∂μ < ⊤ := by
  obtain ⟨_, ⟨C, k, hC⟩, _⟩ := hμ
  have hpt : ∀ y : E4, ENNReal.ofReal (Real.exp (-(‖y‖ ^ 2 / S)))
      ≤ ∑' n : ℕ, (Metric.closedBall (0 : E4) (n + 1)).indicator
        (fun _ => ENNReal.ofReal (Real.exp (-((n : ℝ) ^ 2 / S)))) y := by
    intro y
    refine le_trans ?_ (ENNReal.le_tsum ⌊‖y‖⌋₊)
    have hmem : y ∈ Metric.closedBall (0 : E4) ((⌊‖y‖⌋₊ : ℝ) + 1) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (Nat.lt_floor_add_one _).le
    rw [Set.indicator_of_mem hmem]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg ?_))
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (norm_nonneg _)) 2) hS.le
  have hb : ∀ n : ℕ, ENNReal.ofReal (Real.exp (-((n : ℝ) ^ 2 / S)))
        * μ (Metric.closedBall (0 : E4) (n + 1))
      ≤ ENNReal.ofReal (max C 0 * (((n : ℝ) + 1) ^ k * Real.exp (-(1 / S) * n))) := by
    intro n
    have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      linarith
    have h2 : μ (Metric.closedBall (0 : E4) (n + 1))
        ≤ ENNReal.ofReal (max C 0 * ((n : ℝ) + 1) ^ k) :=
      (hC _ h1).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    refine (mul_le_mul_right h2 _).trans ?_
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : Real.exp (-((n : ℝ) ^ 2 / S)) ≤ Real.exp (-(1 / S) * n) := by
      refine Real.exp_le_exp.2 ?_
      have h4 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
        exact_mod_cast Nat.le_self_pow two_ne_zero n
      have h5 : (n : ℝ) / S ≤ (n : ℝ) ^ 2 / S := div_le_div_of_nonneg_right h4 hS.le
      have h6 : -(1 / S) * (n : ℝ) = -((n : ℝ) / S) := by ring
      linarith
    calc Real.exp (-((n : ℝ) ^ 2 / S)) * (max C 0 * ((n : ℝ) + 1) ^ k)
        ≤ Real.exp (-(1 / S) * n) * (max C 0 * ((n : ℝ) + 1) ^ k) :=
          mul_le_mul_of_nonneg_right h3 (mul_nonneg (le_max_right _ _) (by positivity))
      _ = _ := by ring
  have hsum : Summable fun n : ℕ => max C 0 * (((n : ℝ) + 1) ^ k * Real.exp (-(1 / S) * n)) := by
    refine Summable.mul_left _ ?_
    have h := Real.summable_pow_mul_exp_neg_nat_mul k (r := 1 / S) (by positivity)
    have h1 := ((summable_nat_add_iff 1).2 h).mul_left (Real.exp (1 / S))
    refine h1.congr fun n => ?_
    push_cast
    rw [mul_left_comm, ← Real.exp_add]
    ring_nf
  refine lt_of_le_of_lt (lintegral_mono hpt) ?_
  rw [lintegral_tsum (fun n => (measurable_const.indicator
    Metric.isClosed_closedBall.measurableSet).aemeasurable)]
  simp_rw [lintegral_indicator_const Metric.isClosed_closedBall.measurableSet]
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum hb) ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun n => mul_nonneg (le_max_right _ _) (by positivity)) hsum]
  exact ENNReal.ofReal_lt_top

/-! ### The lattice side -/

private lemma E11_toE_add (y : Z4) (i : Fin 4) : toE (y + unit i) = toE y + E11_e i := by
  ext j
  by_cases h : j = i <;> simp [toE, E11_e, unit, h]

private lemma E11_toE_sub (y : Z4) (i : Fin 4) : toE (y - unit i) = toE y - E11_e i := by
  ext j
  by_cases h : j = i <;> simp [toE, E11_e, unit, h]

private lemma E11_walkPow_succ (n : ℕ) (f : Z4 → ℝ) (y : Z4) :
    walkPow (n + 1) f y
      = (∑ i : Fin 4, (walkPow n f (y + unit i) + walkPow n f (y - unit i))) / 8 := by
  have hs : ∀ w : Z4, Summable fun x => pk n w x * f x :=
    fun w => Sandpile.summable_heatKernel_mul n w f
  have h : ∀ x, pk (n + 1) y x * f x
      = (∑ i : Fin 4, (pk n (y + unit i) x * f x + pk n (y - unit i) x * f x)) / 8 := by
    intro x
    have h1 : pk (n + 1) y x
        = (∑ i : Fin 4, (pk n (y + unit i) x + pk n (y - unit i) x)) / (2 * ((4 : ℕ) : ℝ)) := rfl
    rw [h1, div_mul_eq_mul_div, Finset.sum_mul]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · push_cast
      norm_num
  unfold walkPow
  rw [tsum_congr h, tsum_div_const,
    Summable.tsum_finsetSum fun i _ => (hs (y + unit i)).add (hs (y - unit i))]
  congr 1
  exact Finset.sum_congr rfl fun i _ => (hs _).tsum_add (hs _)

private lemma E11_walkPow_zero (f : Z4 → ℝ) (y : Z4) : walkPow 0 f y = f y := by
  unfold walkPow
  have h : ∀ x, pk 0 y x = if y = x then 1 else 0 := fun _ => rfl
  rw [tsum_eq_single y]
  · rw [h, ite_eq_left rfl, one_mul]
  · intro x hx
    rw [h, ite_eq_right (Ne.symm hx), zero_mul]

private lemma E11_walkPow_eq (c : ℝ) (g : E4 → ℝ) (z0 : E4) (n : ℕ) (y : Z4) :
    walkPow n (fun x => g (c • toE x + z0)) y = (E11_P c)^[n] g (c • toE y + z0) := by
  induction n generalizing y with
  | zero => rw [E11_walkPow_zero]; rfl
  | succ n ih =>
      rw [E11_walkPow_succ, Function.iterate_succ_apply']
      show _ = (∑ i, ((E11_P c)^[n] g (c • toE y + z0 + c • E11_e i)
          + (E11_P c)^[n] g (c • toE y + z0 - c • E11_e i))) / 8
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ih, ih, E11_toE_add, E11_toE_sub, smul_add, smul_sub, add_right_comm,
        sub_add_eq_add_sub]

/-- The unit cube. -/
private def E11_cube : Set E4 := {θ | ∀ i, θ i ∈ Set.Ico (0 : ℝ) 1}

private lemma E11_cube_meas : MeasurableSet E11_cube := by
  have e : E11_cube = ⋂ i, (fun θ : E4 => θ i) ⁻¹' Set.Ico (0 : ℝ) 1 := by
    ext θ
    simp [E11_cube]
  rw [e]
  exact MeasurableSet.iInter fun i =>
    (PiLp.continuous_apply 2 _ i).measurable measurableSet_Ico

private lemma E11_cube_volume : volume E11_cube = 1 := by
  have h := (PiLp.volume_preserving_toLp (Fin 4)).measure_preimage
    E11_cube_meas.nullMeasurableSet
  have e : (WithLp.toLp 2) ⁻¹' E11_cube
      = Set.univ.pi fun _ : Fin 4 => Set.Ico (0 : ℝ) 1 := by
    ext v
    simp [E11_cube]
  rw [← h, e, Real.volume_pi_Ico]
  simp

private lemma E11_cube_norm {θ : E4} (hθ : θ ∈ E11_cube) : ‖θ‖ ≤ 2 := by
  have h : ‖θ‖ ^ 2 ≤ 2 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have h1 : ∀ i, (θ i) ^ 2 ≤ 1 := fun i => by
      have := hθ i
      nlinarith [this.1, this.2]
    refine (Finset.sum_le_sum fun i _ => h1 i).trans_eq ?_
    norm_num
  exact le_of_pow_le_pow_left₀ two_ne_zero zero_le_two h

private lemma E11_cell_meas (N : ℝ) : Measurable (cell N) :=
  Measurable.of_eval fun i => Int.measurable_floor.comp
    (measurable_const.mul (PiLp.continuous_apply 2 _ i).measurable)

/-- The integral of the test function over one cell, as an average over the unit cube. -/
private lemma E11_cell_integral {N : ℝ} (hN : 0 < N) (φ : E4 → ℝ) (x : Z4) :
    ∫ z, (cell N ⁻¹' {x}).indicator φ z
      = (N⁻¹) ^ 4 * ∫ θ in E11_cube, φ (N⁻¹ • toE x + N⁻¹ • θ) := by
  set c : ℝ := N⁻¹ with hc
  have hc0 : 0 < c := inv_pos.2 hN
  set F : E4 → ℝ := (cell N ⁻¹' {x}).indicator φ with hF
  have h1 : ∫ w, F (c • w) = (c ^ 4)⁻¹ * ∫ z, F z := by
    rw [Measure.integral_comp_smul, finrank_euclideanSpace_fin, abs_of_pos (by positivity),
      smul_eq_mul]
  have h2 : ∫ z, F z = c ^ 4 * ∫ w, F (c • w) := by
    rw [h1, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  rw [h2, ← integral_add_left_eq_self (fun w => F (c • w)) (toE x),
    ← integral_indicator E11_cube_meas]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
  dsimp only
  have hcell : cell N (c • (toE x + θ)) = x ↔ θ ∈ E11_cube := by
    have h3 : ∀ i, ⌊N * (c • (toE x + θ)) i⌋ = x i + ⌊θ i⌋ := by
      intro i
      have h4 : N * (c • (toE x + θ)) i = (x i : ℝ) + θ i := by
        simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, toE, hc]
        field_simp
      rw [h4, Int.floor_intCast_add]
    unfold cell E11_cube
    rw [funext_iff]
    refine forall_congr' fun i => ?_
    rw [h3, add_eq_left, Int.floor_eq_zero_iff]
  by_cases h : θ ∈ E11_cube
  · have h8 : c • (toE x + θ) ∈ cell N ⁻¹' {x} := hcell.2 h
    rw [Set.indicator_of_mem h, hF, Set.indicator_of_mem h8, smul_add]
  · have h8 : c • (toE x + θ) ∉ cell N ⁻¹' {x} := fun h9 => h (hcell.1 h9)
    rw [Set.indicator_of_notMem h, hF, Set.indicator_of_notMem h8]

/-! ### The observation time -/

private lemma E11_kernel_symm {s : ℝ} (hs : 0 < s) (x y : E4) :
    heatKernelBM 4 s x y = heatKernelBM 4 s y x := by
  rw [HeatPot_kernel_eq hs, HeatPot_kernel_eq hs, norm_sub_rev]

private lemma E11_finite_sites (K c : ℝ) (hc : 0 < c) :
    {y : Z4 | ‖c • toE y‖ ≤ K}.Finite := by
  refine Set.Finite.subset (Finset.finite_toSet (Fintype.piFinset fun _ : Fin 4 =>
    Finset.Icc (-⌈K / c⌉) ⌈K / c⌉)) fun y hy => ?_
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro i
  have h1 : |c * (y i : ℝ)| ≤ K := by
    have h := PiLp.norm_apply_le (c • toE y) i
    simp only [PiLp.smul_apply, smul_eq_mul, toE, Real.norm_eq_abs] at h
    exact h.trans hy
  rw [abs_mul, abs_of_pos hc, mul_comm, ← le_div_iff₀ hc] at h1
  have h2 := h1.trans (Int.le_ceil _)
  rw [Finset.mem_Icc]
  rw [← Int.cast_abs, Int.cast_le] at h2
  exact abs_le.1 h2

/-- A continuous cut off: one on `[-K, K]`, zero outside `[-K-1, K+1]`. -/
private noncomputable def E11_cut (K v : ℝ) : ℝ := max 0 (min 1 (K + 1 - v))

private lemma E11_cut_nonneg (K v : ℝ) : 0 ≤ E11_cut K v := le_max_left _ _

private lemma E11_cut_le (K v : ℝ) : E11_cut K v ≤ 1 := max_le zero_le_one (min_le_left _ _)

private lemma E11_cut_one {K v : ℝ} (h : v ≤ K) : E11_cut K v = 1 := by
  unfold E11_cut
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

private lemma E11_cut_zero {K v : ℝ} (h : K + 1 ≤ v) : E11_cut K v = 0 := by
  unfold E11_cut
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

private lemma E11_cut_cont (K : ℝ) : Continuous (E11_cut K) := by
  unfold E11_cut
  fun_prop

-- One long proof: the default number of heartbeats is not enough for it.
set_option maxHeartbeats 1000000 in
theorem E11_terminal_holds : E11_terminal := by
  intro Nk hNk hN1 μ hμ w hw r hr T hT γ hγ hsrc hdom φ hφ
  obtain ⟨M, hg⟩ := E11_test_exists hφ.1 hφ.2.1
  have hφc : Continuous φ := hg.smooth.continuous
  have hM0 := hg.nonneg
  obtain ⟨R0, hR0⟩ : ∃ R0, ∀ z, R0 < ‖z‖ → φ z = 0 := by
    obtain ⟨R0, hR⟩ := (hφ.2.1.isCompact.isBounded).subset_closedBall (0 : E4)
    refine ⟨R0, fun z hz => image_eq_zero_of_notMem_tsupport fun h => ?_⟩
    have := hR h
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact absurd this (not_le.2 hz)
  set E : ℝ := Real.exp (R0 ^ 2 / T) with hE
  have hE0 : 0 < E := Real.exp_pos _
  -- the Gaussian averages of the test function
  set U : ℝ → E4 → ℝ := fun s z => E11_Q φ s z with hU
  have hUc : Continuous (fun p : ℝ × E4 => U p.1 p.2) := E11_Q_cont hφc hg.bound
  have hUtail : ∀ s, 0 ≤ s → s ≤ T → ∀ z, |U s z|
      ≤ 4 * M * E * Real.exp (-(‖z‖ ^ 2 / (16 * T))) :=
    fun s hs hsT z => E11_Q_tail hφc hg.bound hR0 hT hs hsT z
  have hUlip : ∀ s z z', |U s z - U s z'| ≤ M * ‖z - z'‖ := by
    intro s z z'
    simp only [hU, E11_Q]
    rw [← integral_sub (E11_integrand_int hφc hg.bound _ _)
      (E11_integrand_int hφc hg.bound _ _)]
    have h := norm_integral_le_of_norm_le (E11_G_integrable.mul_const (M * ‖z - z'‖))
      (f := fun w => E11_G w * φ (z + Real.sqrt s • w) - E11_G w * φ (z' + Real.sqrt s • w))
      (Eventually.of_forall fun v => by
        rw [← mul_sub, norm_mul, Real.norm_of_nonneg (E11_G_nonneg v), Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left ?_ (E11_G_nonneg v)
        have h := hg.lip (z' + Real.sqrt s • v) (z - z')
        have e : z' + Real.sqrt s • v + (z - z') = z + Real.sqrt s • v := by abel
        rwa [e] at h)
    rwa [integral_mul_const, E11_G_total, one_mul, Real.norm_eq_abs] at h
  have hUnear : ∀ b, 0 < b → ∀ z, |U b z - φ z| ≤ 2 * M * b := by
    intro b hb z
    have h := abs_le.1 (E11_gauss_step hg (Real.sqrt_nonneg b) z)
    -- symmetric second difference
    have hi : Integrable (fun v => E11_G v * φ (z + Real.sqrt b • v)) :=
      E11_integrand_int hφc hg.bound b z
    have hi' : Integrable (fun v => E11_G v * φ (z - Real.sqrt b • v)) := by
      have h := hi.comp_neg
      simpa only [E11_G_neg, smul_neg, ← sub_eq_add_neg] using h
    have hsym : ∫ v, E11_G v * φ (z - Real.sqrt b • v) = U b z := by
      have h := integral_neg_eq_self (fun v : E4 => E11_G v * φ (z + Real.sqrt b • v)) volume
      simpa only [E11_G_neg, smul_neg, ← sub_eq_add_neg, hU, E11_Q] using h
    have h3 : ∫ v, (E11_G v * φ (z + Real.sqrt b • v) + E11_G v * φ (z - Real.sqrt b • v)
        - 2 * (E11_G v * φ z)) = 2 * (U b z - φ z) := by
      have a1 := integral_sub (hi.add hi') ((E11_G_integrable.mul_const (φ z)).const_mul 2)
      have a2 := integral_add hi hi'
      simp only [Pi.add_apply] at a1 a2
      rw [a1, a2, hsym, integral_const_mul, integral_mul_const, E11_G_total]
      simp only [hU, E11_Q]
      ring
    have h4 := norm_integral_le_of_norm_le (E11_G_sq_integrable.const_mul (M * b))
      (f := fun v => E11_G v * φ (z + Real.sqrt b • v) + E11_G v * φ (z - Real.sqrt b • v)
        - 2 * (E11_G v * φ z))
      (Eventually.of_forall fun v => by
        have e : E11_G v * φ (z + Real.sqrt b • v) + E11_G v * φ (z - Real.sqrt b • v)
            - 2 * (E11_G v * φ z)
            = E11_G v * (φ (z + Real.sqrt b • v) + φ (z - Real.sqrt b • v) - 2 * φ z) := by
          ring
        rw [e, norm_mul, Real.norm_of_nonneg (E11_G_nonneg v), Real.norm_eq_abs]
        have h := hg.second z (Real.sqrt b • v)
        rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
          Real.sq_sqrt hb.le] at h
        refine (mul_le_mul_of_nonneg_left h (E11_G_nonneg v)).trans_eq ?_
        ring)
    rw [h3, integral_const_mul, Real.norm_eq_abs, abs_mul, abs_two] at h4
    have h5 : M * b * ∫ v, E11_G v * ‖v‖ ^ 2 ≤ M * b * 4 :=
      mul_le_mul_of_nonneg_left E11_G_sq_bound (mul_nonneg hM0 hb.le)
    linarith
  have hUtime : ∀ a a', 0 ≤ a → a ≤ a' → ∀ z, |U a' z - U a z| ≤ 2 * M * (a' - a) := by
    intro a a' ha haa z
    rcases haa.eq_or_lt with h | h
    · rw [h]
      simp
    have hb : 0 < a' - a := sub_pos.2 h
    have hQc : Continuous (U (a' - a)) :=
      hUc.comp (Continuous.prodMk_right (a' - a))
    have hQb : ∀ y, |U (a' - a) y| ≤ M := by
      intro y
      have h := norm_integral_le_of_norm_le (E11_G_integrable.mul_const M)
        (f := fun v => E11_G v * φ (y + Real.sqrt (a' - a) • v))
        (Eventually.of_forall fun v => by
          rw [norm_mul, Real.norm_of_nonneg (E11_G_nonneg v), Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hg.bound _) (E11_G_nonneg v))
      rwa [integral_mul_const, E11_G_total, one_mul, Real.norm_eq_abs] at h
    have e : U a' z = E11_Q (U (a' - a)) a z := by
      have h := E11_Q_semigroup hφc hg.bound ha hb z
      rwa [add_sub_cancel] at h
    rw [e]
    show |(∫ v, E11_G v * U (a' - a) (z + Real.sqrt a • v))
        - ∫ v, E11_G v * φ (z + Real.sqrt a • v)| ≤ 2 * M * (a' - a)
    rw [← integral_sub (E11_integrand_int hQc hQb _ _) (E11_integrand_int hφc hg.bound _ _)]
    have h6 := norm_integral_le_of_norm_le (E11_G_integrable.mul_const (2 * M * (a' - a)))
      (f := fun v => E11_G v * U (a' - a) (z + Real.sqrt a • v)
        - E11_G v * φ (z + Real.sqrt a • v))
      (Eventually.of_forall fun v => by
        rw [← mul_sub, norm_mul, Real.norm_of_nonneg (E11_G_nonneg v), Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hUnear _ hb _) (E11_G_nonneg v))
    rwa [integral_mul_const, E11_G_total, one_mul, Real.norm_eq_abs] at h6
  -- the measure on the time strip
  have hγloc : IsLocallyFiniteMeasure γ := hγ
  have hμloc : IsLocallyFiniteMeasure μ := hμ.1
  set S : Set (ℝ × E4) := Set.Icc 0 T ×ˢ Set.univ with hS
  set S' : Set (ℝ × E4) := Set.Ico 0 T ×ˢ Set.univ with hS'
  have hSm : MeasurableSet S := measurableSet_Icc.prod MeasurableSet.univ
  have hS'm : MeasurableSet S' := measurableSet_Ico.prod MeasurableSet.univ
  have hts : (timeSpace μ).restrict S = (volume.restrict (Set.Icc 0 T)).prod μ := by
    unfold timeSpace
    rw [hS, ← Measure.prod_restrict, Measure.restrict_univ,
      Measure.restrict_restrict_of_subset Set.Icc_subset_Ici_self]
  have hnull : γ ({T} ×ˢ (Set.univ : Set E4)) = 0 := by
    have hsub : ({T} ×ˢ (Set.univ : Set E4)) ⊆ S :=
      Set.prod_mono (Set.singleton_subset_iff.2 (Set.right_mem_Icc.2 hT.le)) subset_rfl
    have h := hdom ({T} ×ˢ Set.univ)
    rw [Measure.restrict_eq_self γ hsub, hts, Measure.prod_prod,
      Measure.restrict_apply (measurableSet_singleton T)] at h
    have h0 : volume ({T} ∩ Set.Icc 0 T) = 0 :=
      measure_mono_null Set.inter_subset_left (by simp)
    rw [h0, zero_mul] at h
    exact nonpos_iff_eq_zero.1 h
  have hSS' : γ.restrict S' = γ.restrict S := by
    refine Measure.restrict_congr_set (ae_eq_set.2 ⟨?_, ?_⟩)
    · have : S' \ S = ∅ :=
        Set.sdiff_eq_empty.2 (Set.prod_mono Set.Ico_subset_Icc_self subset_rfl)
      rw [this, measure_empty]
    · refine measure_mono_null (fun q hq => ?_) hnull
      obtain ⟨⟨h1, -⟩, h2⟩ := hq
      have h3 : ¬ q.1 < T := fun h => h2 ⟨⟨h1.1, h⟩, trivial⟩
      exact ⟨le_antisymm h1.2 (not_lt.1 h3), trivial⟩
  -- the dominating function
  set G : E4 → ℝ := fun y => Real.exp (-(‖y‖ ^ 2 / (16 * T))) with hG
  have hGi : Integrable (fun q : ℝ × E4 => G q.2) (γ.restrict S) := by
    have hGm : Measurable G := by
      have : Continuous G := by
        rw [hG]
        fun_prop
      exact this.measurable
    refine ⟨(hGm.comp measurable_snd).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun q => Real.exp_nonneg _)]
    refine lt_of_le_of_lt (lintegral_mono' hdom le_rfl) ?_
    rw [hts, lintegral_prod _ (show Measurable (fun q : ℝ × E4 => ENNReal.ofReal (G q.2)) from
      (hGm.comp measurable_snd).ennreal_ofReal).aemeasurable]
    simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]
    exact ENNReal.mul_lt_top (E11_weight hμ (by positivity)) ENNReal.ofReal_lt_top
  -- the limit
  set L : ℝ := ∫ q in S, U (T - q.1) q.2 ∂γ with hL
  have haeS : ∀ᵐ q ∂(γ.restrict S), 0 ≤ q.1 ∧ q.1 < T := by
    rw [← hSS']
    filter_upwards [ae_restrict_mem hS'm] with q hq
    exact hq.1
  have hHm : Continuous (fun q : ℝ × E4 => U (T - q.1) q.2) :=
    hUc.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd)
  have hHb : ∀ᵐ q ∂(γ.restrict S), ‖U (T - q.1) q.2‖ ≤ 4 * M * E * G q.2 := by
    filter_upwards [haeS] with q hq
    rw [Real.norm_eq_abs]
    exact hUtail _ (by linarith [hq.2]) (by linarith [hq.1]) _
  have hHi : Integrable (fun q : ℝ × E4 => U (T - q.1) q.2) (γ.restrict S) :=
    Integrable.mono' (hGi.const_mul _) hHm.aestronglyMeasurable hHb
  -- the limit as an integral of the potential
  have hpot : Integrable (fun x => (heatOf γ T x).toReal * φ x)
      ∧ L = ∫ x, (heatOf γ T x).toReal * φ x := by
    set f : (ℝ × E4) × E4 → ℝ := fun p => heatKernelBM 4 (T - p.1.1) p.2 p.1.2 * φ p.2 with hf
    have hfm : Measurable f :=
      (heatSemi_kernel_meas.comp ((measurable_const.sub measurable_fst.fst).prodMk
        (measurable_snd.prodMk measurable_fst.snd))).mul (hφc.measurable.comp measurable_snd)
    have hae' : ∀ᵐ q ∂(γ.restrict S'), 0 < T - q.1 ∧ T - q.1 ≤ T := by
      filter_upwards [ae_restrict_mem hS'm] with q hq
      exact ⟨by linarith [hq.1.2], by linarith [hq.1.1]⟩
    have hGi' : Integrable (fun q : ℝ × E4 => G q.2) (γ.restrict S') := by
      rw [hSS']
      exact hGi
    have habs : Continuous (fun z => |φ z|) := hφc.abs
    have habsb : ∀ z, |(|φ z|)| ≤ M := fun z => by
      rw [abs_abs]
      exact hg.bound z
    have hfi : Integrable f ((γ.restrict S').prod volume) := by
      refine (integrable_prod_iff hfm.aestronglyMeasurable).2 ⟨?_, ?_⟩
      · filter_upwards [hae'] with q hq
        refine Integrable.mono' ((E11_kernel_int hq.1 q.2).mul_const M)
          (hfm.comp measurable_prodMk_left).aestronglyMeasurable
          (Eventually.of_forall fun x => ?_)
        simp only [hf]
        rw [E11_kernel_symm hq.1 x, norm_mul,
          Real.norm_of_nonneg (E11_kernel_nonneg hq.1 _ _), Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hg.bound x) (E11_kernel_nonneg hq.1 _ _)
      · refine Integrable.mono' (hGi'.const_mul (4 * M * E))
          hfm.aestronglyMeasurable.norm.integral_prod_right' ?_
        filter_upwards [hae'] with q hq
        have e : ∫ x, ‖f (q, x)‖ = E11_Q (fun z => |φ z|) (T - q.1) q.2 := by
          rw [E11_Q_kernel _ hq.1]
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          simp only [hf]
          rw [E11_kernel_symm hq.1 x, norm_mul,
            Real.norm_of_nonneg (E11_kernel_nonneg hq.1 _ _), Real.norm_eq_abs]
        rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), e]
        refine (le_abs_self _).trans (E11_Q_tail habs habsb (R0 := R0) (fun z hz => ?_) hT
          hq.1.le hq.2 q.2)
        rw [hR0 z hz, abs_zero]
    have hinner : ∀ x, ∫ q in S', f (q, x) ∂γ = (heatOf γ T x).toReal * φ x := by
      intro x
      simp only [hf]
      rw [integral_mul_const]
      congr 1
      have hset : S' = {q : ℝ × E4 | 0 ≤ q.1 ∧ q.1 < T} := by
        ext q
        simp [hS', Set.mem_prod]
      rw [integral_eq_lintegral_of_nonneg_ae]
      · unfold heatOf
        rw [hset]
      · filter_upwards [hae'] with q hq
        exact E11_kernel_nonneg hq.1 _ _
      · exact (heatSemi_kernel_meas.comp ((measurable_const.sub measurable_fst).prodMk
          (measurable_const.prodMk measurable_snd))).aestronglyMeasurable
    refine ⟨?_, ?_⟩
    · exact hfi.integral_prod_right.congr (Eventually.of_forall hinner)
    · have hsw := integral_integral_swap (f := fun q x => f (q, x)) hfi
      have h1 : ∫ q in S', (∫ x, f (q, x)) ∂γ = ∫ q in S', U (T - q.1) q.2 ∂γ := by
        refine integral_congr_ae ?_
        filter_upwards [hae'] with q hq
        simp only [hU]
        rw [E11_Q_kernel _ hq.1]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [hf]
        rw [E11_kernel_symm hq.1]
      rw [hL, ← hSS', ← h1, hsw]
      exact integral_congr_ae (Eventually.of_forall hinner)
  refine ⟨hpot.1, ?_⟩
  rw [← hpot.2]
  -- convergence
  rw [Metric.tendsto_nhds]
  intro δ hδ
  set κ : ℝ := 1 / (32 * T) with hκ
  have hκ0 : 0 < κ := by positivity
  set B : ℝ := M * E * (Real.exp (1 / (4 * T)) + 4) with hB
  have hB0 : 0 ≤ B := mul_nonneg (mul_nonneg hM0 hE0.le) (by positivity)
  set ε : ℝ := δ / (4 * (T + 1) * (B + 1)) with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨R1, hR1⟩ := hw.tail κ hκ0 ε hε0
  -- the cut off far away
  have hcutlim : Tendsto (fun n : ℕ => ∫ q in S, (1 - E11_cut n ‖q.2‖) * |U (T - q.1) q.2| ∂γ)
      atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := γ.restrict S)
      (F := fun (n : ℕ) (q : ℝ × E4) => (1 - E11_cut n ‖q.2‖) * |U (T - q.1) q.2|)
      (f := fun _ => (0 : ℝ)) (fun q => |U (T - q.1) q.2|)
      (fun n => ((continuous_const.sub ((E11_cut_cont n).comp
        continuous_snd.norm)).mul hHm.abs).aestronglyMeasurable)
      hHi.abs (fun n => Eventually.of_forall fun q => ?_) (Eventually.of_forall fun q => ?_)
    · simpa using h
    · have h1 := E11_cut_le n ‖q.2‖
      have h2 := E11_cut_nonneg n ‖q.2‖
      rw [norm_mul, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - E11_cut n ‖q.2‖),
        Real.norm_eq_abs, abs_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈‖q.2‖⌉₊] with n hn
      rw [E11_cut_one (Nat.ceil_le.1 hn), sub_self, zero_mul]
  obtain ⟨n, hn1, hn2⟩ := ((hcutlim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < δ / 4))).and
    (eventually_ge_atTop ⌈max R1 0⌉₊)).exists
  set R : ℝ := (n : ℝ) with hR
  have hRR1 : max R1 0 ≤ R := Nat.ceil_le.1 hn2
  -- the test function in time and place
  set ψ : ℝ × E4 → ℝ := fun q =>
    E11_cut (T + 1) |q.1| * E11_cut R ‖q.2‖ * U (max (T - q.1) 0) q.2 with hψ
  have hψc : Continuous ψ :=
    (((E11_cut_cont _).comp continuous_fst.abs).mul ((E11_cut_cont _).comp
      continuous_snd.norm)).mul (hUc.comp (((continuous_const.sub continuous_fst).max
        continuous_const).prodMk continuous_snd))
  have hψs : HasCompactSupport ψ := by
    refine HasCompactSupport.intro ((isCompact_Icc (a := -(T + 2)) (b := T + 2)).prod
      (isCompact_closedBall (0 : E4) (R + 1))) fun q hq => ?_
    simp only [hψ]
    rcases not_and_or.1 (fun h => hq (Set.mem_prod.2 h)) with h | h
    · have h1 : T + 1 + 1 ≤ |q.1| := by
        rw [Set.mem_Icc, ← abs_le] at h
        linarith [not_le.1 h]
      rw [E11_cut_zero h1, zero_mul, zero_mul]
    · have h1 : R + 1 ≤ ‖q.2‖ := by
        rw [Metric.mem_closedBall, dist_zero_right] at h
        exact (not_le.1 h).le
      rw [E11_cut_zero h1, mul_zero, zero_mul]
  have hψlim := hsrc ψ hψc hψs
  have hψL : |(∫ q in S, ψ q ∂γ) - L| < δ / 4 := by
    have hψS : ∀ᵐ q ∂(γ.restrict S), ψ q = E11_cut R ‖q.2‖ * U (T - q.1) q.2 := by
      filter_upwards [haeS] with q hq
      simp only [hψ]
      rw [abs_of_nonneg hq.1, E11_cut_one (by linarith [hq.2]), one_mul,
        max_eq_left (by linarith [hq.2])]
    have hcHi : Integrable (fun q : ℝ × E4 => E11_cut R ‖q.2‖ * U (T - q.1) q.2)
        (γ.restrict S) := by
      refine Integrable.mono' hHi.norm (((E11_cut_cont _).comp continuous_snd.norm).mul
        hHm).aestronglyMeasurable (Eventually.of_forall fun q => ?_)
      rw [norm_mul, Real.norm_of_nonneg (E11_cut_nonneg _ _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (E11_cut_le _ _)
    rw [hL, integral_congr_ae hψS, ← integral_sub hcHi hHi]
    have hdi : Integrable (fun q : ℝ × E4 => (1 - E11_cut R ‖q.2‖) * |U (T - q.1) q.2|)
        (γ.restrict S) := by
      refine Integrable.mono' hHi.norm ((continuous_const.sub ((E11_cut_cont _).comp
        continuous_snd.norm)).mul hHm.abs).aestronglyMeasurable (Eventually.of_forall fun q => ?_)
      have h1 := E11_cut_le R ‖q.2‖
      have h2 := E11_cut_nonneg R ‖q.2‖
      rw [norm_mul, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - E11_cut R ‖q.2‖),
        Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
    have h := norm_integral_le_of_norm_le hdi
      (f := fun q : ℝ × E4 => E11_cut R ‖q.2‖ * U (T - q.1) q.2 - U (T - q.1) q.2)
      (Eventually.of_forall fun q => by
        have h1 := E11_cut_le R ‖q.2‖
        have e : E11_cut R ‖q.2‖ * U (T - q.1) q.2 - U (T - q.1) q.2
            = -((1 - E11_cut R ‖q.2‖) * U (T - q.1) q.2) := by ring
        rw [e, norm_neg, norm_mul,
          Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - E11_cut R ‖q.2‖), Real.norm_eq_abs])
    rw [Real.norm_eq_abs] at h
    exact h.trans_lt hn1
  -- the mass near the origin
  obtain ⟨CR, hCR⟩ := hw.compact (fun z => E11_cut R ‖z‖)
    ((E11_cut_cont _).comp continuous_norm)
    (HasCompactSupport.intro (isCompact_closedBall (0 : E4) (R + 1)) fun z hz => by
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      exact E11_cut_zero (not_le.1 hz).le)
  set A : ℝ := 5 * M * T + 4 * M with hA
  have hA0 : 0 ≤ A := by
    have := mul_nonneg hM0 hT.le
    nlinarith
  have hc0 : Tendsto (fun k => (T + 1) * (A * CR * (Nk k)⁻¹)) atTop (𝓝 0) := by
    have h := ((tendsto_inv_atTop_zero.comp hNk).const_mul (A * CR)).const_mul (T + 1)
    simpa using h
  filter_upwards [hR1, hc0.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < δ / 4)),
    Metric.tendsto_nhds.1 hψlim (δ / 4) (by positivity)] with k hk1 hk2 hk3
  set N : ℝ := Nk k with hN
  have hN0 : 0 < N := lt_of_lt_of_le one_pos (hN1 k)
  set c : ℝ := N⁻¹ with hc
  have hc0' : 0 < c := inv_pos.2 hN0
  have hc1 : c ≤ 1 := inv_le_one_of_one_le₀ (hN1 k)
  set J : ℕ := ⌊T * N ^ 2⌋₊ with hJ
  have hJle : (J : ℝ) * c ^ 2 ≤ T := by
    have h : (J : ℝ) ≤ T * N ^ 2 := Nat.floor_le (by positivity)
    have h1 := mul_le_mul_of_nonneg_right h (sq_nonneg c)
    have e : T * N ^ 2 * c ^ 2 = T := by
      rw [hc]
      field_simp
    rwa [e] at h1
  have hJlt : T - (J : ℝ) * c ^ 2 ≤ c ^ 2 := by
    have h : T * N ^ 2 < (J : ℝ) + 1 := Nat.lt_floor_add_one _
    have h1 := mul_le_mul_of_nonneg_right h.le (sq_nonneg c)
    have e : T * N ^ 2 * c ^ 2 = T := by
      rw [hc]
      field_simp
    rw [e, add_mul, one_mul] at h1
    linarith
  -- the walk applied to the test function
  set a : ℕ → Z4 → ℝ := fun i y => ∫ θ in E11_cube, (E11_P c)^[i] φ (c • toE y + c • θ) with ha
  set Φ : Z4 → ℝ := fun x => ∫ z, (cell N ⁻¹' {x}).indicator φ z with hΦ
  have hΦa : ∀ x, Φ x = c ^ 4 * ∫ θ in E11_cube, φ (c • toE x + c • θ) :=
    fun x => E11_cell_integral hN0 φ x
  have hcubefin : IsFiniteMeasure (volume.restrict E11_cube) :=
    ⟨by rw [Measure.restrict_apply_univ, E11_cube_volume]; exact ENNReal.one_lt_top⟩
  have hPint : ∀ (i : ℕ) (y : Z4),
      Integrable (fun θ => (E11_P c)^[i] φ (c • toE y + c • θ)) (volume.restrict E11_cube) := by
    intro i y
    have hb : ∀ z, |(E11_P c)^[i] φ z| ≤ M := by
      intro z
      induction i generalizing z with
      | zero => exact hg.bound z
      | succ i ih =>
          rw [Function.iterate_succ_apply']
          exact E11_P_bound ih z
    exact Integrable.of_bound ((E11_P_iter_cont hφc i).comp
      (by fun_prop : Continuous fun θ : E4 => c • toE y + c • θ)).aestronglyMeasurable M
      (Eventually.of_forall fun θ => hb _)
  have hwalkΦ : ∀ (i : ℕ) (y : Z4), walkPow i Φ y = c ^ 4 * a i y := by
    intro i y
    have h1 : walkPow i Φ y = ∑ x ∈ Sandpile.boxFinset y i, pk i y x * Φ x :=
      Sandpile.tsum_heatKernel_mul_eq_sum i y Φ
    have h2 : ∀ θ, (E11_P c)^[i] φ (c • toE y + c • θ)
        = ∑ x ∈ Sandpile.boxFinset y i, pk i y x * φ (c • toE x + c • θ) := by
      intro θ
      rw [← E11_walkPow_eq]
      exact Sandpile.tsum_heatKernel_mul_eq_sum i y _
    have hint : ∀ x : Z4,
        Integrable (fun θ => φ (c • toE x + c • θ)) (volume.restrict E11_cube) :=
      fun x => hPint 0 x
    simp only [ha]
    rw [h1, integral_congr_ae (Eventually.of_forall h2),
      integral_finsetSum _ fun x _ => (hint x).const_mul _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_const_mul, hΦa]
    ring
  -- the sites met by the test function
  set m : ℕ := ⌈N * max R0 0⌉₊ + 1 with hm
  set Sx : Finset Z4 := Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(m : ℤ)) m with hSx
  have hcellS : ∀ z, φ z ≠ 0 → cell N z ∈ Sx := by
    intro z hz
    have hzR : ‖z‖ ≤ max R0 0 :=
      (not_lt.1 fun h => hz (hR0 z h)).trans (le_max_left _ _)
    rw [hSx, Fintype.mem_piFinset]
    intro i
    have h1 : |N * z i| ≤ N * max R0 0 := by
      rw [abs_mul, abs_of_pos hN0]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ hzR) hN0.le
      rw [← Real.norm_eq_abs]
      exact PiLp.norm_apply_le z i
    have h2 : N * max R0 0 ≤ (⌈N * max R0 0⌉₊ : ℝ) := Nat.le_ceil _
    have h3 := abs_le.1 (h1.trans h2)
    have h4 : (⌈N * max R0 0⌉₊ : ℤ) ≤ (m : ℤ) := by
      rw [hm]
      push_cast
      linarith
    rw [Finset.mem_Icc]
    unfold cell
    constructor
    · refine (neg_le_neg h4).trans (Int.le_floor.2 ?_)
      push_cast
      exact h3.1
    · refine le_trans (Int.floor_le_floor h3.2) (le_trans ?_ h4)
      rw [Int.floor_natCast]
  have hΦ0 : ∀ x, x ∉ Sx → Φ x = 0 := by
    intro x hx
    simp only [hΦ]
    have : (cell N ⁻¹' {x}).indicator φ = fun _ => (0 : ℝ) := by
      funext z
      refine Set.indicator_apply_eq_zero.2 fun hz => ?_
      by_contra h
      exact hx (by rw [← Set.mem_singleton_iff.1 hz]; exact hcellS z h)
    rw [this, integral_zero]
  have hpair : ∀ F : Z4 → ℝ, latticePairing N F φ = ∑ x ∈ Sx, F x * Φ x := by
    intro F
    have hφi : Integrable φ := hφc.integrable_of_hasCompactSupport hφ.2.1
    have hmx : ∀ x : Z4, MeasurableSet (cell N ⁻¹' {x}) :=
      fun x => E11_cell_meas N (measurableSet_singleton x)
    have h : ∀ z, embed N F z * φ z = ∑ x ∈ Sx, F x * (cell N ⁻¹' {x}).indicator φ z := by
      intro z
      by_cases hz : φ z = 0
      · rw [hz, mul_zero]
        refine (Finset.sum_eq_zero fun x _ => ?_).symm
        rw [Set.indicator_apply_eq_zero.2 fun _ => hz, mul_zero]
      rw [Finset.sum_eq_single (cell N z)]
      · rw [Set.indicator_of_mem (by simp)]
        rfl
      · intro x _ hx
        rw [Set.indicator_of_notMem (by simpa using Ne.symm hx), mul_zero]
      · exact fun h => absurd (hcellS z hz) h
    unfold latticePairing
    rw [integral_congr_ae (Eventually.of_forall h),
      integral_finsetSum _ fun x _ => (hφi.indicator (hmx x)).const_mul _]
    exact Finset.sum_congr rfl fun x _ => integral_const_mul _ _
  -- all sites that matter
  set Bs : Finset Z4 := Sx.biUnion fun x => Sandpile.boxFinset x J with hBs
  have ha0 : ∀ i ≤ J, ∀ y, y ∉ Bs → c ^ 4 * a i y = 0 := by
    intro i hi y hy
    rw [← hwalkΦ]
    unfold walkPow
    refine (tsum_congr fun x => ?_).trans tsum_zero
    by_cases hx : x ∈ Sx
    · have : pk i y x = 0 := by
        by_contra h
        have h' : Sandpile.heatKernel 4 i x y ≠ 0 := by
          rw [Sandpile.heatKernel_symm]
          exact h
        have hb : Sandpile.boxDist x y ≤ i := Sandpile.heatKernel_support i x h'
        exact hy (Finset.mem_biUnion.2 ⟨x, hx, Sandpile.mem_boxFinset (hb.trans hi)⟩)
      rw [this, zero_mul]
    · rw [hΦ0 x hx, mul_zero]
  have hrsum : ∀ j, ∀ i ≤ J, Summable fun y => r k j y * (c ^ 4 * a i y) := by
    intro j i hi
    refine summable_of_ne_finset_zero (s := Bs) fun y hy => ?_
    rw [ha0 i hi y hy, mul_zero]
  have hmain : latticePairing N (fun x => ∑ i ∈ Finset.range (J + 1),
        walkPow i (r k (J - i)) x) φ
      = ∑ j ∈ Finset.range (J + 1), ∑' y, r k j y * (c ^ 4 * a (J - j) y) := by
    rw [hpair]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have h1 : ∀ i ∈ Finset.range (J + 1), ∑ x ∈ Sx, walkPow i (r k (J - i)) x * Φ x
        = ∑' y, r k (J - i) y * (c ^ 4 * a i y) := by
      intro i _
      have hs : ∀ x : Z4, Summable fun y => pk i x y * r k (J - i) y * Φ x := fun x =>
        (Sandpile.summable_heatKernel_mul i x (r k (J - i))).mul_right _
      have h2 : ∀ x : Z4, walkPow i (r k (J - i)) x * Φ x
          = ∑' y, pk i x y * r k (J - i) y * Φ x := fun x => by
        unfold walkPow
        rw [tsum_mul_right]
      simp_rw [h2]
      rw [← Summable.tsum_finsetSum fun x _ => hs x]
      refine tsum_congr fun y => ?_
      have h3 : walkPow i Φ y = ∑ x ∈ Sx, pk i y x * Φ x := by
        unfold walkPow
        exact tsum_eq_sum fun x hx => by rw [hΦ0 x hx, mul_zero]
      rw [← hwalkΦ, h3, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have h4 : pk i x y = pk i y x := Sandpile.heatKernel_symm i x y
      rw [h4]
      ring
    rw [Finset.sum_congr rfl h1,
      ← Finset.sum_range_reflect (fun j => ∑' y, r k j y * (c ^ 4 * a (J - j) y))]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    have e1 : J + 1 - 1 - i = J - i := by omega
    have e2 : J - (J - i) = i := by omega
    rw [e1, e2]
  -- the lattice source against the test function
  have hψsum : ∀ j : ℕ, Summable fun y => r k j y
      * ψ ((j : ℝ) / N ^ 2, N⁻¹ • toE y) := by
    intro j
    refine summable_of_ne_finset_zero (s := (E11_finite_sites (R + 1) c hc0').toFinset)
      fun y hy => ?_
    rw [Set.Finite.mem_toFinset] at hy
    have h : R + 1 ≤ ‖c • toE y‖ := (not_le.1 hy).le
    simp only [hψ, ← hc]
    rw [E11_cut_zero h, mul_zero, zero_mul, mul_zero]
  have hgamma : gammaPair N J (r k) ψ
      = ∑ j ∈ Finset.range (J + 1), ∑' y, c ^ 4 * (r k j y * ψ ((j : ℝ) / N ^ 2,
          N⁻¹ • toE y)) := by
    unfold gammaPair
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [tsum_mul_left, hc, inv_pow]
  have hdiff : |latticePairing N (fun x => ∑ i ∈ Finset.range (J + 1),
        walkPow i (r k (J - i)) x) φ - gammaPair N J (r k) ψ|
      ≤ (T + 1) * (A * CR * c + B * ε) := by
    set Fn : Finset Z4 := (E11_finite_sites R c hc0').toFinset with hFn
    set far : Z4 → ℝ := fun y => {x : Z4 | R1 * N < ‖toE x‖}.indicator
      (fun x => w k x * Real.exp (-κ * (‖toE x‖ / N) ^ 2)) y with hfar
    have hfars : Summable far := hk1.1
    have hfarsum : ∑' y, far y ≤ ε * N ^ 2 := by
      have h := hk1.2
      have h' : (N ^ 2)⁻¹ * ∑' y, far y ≤ ε := h
      rw [inv_mul_le_iff₀ (by positivity), mul_comm] at h'
      exact h'
    have hfar0 : ∀ y, 0 ≤ far y := fun y =>
      Set.indicator_nonneg (fun x _ => mul_nonneg (hw.nonneg k x) (Real.exp_nonneg _)) y
    have hnear : ∑ y ∈ Fn, w k y ≤ CR * N ^ 2 := by
      have hs : Summable fun x => w k x * E11_cut R ‖N⁻¹ • toE x‖ := by
        refine summable_of_ne_finset_zero (s := (E11_finite_sites (R + 1) c hc0').toFinset)
          fun y hy => ?_
        rw [Set.Finite.mem_toFinset] at hy
        rw [← hc, E11_cut_zero (not_le.1 hy).le, mul_zero]
      have h1 : ∑ y ∈ Fn, w k y ≤ ∑' x, w k x * E11_cut R ‖N⁻¹ • toE x‖ := by
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun y hy => ?_))
          (hs.sum_le_tsum Fn fun x _ => mul_nonneg (hw.nonneg k x) (E11_cut_nonneg _ _))
        rw [hFn, Set.Finite.mem_toFinset] at hy
        rw [← hc, E11_cut_one hy, mul_one]
      have h2 := (le_abs_self _).trans (hCR k)
      unfold omegaPair at h2
      rw [← hN, inv_mul_le_iff₀ (by positivity), mul_comm] at h2
      exact h1.trans h2
    have hterm : ∀ j ∈ Finset.range (J + 1),
        |(∑' y, r k j y * (c ^ 4 * a (J - j) y))
          - ∑' y, c ^ 4 * (r k j y * ψ ((j : ℝ) / N ^ 2, N⁻¹ • toE y))|
        ≤ c ^ 2 * (A * CR * c + B * ε) := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hjJ : j ≤ J := by omega
      have hjc : (j : ℝ) * c ^ 2 ≤ T :=
        le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hjJ) (sq_nonneg c)) hJle
      have htime : (j : ℝ) / N ^ 2 = j * c ^ 2 := by
        rw [hc, inv_pow, div_eq_mul_inv]
      have hψval : ∀ y, ψ ((j : ℝ) / N ^ 2, N⁻¹ • toE y)
          = E11_cut R ‖c • toE y‖ * U (T - j * c ^ 2) (c • toE y) := by
        intro y
        have h0 : (0 : ℝ) ≤ j * c ^ 2 := by positivity
        simp only [hψ, ← hc, htime]
        rw [abs_of_nonneg h0, E11_cut_one (by linarith), one_mul,
          max_eq_left (by linarith)]
      have hs1 := hrsum j (J - j) (Nat.sub_le _ _)
      have hs2 := (hψsum j).mul_left (c ^ 4)
      rw [← hs1.tsum_sub hs2]
      set g : Z4 → ℝ := fun y => c ^ 4 * (A * c * (if y ∈ Fn then w k y else 0) + B * far y)
        with hg'
      have hnears : Summable fun y => if y ∈ Fn then w k y else 0 :=
        summable_of_ne_finset_zero (s := Fn) fun y hy => ite_eq_right hy
      have hgs : HasSum g (c ^ 4 * (A * c * (∑ y ∈ Fn, w k y) + B * ∑' y, far y)) := by
        have h1 : HasSum (fun y => if y ∈ Fn then w k y else 0) (∑ y ∈ Fn, w k y) := by
          have h := hasSum_sum_of_ne_finset_zero (s := Fn)
            (f := fun y => if y ∈ Fn then w k y else 0) (L := SummationFilter.unconditional _)
            fun y hy => ite_eq_right hy
          rwa [Finset.sum_congr rfl fun y hy => ite_eq_left hy] at h
        exact ((h1.mul_left _).add (hfars.hasSum.mul_left _)).mul_left _
      have hbound : ∀ y, ‖r k j y * (c ^ 4 * a (J - j) y)
          - c ^ 4 * (r k j y * ψ ((j : ℝ) / N ^ 2, N⁻¹ • toE y))‖ ≤ g y := by
        intro y
        have hr0 := (hr k j y).1
        have hrw := (hr k j y).2
        have e : r k j y * (c ^ 4 * a (J - j) y)
            - c ^ 4 * (r k j y * ψ ((j : ℝ) / N ^ 2, N⁻¹ • toE y))
            = c ^ 4 * (r k j y * (a (J - j) y - ψ ((j : ℝ) / N ^ 2, N⁻¹ • toE y))) := by
          ring
        rw [e, norm_mul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ c ^ 4), norm_mul,
          Real.norm_of_nonneg hr0, Real.norm_eq_abs, hψval]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        set n' : ℕ := J - j with hn'
        have hn'c : (n' : ℝ) * c ^ 2 = J * c ^ 2 - j * c ^ 2 := by
          rw [hn', Nat.cast_sub hjJ, sub_mul]
        have hn'T : (n' : ℝ) * c ^ 2 ≤ T := by
          have : (0 : ℝ) ≤ j * c ^ 2 := by positivity
          linarith
        by_cases hy : ‖c • toE y‖ ≤ R
        · have hyF : y ∈ Fn := by
            rw [hFn, Set.Finite.mem_toFinset]
            exact hy
          rw [E11_cut_one hy, one_mul, ite_eq_left hyF]
          have hpt : ∀ θ ∈ E11_cube, ‖(E11_P c)^[n'] φ (c • toE y + c • θ)
              - U (T - j * c ^ 2) (c • toE y)‖ ≤ A * c := by
            intro θ hθ
            rw [Real.norm_eq_abs]
            have h1 := E11_iterate hg hc0' n' (c • toE y + c • θ)
            have h2 := hUlip (n' * c ^ 2) (c • toE y + c • θ) (c • toE y)
            have h3 := hUtime (n' * c ^ 2) (T - j * c ^ 2) (by positivity)
              (by linarith) (c • toE y)
            rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hc0'.le] at h2
            have h4 : M * (c * ‖θ‖) ≤ M * (c * 2) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (E11_cube_norm hθ) hc0'.le) hM0
            have h5 : (n' : ℝ) * (5 * M * c ^ 4) ≤ 5 * M * T * c ^ 2 := by
              have h6 := mul_le_mul_of_nonneg_left hn'T
                (by positivity : (0 : ℝ) ≤ 5 * M * c ^ 2)
              nlinarith
            have h7 : 2 * M * (T - j * c ^ 2 - n' * c ^ 2) ≤ 2 * M * c ^ 2 :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            have h8 : c ^ 2 ≤ c := by
              rw [pow_two]
              exact mul_le_of_le_one_left hc0'.le hc1
            have h9 : 5 * M * T * c ^ 2 + 2 * M * c ^ 2 ≤ (5 * M * T + 2 * M) * c := by
              rw [← add_mul]
              exact mul_le_mul_of_nonneg_left h8 (by
                have := mul_nonneg hM0 hT.le
                nlinarith)
            have h10 : |U (T - j * c ^ 2) (c • toE y) - U (n' * c ^ 2) (c • toE y)|
                ≤ 2 * M * c ^ 2 := h3.trans h7
            have h11 := abs_sub_le ((E11_P c)^[n'] φ (c • toE y + c • θ))
              (U (n' * c ^ 2) (c • toE y + c • θ)) (U (T - j * c ^ 2) (c • toE y))
            have h12 := abs_sub_le (U (n' * c ^ 2) (c • toE y + c • θ))
              (U (n' * c ^ 2) (c • toE y)) (U (T - j * c ^ 2) (c • toE y))
            rw [abs_sub_comm] at h10
            have h13 : |(E11_P c)^[n'] φ (c • toE y + c • θ)
                - U (n' * c ^ 2) (c • toE y + c • θ)| ≤ 5 * M * T * c ^ 2 := h1.trans h5
            have h14 := h2.trans h4
            have h15 : A * c = (5 * M * T + 2 * M) * c + M * (c * 2) := by
              rw [hA]
              ring
            linarith
          have hcst : a n' y - U (T - j * c ^ 2) (c • toE y)
              = ∫ θ in E11_cube, ((E11_P c)^[n'] φ (c • toE y + c • θ)
                - U (T - j * c ^ 2) (c • toE y)) := by
            rw [integral_sub (hPint _ _) (integrable_const _), integral_const,
              measureReal_restrict_apply_univ, measureReal_def, E11_cube_volume]
            simp [ha]
          have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := E11_cube)
            (by rw [E11_cube_volume]; exact ENNReal.one_lt_top) hpt
          rw [measureReal_def, E11_cube_volume, ENNReal.toReal_one, mul_one,
            ← hcst, Real.norm_eq_abs] at h
          have h16 : w k y * |a n' y - U (T - j * c ^ 2) (c • toE y)| ≤ A * c * w k y := by
            rw [mul_comm (A * c)]
            exact mul_le_mul_of_nonneg_left h (hw.nonneg k y)
          refine (mul_le_mul_of_nonneg_right hrw (abs_nonneg _)).trans (h16.trans ?_)
          exact le_add_of_nonneg_right (mul_nonneg hB0 (hfar0 y))
        · rw [not_le] at hy
          have hyfar : y ∈ {x : Z4 | R1 * N < ‖toE x‖} := by
            have h1 : R1 < ‖c • toE y‖ := lt_of_le_of_lt (le_trans (le_max_left _ _) hRR1) hy
            rw [norm_smul, Real.norm_of_nonneg hc0'.le, hc, inv_mul_eq_div,
              lt_div_iff₀ hN0] at h1
            exact h1
          have hfy : far y = w k y * Real.exp (-κ * ‖c • toE y‖ ^ 2) := by
            simp only [hfar]
            rw [Set.indicator_of_mem hyfar, norm_smul, Real.norm_of_nonneg hc0'.le, hc,
              inv_mul_eq_div]
          have hyF : y ∉ Fn := by
            rw [hFn, Set.Finite.mem_toFinset]
            exact not_le.2 hy
          rw [ite_eq_right hyF, mul_zero, zero_add, hfy]
          set e1 : ℝ := Real.exp (-κ * ‖c • toE y‖ ^ 2) with he1
          have hab : |a n' y| ≤ M * E * Real.exp (1 / (4 * T)) * e1 := by
            have hpt : ∀ θ ∈ E11_cube, ‖(E11_P c)^[n'] φ (c • toE y + c • θ)‖
                ≤ M * E * Real.exp (1 / (4 * T)) * e1 := by
              intro θ hθ
              rw [Real.norm_eq_abs]
              refine (E11_walk_tail hg.bound hR0 hT hn'T _).trans ?_
              rw [he1, ← hE, mul_assoc (M * E), ← Real.exp_add]
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (mul_nonneg hM0 hE0.le)
              have h1 : ‖c • θ‖ ≤ 2 := by
                rw [norm_smul, Real.norm_of_nonneg hc0'.le]
                exact (mul_le_mul hc1 (E11_cube_norm hθ) (norm_nonneg _) zero_le_one).trans_eq
                  (one_mul _)
              have h2 : ‖c • toE y‖ ≤ ‖c • toE y + c • θ‖ + ‖c • θ‖ := by
                have h := norm_sub_le (c • toE y + c • θ) (c • θ)
                rwa [add_sub_cancel_right] at h
              have h3 : ‖c • toE y‖ ^ 2 ≤ 2 * ‖c • toE y + c • θ‖ ^ 2 + 8 := by
                have h4 := pow_le_pow_left₀ (norm_nonneg _)
                  (h2.trans (add_le_add le_rfl h1)) 2
                nlinarith [sq_nonneg (‖c • toE y + c • θ‖ - 2)]
              have h5 : 1 / (4 * T) + -κ * ‖c • toE y‖ ^ 2
                  - -(‖c • toE y + c • θ‖ ^ 2 / (16 * T))
                  = (2 * ‖c • toE y + c • θ‖ ^ 2 + 8 - ‖c • toE y‖ ^ 2) / (32 * T) := by
                rw [hκ]
                field_simp
                ring
              have h6 : 0 ≤ (2 * ‖c • toE y + c • θ‖ ^ 2 + 8 - ‖c • toE y‖ ^ 2) / (32 * T) :=
                div_nonneg (by linarith) (by positivity)
              linarith
            have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := E11_cube)
              (by rw [E11_cube_volume]; exact ENNReal.one_lt_top) hpt
            rwa [measureReal_def, E11_cube_volume, ENNReal.toReal_one, mul_one,
              Real.norm_eq_abs] at h
          have hψb : |E11_cut R ‖c • toE y‖ * U (T - j * c ^ 2) (c • toE y)|
              ≤ 4 * M * E * e1 := by
            have h0 : (0 : ℝ) ≤ j * c ^ 2 := by positivity
            rw [abs_mul, abs_of_nonneg (E11_cut_nonneg _ _)]
            refine (mul_le_of_le_one_left (abs_nonneg _) (E11_cut_le _ _)).trans ?_
            refine (hUtail _ (by linarith) (by linarith) _).trans ?_
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
              (mul_nonneg (mul_nonneg (by norm_num) hM0) hE0.le)
            have h1 : -κ * ‖c • toE y‖ ^ 2 - -(‖c • toE y‖ ^ 2 / (16 * T))
                = ‖c • toE y‖ ^ 2 / (32 * T) := by
              rw [hκ]
              field_simp
              ring
            have h2 : 0 ≤ ‖c • toE y‖ ^ 2 / (32 * T) := by positivity
            linarith
          have h17 : |a n' y - E11_cut R ‖c • toE y‖ * U (T - j * c ^ 2) (c • toE y)|
              ≤ B * e1 := by
            refine (abs_sub _ _).trans ((add_le_add hab hψb).trans_eq ?_)
            rw [hB]
            ring
          calc r k j y * |a n' y - E11_cut R ‖c • toE y‖ * U (T - j * c ^ 2) (c • toE y)|
              ≤ w k y * (B * e1) := mul_le_mul hrw h17 (abs_nonneg _) (hw.nonneg k y)
            _ = B * (w k y * e1) := by ring
      have h := tsum_of_norm_bounded hgs hbound
      rw [Real.norm_eq_abs] at h
      refine h.trans ?_
      have h18 : A * c * (∑ y ∈ Fn, w k y) + B * ∑' y, far y
          ≤ A * c * (CR * N ^ 2) + B * (ε * N ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hnear (mul_nonneg hA0 hc0'.le))
          (mul_le_mul_of_nonneg_left hfarsum hB0)
      refine (mul_le_mul_of_nonneg_left h18 (by positivity)).trans_eq ?_
      rw [hc]
      field_simp
    rw [hmain, hgamma, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
    have hCR0 : 0 ≤ CR := le_trans (abs_nonneg _) (hCR k)
    refine mul_le_mul_of_nonneg_right ?_
      (add_nonneg (mul_nonneg (mul_nonneg hA0 hCR0) hc0'.le) (mul_nonneg hB0 hε0.le))
    have h1 : c ^ 2 ≤ 1 := pow_le_one₀ hc0'.le hc1
    push_cast
    rw [add_mul, one_mul]
    exact add_le_add hJle h1
  -- the three errors
  have hBε : (T + 1) * (B * ε) ≤ δ / 4 := by
    have h1 : (T + 1) * (B * ε) = δ / 4 * (B / (B + 1)) := by
      rw [hε]
      field_simp
    rw [h1]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [div_le_one (by positivity)]
    linarith
  have h1 : |latticePairing N (fun x => ∑ i ∈ Finset.range (J + 1),
      walkPow i (r k (J - i)) x) φ - gammaPair N J (r k) ψ| < δ / 2 := by
    refine lt_of_le_of_lt hdiff ?_
    rw [mul_add]
    linarith
  have h2 : |gammaPair N J (r k) ψ - ∫ q in S, ψ q ∂γ| < δ / 4 := by
    rw [← Real.dist_eq]
    exact hk3
  rw [Real.dist_eq]
  have h3 := abs_sub_le (latticePairing N (fun x => ∑ i ∈ Finset.range (J + 1),
    walkPow i (r k (J - i)) x) φ) (gammaPair N J (r k) ψ) L
  have h4 := abs_sub_le (gammaPair N J (r k) ψ) (∫ q in S, ψ q ∂γ) L
  linarith

end D4
