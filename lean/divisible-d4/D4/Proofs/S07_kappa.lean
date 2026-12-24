-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
The kernel `κ`: it is continuous, `κ 0 = 1`, and `0 ≤ 1 - κ x ≤ C ‖x‖²`
(text l.253-254, l.512).
-/
import D4.Pieces.Scales
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-- The weight of which `κ` is the cosine transform. -/
noncomputable def S07_weight (χ : ℝ → ℝ) (ξ : E4) : ℝ :=
  4 * nuStar ^ 2 / (moment χ 4 * (2 * Real.pi) ^ 4) * χ (‖ξ‖ / 2)

theorem S07_kappa_eq (χ : ℝ → ℝ) (x : E4) :
    kappa χ x = ∫ ξ : E4, Real.cos (inner ℝ x ξ) * S07_weight χ ξ := by
  unfold kappa S07_weight
  rw [← integral_const_mul]
  congr 1
  funext ξ
  ring

theorem S07_pow_integrableOn (χ : 𝓢(ℝ, ℝ)) (hχ : Admissible χ) (n : ℕ) :
    IntegrableOn (fun t : ℝ => t ^ n * χ t) (Set.Ioi 0) := by
  have h := (χ.integrable_pow_mul volume n).integrableOn (s := Set.Ioi (0 : ℝ))
  refine h.congr_fun (fun t ht => ?_) measurableSet_Ioi
  have h0 : 0 < t := ht
  simp only [Real.norm_of_nonneg h0.le, Real.norm_of_nonneg (hχ.nonneg t)]

theorem S07_moment_pos (χ : 𝓢(ℝ, ℝ)) (hχ : Admissible χ) : 0 < moment χ 4 := by
  obtain ⟨t0, ht0, hpos⟩ : ∃ t : ℝ, 0 < t ∧ 0 < χ t := by
    by_contra hcon
    push Not at hcon
    have h0 : ∀ t : ℝ, 0 < t → χ t = 0 := fun t ht => le_antisymm (hcon t ht) (hχ.nonneg t)
    have h1 : ∀ t : ℝ, t ≠ 0 → χ t = 0 := by
      intro t ht
      rcases lt_or_gt_of_ne ht with h | h
      · rw [← hχ.even t]
        exact h0 (-t) (by linarith)
      · exact h0 t h
    have h2 : (fun t => χ t) = fun _ => (0 : ℝ) :=
      Continuous.ext_on (dense_compl_singleton (0 : ℝ)) χ.continuous continuous_const
        fun t ht => h1 t ht
    exact hχ.ne_zero (SchwartzMap.ext fun t => by simpa using congrFun h2 t)
  unfold moment
  have hint := S07_pow_integrableOn χ hχ 3
  rw [setIntegral_pos_iff_support_of_nonneg_ae]
  · have hU : IsOpen (Set.Ioi (0 : ℝ) ∩ {t | 0 < χ t}) :=
      isOpen_Ioi.inter (isOpen_lt continuous_const χ.continuous)
    refine lt_of_lt_of_le (hU.measure_pos volume ⟨t0, ht0, hpos⟩) (measure_mono ?_)
    rintro t ⟨ht, hc⟩
    refine ⟨?_, ht⟩
    have ht' : 0 < t := ht
    have hc' : 0 < χ t := hc
    exact (mul_pos (pow_pos ht' 3) hc').ne'
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    have ht' : 0 < t := ht
    exact mul_nonneg (pow_pos ht' _).le (hχ.nonneg t)
  · exact hint

theorem S07_weight_nonneg (χ : 𝓢(ℝ, ℝ)) (hχ : Admissible χ) (ξ : E4) : 0 ≤ S07_weight χ ξ := by
  have h := S07_moment_pos χ hχ
  have hpi := Real.pi_pos
  exact mul_nonneg (div_nonneg (by positivity) (by positivity)) (hχ.nonneg _)

theorem S07_weight_neg (χ : ℝ → ℝ) (ξ : E4) : S07_weight χ (-ξ) = S07_weight χ ξ := by
  unfold S07_weight
  rw [norm_neg]

theorem S07_weight_continuous (χ : 𝓢(ℝ, ℝ)) : Continuous (S07_weight χ) := by
  unfold S07_weight
  exact continuous_const.mul (χ.continuous.comp (continuous_norm.div_const 2))

theorem S07_finrank : Module.finrank ℝ E4 = 4 := finrank_euclideanSpace_fin

theorem S07_norm_pow_weight_integrable (χ : 𝓢(ℝ, ℝ)) (hχ : Admissible χ) (j : ℕ) :
    Integrable (fun ξ : E4 => ‖ξ‖ ^ j * S07_weight χ ξ) := by
  have h1 : IntegrableOn (fun y : ℝ => y ^ (3 + j) * χ (y / 2)) (Set.Ioi 0) := by
    have h2 : IntegrableOn (fun y : ℝ => (fun t : ℝ => t ^ (3 + j) * χ t) (2⁻¹ * y))
        (Set.Ioi 0) := by
      refine (integrableOn_Ioi_comp_mul_left_iff (fun t : ℝ => t ^ (3 + j) * χ t) 0
        (by norm_num : (0 : ℝ) < 2⁻¹)).2 ?_
      rw [mul_zero]
      exact S07_pow_integrableOn χ hχ (3 + j)
    refine IntegrableOn.congr_fun (h2.const_mul (2 ^ (3 + j))) (fun y _ => ?_) measurableSet_Ioi
    have h3 : (2 : ℝ)⁻¹ * y = y / 2 := by ring
    simp only [h3]
    rw [← mul_assoc, ← mul_pow, mul_div_cancel₀ y two_ne_zero]
  have h4 : Integrable (fun ξ : E4 => (fun r : ℝ => r ^ j * χ (r / 2)) ‖ξ‖) := by
    rw [integrable_fun_norm_addHaar volume (f := fun r : ℝ => r ^ j * χ (r / 2))]
    refine h1.congr_fun (fun y _ => ?_) measurableSet_Ioi
    simp only [S07_finrank, smul_eq_mul]
    rw [pow_add]
    ring
  refine (h4.const_mul (4 * nuStar ^ 2 / (moment χ 4 * (2 * Real.pi) ^ 4))).congr
    (Eventually.of_forall fun ξ => ?_)
  unfold S07_weight
  ring

theorem S07_weight_integrable (χ : 𝓢(ℝ, ℝ)) (hχ : Admissible χ) :
    Integrable (S07_weight χ) := by
  simpa using S07_norm_pow_weight_integrable χ hχ 0

theorem S07_trig_integrable (χ : 𝓢(ℝ, ℝ)) (hχ : Admissible χ) {g : E4 → ℝ} (hg : Continuous g)
    (hb : ∀ ξ, |g ξ| ≤ 1) : Integrable (fun ξ : E4 => g ξ * S07_weight χ ξ) := by
  refine (S07_weight_integrable χ hχ).bdd_mul (c := 1) hg.aestronglyMeasurable
    (Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_eq_abs]
  exact hb ξ

theorem S07_kappa_zero (χ : 𝓢(ℝ, ℝ)) (hχ : Admissible χ) : kappa χ 0 = 1 := by
  have hm := S07_moment_pos χ hχ
  have hpi := Real.pi_pos
  have h1 : ∫ ξ : E4, χ (‖ξ‖ / 2) = 32 * Real.pi ^ 2 * moment χ 4 := by
    rw [integral_fun_norm_addHaar volume (fun r : ℝ => χ (r / 2))]
    have hball : (volume : Measure E4).real (Metric.ball 0 1) = Real.pi ^ 2 / 2 := by
      have h3 : Real.Gamma ((4 : ℕ) / 2 + 1) = 2 := by
        have h4 : (((4 : ℕ) : ℝ) / 2 + 1) = ((2 : ℕ) : ℝ) + 1 := by norm_num
        rw [h4, Real.Gamma_nat_eq_factorial]
        norm_num [Nat.factorial]
      have h5 : Real.sqrt Real.pi ^ 4 = Real.pi ^ 2 := by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hpi.le]
      rw [measureReal_def, EuclideanSpace.volume_ball, Fintype.card_fin, h3, h5,
        ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal (by positivity)]
    have h6 : ∫ y in Set.Ioi (0 : ℝ), y ^ (4 - 1) • χ (y / 2) = 16 * moment χ 4 := by
      have h7 := integral_comp_mul_left_Ioi (fun t : ℝ => t ^ 3 * χ t) 0
        (by norm_num : (0 : ℝ) < 2⁻¹)
      rw [mul_zero, inv_inv, smul_eq_mul] at h7
      have h8 : ∫ y in Set.Ioi (0 : ℝ), y ^ (4 - 1) • χ (y / 2) =
          ∫ y in Set.Ioi (0 : ℝ), 8 * ((2⁻¹ * y) ^ 3 * χ (2⁻¹ * y)) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
        have h9 : (2 : ℝ)⁻¹ * y = y / 2 := by ring
        simp only [h9, smul_eq_mul, show 4 - 1 = 3 from rfl]
        ring
      rw [h8, integral_const_mul, h7]
      unfold moment
      rw [show 4 - 1 = 3 from rfl]
      ring
    simp only [S07_finrank]
    rw [hball, h6]
    simp only [nsmul_eq_mul, smul_eq_mul]
    push_cast
    ring
  have h10 : kappa χ 0 =
      4 * nuStar ^ 2 / (moment χ 4 * (2 * Real.pi) ^ 4) * (32 * Real.pi ^ 2 * moment χ 4) := by
    unfold kappa
    rw [← h1]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    simp
  have h11 : nuStar ^ 2 = Real.pi ^ 2 / 8 := by
    unfold nuStar
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)]
  rw [h10, h11]
  field_simp
  try ring

theorem S07_kappa_continuous (χ : 𝓢(ℝ, ℝ)) (hχ : Admissible χ) : Continuous (kappa χ) := by
  have h : kappa χ = fun x => ∫ ξ : E4, Real.cos (inner ℝ x ξ) * S07_weight χ ξ :=
    funext (S07_kappa_eq χ)
  rw [h]
  refine continuous_of_dominated (bound := S07_weight χ) (fun x => ?_) (fun x => ?_)
    (S07_weight_integrable χ hχ) (Eventually.of_forall fun ξ => ?_)
  · exact ((Real.continuous_cos.comp (continuous_const.inner continuous_id)).mul
      (S07_weight_continuous χ)).aestronglyMeasurable
  · refine Eventually.of_forall fun ξ => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (S07_weight_nonneg χ hχ ξ)]
    exact mul_le_of_le_one_left (S07_weight_nonneg χ hχ ξ) (Real.abs_cos_le_one _)
  · exact (Real.continuous_cos.comp (continuous_id.inner continuous_const)).mul
      continuous_const

theorem S07_one_sub_eq (χ : 𝓢(ℝ, ℝ)) (hχ : Admissible χ) (x : E4) :
    1 - kappa χ x = ∫ ξ : E4, (1 - Real.cos (inner ℝ x ξ)) * S07_weight χ ξ := by
  have hc : Integrable (fun ξ : E4 => Real.cos (inner ℝ x ξ) * S07_weight χ ξ) :=
    S07_trig_integrable χ hχ (Real.continuous_cos.comp (continuous_const.inner continuous_id))
      fun ξ => Real.abs_cos_le_one _
  have h0 : ∫ ξ : E4, S07_weight χ ξ = 1 := by
    rw [← S07_kappa_zero χ hχ, S07_kappa_eq]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    simp
  simp only [sub_mul, one_mul]
  rw [integral_sub (S07_weight_integrable χ hχ) hc, h0, S07_kappa_eq]

theorem S07_kappa_holds : S07_kappa := by
  intro χ hχ
  refine ⟨S07_kappa_continuous χ hχ, S07_kappa_zero χ hχ,
    ∫ ξ : E4, ‖ξ‖ ^ 2 * S07_weight χ ξ, fun x => ?_⟩
  rw [S07_one_sub_eq χ hχ x]
  refine ⟨integral_nonneg fun ξ => mul_nonneg (sub_nonneg.2 (Real.cos_le_one _))
    (S07_weight_nonneg χ hχ ξ), ?_⟩
  rw [← integral_mul_const]
  refine integral_mono_of_nonneg
    (Eventually.of_forall fun ξ => mul_nonneg (sub_nonneg.2 (Real.cos_le_one _))
      (S07_weight_nonneg χ hχ ξ))
    ((S07_norm_pow_weight_integrable χ hχ 2).mul_const _)
    (Eventually.of_forall fun ξ => ?_)
  have h1 : 1 - Real.cos (inner ℝ x ξ) ≤ ‖x‖ ^ 2 * ‖ξ‖ ^ 2 := by
    have h2 := Real.one_sub_sq_div_two_le_cos (x := inner ℝ x ξ)
    have h3 : |inner ℝ x ξ| ≤ ‖x‖ * ‖ξ‖ := abs_real_inner_le_norm x ξ
    have h4 : (inner ℝ x ξ : ℝ) ^ 2 ≤ (‖x‖ * ‖ξ‖) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h3 2
    rw [mul_pow] at h4
    nlinarith [sq_nonneg (inner ℝ x ξ : ℝ)]
  calc (1 - Real.cos (inner ℝ x ξ)) * S07_weight χ ξ
      ≤ (‖x‖ ^ 2 * ‖ξ‖ ^ 2) * S07_weight χ ξ :=
        mul_le_mul_of_nonneg_right h1 (S07_weight_nonneg χ hχ ξ)
    _ = ‖ξ‖ ^ 2 * S07_weight χ ξ * ‖x‖ ^ 2 := by ring

end D4
