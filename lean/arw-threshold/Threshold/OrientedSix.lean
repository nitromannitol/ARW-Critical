/-
The integral of `(1 - |mean of e^{i t_j}|^2)^{-2}` over six angles is finite.
-/
import Threshold.Pieces

open MeasureTheory Real
open scoped ENNReal

namespace ArwThreshold

namespace OrientedSix

/-- The one-variable bound. -/
noncomputable def phi (u : ℝ) : ℝ := |sin (u / 2)| ^ (-(4 / 5) : ℝ)

lemma measurable_phi : Measurable phi := by
  unfold phi
  exact (continuous_sin.comp (continuous_id.div_const 2)).abs.measurable.pow_const _

lemma periodic_phi : Function.Periodic phi (2 * π) := by
  intro u
  unfold phi
  rw [show (u + 2 * π) / 2 = u / 2 + π by ring, sin_add_pi, abs_neg]

lemma phi_le (u : ℝ) (h0 : 0 < u) (h1 : u < 2 * π) :
    phi u ≤ π ^ (4 / 5 : ℝ) * (u ^ (-(4 / 5) : ℝ) + (2 * π - u) ^ (-(4 / 5) : ℝ)) := by
  have hπ := pi_pos
  have key : ∀ v : ℝ, 0 < v → v ≤ |sin (u / 2)| * π →
      phi u ≤ π ^ (4 / 5 : ℝ) * v ^ (-(4 / 5) : ℝ) := by
    intro v hv h
    have h2 : v / π ≤ |sin (u / 2)| := (div_le_iff₀ hπ).2 h
    refine (rpow_le_rpow_of_nonpos (div_pos hv hπ) h2 (by norm_num)).trans_eq ?_
    rw [div_rpow hv.le hπ.le, rpow_neg hπ.le, div_inv_eq_mul, mul_comm]
  have ha : 0 ≤ u ^ (-(4 / 5) : ℝ) := rpow_nonneg h0.le _
  have hb : 0 ≤ (2 * π - u) ^ (-(4 / 5) : ℝ) := rpow_nonneg (by linarith) _
  have hc : 0 ≤ π ^ (4 / 5 : ℝ) := rpow_nonneg hπ.le _
  have jordan : ∀ x : ℝ, 0 ≤ x → x ≤ π / 2 → 2 * x ≤ sin x * π := by
    intro x hx hx'
    have h := mul_le_sin hx hx'
    rw [div_mul_eq_mul_div, div_le_iff₀ hπ] at h
    linarith
  rcases le_total u π with h | h
  · refine (key u h0 ?_).trans (mul_le_mul_of_nonneg_left (by linarith) hc)
    have := jordan (u / 2) (by linarith) (by linarith)
    have := mul_le_mul_of_nonneg_right (le_abs_self (sin (u / 2))) hπ.le
    linarith
  · refine (key (2 * π - u) (by linarith) ?_).trans (mul_le_mul_of_nonneg_left (by linarith) hc)
    have h' := jordan (π - u / 2) (by linarith) (by linarith)
    rw [sin_pi_sub] at h'
    have := mul_le_mul_of_nonneg_right (le_abs_self (sin (u / 2))) hπ.le
    linarith

lemma intervalIntegrable_phi_period : IntervalIntegrable phi volume 0 (2 * π) := by
  have h2 : (0 : ℝ) ≤ 2 * π := by positivity
  have h1 : IntervalIntegrable (fun u : ℝ => u ^ (-(4 / 5) : ℝ)) volume 0 (2 * π) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have h3 : IntervalIntegrable (fun u : ℝ => (2 * π - u) ^ (-(4 / 5) : ℝ)) volume 0 (2 * π) := by
    have := (h1.comp_sub_left (2 * π)).symm
    rwa [sub_self, sub_zero] at this
  refine ((h1.add h3).const_mul (π ^ (4 / 5 : ℝ))).mono_fun'
    measurable_phi.aestronglyMeasurable ?_
  rw [Set.uIoc_of_le h2, Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
  have hne : ∀ᵐ u : ℝ ∂volume, u ≠ 2 * π := by
    simp [ae_iff, measure_singleton]
  filter_upwards [hne] with u hu hmem
  rw [norm_of_nonneg (show 0 ≤ phi u from rpow_nonneg (abs_nonneg _) _)]
  exact phi_le u hmem.1 (lt_of_le_of_ne hmem.2 hu)

/-- The measure of one angle. -/
noncomputable abbrev nu : Measure ℝ := volume.restrict (Set.Ioc 0 (2 * π))

lemma integrable_phi_sub (x : ℝ) : Integrable (fun u => phi (u - x)) nu := by
  have h2 : (0 : ℝ) ≤ 2 * π := by positivity
  have h : IntervalIntegrable phi volume (-x) (2 * π - x) :=
    periodic_phi.intervalIntegrable (t := 0) two_pi_pos.ne'
      (by rw [zero_add]; exact intervalIntegrable_phi_period) _ _
  have h' := h.comp_sub_right x
  rw [neg_add_cancel, sub_add_cancel] at h'
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le h2).1 h'

lemma integral_phi_sub (x : ℝ) : ∫ u, phi (u - x) ∂nu = ∫ u in (0 : ℝ)..2 * π, phi u := by
  have h2 : (0 : ℝ) ≤ 2 * π := by positivity
  rw [← intervalIntegral.integral_of_le h2, intervalIntegral.integral_comp_sub_right,
    zero_sub, show 2 * π - x = -x + 2 * π by ring,
    periodic_phi.intervalIntegral_add_eq (-x) 0, zero_add]

/-- The product of the five one-variable bounds is integrable. -/
lemma integrable_prod_phi :
    Integrable (fun p : ℝ × (Fin 5 → ℝ) => ∏ j, phi (p.2 j - p.1))
      (nu.prod (Measure.pi fun _ : Fin 5 => nu)) := by
  have hm : Measurable fun p : ℝ × (Fin 5 → ℝ) => ∏ j, phi (p.2 j - p.1) :=
    Finset.measurable_prod _ fun j _ => measurable_phi.comp
      (((measurable_pi_apply j).comp measurable_snd).sub measurable_fst)
  refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨?_, ?_⟩
  · exact Filter.Eventually.of_forall fun x =>
      Integrable.fintype_prod (f := fun (_ : Fin 5) u => phi (u - x))
        fun _ => integrable_phi_sub x
  · have e : (fun x : ℝ => ∫ y : Fin 5 → ℝ, ‖∏ j, phi (y j - x)‖ ∂Measure.pi fun _ => nu)
        = fun _ => (∫ u in (0 : ℝ)..2 * π, phi u) ^ 5 := by
      funext x
      have h0 : ∀ y : Fin 5 → ℝ, ‖∏ j, phi (y j - x)‖ = ∏ j, phi (y j - x) := fun y =>
        norm_of_nonneg (Finset.prod_nonneg fun j _ => rpow_nonneg (abs_nonneg _) _)
      simp only [h0]
      rw [integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun (_ : Fin 5) u => phi (u - x))]
      simp only [integral_phi_sub, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [e]
    exact integrable_const _

lemma ae_sin_ne_zero :
    ∀ᵐ p ∂nu.prod (Measure.pi fun _ : Fin 5 => nu), ∀ j, sin ((p.2 j - p.1) / 2) ≠ 0 := by
  have hm : MeasurableSet {p : ℝ × (Fin 5 → ℝ) | ∀ j, sin ((p.2 j - p.1) / 2) ≠ 0} := by
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun j => ?_
    have : Measurable fun p : ℝ × (Fin 5 → ℝ) => sin ((p.2 j - p.1) / 2) := by
      fun_prop
    exact (this (measurableSet_singleton 0)).compl
  refine (Measure.ae_prod_iff_ae_ae hm).2 (Filter.Eventually.of_forall fun x => ?_)
  refine ae_all_iff.2 fun j => ?_
  have h1 : ∀ᵐ u ∂nu, sin ((u - x) / 2) ≠ 0 := by
    have hc : {u : ℝ | sin ((u - x) / 2) = 0}.Countable := by
      refine (Set.countable_range fun n : ℤ => x + 2 * (n * π)).mono fun u hu => ?_
      obtain ⟨n, hn⟩ := sin_eq_zero_iff.1 hu
      refine ⟨n, ?_⟩
      change x + 2 * (n * π) = u
      rw [hn]
      ring
    refine ae_restrict_of_ae ?_
    rw [ae_iff]
    simpa only [not_not] using hc.measure_zero volume
  exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin 5 => nu) j).ae h1

/-- The bound of the integrand where no difference of angles is a multiple of `2 π`. -/
lemma integrand_le (t : Fin 6 → ℝ)
    (h : ∀ j : Fin 5, sin ((t j.castSucc - t (Fin.last 5)) / 2) ≠ 0) :
    ((1 - torusQ 6 t) ^ 2)⁻¹
      ≤ 81 / 25 * ∏ j : Fin 5, phi (t j.castSucc - t (Fin.last 5)) := by
  set s : Fin 5 → ℝ := fun j => |sin ((t j.castSucc - t (Fin.last 5)) / 2)| with hs
  have hs0 : ∀ j, 0 < s j := fun j => abs_pos.2 (h j)
  set g : Fin 6 → Fin 6 → ℝ := fun j k => 1 - cos (t j - t k) with hg
  have hg0 : ∀ j k, 0 ≤ g j k := fun j k => sub_nonneg.2 (cos_le_one _)
  have htot : 36 * (1 - torusQ 6 t) = ∑ j, ∑ k, g j k := by
    have e : ∑ j, ∑ k, g j k
        = 36 - ((∑ j, cos (t j)) ^ 2 + (∑ j, sin (t j)) ^ 2) := by
      simp only [hg, cos_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      ring
    rw [e, torusQ]
    push_cast
    ring
  have hpair : ∀ j : Fin 5,
      g j.castSucc (Fin.last 5) + g (Fin.last 5) j.castSucc = 4 * s j ^ 2 := by
    intro j
    have e : cos (t (Fin.last 5) - t j.castSucc) = cos (t j.castSucc - t (Fin.last 5)) := by
      rw [← cos_neg, neg_sub]
    have e2 : cos (t j.castSucc - t (Fin.last 5))
        = 1 - 2 * sin ((t j.castSucc - t (Fin.last 5)) / 2) ^ 2 := by
      have := cos_two_mul' ((t j.castSucc - t (Fin.last 5)) / 2)
      rw [mul_div_cancel₀ _ (two_ne_zero' ℝ), cos_sq'] at this
      linarith
    simp only [hg, hs, sq_abs, e, e2]
    ring
  have hlow : ∑ j : Fin 5, 4 * s j ^ 2 ≤ ∑ j, ∑ k, g j k := by
    simp only [← hpair, Finset.sum_add_distrib]
    rw [Fin.sum_univ_castSucc (fun j => ∑ k, g j k)]
    refine add_le_add (Finset.sum_le_sum fun j _ => ?_) ?_
    · exact Finset.single_le_sum (fun k _ => hg0 j.castSucc k) (Finset.mem_univ _)
    · rw [Fin.sum_univ_castSucc (fun k => g (Fin.last 5) k)]
      exact le_add_of_nonneg_right (hg0 _ _)
  set P : ℝ := ∏ j, (s j ^ 2) ^ (1 / 5 : ℝ) with hP
  have hP0 : 0 < P := Finset.prod_pos fun j _ => rpow_pos_of_pos (pow_pos (hs0 j) 2) _
  have hamgm : P ≤ ∑ j : Fin 5, 1 / 5 * s j ^ 2 :=
    geom_mean_le_arith_mean_weighted Finset.univ (fun _ => 1 / 5) (fun j => s j ^ 2)
      (fun _ _ => by norm_num) (by simp) fun _ _ => sq_nonneg _
  have hQ : 5 / 9 * P ≤ 1 - torusQ 6 t := by
    rw [← Finset.mul_sum] at hamgm
    rw [← Finset.mul_sum] at hlow
    linarith
  have hprod : ∏ j : Fin 5, phi (t j.castSucc - t (Fin.last 5)) = (P ^ 2)⁻¹ := by
    rw [hP, ← Finset.prod_pow, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    change s j ^ (-(4 / 5) : ℝ) = _
    rw [rpow_neg (hs0 j).le, ← rpow_natCast (s j) 2, ← rpow_mul (hs0 j).le,
      ← rpow_natCast _ 2, ← rpow_mul (hs0 j).le]
    norm_num
  rw [hprod]
  refine (inv_anti₀ (pow_pos (by positivity) 2)
    (pow_le_pow_left₀ (by positivity) hQ 2)).trans_eq ?_
  rw [mul_pow, mul_inv]
  norm_num

end OrientedSix

open OrientedSix in
theorem OrientedSixPiece_holds : OrientedSixPiece := by
  unfold OrientedSixPiece
  rw [IntegrableOn, volume_pi, Measure.restrict_pi_pi]
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin 6 => nu) (Fin.last 5)
  have hbound := hmp.integrable_comp_of_integrable integrable_prod_phi
  have hae := hmp.quasiMeasurePreserving.ae ae_sin_ne_zero
  have hm : Measurable fun t : Fin 6 → ℝ => ((1 - torusQ 6 t) ^ 2)⁻¹ := by
    unfold torusQ
    fun_prop
  refine (hbound.const_mul (81 / 25)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [hae] with t ht
  rw [norm_of_nonneg (inv_nonneg.2 (sq_nonneg _))]
  simp only [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv,
    Equiv.coe_fn_symm_mk, Fin.removeNth, Fin.succAbove_last] at ht ⊢
  exact integrand_le t ht

end ArwThreshold
