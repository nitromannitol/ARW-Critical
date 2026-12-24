/-
NG06c (l.1669, l.1689-1690): equality in the one-dimensional Gaussian Poincaré inequality
makes a Lipschitz function affine.  The derivative takes the same value at `U` and at
`cos θ U - sin θ V`, so it is constant by the positive joint density.
-/
import D4.Stage2.NonGauss
import D4.Proofs.Shared.GaussCov

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace D4

theorem NG06c_equality_holds : NG06c_equality := by
  intro h K hh hle
  set γ1 := gaussianReal 0 1 with hγ1
  set f : (Fin 1 → ℝ) → ℝ := fun x => h (x 0) with hf
  have hfl : LipschitzWith K f := by
    have := hh.comp (LipschitzWith.eval (α := fun _ : Fin 1 => ℝ) 0)
    rwa [mul_one] at this
  have hev : MeasurePreserving (fun x : Fin 1 → ℝ => x 0) (gaussCov_std 1) γ1 :=
    measurePreserving_eval (fun _ : Fin 1 => gaussianReal 0 1) 0
  have hd : ∀ x : Fin 1 → ℝ, gaussCov_d f 0 x = deriv h (x 0) := by
    intro x
    have hline : ∀ t : ℝ, (x + t • Pi.single 0 1 : Fin 1 → ℝ) 0 = x 0 + t := by
      intro t
      simp
    have hld : lineDeriv ℝ f x (Pi.single 0 1) = deriv h (x 0) := by
      unfold lineDeriv
      have e : (fun t : ℝ => f (x + t • Pi.single 0 1)) = fun t => h (x 0 + t) := by
        funext t
        simp only [hf, hline]
      rw [e, deriv_comp_const_add, add_zero]
    by_cases hx : DifferentiableAt ℝ h (x 0)
    · have hfd : DifferentiableAt ℝ f x := hx.comp x (differentiable_apply 0 x)
      rw [← hld, hfd.lineDeriv_eq_fderiv]
    · have hnf : ¬ DifferentiableAt ℝ f x := by
        intro hfd
        apply hx
        have hc : Differentiable ℝ (fun s : ℝ => (fun _ : Fin 1 => s)) :=
          differentiable_pi.2 fun _ => differentiable_id
        have e : x = fun _ : Fin 1 => x 0 := by
          funext i
          rw [Subsingleton.elim i 0]
        rw [e] at hfd
        exact DifferentiableAt.comp (𝕜 := ℝ) (g := f) (f := fun (t : ℝ) (_ : Fin 1) => t)
          (x 0) hfd (hc (x 0))
      rw [deriv_zero_of_not_differentiableAt hx]
      simp only [gaussCov_d, fderiv_zero_of_not_differentiableAt hnf,
        zero_apply]
  have hle' : ∫ x, ∑ i, gaussCov_d f i x ^ 2 ∂gaussCov_std 1 ≤ variance f (gaussCov_std 1) := by
    have h1 : ∫ x, ∑ i, gaussCov_d f i x ^ 2 ∂gaussCov_std 1 = ∫ s, deriv h s ^ 2 ∂γ1 := by
      rw [← hev.map_eq, integral_map hev.measurable.aemeasurable
        ((measurable_deriv h).pow_const 2).aestronglyMeasurable]
      exact integral_congr_ae (ae_of_all _ fun x => by
        simp only [Fin.sum_univ_one, hd])
    have h2 : variance f (gaussCov_std 1) = variance h γ1 := by
      rw [← hev.map_eq, variance_map hh.continuous.aemeasurable hev.measurable.aemeasurable]
      rfl
    rw [h1, h2]
    exact hle
  obtain ⟨θ, hθ, heq⟩ := gaussCov_equality hfl hle'
  set c := Real.cos θ with hc
  set s := Real.sin θ with hs
  have hs0 : 0 < s :=
    Real.sin_pos_of_pos_of_lt_pi hθ.1 (hθ.2.trans (by linarith [Real.pi_pos]))
  have hpair : ∀ᵐ q ∂γ1.prod γ1, deriv h (c * q.1 - s * q.2) = deriv h q.1 := by
    have hm := hev.prod hev
    rw [← hm.map_eq, ae_map_iff hm.measurable.aemeasurable]
    · filter_upwards [heq 0] with p hp
      rw [hd, hd] at hp
      simpa [gaussCov_A, ← hc, ← hs] using hp
    · exact measurableSet_eq_fun ((measurable_deriv h).comp (by fun_prop))
        ((measurable_deriv h).comp measurable_fst)
  obtain ⟨u, hu⟩ := (Measure.ae_ae_of_ae_prod hpair).exists
  set a := deriv h u with ha
  -- the derivative is constant almost everywhere
  have hlaw : γ1.map (fun v => c * u - s * v) =
      gaussianReal (c * u) (NNReal.mk (s ^ 2) (sq_nonneg _)) := by
    have h1 : γ1.map (fun v => s * v) = gaussianReal 0 (NNReal.mk (s ^ 2) (sq_nonneg _)) := by
      rw [hγ1, gaussianReal_map_const_mul]
      simp
    have h2 : (fun v => c * u - s * v) = (fun y => c * u - y) ∘ fun v => s * v := rfl
    rw [h2, ← Measure.map_map (by fun_prop) (by fun_prop), h1, gaussianReal_map_const_sub,
      sub_zero]
  have hv0 : NNReal.mk (s ^ 2) (sq_nonneg _) ≠ 0 := by
    intro h0
    have := congrArg NNReal.toReal h0
    simp only [NNReal.coe_mk, NNReal.coe_zero] at this
    exact (pow_pos hs0 2).ne' this
  have hz : ∀ᵐ z ∂volume, deriv h z = a := by
    refine (gaussianReal_absolutelyContinuous' (c * u) hv0).ae_le ?_
    rw [← hlaw]
    exact (ae_map_iff (by fun_prop : AEMeasurable (fun v => c * u - s * v) γ1)
      (measurableSet_eq_fun (measurable_deriv h) measurable_const)).2 hu
  refine ⟨a, h 0, fun x => ?_⟩
  have hac : AbsolutelyContinuousOnInterval h 0 x :=
    hh.lipschitzOnWith.absolutelyContinuousOnInterval
  have hftc := hac.integral_deriv_eq_sub
  have hi : ∫ z in (0 : ℝ)..x, deriv h z = ∫ _ in (0 : ℝ)..x, a :=
    intervalIntegral.integral_congr_ae (hz.mono fun z hz _ => hz)
  rw [hi, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hftc
  linarith

end D4

#print axioms D4.NG06c_equality_holds
