/-
Line 768: a variable with an exponential tail at scale `σ` has an
exponential moment at scale `K σ`, with `K` depending only on the two constants of the tail.
The proof is the layer cake formula.
-/
import PairedD1.Common.ModelMeasure
import PairedD1.Balanced.Statements

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal NNReal

namespace ArwHyper

theorem TailMomentStmt_primitive (K y : ℝ) (_hK : K ≠ 0) :
    ∫ t in (0 : ℝ)..y, Real.exp (t / K) / K = Real.exp (y / K) - 1 := by
  have h : ∀ t : ℝ, HasDerivAt (fun t => Real.exp (t / K)) (Real.exp (t / K) / K) t := by
    intro t
    have := ((hasDerivAt_id t).div_const K).exp
    rw [mul_one_div] at this
    rw [div_eq_mul_inv (Real.exp (t / K))]
    exact this
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t)
    ((by fun_prop : Continuous fun t : ℝ => Real.exp (t / K) / K).intervalIntegrable _ _)]
  simp

theorem TailMomentStmt_holds : TailMomentStmt := by
  intro c C hc hC
  set K : ℝ := max (2 / c) (2 + 2 * C / c) with hKdef
  have hK2 : 2 + 2 * C / c ≤ K := le_max_right _ _
  have hKc : 2 / c ≤ K := le_max_left _ _
  have hK1 : 1 ≤ K := by
    have : 0 ≤ 2 * C / c := by positivity
    linarith
  have hK0 : 0 < K := by linarith
  refine ⟨K, hK0, fun Ω _ μ _ X hX hX0 σ hσ htail => ?_⟩
  set Y : Ω → ℝ := fun ω => X ω / σ with hY
  have hY0 : ∀ ω, 0 ≤ Y ω := fun ω => div_nonneg (hX0 ω) hσ.le
  have hYm : Measurable Y := hX.div_const _
  set g : ℝ → ℝ := fun t => Real.exp (t / K) / K with hg
  have hgc : Continuous g := by rw [hg]; fun_prop
  have hg0 : ∀ t, 0 ≤ g t := fun t => by rw [hg]; positivity
  have layer : ∫⁻ ω, ENNReal.ofReal (Real.exp (Y ω / K) - 1) ∂μ
      = ∫⁻ t in Ioi 0, μ {a | t < Y a} * ENNReal.ofReal (g t) := by
    rw [← lintegral_comp_eq_lintegral_meas_lt_mul μ (Eventually.of_forall hY0) hYm.aemeasurable
      (fun t _ => hgc.intervalIntegrable _ _) (Eventually.of_forall hg0)]
    refine lintegral_congr fun ω => ?_
    rw [hg, TailMomentStmt_primitive K _ hK0.ne']
  have low : ∫⁻ t in Ioc 0 1, μ {a | t < Y a} * ENNReal.ofReal (g t)
      ≤ ENNReal.ofReal (Real.exp (1 / K) - 1) := by
    refine (lintegral_mono fun t => mul_le_of_le_one_left' prob_le_one).trans (le_of_eq ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal hgc.integrableOn_Ioc (Eventually.of_forall hg0),
      ← intervalIntegral.integral_of_le zero_le_one, hg, TailMomentStmt_primitive K _ hK0.ne']
  have high : ∫⁻ t in Ioi 1, μ {a | t < Y a} * ENNReal.ofReal (g t)
      ≤ ENNReal.ofReal (2 * C / (c * K)) := by
    have hint : IntegrableOn (fun t => C / K * Real.exp (-(c / 2) * t)) (Ioi 1) :=
      (exp_neg_integrableOn_Ioi 1 (by positivity : 0 < c / 2)).const_mul _
    have hval : ∫ t in Ioi (1 : ℝ), C / K * Real.exp (-(c / 2) * t) ≤ 2 * C / (c * K) := by
      rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -(c / 2) < 0)]
      have h1 : Real.exp (-(c / 2) * 1) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have e : C / K * (-Real.exp (-(c / 2) * 1) / -(c / 2))
          = 2 * C / (c * K) * Real.exp (-(c / 2) * 1) := by
        field_simp
      rw [e]
      exact mul_le_of_le_one_right (by positivity) h1
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal hval)
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun t => by positivity)]
    refine setLIntegral_mono' measurableSet_Ioi fun t (ht : 1 < t) => ?_
    have h1 : μ {a | t < Y a} ≤ ENNReal.ofReal (C * Real.exp (-(c * t))) := by
      refine le_trans (measure_mono fun ω (hω : t < Y ω) => ?_) (htail t ht.le)
      exact (lt_div_iff₀ hσ).1 hω
    refine (mul_le_mul_left h1 _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : Real.exp (-(c * t)) * Real.exp (t / K) ≤ Real.exp (-(c / 2) * t) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h3 : t / K ≤ c / 2 * t := by
        rw [div_le_iff₀ hK0]
        have := (div_le_iff₀ hc).1 hKc
        nlinarith
      linarith
    have e : C * Real.exp (-(c * t)) * g t
        = C / K * (Real.exp (-(c * t)) * Real.exp (t / K)) := by
      rw [hg]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have main : ∫⁻ ω, ENNReal.ofReal (Real.exp (Y ω / K) - 1) ∂μ
      ≤ ENNReal.ofReal (Real.exp (1 / K) - 1) + ENNReal.ofReal (2 * C / (c * K)) := by
    rw [layer, ← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
    exact (lintegral_union_le _ _ _).trans (add_le_add low high)
  have e : ∀ ω, ENNReal.ofReal (Real.exp (X ω / (K * σ)))
      = ENNReal.ofReal (Real.exp (Y ω / K) - 1) + 1 := by
    intro ω
    have h1 : X ω / (K * σ) = Y ω / K := by
      simp only [hY]
      rw [div_div, mul_comm K]
    have h2 : 0 ≤ Real.exp (Y ω / K) - 1 := by
      have := Real.one_le_exp (div_nonneg (hY0 ω) hK0.le)
      linarith
    rw [h1, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add h2 zero_le_one, sub_add_cancel]
  rw [lintegral_congr e, lintegral_add_right _ measurable_const, lintegral_one, measure_univ]
  have h1 : 0 ≤ Real.exp (1 / K) - 1 := by
    have := Real.one_le_exp (show 0 ≤ 1 / K by positivity)
    linarith
  have h2 : Real.exp (1 / K) - 1 ≤ 2 / K := by
    have h3 : |1 / K| ≤ 1 := by
      rw [abs_of_pos (by positivity), div_le_one hK0]
      exact hK1
    have := (le_abs_self _).trans (Real.abs_exp_sub_one_le h3)
    rwa [abs_of_pos (by positivity : (0 : ℝ) < 1 / K), mul_one_div] at this
  have h3 : 2 / K + 2 * C / (c * K) ≤ 1 := by
    have e : 2 / K + 2 * C / (c * K) = (2 + 2 * C / c) / K := by
      field_simp
    rw [e, div_le_one hK0]
    exact hK2
  refine (add_le_add main le_rfl).trans ?_
  rw [← ENNReal.ofReal_add h1 (by positivity), ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add (by positivity) zero_le_one, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end ArwHyper

#print axioms ArwHyper.TailMomentStmt_holds
