import HyperuniformD1.Variance.Statements

/-! # Exponential tails at a scale below `sqrt n` give hyperuniformity -/

open Filter MeasureTheory ProbabilityTheory ArwStacks ArwDensity ArwMonotonicity
open scoped Topology ENNReal NNReal

namespace ArwHyper.Variance

private lemma EndStmt_measurable_count (I : Finset (Site 1)) :
    Measurable fun ω : Site 1 → Bool => (countZ I ω : ℝ) := by
  have h : (fun ω : Site 1 → Bool => (countZ I ω : ℝ))
      = fun ω => ∑ z ∈ I, if ω z = true then (1 : ℝ) else 0 := by
    funext ω
    unfold countZ
    rw [Finset.sum_boole]
  rw [h]
  exact Finset.measurable_sum _ fun z _ =>
    Measurable.ite (measurableSet_eq_fun (measurable_pi_apply z) measurable_const)
      measurable_const measurable_const

theorem EndStmt_holds : EndStmt := by
  intro lam β c C hβ hc hC ν hν htail
  have : IsProbabilityMeasure ν := hν.1
  set C' : ℝ := max C (Real.exp c) with hC'
  set L : ℝ≥0∞ := ∫⁻ t in Set.Ioi (0 : ℝ),
    ENNReal.ofReal (t ^ (1 : ℝ) * Real.exp (-c * t ^ (1 : ℝ))) with hL
  have hLtop : L ≠ ⊤ := by
    have hint : IntegrableOn (fun t : ℝ => t ^ (1 : ℝ) * Real.exp (-c * t ^ (1 : ℝ)))
        (Set.Ioi 0) :=
      integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num) one_pos hc
    exact (hint.lintegral_lt_top).ne
  set K : ℝ≥0∞ := ENNReal.ofReal 2 * (ENNReal.ofReal C' * L) with hK
  have hKtop : K ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hLtop)
  have hvar : ∀ n : ℕ, 1 ≤ n → varZ ν (seg 0 n) ≤ ((n : ℝ) ^ β) ^ 2 * K.toReal := by
    intro n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hs : (0 : ℝ) < (n : ℝ) ^ β := Real.rpow_pos_of_pos hnpos β
    set N : (Site 1 → Bool) → ℝ := fun ω => (countZ (seg 0 n) ω : ℝ) with hN
    have hNm : Measurable N := EndStmt_measurable_count _
    set ρn : ℝ := (rhoC 1 lam : ℝ) * n with hρ
    set X : (Site 1 → Bool) → ℝ := fun ω => |N ω - ρn| / (n : ℝ) ^ β with hX
    have hXm : Measurable X := by
      have : Measurable fun ω => |N ω - ρn| := by
        simpa only [Real.norm_eq_abs] using (hNm.sub_const ρn).norm
      exact this.div_const _
    have hX0 : ∀ ω, 0 ≤ X ω := fun ω => div_nonneg (abs_nonneg _) hs.le
    have htl : ∀ t : ℝ, 0 < t → ν {ω | t < X ω} ≤ ENNReal.ofReal (C' * Real.exp (-c * t)) := by
      intro t ht
      rcases le_or_gt 1 t with h1 | h1
      · have hset : {ω | t < X ω} = {ω | t * (n : ℝ) ^ β < |(countZ (seg 0 n) ω : ℝ) - ρn|} := by
          ext ω
          simp only [hX, hN, Set.mem_ofPred_eq, lt_div_iff₀ hs]
        have h := htail 0 n hn t h1
        unfold tailZ at h
        rw [← hρ, ← hset, measureReal_def] at h
        rw [← ENNReal.ofReal_toReal (measure_ne_top ν {ω | t < X ω}), neg_mul]
        refine ENNReal.ofReal_le_ofReal (h.trans ?_)
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
      · refine prob_le_one.trans (ENNReal.one_le_ofReal.2 ?_)
        have h2 : Real.exp c * Real.exp (-c * t) ≤ C' * Real.exp (-c * t) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
        refine le_trans ?_ h2
        rw [← Real.exp_add]
        refine Real.one_le_exp ?_
        nlinarith
    have hX2 : ∫⁻ ω, ENNReal.ofReal (X ω ^ (2 : ℝ)) ∂ν ≤ K := by
      rw [lintegral_rpow_eq_lintegral_meas_lt_mul ν (ae_of_all _ hX0) hXm.aemeasurable two_pos, hK]
      refine mul_le_mul_right ?_ _
      rw [hL, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
      have ht0 : (0 : ℝ) < t := ht
      refine (mul_le_mul_left (htl t ht0) _).trans_eq ?_
      have hC'0 : 0 ≤ C' := hC.le.trans (le_max_left _ _)
      rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
        ← ENNReal.ofReal_mul (mul_nonneg hC'0 (Real.exp_pos _).le), ← ENNReal.ofReal_mul hC'0]
      congr 1
      ring
    have hsq : ∫ ω, (N ω - ρn) ^ 2 ∂ν ≤ ((n : ℝ) ^ β) ^ 2 * K.toReal := by
      have heq : ∀ ω, (N ω - ρn) ^ 2 = ((n : ℝ) ^ β) ^ 2 * X ω ^ (2 : ℝ) := by
        intro ω
        rw [Real.rpow_two, hX]
        simp only
        rw [div_pow, sq_abs]
        field_simp
      simp only [heq]
      rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      rw [integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun ω => Real.rpow_nonneg (hX0 ω) _)
        (hXm.pow_const (2 : ℝ)).aestronglyMeasurable]
      exact ENNReal.toReal_mono hKtop hX2
    have hv : varZ ν (seg 0 n) = variance N ν := by
      rw [variance_eq_integral hNm.aemeasurable]
      rfl
    rw [hv, ← variance_sub_const hNm.aestronglyMeasurable ρn]
    exact (variance_le_expectation_sq (hNm.sub_const ρn).aestronglyMeasurable).trans hsq
  have hlim : Tendsto (fun n : ℕ => K.toReal * (n : ℝ) ^ (-(1 - 2 * β))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (y := 1 - 2 * β) (by linarith)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa using h.const_mul K.toReal
  refine squeeze_zero' (Eventually.of_forall fun n => ?_) ?_ hlim
  · refine div_nonneg ?_ (Nat.cast_nonneg _)
    unfold varZ
    exact integral_nonneg fun ω => sq_nonneg _
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    refine (div_le_div_of_nonneg_right (hvar n hn) hnpos.le).trans_eq ?_
    have h : ((n : ℝ) ^ β) ^ 2 = (n : ℝ) ^ (-(1 - 2 * β)) * n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnpos.le]
      conv_rhs => arg 2; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hnpos]
      congr 1
      push_cast
      ring
    rw [h]
    field_simp

end ArwHyper.Variance
