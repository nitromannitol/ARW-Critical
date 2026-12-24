import HyperuniformD1.Wired.Statements
import ArwDensity.FamilyWired

/-! # The variance from the tail -/

open MeasureTheory ProbabilityTheory ArwStacks ArwDensity ArwMonotonicity
open scoped ENNReal

namespace ArwHyper.Wired

/-- A count with exponential tails at scale `s` about `ρ` has variance of order `s ^ 2`, with a
constant that depends on the two constants of the tail only. -/
private lemma VarStmt_core (c C : ℝ) (hc : 0 < c) (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ (Ω : Type) [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
      (N : Ω → ℝ), Measurable N → ∀ ρ s : ℝ, 0 < s →
      (∀ t : ℝ, 1 ≤ t → ν.real {ω | t * s < |N ω - ρ|} ≤ C * Real.exp (-(c * t))) →
      ∫ ω, (N ω - ∫ ω', N ω' ∂ν) ^ 2 ∂ν ≤ K * s ^ 2 := by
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
  refine ⟨K.toReal + 1, by positivity, ?_⟩
  intro Ω _ ν _ N hNm ρ s hs htail
  set X : Ω → ℝ := fun ω => |N ω - ρ| / s with hX
  have hXm : Measurable X := by
    have : Measurable fun ω => |N ω - ρ| := by
      simpa only [Real.norm_eq_abs] using (hNm.sub_const ρ).norm
    exact this.div_const _
  have hX0 : ∀ ω, 0 ≤ X ω := fun ω => div_nonneg (abs_nonneg _) hs.le
  have htl : ∀ t : ℝ, 0 < t → ν {ω | t < X ω} ≤ ENNReal.ofReal (C' * Real.exp (-c * t)) := by
    intro t ht
    rcases le_or_gt 1 t with h1 | h1
    · have hset : {ω | t < X ω} = {ω | t * s < |N ω - ρ|} := by
        ext ω
        simp only [hX, Set.mem_ofPred_eq, lt_div_iff₀ hs]
      have h := htail t h1
      rw [← hset, measureReal_def] at h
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
  have hsq : ∫ ω, (N ω - ρ) ^ 2 ∂ν ≤ s ^ 2 * K.toReal := by
    have heq : ∀ ω, (N ω - ρ) ^ 2 = s ^ 2 * X ω ^ (2 : ℝ) := by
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
  have hv : ∫ ω, (N ω - ∫ ω', N ω' ∂ν) ^ 2 ∂ν = variance N ν := by
    rw [variance_eq_integral hNm.aemeasurable]
  rw [hv, ← variance_sub_const hNm.aestronglyMeasurable ρ]
  refine (variance_le_expectation_sq (hNm.sub_const ρ).aestronglyMeasurable).trans ?_
  refine hsq.trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

theorem VarStmt_holds : VarStmt := by
  intro lam β c C hlam hc hC htail
  obtain ⟨K, hK, core⟩ := VarStmt_core c C hc hC
  have hpow : ∀ n : ℕ, 1 ≤ n → ((n : ℝ) ^ β) ^ 2 = (n : ℝ) ^ (2 * β) := by
    intro n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    congr 1
    push_cast
    ring
  have hs : ∀ n : ℕ, 1 ≤ n → (0 : ℝ) < (n : ℝ) ^ β := fun n hn =>
    Real.rpow_pos_of_pos (by exact_mod_cast hn) β
  refine ⟨K, hK, ?_, ?_⟩
  · intro V x n hn hsub
    have hw0 : ∀ y : V → Bool, 0 ≤ wired 1 lam V y := fun y =>
      (family_wired le_rfl hlam).nonneg V y
    have hw1 : ∑ y : V → Bool, ENNReal.ofReal (wired 1 lam V y) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun y _ => hw0 y, (family_wired le_rfl hlam).sum_one V,
        ENNReal.ofReal_one]
    set p : PMF (V → Bool) := PMF.ofFintype (fun y => ENNReal.ofReal (wired 1 lam V y)) hw1 with hp
    have hpr : ∀ y, (p y).toReal = wired 1 lam V y := fun y => by
      rw [hp, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw0 y)]
    have hint : ∀ f : (V → Bool) → ℝ, ∫ y, f y ∂p.toMeasure = ∑ y, wired 1 lam V y * f y := by
      intro f
      rw [PMF.integral_eq_sum]
      exact Finset.sum_congr rfl fun y _ => by rw [hpr, smul_eq_mul]
    set N : (V → Bool) → ℝ := fun y => (countIn V (seg x n) y : ℝ) with hN
    have htl : ∀ t : ℝ, 1 ≤ t →
        p.toMeasure.real {y | t * (n : ℝ) ^ β < |N y - (rhoC 1 lam : ℝ) * n|}
          ≤ C * Real.exp (-(c * t)) := by
      intro t ht
      refine le_of_eq_of_le ?_ (htail.1 V x n hn hsub t ht)
      unfold tailV
      rw [← integral_indicator_one (Set.toFinite _).measurableSet, hint, Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases h : t * (n : ℝ) ^ β < |N y - (rhoC 1 lam : ℝ) * n|
      · have h' : t * (n : ℝ) ^ β < |(countIn V (seg x n) y : ℝ) - (rhoC 1 lam : ℝ) * n| := h
        rw [Set.indicator_of_mem (show y ∈ {y | t * (n : ℝ) ^ β < |N y - (rhoC 1 lam : ℝ) * n|}
          from h), ite_eq_left h']
        simp
      · have h' : ¬ t * (n : ℝ) ^ β < |(countIn V (seg x n) y : ℝ) - (rhoC 1 lam : ℝ) * n| := h
        rw [Set.indicator_of_notMem (show y ∉ {y | t * (n : ℝ) ^ β < |N y - (rhoC 1 lam : ℝ) * n|}
          from h), ite_eq_right h']
        simp
    have h := core (V → Bool) p.toMeasure N (measurable_of_finite N) _ _ (hs n hn) htl
    rw [hpow n hn] at h
    refine le_of_eq_of_le ?_ h
    unfold varV
    rw [hint, hint]
  · intro μ hμ x n hn
    have : IsProbabilityMeasure μ := hμ.1
    have hNm : Measurable fun ω : Site 1 → Bool => (countZ (seg x n) ω : ℝ) := by
      have h : (fun ω : Site 1 → Bool => (countZ (seg x n) ω : ℝ))
          = fun ω => ∑ z ∈ seg x n, if ω z = true then (1 : ℝ) else 0 := by
        funext ω
        unfold countZ
        rw [Finset.sum_boole]
      rw [h]
      exact Finset.measurable_sum _ fun z _ =>
        Measurable.ite (measurableSet_eq_fun (measurable_pi_apply z) measurable_const)
          measurable_const measurable_const
    have h := core (Site 1 → Bool) μ (fun ω => (countZ (seg x n) ω : ℝ)) hNm _ _ (hs n hn)
      (fun t ht => htail.2 μ hμ x n hn t ht)
    rw [hpow n hn] at h
    exact h

end ArwHyper.Wired
