/-
The moments of one mass cut at height `√n` and centred, when the masses are bounded below and
have a finite third moment. The second and third moments are bounded in `n`, the fourth is at
most a constant times `√n`, and the sixth is controlled by the sixth moment of the cut positive
part.
-/
import DivisibleEndpoint.Statements

open MeasureTheory

namespace DivisibleEndpoint

/-- **P4.** -/
theorem truncMoments_holds : TruncMoments := by
  intro ν hν M m hlow hcube _ _
  have hid : Integrable (fun z : ℝ => |z|) ν := by
    refine Integrable.mono' ((integrable_const 1).add hcube)
      continuous_abs.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_abs]
    show |z| ≤ 1 + |z| ^ 3
    rcases le_total |z| 1 with h | h
    · have := pow_nonneg (abs_nonneg z) 3
      linarith
    · have := le_self_pow₀ h (show (3 : ℕ) ≠ 0 by norm_num)
      linarith
  set μ1 : ℝ := ∫ z, |z| ∂ν with hμ1
  have hμ0 : 0 ≤ μ1 := integral_nonneg fun z => abs_nonneg z
  -- the cut mass
  have hcut : ∀ (n : ℕ) (z : ℝ), |cut n z| ≤ |z| := by
    intro n z
    have hr := Real.sqrt_nonneg (n : ℝ)
    unfold cut
    rcases le_total z (Real.sqrt n) with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, abs_of_nonneg hr, abs_of_nonneg (hr.trans h)]
      exact h
  have hmean : ∀ n : ℕ, |cutMean ν n| ≤ μ1 := by
    intro n
    unfold cutMean
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le hid (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]; exact hcut n z)
  -- the integrable bound for the moments up to order three
  set g : ℝ → ℝ := fun z => (1 + μ1 + |z|) ^ 3 with hg
  have hgint : Integrable g ν := by
    refine Integrable.mono' (((integrable_const ((1 + μ1) ^ 3)).add hcube).const_mul 4)
      (by fun_prop) (ae_of_all _ fun z => ?_)
    have h1 : 0 ≤ 1 + μ1 := by linarith
    have h2 := add_pow_le h1 (abs_nonneg z) 3
    have h3 : 0 ≤ g z := by
      simp only [hg]
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg h3]
    norm_num at h2
    exact h2
  set I : ℝ := ∫ z, g z ∂ν with hI
  have hI0 : 0 ≤ I := integral_nonneg fun z => by simp only [hg]; positivity
  set K : ℝ := |M| + μ1 with hK
  have hK0 : 0 ≤ K := add_nonneg (abs_nonneg _) hμ0
  refine ⟨I * (1 + K) + 32 * (1 + K ^ 6), by positivity, fun n hn => ?_⟩
  have hr1 : 1 ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hr0 : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  have hcen : ∀ z : ℝ, |cut n z - cutMean ν n| ≤ |cut n z| + μ1 := fun z =>
    (abs_sub _ _).trans (add_le_add le_rfl (hmean n))
  have hle_g : ∀ k : ℕ, k ≤ 3 → ∀ z : ℝ, |cut n z - cutMean ν n| ^ k ≤ g z := by
    intro k hk z
    have h1 : |cut n z - cutMean ν n| ≤ 1 + μ1 + |z| := by
      have := hcen z
      have := hcut n z
      linarith
    refine (pow_le_pow_left₀ (abs_nonneg _) h1 k).trans (pow_le_pow_right₀ ?_ hk)
    have := abs_nonneg z
    linarith
  have hlow3 : ∀ k : ℕ, k ≤ 3 → cutMoment ν n k ≤ I := fun k hk =>
    integral_mono_of_nonneg (ae_of_all _ fun z => by positivity) hgint
      (ae_of_all _ (hle_g k hk))
  have hC1 : I ≤ I * (1 + K) + 32 * (1 + K ^ 6) := by
    have h1 := mul_nonneg hI0 hK0
    have h2 := pow_nonneg hK0 6
    linarith
  -- the values of the cut mass, almost everywhere
  have hsplit : ∀ᵐ z ∂ν, |cut n z| ≤ min (max z 0) (Real.sqrt n) + |M| := by
    filter_upwards [hlow] with z hz
    have hM := le_abs_self M
    have hM0 := abs_nonneg M
    unfold cut
    rcases le_total 0 z with h | h
    · rw [max_eq_left h, abs_of_nonneg (le_min h hr0)]
      linarith
    · rw [max_eq_right h, min_eq_left hr0, min_eq_left (h.trans hr0), abs_of_nonpos h]
      linarith
  refine ⟨(hlow3 2 (by norm_num)).trans hC1, (hlow3 3 le_rfl).trans hC1, ?_, ?_⟩
  · -- the fourth moment
    have h4 : cutMoment ν n 4 ≤ ∫ z, (1 + K) * Real.sqrt n * g z ∂ν := by
      refine integral_mono_of_nonneg (ae_of_all _ fun z => by positivity)
        (hgint.const_mul _) ?_
      filter_upwards [hsplit] with z hz
      have h1 : |cut n z - cutMean ν n| ≤ (1 + K) * Real.sqrt n := by
        have h2 := hcen z
        have h3 := min_le_right (max z 0) (Real.sqrt n)
        have h5 := mul_le_mul_of_nonneg_left hr1 hK0
        rw [hK] at h5 ⊢
        linarith
      rw [pow_succ']
      exact mul_le_mul h1 (hle_g 3 le_rfl z) (by positivity) (by positivity)
    rw [integral_const_mul] at h4
    refine h4.trans ?_
    have h1 : 0 ≤ 32 * (1 + K ^ 6) * Real.sqrt n := by positivity
    calc (1 + K) * Real.sqrt n * I = I * (1 + K) * Real.sqrt n := by ring
      _ ≤ (I * (1 + K) + 32 * (1 + K ^ 6)) * Real.sqrt n := by linarith
  · -- the sixth moment
    set S : ℝ → ℝ := fun z => min (max z 0) (Real.sqrt n) with hS
    have hS0 : ∀ z, 0 ≤ S z := fun z => le_min (le_max_right _ _) hr0
    have hSint : Integrable (fun z => S z ^ 6) ν := by
      refine Integrable.mono' (integrable_const (Real.sqrt n ^ 6)) (by fun_prop)
        (ae_of_all _ fun z => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hS0 z) 6)]
      exact pow_le_pow_left₀ (hS0 z) (min_le_right _ _) 6
    have h6 : cutMoment ν n 6 ≤ ∫ z, 32 * (S z ^ 6 + K ^ 6) ∂ν := by
      refine integral_mono_of_nonneg (ae_of_all _ fun z => by positivity)
        ((hSint.add (integrable_const _)).const_mul _) ?_
      filter_upwards [hsplit] with z hz
      have h1 : |cut n z - cutMean ν n| ≤ S z + K := by
        have h2 := hcen z
        simp only [hS, hK]
        linarith
      refine (pow_le_pow_left₀ (abs_nonneg _) h1 6).trans ?_
      have := add_pow_le (hS0 z) hK0 6
      norm_num at this
      exact this
    rw [integral_const_mul, integral_add hSint (integrable_const _), integral_const,
      probReal_univ, one_smul] at h6
    have hJ : 0 ≤ ∫ z, S z ^ 6 ∂ν := integral_nonneg fun z => pow_nonneg (hS0 z) 6
    change cutMoment ν n 6 ≤ _ * (1 + ∫ z, S z ^ 6 ∂ν)
    refine h6.trans ?_
    have hK6 := pow_nonneg hK0 6
    calc 32 * ((∫ z, S z ^ 6 ∂ν) + K ^ 6)
        ≤ 32 * (1 + K ^ 6) * (1 + ∫ z, S z ^ 6 ∂ν) := by
          have := mul_nonneg hK6 hJ
          linarith
      _ ≤ (I * (1 + K) + 32 * (1 + K ^ 6)) * (1 + ∫ z, S z ^ 6 ∂ν) := by
          refine mul_le_mul_of_nonneg_right ?_ (by linarith)
          have := mul_nonneg hI0 (show 0 ≤ 1 + K by linarith)
          linarith

end DivisibleEndpoint
