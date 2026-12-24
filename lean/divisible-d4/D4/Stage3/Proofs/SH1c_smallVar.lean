/- The variance of the scale limit tested on `φ_ε^x` is `log(1/ε) + O(1)`, uniformly in `x`. -/
import D4.Stage3.Pieces

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

private lemma SH1c_smallVar_exp (c a b : ℝ) (hc : c ≠ 0) :
    ∫ s in a..b, Real.exp (c * s) = (Real.exp (c * b) - Real.exp (c * a)) / c := by
  have hd : ∀ s : ℝ, HasDerivAt (fun s => Real.exp (c * s) / c) (Real.exp (c * s)) s := by
    intro s
    have h := (((hasDerivAt_id s).const_mul c).exp).div_const c
    simp only [id_eq, mul_one] at h
    rwa [mul_div_cancel_right₀ _ hc] at h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    ((by fun_prop : Continuous fun s => Real.exp (c * s)).intervalIntegrable a b), sub_div]

/-- The integral of a function with the two bounds of `pairKappa` over `[-L, M]`. -/
private lemma SH1c_smallVar_bound {g : ℝ → ℝ} (hg : Continuous g) {C : ℝ}
    (h0 : ∀ r ∈ Set.Icc (0 : ℝ) 1, |g r - 1| ≤ C * r ^ 2)
    (h1 : ∀ r : ℝ, 1 ≤ r → |g r| ≤ C / r ^ 4) {L M : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M) :
    |(∫ s in (-L)..M, g (Real.exp s)) - L| ≤ |C| / 2 + |C| / 4 := by
  have hc : Continuous fun s => g (Real.exp s) := hg.comp Real.continuous_exp
  have hA : |(∫ s in (-L)..0, g (Real.exp s)) - L| ≤ |C| / 2 := by
    have e : (∫ s in (-L)..0, g (Real.exp s)) - L =
        ∫ s in (-L)..0, (g (Real.exp s) - 1) := by
      rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _)
        intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [e, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun s => |C| * Real.exp (2 * s))
      (neg_nonpos.2 hL) (ae_of_all _ fun s hs => ?_)
      ((by fun_prop : Continuous fun s => |C| * Real.exp (2 * s)).intervalIntegrable _ _)).trans ?_
    · have h := h0 (Real.exp s) ⟨(Real.exp_pos s).le, Real.exp_le_one_iff.2 hs.2⟩
      have e2 : Real.exp s ^ 2 = Real.exp (2 * s) := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [Real.norm_eq_abs]
      rw [e2] at h
      exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
    · rw [intervalIntegral.integral_const_mul, SH1c_smallVar_exp 2 _ _ two_ne_zero]
      rw [mul_zero, Real.exp_zero, div_eq_mul_inv |C|]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      linarith [Real.exp_pos (2 * -L)]
  have hB : |∫ s in (0 : ℝ)..M, g (Real.exp s)| ≤ |C| / 4 := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le
      (g := fun s => |C| * Real.exp ((-4) * s)) hM (ae_of_all _ fun s hs => ?_)
      ((by fun_prop : Continuous fun s => |C| * Real.exp ((-4) * s)).intervalIntegrable _ _)).trans
      ?_
    · have h := h1 (Real.exp s) (Real.one_le_exp hs.1.le)
      have e4 : C / Real.exp s ^ 4 = C * Real.exp ((-4) * s) := by
        rw [← Real.exp_nat_mul, div_eq_mul_inv, ← Real.exp_neg]
        norm_num
      rw [Real.norm_eq_abs]
      rw [e4] at h
      exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
    · rw [intervalIntegral.integral_const_mul, SH1c_smallVar_exp (-4) _ _ (by norm_num)]
      rw [mul_zero, Real.exp_zero, div_eq_mul_inv |C|]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      linarith [Real.exp_pos ((-4) * M)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-L) 0)
    (hc.intervalIntegrable 0 M), add_sub_right_comm]
  exact (abs_add_le _ _).trans (add_le_add hA hB)

theorem SH1c_smallVar_holds : SH1c_smallVar := by
  intro h1 h2 χ hχ φ hφ hφ1
  obtain ⟨hcont, hscale, hb⟩ := h2 χ hχ φ hφ
  obtain ⟨C, h0, hinf⟩ := hb hφ1
  refine ⟨|C| / 2 + |C| / 4, fun Ω _ P _ X F hin Xlim hXl x ε hε hε1 => ?_⟩
  obtain ⟨V, hV0, hVlim, hlaw⟩ := h1 χ hχ (shrink ε x φ) (isTestFn_shrink hφ hε x)
  refine ⟨V, hV0, hlaw Ω P X F hin Xlim hXl, ?_⟩
  set L : ℝ := Real.log (1 / ε) with hLdef
  have hL : 0 ≤ L := Real.log_nonneg (one_le_one_div hε hε1)
  have hexp : ∀ r : ℝ, ε * Real.exp r = Real.exp (r - L) := by
    intro r
    have e : Real.exp L = ε⁻¹ := by
      rw [hLdef, one_div, Real.exp_log (inv_pos.2 hε)]
    rw [Real.exp_sub, e, div_inv_eq_mul, mul_comm]
  refine le_of_tendsto ((hVlim.sub_const L).abs) ?_
  filter_upwards [eventually_ge_atTop L] with l hl
  have e : (∫ r in (0 : ℝ)..l, pairKappa χ (shrink ε x φ) (Real.exp r)) =
      ∫ s in (-L)..(l - L), pairKappa χ φ (Real.exp s) := by
    rw [← zero_sub L, ← intervalIntegral.integral_comp_sub_right
      (fun s => pairKappa χ φ (Real.exp s))]
    refine intervalIntegral.integral_congr fun r _ => ?_
    simp only [hscale x ε _ hε, hexp]
  rw [e]
  exact SH1c_smallVar_bound hcont h0 hinf hL (sub_nonneg.2 hl)

end D4
