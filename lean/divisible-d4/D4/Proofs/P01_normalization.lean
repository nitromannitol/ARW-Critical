-- "l." and line numbers in this file are lines of the text `d4-diffusive.tex`.
/-
P01 (eq:normalization, l.377-378):
`N^2 e^{-a^2 n/2} n^{-3/2} → e^{-2 c_*}` with `n = V(N)`, `m = 2n - (3/4) log n`, `a = m/n`.
The exponent is `2 (log N - n) - (9/32) (log n)^2 / n`, and `n - log N → c_*`.
-/
import D4.Pieces.Scales

open MeasureTheory ProbabilityTheory Filter
open LatticeProb.Sobolev Sandpile.Continuum
open scoped ENNReal NNReal Topology SchwartzMap

namespace D4

/-- `V(N) - log N → c_*`, from the rate in S08. -/
private theorem P01_tendsto_sub_log (χ : ℝ → ℝ) (C : ℝ)
    (hC : ∀ N : ℝ, 1 ≤ N → |Vsc χ N - Real.log N - cstar χ| ≤ C / N ^ 2) :
    Tendsto (fun N : ℝ => Vsc χ N - Real.log N) atTop (𝓝 (cstar χ)) := by
  have h0 : Tendsto (fun N : ℝ => C / N ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
  have h1 : Tendsto (fun N : ℝ => Vsc χ N - Real.log N - cstar χ) atTop (𝓝 0) :=
    squeeze_zero_norm' (by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with N hN
      simpa only [Real.norm_eq_abs] using hC N hN) h0
  simpa using h1.add_const (cstar χ)

/-- The identity behind eq:normalization, at one `N`. -/
private theorem P01_identity (N n : ℝ) (hN : 0 < N) (hn : 0 < n) :
    N ^ 2 * Real.exp (-(slope n) ^ 2 * n / 2) * n ^ (-(3 : ℝ) / 2) =
      Real.exp (-2 * (n - Real.log N) - 9 / 32 * (Real.log n ^ 2 / n)) := by
  have h1 : N ^ 2 = Real.exp (2 * Real.log N) := by
    rw [two_mul, Real.exp_add, Real.exp_log hN, sq]
  rw [h1, Real.rpow_def_of_pos hn, ← Real.exp_add, ← Real.exp_add]
  congr 1
  simp only [slope, mlat]
  field_simp
  ring

theorem P01_normalization_holds (h08 : S08_variance) : P01_normalization := by
  intro χ hχ
  obtain ⟨-, -, -, htop, -, -, C, hC⟩ := h08 χ hχ
  have hsub := P01_tendsto_sub_log χ C hC
  have hlog : Tendsto (fun N : ℝ => Real.log (Vsc χ N) ^ 2 / Vsc χ N) atTop (𝓝 0) := by
    have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
    simp only [one_mul, add_zero] at h
    exact h.comp htop
  have hlim := Real.continuous_exp.tendsto (-2 * cstar χ - 9 / 32 * 0)
  have hin := (hsub.const_mul (-2)).sub (hlog.const_mul (9 / 32 : ℝ))
  have h := hlim.comp hin
  rw [mul_zero, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), htop.eventually_gt_atTop 0] with N hN hn
  exact (P01_identity N (Vsc χ N) hN hn).symm

end D4
