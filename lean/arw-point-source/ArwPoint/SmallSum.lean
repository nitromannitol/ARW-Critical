/-
Sums over the lattice cube of side `2 ⌈A R⌉ + 1` against `R ^ d`.
-/
import ArwPoint.PiecesB

open MeasureTheory Filter ArwDensity ArwMonotonicity ArwStacks
open scoped Topology

namespace ArwPoint

/-- A sum over the lattice cube of side `2 ⌈A R⌉ + 1` of uniformly small terms is small against
`R ^ d`. -/
lemma small_sum (d : ℕ) {A : ℝ} (hA : 0 < A) {R : ℕ → ℕ} (hR1 : ∀ k, 1 ≤ R k)
    (F : ℕ → Site d → ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ y ∈ nbox (0 : Site d) ⌈A * R k⌉₊, |F k y| ≤ ε) :
    Tendsto (fun k => (∑ y ∈ nbox (0 : Site d) ⌈A * R k⌉₊, F k y) / (R k : ℝ) ^ d)
      atTop (𝓝 0) := by
  have hcard : ∀ k, ((nbox (0 : Site d) ⌈A * R k⌉₊).card : ℝ) ≤ (2 * A + 3) ^ d * (R k : ℝ) ^ d := by
    intro k
    have hR : (1 : ℝ) ≤ R k := by exact_mod_cast hR1 k
    have e : (nbox (0 : Site d) ⌈A * R k⌉₊).card = (2 * ⌈A * R k⌉₊ + 1) ^ d := by
      rw [nbox, Fintype.card_piFinset]
      have : ∀ i : Fin d, (Finset.Icc ((0 : Site d) i - (⌈A * R k⌉₊ : ℤ))
          ((0 : Site d) i + (⌈A * R k⌉₊ : ℤ))).card = 2 * ⌈A * R k⌉₊ + 1 := by
        intro i
        rw [Int.card_Icc]
        simp only [Pi.zero_apply, zero_sub, zero_add]
        omega
      rw [Finset.prod_congr rfl fun i _ => this i, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    rw [e, ← mul_pow, Nat.cast_pow]
    refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ d
    have := (Nat.ceil_lt_add_one (show (0 : ℝ) ≤ A * R k by positivity)).le
    push_cast
    nlinarith
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hK : 0 < (2 * A + 3) ^ d := by positivity
  filter_upwards [h (ε / (2 * (2 * A + 3) ^ d)) (by positivity)] with k hk
  have hR : (0 : ℝ) < (R k : ℝ) ^ d := by
    have : (0 : ℝ) < R k := by exact_mod_cast hR1 k
    positivity
  rw [dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hR, div_lt_iff₀ hR]
  have h1 : |∑ y ∈ nbox (0 : Site d) ⌈A * R k⌉₊, F k y|
      ≤ (nbox (0 : Site d) ⌈A * R k⌉₊).card * (ε / (2 * (2 * A + 3) ^ d)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hk).trans_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
  refine h1.trans_lt ((mul_le_mul_of_nonneg_right (hcard k) (by positivity)).trans_lt ?_)
  have e : (2 * A + 3) ^ d * (R k : ℝ) ^ d * (ε / (2 * (2 * A + 3) ^ d))
      = ε / 2 * (R k : ℝ) ^ d := by
    field_simp
  rw [e]
  exact mul_lt_mul_of_pos_right (half_lt_self hε) hR

end ArwPoint
