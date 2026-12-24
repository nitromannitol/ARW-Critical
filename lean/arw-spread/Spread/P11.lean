/-
Below the critical density, the number of jumps from the origin when the whole lattice is
stabilized has finite moments of every order. This follows from its stretched exponential tail,
since a power of a number times a stretched exponential is summable.
-/
import Spread.Pieces
import ArwDensity.StackProb

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped NNReal ENNReal Classical

namespace ArwSpread

namespace MomentsProof

/-- A power times a stretched exponential is summable: for `c > 0` the terms
`(k + 1)^n exp(-c √(k + 1))` are at most a constant times `1 / (k + 1)^2`. -/
lemma summable_pow_mul_exp (n : ℕ) {c : ℝ} (hc : 0 < c) :
    Summable fun k : ℕ => ((k : ℝ) + 1) ^ n * Real.exp (-c * Real.sqrt ((k : ℝ) + 1)) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 2 * n + 4 := ⟨_, rfl⟩
  have hsum : Summable fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2 :=
    ((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)).congr
      fun k => by norm_num
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    (hsum.mul_left ((m.factorial : ℝ) / c ^ m))
  set x : ℝ := (k : ℝ) + 1 with hxdef
  have hx : 1 ≤ x := by simp [hxdef]
  set s := Real.sqrt x
  have hs : s ^ 2 = x := Real.sq_sqrt (by linarith)
  have hspos : 0 < s := Real.sqrt_pos.2 (by linarith)
  have he := Real.pow_div_factorial_le_exp (c * s) (mul_nonneg hc.le hspos.le) m
  have hpow : (c * s) ^ m = c ^ m * (x ^ n * x ^ 2) := by
    rw [show m = 2 * (n + 2) by omega, mul_pow, pow_mul s, hs]
    ring
  have hE : 0 < Real.exp (c * s) := Real.exp_pos _
  have hx0 : x ≠ 0 := by positivity
  have hc0 : c ≠ 0 := hc.ne'
  have hf0 : (m.factorial : ℝ) ≠ 0 := by positivity
  rw [neg_mul, Real.exp_neg]
  calc x ^ n * (Real.exp (c * s))⁻¹
      = ((c * s) ^ m / m.factorial) * ((m.factorial : ℝ) / c ^ m * (1 / x ^ 2))
          * (Real.exp (c * s))⁻¹ := by
        rw [hpow]; field_simp
    _ ≤ Real.exp (c * s) * ((m.factorial : ℝ) / c ^ m * (1 / x ^ 2))
          * (Real.exp (c * s))⁻¹ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (by positivity))
          (by positivity)
    _ = (m.factorial : ℝ) / c ^ m * (1 / x ^ 2) := by field_simp

/-- Pointwise bound: `x^n` is at most `1` plus the sum over `k` of `(k + 1)^n` times the
indicator of `k + 1 ≤ x`. For finite `x ≥ 1` the term `k = x - 1` suffices; for `x = ∞` every
term is at least one, so the sum is infinite. -/
lemma pow_le_tsum (x : ℕ∞) (n : ℕ) :
    (ENat.toENNReal x) ^ n ≤ 1 + ∑' k : ℕ,
      {y : ℕ∞ | ((k + 1 : ℕ) : ℕ∞) ≤ y}.indicator (fun _ => ((k : ℝ≥0∞) + 1) ^ n) x := by
  induction x using ENat.recTopCoe with
  | top =>
    have h1 : ∑' _ : ℕ, (1 : ℝ≥0∞) = ⊤ := ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
    have h2 : ∑' k : ℕ, {y : ℕ∞ | ((k + 1 : ℕ) : ℕ∞) ≤ y}.indicator
        (fun _ => ((k : ℝ≥0∞) + 1) ^ n) ⊤ = ⊤ := by
      refine top_unique (h1.symm.le.trans (ENNReal.tsum_le_tsum fun k => ?_))
      rw [Set.indicator_of_mem (by simp)]
      exact one_le_pow₀ le_add_self
    rw [h2, add_top]
    exact le_top
  | coe m =>
    rcases m with _ | j
    · refine le_add_right ?_
      simp only [Nat.cast_zero, ENat.toENNReal_zero]
      exact pow_le_one₀ le_rfl zero_le_one
    · refine le_add_left (le_trans ?_ (ENNReal.le_tsum j))
      rw [Set.indicator_of_mem (by simp)]
      simp

end MomentsProof

open MomentsProof in
/-- Below `ρ_c`, the number of jumps from the origin when `ℤ^d` is stabilized has finite moments
of every order, given its stretched exponential tail. -/
theorem Moments_holds : Moments := by
  intro d lam hd hlam hTail p hp n
  have : IsProbabilityMeasure (stackMeasure d lam p) := stackProb_holds d lam p (by omega) hlam
  obtain ⟨C, c, hc, hC⟩ := hTail p hp
  set P := stackMeasure d lam p
  -- Measurable sets containing the events `k + 1 ≤ X` with the same measure.
  set S : ℕ → Set (Stacks d) :=
    fun k => toMeasurable P {ω | ((k + 1 : ℕ) : ℕ∞) ≤ jumpsInf d ω 0} with hS
  have hmeas : ∀ k, MeasurableSet (S k) := fun k => measurableSet_toMeasurable _ _
  set f : ℕ → ℝ := fun k =>
    max C 0 * (((k : ℝ) + 1) ^ n * Real.exp (-c * Real.sqrt ((k : ℝ) + 1))) with hf
  have hf0 : ∀ k, 0 ≤ f k := fun k => by positivity
  have hfs : Summable f := (summable_pow_mul_exp n hc).mul_left _
  have hpt : ∀ ω, (ENat.toENNReal (jumpsInf d ω 0)) ^ n
      ≤ 1 + ∑' k, (S k).indicator (fun _ => ((k : ℝ≥0∞) + 1) ^ n) ω := by
    intro ω
    refine (pow_le_tsum _ n).trans (add_le_add le_rfl (ENNReal.tsum_le_tsum fun k => ?_))
    by_cases h : ((k + 1 : ℕ) : ℕ∞) ≤ jumpsInf d ω 0
    · have h' : jumpsInf d ω 0 ∈ {y : ℕ∞ | ((k + 1 : ℕ) : ℕ∞) ≤ y} := h
      have h2 : ω ∈ S k :=
        subset_toMeasurable P {ω : Stacks d | ((k + 1 : ℕ) : ℕ∞) ≤ jumpsInf d ω 0} h
      rw [Set.indicator_of_mem h', Set.indicator_of_mem h2]
    · have h' : jumpsInf d ω 0 ∉ {y : ℕ∞ | ((k + 1 : ℕ) : ℕ∞) ≤ y} := h
      rw [Set.indicator_of_notMem h']
      positivity
  calc ∫⁻ ω, (ENat.toENNReal (jumpsInf d ω 0)) ^ n ∂P
      ≤ ∫⁻ ω, (1 + ∑' k, (S k).indicator (fun _ => ((k : ℝ≥0∞) + 1) ^ n) ω) ∂P :=
        lintegral_mono hpt
    _ = 1 + ∑' k : ℕ, ((k : ℝ≥0∞) + 1) ^ n * P (S k) := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul,
          lintegral_tsum fun k => (measurable_const.indicator (hmeas k)).aemeasurable]
        simp_rw [lintegral_indicator_const (hmeas _)]
    _ ≤ 1 + ∑' k, ENNReal.ofReal (f k) := by
        refine add_le_add le_rfl (ENNReal.tsum_le_tsum fun k => ?_)
        rw [hS, measure_toMeasurable]
        have e1 : ((k : ℝ≥0∞) + 1) ^ n = ENNReal.ofReal (((k : ℝ) + 1) ^ n) := by
          rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_add (by positivity) zero_le_one,
            ENNReal.ofReal_natCast, ENNReal.ofReal_one]
        refine (mul_le_mul_of_nonneg_left (hC (k + 1) (by omega)) (by positivity)).trans ?_
        rw [e1, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hA : 0 ≤ ((k : ℝ) + 1) ^ n * Real.exp (-c * Real.sqrt ((k : ℝ) + 1)) := by
          positivity
        push_cast
        calc ((k : ℝ) + 1) ^ n * (C * Real.exp (-c * Real.sqrt ((k : ℝ) + 1)))
            = C * (((k : ℝ) + 1) ^ n * Real.exp (-c * Real.sqrt ((k : ℝ) + 1))) := by ring
          _ ≤ f k := mul_le_mul_of_nonneg_right (le_max_left _ _) hA
    _ = 1 + ENNReal.ofReal (∑' k, f k) := by rw [ENNReal.ofReal_tsum_of_nonneg hf0 hfs]
    _ < ⊤ := ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, ENNReal.ofReal_lt_top⟩

end ArwSpread
